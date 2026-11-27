
// ============================================================================
// SHEPHERD'S CUBE — DATABASE GENERATOR
// ============================================================================
//
// Generates a diversified corner-solving database for Shepherd's Cube.
//
// Generation stages:
//
//   1. Build move transition tables.
//   2. Find shortest corner solutions using breadth-first search.
//   3. Generate corner-preserving loops.
//   4. Assign conflict-free solutions to every corner state.
//   5. Convert transformations into forward solving transformations.
//   6. Assemble and save the binary database.
//
// Node.js:
//     node create_tables.js
//
// Browser worker:
//     importScripts("create_tables.js");
//     const database = createTables();
//
// No external packages are required.
//
// ============================================================================

"use strict";


function createTables(onProgress = console.log, options = {}) {

    // ========================================================================
    // 1. CONFIGURATION
    // ========================================================================

    const CONFIG = {
        loops: 1024,
        pool: 8192,
        walk: 20,
        seed: 123456789,
        edgeMoves: 9,
        saveTransitions: true,
        ...options
    };

    CONFIG.pool = Math.max(CONFIG.pool, CONFIG.loops);

    if (![3, 9].includes(CONFIG.edgeMoves)) {
        throw new Error("Edge transition stride must be 3 or 9.");
    }

    if (
        !Number.isInteger(CONFIG.loops) ||
        CONFIG.loops < 10 ||
        CONFIG.loops > 65536
    ) {
        throw new Error("Loop count must be between 10 and 65536.");
    }


    // ========================================================================
    // 2. CUBE CONSTANTS
    // ========================================================================

    // Move numbering must match solver.js.

    const MOVE_NAMES = [
        "U", "U2", "U'",
        "R", "R2", "R'",
        "F", "F2", "F'"
    ];

    const INVERSE_MOVE = [
        2, 1, 0,
        5, 4, 3,
        8, 7, 6
    ];

    const MOVE_COUNT = MOVE_NAMES.length;

    const faceOf = move => Math.floor(move / 3);
    const powerOf = move => move % 3 + 1;

    // Exclude the fixed DBL corner and three stationary edges.

    const CORNER_POSITIONS = [0, 1, 2, 3, 4, 5, 7];
    const EDGE_POSITIONS = [0, 1, 2, 3, 4, 5, 8, 9, 11];

    const CORNER_PERMS = 5040;       // 7!
    const CORNER_ORIS = 729;         // 3^6
    const CORNER_COUNT = CORNER_PERMS * CORNER_ORIS;

    const EDGE_PERMS = 362880;       // 9!
    const EDGE_ORIS = 256;           // 2^8
    const EDGE_COUNT = EDGE_PERMS * EDGE_ORIS;

    const WING_MASK = 0x03ffffff;
    const UNVISITED = 255;


    // ========================================================================
    // 3. SEEDED RANDOM NUMBER GENERATOR
    // ========================================================================

    // Xorshift32 makes database generation reproducible.

    let randomSeed = CONFIG.seed >>> 0;

    if (randomSeed === 0) {
        throw new Error("Random seed must be nonzero.");
    }

    function random32() {
        randomSeed ^= randomSeed << 13;
        randomSeed ^= randomSeed >>> 17;
        randomSeed ^= randomSeed << 5;

        return randomSeed >>> 0;
    }

    // Rejection sampling avoids modulo bias.

    function randomInt(n) {
        const range = 2 ** 32;
        const limit = range - range % n;

        let value;

        do {
            value = random32();
        } while (value >= limit);

        return value % n;
    }


    // ========================================================================
    // 4. PERMUTATION RANKING
    // ========================================================================

    // Factorials from 0! through 9!.

    const FACT = new Uint32Array(10);

    FACT[0] = 1;

    for (let i = 1; i < FACT.length; i++) {
        FACT[i] = FACT[i - 1] * i;
    }

    // Number of set bits in every possible nine-bit integer.

    const POPCOUNT = new Uint8Array(512);

    for (let i = 1; i < POPCOUNT.length; i++) {
        POPCOUNT[i] = POPCOUNT[i >>> 1] + (i & 1);
    }


    // Encode a permutation as its Lehmer rank.
    // The identity permutation has rank zero.

    function rankPermutation(permutation) {
        const n = permutation.length;

        let rank = 0;
        let available = (1 << n) - 1;

        for (let i = 0; i < n; i++) {
            const bit = 1 << permutation[i];
            const smaller = POPCOUNT[available & (bit - 1)];

            rank += smaller * FACT[n - 1 - i];
            available ^= bit;
        }

        return rank;
    }


    // Decode a permutation rank into an existing array.
    // Reusing arrays avoids unnecessary allocations.

    function unrankPermutation(rank, n, out, offset = 0) {
        let available = (1 << n) - 1;

        for (let i = 0; i < n; i++) {
            const factorial = FACT[n - 1 - i];

            let digit = Math.floor(rank / factorial);
            rank %= factorial;

            let mask = available;

            while (digit-- > 0) {
                mask &= mask - 1;
            }

            const bit = mask & -mask;

            out[offset + i] = 31 - Math.clz32(bit);
            available ^= bit;
        }

        return out;
    }


    // Permutation parity: 0 = even, 1 = odd.

    function permutationParity(rank, n) {
        let parity = 0;

        for (let i = n - 1; i >= 1; i--) {
            parity ^= Math.floor(rank / FACT[i]) & 1;
            rank %= FACT[i];
        }

        return parity;
    }


    // Cache corner permutation parity.

    const CORNER_PARITY = new Uint8Array(CORNER_PERMS);

    for (let p = 0; p < CORNER_PERMS; p++) {
        CORNER_PARITY[p] = permutationParity(p, 7);
    }

    function cornerParity(state) {
        return CORNER_PARITY[Math.floor(state / CORNER_ORIS)];
    }


    // Consecutive permutation ranks 2k and 2k+1 have opposite parity.
    // This allows one permutation bit to be omitted from storage.

    const EDGE_PAIR_PARITY = new Uint8Array(EDGE_PERMS / 2);

    for (let i = 0; i < EDGE_PAIR_PARITY.length; i++) {
        EDGE_PAIR_PARITY[i] = permutationParity(i * 2, 9);
    }


    // ========================================================================
    // 5. MOVE DEFINITIONS
    // ========================================================================
    //
    // Corner order:
    //     URF UFL ULB UBR DFR DLF DBL DRB
    //
    // Edge order:
    //     UR UF UL UB DR DF DL DB FR FL BL BR
    //
    // cp = corner permutation
    // co = corner orientation change
    // ep = edge permutation
    // eo = edge orientation change
    //
    // Permutations use destination-to-source notation:
    //     new[i] = old[permutation[i]]
    //
    // ========================================================================

    const BASE_MOVES = [

        // U quarter turn
        {
            cp: [3, 0, 1, 2, 4, 5, 6, 7],
            co: [0, 0, 0, 0, 0, 0, 0, 0],

            ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
            eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        },

        // R quarter turn
        {
            cp: [4, 1, 2, 0, 7, 5, 6, 3],
            co: [2, 0, 0, 1, 1, 0, 0, 2],

            ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
            eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        },

        // F quarter turn
        {
            cp: [1, 5, 2, 3, 0, 4, 6, 7],
            co: [1, 2, 0, 0, 2, 1, 0, 0],

            ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
            eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]
        }
    ];


    // Compose two moves: apply a first, then b.

    function composeMoves(a, b) {
        return {
            cp: b.cp.map(source => a.cp[source]),

            co: b.cp.map((source, i) =>
                (a.co[source] + b.co[i]) % 3
            ),

            ep: b.ep.map(source => a.ep[source]),

            eo: b.ep.map((source, i) =>
                a.eo[source] ^ b.eo[i]
            )
        };
    }


    // Remove stationary pieces and renumber movable pieces.

    function compressMove(move) {
        return {
            cp: CORNER_POSITIONS.map(i =>
                CORNER_POSITIONS.indexOf(move.cp[i])
            ),

            co: CORNER_POSITIONS.map(i => move.co[i]),

            ep: EDGE_POSITIONS.map(i =>
                EDGE_POSITIONS.indexOf(move.ep[i])
            ),

            eo: EDGE_POSITIONS.map(i => move.eo[i])
        };
    }


    // Generate quarter turns, half turns and inverse quarter turns.

    const MOVES = [];

    for (const quarterTurn of BASE_MOVES) {
        let move = quarterTurn;

        for (let power = 1; power <= 3; power++) {
            MOVES.push(compressMove(move));
            move = composeMoves(move, quarterTurn);
        }
    }


    // ========================================================================
    // 6. ORIENTATION ENCODING
    // ========================================================================

    // Six independent corner twists are stored in base three.
    // The seventh is determined by the zero-sum constraint.

    function rankCornerOrientation(orientation) {
        let rank = 0;

        for (let i = 0; i < 6; i++) {
            rank = rank * 3 + orientation[i];
        }

        return rank;
    }


    function unrankCornerOrientation(rank, out) {
        let sum = 0;

        for (let i = 5; i >= 0; i--) {
            out[i] = rank % 3;
            sum += out[i];

            rank = Math.floor(rank / 3);
        }

        out[6] = (3 - sum % 3) % 3;

        return out;
    }


    // Eight independent wing flips are stored as bits.
    // The ninth is determined by even orientation parity.

    function rankEdgeOrientation(orientation) {
        let rank = 0;

        for (let i = 0; i < 8; i++) {
            rank |= orientation[i] << i;
        }

        return rank;
    }


    function orientationAt(code, position) {
        if (position === 8) {
            return POPCOUNT[code & 255] & 1;
        }

        return (code >>> position) & 1;
    }


    function unrankEdgeOrientation(rank, out) {
        for (let i = 0; i < 9; i++) {
            out[i] = orientationAt(rank, i);
        }

        return out;
    }


    // ========================================================================
    // 7. CENTER ROTATIONS
    // ========================================================================
    //
    // Each center uses two bits:
    //
    //     U: bits 0–1
    //     R: bits 2–3
    //     F: bits 4–5
    //
    // Center rotations are independent and operate modulo four.
    // ========================================================================

    function addCenters(a, b) {
        return (
            ((a + b) & 3) |
            ((((a >>> 2) + (b >>> 2)) & 3) << 2) |
            ((((a >>> 4) + (b >>> 4)) & 3) << 4)
        );
    }


    function invertCenter(code) {
        return (
            ((-code) & 3) |
            (((-(code >>> 2)) & 3) << 2) |
            (((-(code >>> 4)) & 3) << 4)
        );
    }


    // ========================================================================
    // 8. TRANSITION TABLES
    // ========================================================================

    let cornerPermMove;
    let cornerOriMove;

    let edgePermMove;
    let edgeOriMove;

    let centerMove;
    let decodedPermutations;


    // Precompute permutation changes for every state and move.
    //
    // Stride 3 stores quarter turns only.
    // Stride 9 stores all nine moves.

    function buildPermutationMoves(n, count, key, stride, Type) {
        const table = new Type(count * stride);

        const current = new Uint8Array(n);
        const next = new Uint8Array(n);

        for (let rank = 0; rank < count; rank++) {
            unrankPermutation(rank, n, current);

            for (let j = 0; j < stride; j++) {
                const move = stride === 3 ? j * 3 : j;
                const permutation = MOVES[move][key];

                for (let i = 0; i < n; i++) {
                    next[i] = current[permutation[i]];
                }

                table[rank * stride + j] = rankPermutation(next);
            }
        }

        return table;
    }


    // Precompute orientation changes.
    // Corners use modulo three; wings use modulo two.

    function buildOrientationMoves(
        n,
        count,
        permutationKey,
        orientationKey,
        decode,
        encode,
        modulus,
        Type
    ) {
        const table = new Type(count * MOVE_COUNT);

        const current = new Uint8Array(n);
        const next = new Uint8Array(n);

        for (let rank = 0; rank < count; rank++) {
            decode(rank, current);

            for (let m = 0; m < MOVE_COUNT; m++) {
                const move = MOVES[m];

                for (let i = 0; i < n; i++) {
                    const source = move[permutationKey][i];

                    next[i] = (
                        current[source] + move[orientationKey][i]
                    ) % modulus;
                }

                table[rank * MOVE_COUNT + m] = encode(next);
            }
        }

        return table;
    }


    function buildTransitions() {
        cornerPermMove = buildPermutationMoves(
            7, CORNER_PERMS, "cp", 9, Uint16Array
        );

        cornerOriMove = buildOrientationMoves(
            7, CORNER_ORIS, "cp", "co",
            unrankCornerOrientation,
            rankCornerOrientation,
            3, Uint16Array
        );

        edgePermMove = buildPermutationMoves(
            9, EDGE_PERMS, "ep",
            CONFIG.edgeMoves, Uint32Array
        );

        edgeOriMove = buildOrientationMoves(
            9, EDGE_ORIS, "ep", "eo",
            unrankEdgeOrientation,
            rankEdgeOrientation,
            2, Uint8Array
        );

        // All 64 center configurations.

        centerMove = new Uint8Array(64 * MOVE_COUNT);

        for (let center = 0; center < 64; center++) {
            for (let m = 0; m < MOVE_COUNT; m++) {
                const rotation = powerOf(m) << (2 * faceOf(m));

                centerMove[center * MOVE_COUNT + m] =
                    addCenters(center, rotation);
            }
        }

        // Cache decoded permutations for fast wing composition.

        decodedPermutations = new Uint8Array(EDGE_PERMS * 9);

        for (let p = 0; p < EDGE_PERMS; p++) {
            unrankPermutation(p, 9, decodedPermutations, p * 9);
        }
    }


    // ========================================================================
    // 9. APPLY INDIVIDUAL MOVES
    // ========================================================================

    // Corner state = permutation rank * 729 + orientation rank.

    function nextCorner(state, move) {
        const p = Math.floor(state / CORNER_ORIS);
        const o = state % CORNER_ORIS;

        return (
            cornerPermMove[p * 9 + move] * CORNER_ORIS +
            cornerOriMove[o * 9 + move]
        );
    }


    // Wing state = permutation rank * 256 + orientation bits.

    function nextWing(state, move) {
        let p = state >>> 8;
        const o = state & 255;

        if (CONFIG.edgeMoves === 9) {
            p = edgePermMove[p * 9 + move];
        } else {
            const face = faceOf(move);
            const power = powerOf(move);

            for (let i = 0; i < power; i++) {
                p = edgePermMove[p * 3 + face];
            }
        }

        return p * 256 + edgeOriMove[o * 9 + move];
    }


    function nextCenter(state, move) {
        return centerMove[state * 9 + move];
    }


    // ========================================================================
    // 10. WING TRANSFORMATIONS
    // ========================================================================

    // Reusable arrays avoid allocations during database generation.

    const permutationScratch = new Uint8Array(9);
    const inverseScratch = new Uint8Array(9);


    // Apply wing transformation a, followed by transformation b.

    function composeWings(a, b) {
        const offsetA = (a >>> 8) * 9;
        const offsetB = (b >>> 8) * 9;

        let orientation = 0;

        for (let i = 0; i < 9; i++) {
            const source = decodedPermutations[offsetB + i];

            permutationScratch[i] =
                decodedPermutations[offsetA + source];

            if (i < 8) {
                orientation |= (
                    orientationAt(a, source) ^
                    orientationAt(b, i)
                ) << i;
            }
        }

        return rankPermutation(permutationScratch) * 256 +
            orientation;
    }


    // Compute the inverse wing transformation.

    function invertWing(code) {
        const offset = (code >>> 8) * 9;

        for (let i = 0; i < 9; i++) {
            inverseScratch[decodedPermutations[offset + i]] = i;
        }

        let orientation = 0;

        for (let i = 0; i < 8; i++) {
            orientation |= orientationAt(
                code, inverseScratch[i]
            ) << i;
        }

        return rankPermutation(inverseScratch) * 256 +
            orientation;
    }


    // ========================================================================
    // 11. PACKED TRANSFORMATIONS
    // ========================================================================
    //
    // Each wing/center transformation occupies 32 bits:
    //
    //     Bits  0–7  : wing orientations
    //     Bits  8–25 : compressed wing permutation
    //     Bits 26–31 : center rotations
    //
    // The lowest permutation-rank bit is recovered using corner parity.
    // ========================================================================

    function packTransformation(wing, center) {
        const pair = wing >>> 9;
        const orientation = wing & 255;

        return (
            (center << 26) |
            (pair << 8) |
            orientation
        ) >>> 0;
    }


    function unpackWing(packed, requiredParity) {
        const compressed = packed & WING_MASK;

        const pair = compressed >>> 8;
        const orientation = compressed & 255;

        const lowBit = EDGE_PAIR_PARITY[pair] ^ requiredParity;
        const permutation = pair * 2 + lowBit;

        return permutation * 256 + orientation;
    }


    function unpackCenter(packed) {
        return packed >>> 26;
    }


    // ========================================================================
    // 12. PACKED LOOP INDICES
    // ========================================================================

    // Store fixed-width loop indices consecutively in 32-bit words.
    // An individual index may cross a word boundary.

    class PackedIndices {

        constructor(count, bits) {
            this.bits = bits;
            this.mask = (1 << bits) - 1;

            this.words = new Uint32Array(
                Math.ceil(count * bits / 32)
            );
        }

        set(index, value) {
            const position = index * this.bits;

            const word = Math.floor(position / 32);
            const shift = position % 32;

            this.words[word] = (
                (this.words[word] & ~(this.mask << shift)) |
                (value << shift)
            ) >>> 0;

            // Write remaining bits into the following word.

            if (shift + this.bits > 32) {
                const highBits = shift + this.bits - 32;
                const highMask = (1 << highBits) - 1;

                this.words[word + 1] = (
                    (this.words[word + 1] & ~highMask) |
                    (value >>> (32 - shift))
                ) >>> 0;
            }
        }
    }


    // ========================================================================
    // 13. SHORTEST CORNER DATABASE
    // ========================================================================
    //
    // Breadth-first search visits every corner configuration.
    //
    // Each parent byte contains:
    //
    //     Low four bits  : move toward the solved state
    //     High four bits : shortest distance
    //
    // Base transformations initially run from solved to scrambled.
    // ========================================================================

    let parent;
    let baseTransform;


    function parentMove(state) {
        return parent[state] & 15;
    }


    function cornerDistance(state) {
        return parent[state] >>> 4;
    }


    function buildBaseDatabase() {
        parent = new Uint8Array(CORNER_COUNT);
        parent.fill(UNVISITED);

        baseTransform = new Uint32Array(CORNER_COUNT);

        // A fixed-size queue is faster than Array.shift().

        const queue = new Uint32Array(CORNER_COUNT);

        let head = 0;
        let tail = 1;

        queue[0] = 0;
        parent[0] = 15;

        while (head < tail) {
            const state = queue[head++];
            const distance = cornerDistance(state);

            const wing = unpackWing(
                baseTransform[state],
                cornerParity(state)
            );

            const center = unpackCenter(baseTransform[state]);

            for (let m = 0; m < MOVE_COUNT; m++) {
                const next = nextCorner(state, m);

                if (parent[next] !== UNVISITED) {
                    continue;
                }

                const d = distance + 1;

                if (d >= 15) {
                    throw new Error("Corner distance overflow.");
                }

                // The inverse move points back toward solved.

                parent[next] = (d << 4) | INVERSE_MOVE[m];

                baseTransform[next] = packTransformation(
                    nextWing(wing, m),
                    nextCenter(center, m)
                );

                queue[tail++] = next;
            }
        }

        // An incomplete database cannot be used by the solver.

        if (tail !== CORNER_COUNT) {
            throw new Error("Incomplete corner database.");
        }
    }


    // Follow parent moves to reconstruct a shortest corner solution.

    function shortestCornerSolution(state) {
        const sequence = [];

        while (state !== 0) {
            const move = parentMove(state);

            sequence.push(move);
            state = nextCorner(state, move);
        }

        return sequence;
    }


    // ========================================================================
    // 14. MOVE SEQUENCE UTILITIES
    // ========================================================================

    // Combine consecutive moves on the same face.
    //
    // Examples:
    //     U U   -> U2
    //     R R'  -> identity
    //     F2 F' -> F

    function simplifySequence(sequence) {
        const result = [];

        for (const move of sequence) {
            const last = result[result.length - 1];

            if (
                result.length > 0 &&
                faceOf(last) === faceOf(move)
            ) {
                result.pop();

                const power = (powerOf(last) + powerOf(move)) % 4;

                if (power !== 0) {
                    result.push(faceOf(move) * 3 + power - 1);
                }
            } else {
                result.push(move);
            }
        }

        return result;
    }


    // Apply a sequence to an encoded cube state.

    function evaluateSequence(
        sequence,
        corner = 0,
        wing = 0,
        center = 0
    ) {
        for (const move of sequence) {
            corner = nextCorner(corner, move);
            wing = nextWing(wing, move);
            center = nextCenter(center, move);
        }

        return { corner, wing, center };
    }


    // Generate a random walk without consecutive same-face moves.

    function randomSequence(length) {
        const sequence = [];

        let previousFace = -1;

        for (let i = 0; i < length; i++) {
            const face = previousFace === -1
                ? randomInt(3)
                : (previousFace + 1 + randomInt(2)) % 3;

            sequence.push(face * 3 + randomInt(3));

            previousFace = face;
        }

        return sequence;
    }


    // ========================================================================
    // 15. CORNER-PRESERVING LOOP LIBRARY
    // ========================================================================
    //
    // A random walk followed by a shortest corner solution restores
    // the corners while generally changing the wings and centers.
    //
    // Keep the shortest sampled sequence for each distinct wing
    // transformation, then retain the shortest CONFIG.loops candidates.
    // ========================================================================

    let loopOffsets;
    let loopMoves;

    let loopCenters;
    let loopInverseWings;

    let loopCount;


    function buildLoopLibrary() {
        const pool = new Map();

        // Loop zero is always the empty identity loop.

        pool.set(0, {
            wing: 0,
            center: 0,
            sequence: []
        });

        let attempts = 0;

        const targetAttempts = CONFIG.pool * 4;
        const maxAttempts = CONFIG.pool * 100;

        while (
            attempts < maxAttempts &&
            (
                attempts < targetAttempts ||
                pool.size < CONFIG.pool
            )
        ) {
            attempts++;

            // Vary walk lengths to discover different loops.

            const length = Math.max(
                4, CONFIG.walk - 8 + randomInt(17)
            );

            const walk = randomSequence(length);
            const initial = evaluateSequence(walk);

            const solution = shortestCornerSolution(initial.corner);

            const result = evaluateSequence(
                solution,
                initial.corner,
                initial.wing,
                initial.center
            );

            // Identity-wing loops do not improve wing diversity.

            if (result.wing === 0) {
                continue;
            }

            const sequence = simplifySequence(
                walk.concat(solution)
            );

            const existing = pool.get(result.wing);

            if (
                !existing ||
                sequence.length < existing.sequence.length
            ) {
                pool.set(result.wing, {
                    wing: result.wing,
                    center: result.center,
                    sequence
                });
            }
        }

        if (pool.size < CONFIG.loops) {
            throw new Error(
                "Insufficient distinct loops. Increase walk or pool."
            );
        }

        const loops = Array.from(pool.values())
            .sort((a, b) => a.sequence.length - b.sequence.length)
            .slice(0, CONFIG.loops);

        loopCount = loops.length;

        // Store all loop sequences in one contiguous array.
        // Adjacent offsets identify the beginning and end of each loop.

        loopOffsets = new Uint32Array(loopCount + 1);
        loopCenters = new Uint8Array(loopCount);
        loopInverseWings = new Uint32Array(loopCount);

        let moveCount = 0;

        for (let k = 0; k < loopCount; k++) {
            loopOffsets[k] = moveCount;
            moveCount += loops[k].sequence.length;
        }

        loopOffsets[loopCount] = moveCount;

        loopMoves = new Uint8Array(moveCount);

        for (let k = 0; k < loopCount; k++) {
            const loop = loops[k];

            loopMoves.set(loop.sequence, loopOffsets[k]);

            loopCenters[k] = loop.center;
            loopInverseWings[k] = invertWing(loop.wing);
        }
    }


    // ========================================================================
    // 16. ASSIGN CONFLICT-FREE SOLUTIONS
    // ========================================================================
    //
    // Process corner states in increasing numerical order.
    //
    // Previously assigned neighbors can forbid at most nine distinct
    // wing transformations. Therefore, ten distinct loop candidates
    // are sufficient to guarantee a nonconflicting choice.
    //
    // Transformations are initially stored in the inverse direction.
    // ========================================================================

    let selectedTransform;
    let selectedLoop;


    function assignSolutions() {
        selectedTransform = new Uint32Array(CORNER_COUNT);

        const bits = Math.ceil(Math.log2(loopCount));

        selectedLoop = new PackedIndices(CORNER_COUNT, bits);

        const forbidden = new Uint32Array(MOVE_COUNT);

        // The solved corner state uses the identity loop.

        selectedTransform[0] = 0;
        selectedLoop.set(0, 0);

        for (let c = 1; c < CORNER_COUNT; c++) {
            const baseWing = unpackWing(
                baseTransform[c],
                cornerParity(c)
            );

            const baseCenter = unpackCenter(baseTransform[c]);

            let forbiddenCount = 0;

            // Collect conflicts from previously assigned neighbors.

            for (let m = 0; m < MOVE_COUNT; m++) {
                const neighbor = nextCorner(c, m);

                if (neighbor >= c) {
                    continue;
                }

                const neighborWing = unpackWing(
                    selectedTransform[neighbor],
                    cornerParity(neighbor)
                );

                forbidden[forbiddenCount++] = nextWing(
                    neighborWing,
                    INVERSE_MOVE[m]
                );
            }

            // Start at a random loop and try ten distinct candidates.

            const start = randomInt(loopCount);

            let chosen = -1;
            let chosenWing = 0;

            for (let j = 0; j <= MOVE_COUNT; j++) {
                const k = (start + j) % loopCount;

                // Inverse solution = inverse loop, then base transform.

                const candidate = k === 0
                    ? baseWing
                    : composeWings(loopInverseWings[k], baseWing);

                let conflict = false;

                for (let i = 0; i < forbiddenCount; i++) {
                    if (candidate === forbidden[i]) {
                        conflict = true;
                        break;
                    }
                }

                if (!conflict) {
                    chosen = k;
                    chosenWing = candidate;
                    break;
                }
            }

            if (chosen === -1) {
                throw new Error("Conflict-free assignment failed.");
            }

            const chosenCenter = addCenters(
                invertCenter(loopCenters[chosen]),
                baseCenter
            );

            selectedTransform[c] = packTransformation(
                chosenWing,
                chosenCenter
            );

            selectedLoop.set(c, chosen);

            if (c % 1000000 === 0) {
                onProgress(
                    `Assigned ${c.toLocaleString()} corner states`
                );
            }
        }
    }


    // ========================================================================
    // 17. FINALIZE SOLVING TRANSFORMATIONS
    // ========================================================================

    // Convert inverse transformations into forward solving
    // transformations, as expected by solver.js.

    function finalizeTransformations() {
        for (let c = 0; c < CORNER_COUNT; c++) {
            const packed = selectedTransform[c];

            const wing = unpackWing(packed, cornerParity(c));
            const center = unpackCenter(packed);

            selectedTransform[c] = packTransformation(
                invertWing(wing),
                invertCenter(center)
            );
        }

        // Release arrays that are no longer required.

        baseTransform = null;
        loopInverseWings = null;
        loopCenters = null;
    }


    // ========================================================================
    // 18. ASSEMBLE THE DATABASE
    // ========================================================================
    //
    // Binary typed arrays are considerably smaller than JSON arrays.
    //
    // The manifest describes the binary layout, encoding conventions,
    // file sizes and configuration used during generation.
    // ========================================================================

    function assembleDatabase() {
        const endianTest = new Uint16Array([1]);

        if (new Uint8Array(endianTest.buffer)[0] !== 1) {
            throw new Error("Little-endian host required.");
        }

        const tables = {};
        const files = {};

        let primaryBytes = 0;
        let optionalBytes = 0;


        function addTable(filename, array, optional = false) {
            tables[filename] = array;

            files[filename] = {
                bytes: array.byteLength,
                elements: array.length,
                type: array.constructor.name,
                optional
            };

            if (optional) {
                optionalBytes += array.byteLength;
            } else {
                primaryBytes += array.byteLength;
            }
        }


        // Required database tables.

        addTable("transform.u32", selectedTransform);
        addTable("parent_distance.u8", parent);
        addTable("selected_loop_packed.u32", selectedLoop.words);

        addTable("loop_offsets.u32", loopOffsets);
        addTable("loop_moves.u8", loopMoves);

        addTable("corner_perm_move.u16", cornerPermMove);
        addTable("corner_ori_move.u16", cornerOriMove);


        // Optional runtime transition tables.

        if (CONFIG.saveTransitions) {
            addTable("edge_perm_move.u32", edgePermMove, true);
            addTable("edge_ori_move.u8", edgeOriMove, true);
            addTable("center_move.u8", centerMove, true);
        }


        // Version 2 database manifest.

        const manifest = {
            version: 2,

            description:
                "Compressed diversified Shepherd's Cube corner database",

            byteOrder: "little-endian",
            referenceCorner: "DBL",

            cornerCount: CORNER_COUNT,
            cornerPermutationCount: CORNER_PERMS,
            cornerOrientationCount: CORNER_ORIS,

            encodedWingCount: EDGE_COUNT,

            cornerPositions: CORNER_POSITIONS,
            movableEdgePositions: EDGE_POSITIONS,

            moveNames: MOVE_NAMES,

            permutationConvention: "destination-to-source",

            cornerEncoding:
                "permutationRank * 729 + orientationRank",

            wingEncoding:
                "permutationRank * 256 + orientationBits",

            transformationEncoding: {
                orientationBits: [0, 7],
                compressedPermutationBits: [8, 25],
                centerBits: [26, 31],

                permutationCompression:
                    "floor(permutationRank / 2)",

                parityRestoration:
                    "rank = 2 * pair + (parity(2 * pair) XOR cornerParity)",

                centerEncoding:
                    "U bits 0-1, R bits 2-3, F bits 4-5",

                direction:
                    "forward corner-solving transformation"
            },

            parentEncoding: {
                moveBits: [0, 3],
                distanceBits: [4, 7],
                solvedParent: 15
            },

            loopCount,

            loopIndexBits: selectedLoop.bits,

            loopIndexEncoding:
                "Consecutive packed values, least-significant bits first",

            edgeTransitionStride: CONFIG.edgeMoves,

            primaryBytes,
            optionalBytes,

            totalBinaryBytes: primaryBytes + optionalBytes,

            configuration: CONFIG,

            files
        };

        return { manifest, tables };
    }


    // ========================================================================
    // 19. GENERATION PIPELINE
    // ========================================================================

    onProgress("Building transition tables...");
    buildTransitions();


    // Preserve the original seeded random stream.
    //
    // Earlier versions consumed these random values during testing.
    // Advancing the stream preserves reproducibility without running
    // those tests.

    for (let i = 0; i < 10000; i++) {
        randomInt(CORNER_COUNT);
        randomInt(EDGE_COUNT);
        randomInt(64);
        randomInt(MOVE_COUNT);
    }

    for (let bits = 1; bits <= 16; bits++) {
        for (let i = 0; i < 343; i++) {
            randomInt(1 << bits);
        }
    }


    onProgress("Building shortest corner database...");
    buildBaseDatabase();

    onProgress("Generating corner-preserving loops...");
    buildLoopLibrary();

    onProgress("Assigning conflict-free solutions...");
    assignSolutions();

    onProgress("Finalizing solving transformations...");
    finalizeTransformations();

    onProgress("Assembling database...");
    const database = assembleDatabase();

    onProgress("Database generation complete.");

    return database;
}


// ============================================================================
// 20. SAVE DATABASE TO DISK
// ============================================================================
//
// This function is used only by Node.js.
//
// Files are saved in the "tables" directory alongside this script,
// regardless of the current working directory.
//
// The manifest is written last so it indicates completed generation.
// ============================================================================

function saveTables(database) {
    const fs = require("node:fs");
    const path = require("node:path");

    const directory = path.join(__dirname, "tables");

    fs.mkdirSync(directory, { recursive: true });

    const manifestPath = path.join(directory, "manifest.json");

    // Remove any old manifest before replacing the binary files.

    fs.rmSync(manifestPath, { force: true });

    console.log("\nSaving database to:");
    console.log(directory);
    console.log();

    for (const [filename, array] of Object.entries(database.tables)) {
        const filePath = path.join(directory, filename);

        // Preserve the exact binary representation of each typed array.

        const buffer = Buffer.from(
            array.buffer,
            array.byteOffset,
            array.byteLength
        );

        fs.writeFileSync(filePath, buffer);

        const size = (array.byteLength / 1e6).toFixed(3);

        console.log(`${filename.padEnd(30)} ${size} MB`);
    }

    fs.writeFileSync(
        manifestPath,
        JSON.stringify(database.manifest, null, 4),
        "utf8"
    );

    console.log("\nDatabase saved successfully.");

    console.log(
        "Total size:",
        (database.manifest.totalBinaryBytes / 1e6).toFixed(2),
        "MB"
    );
}


// ============================================================================
// 21. PROGRAM ENTRY POINT
// ============================================================================
//
// Node.js:
//     Generate and save the database when executed directly.
//
// Browser:
//     Expose createTables() for use by solver.js.
//
// Importing the generator does not automatically start generation.
// ============================================================================

if (
    typeof module !== "undefined" &&
    typeof require === "function"
) {
    module.exports = { createTables, saveTables };

    if (require.main === module) {
        const start = Date.now();

        try {
            const database = createTables();

            saveTables(database);

            console.log(
                "Elapsed time:",
                ((Date.now() - start) / 1000).toFixed(2),
                "seconds"
            );
        } catch (error) {
            console.error("Database generation failed:", error.message);

            process.exitCode = 1;
        }
    }
} else {
    globalThis.createTables = createTables;
}