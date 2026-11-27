
// ============================================================================
// SHEPHERD'S CUBE — SOLVER AND INTERFACE
// ============================================================================
//
// This file runs in two environments:
//
//   Web Worker:
//       Loads the database, manages cube coordinates and searches for solutions.
//
//   Browser Window:
//       Renders the cube, animates moves and handles user interaction.
//
// Database loading order:
//
//   1. Precomputed files in the repository's "tables" directory.
//   2. Previously generated tables stored in IndexedDB.
//   3. Automatic generation using create_tables.js.
//
// No external libraries are required.
//
// ============================================================================

"use strict";


// ============================================================================
// SHARED CONFIGURATION
// ============================================================================

const TABLE_DIRECTORY = "tables";
const GENERATOR_FILE = "create_tables.js";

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

const SCRAMBLE_LENGTH = 40;
const MAX_DEPTH = 7;
const MAX_NODES = 10000000;

const faceOf = move => Math.floor(move / 3);
const powerOf = move => move % 3 + 1;


// Determine whether this script is running in a worker or browser window.

if (typeof document === "undefined") {
    initializeWorker();
} else {
    initializeInterface();
}


// ============================================================================
// PART ONE — SOLVER WEB WORKER
// ============================================================================

function initializeWorker() {

    // ========================================================================
    // 1. CUBE CONSTANTS
    // ========================================================================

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

    const SOLVED = {
        corner: 0,
        wing: 0,
        center: 0
    };

    // The database may store either three or nine edge moves per state.

    let edgeStride = 9;


    // Reject invalid input or incompatible database files.

    function assert(condition, message = "Invalid cube data") {
        if (!condition) {
            throw new Error(message);
        }
    }


    // Send progress messages to the browser interface.

    function progress(message) {
        self.postMessage({ progress: message });
    }


    // ========================================================================
    // 2. PERMUTATION RANKING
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


    // Encode a permutation as a Lehmer rank.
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


    // Cache the parity of every corner permutation.

    const CORNER_PARITY = new Uint8Array(CORNER_PERMS);

    for (let p = 0; p < CORNER_PERMS; p++) {
        CORNER_PARITY[p] = permutationParity(p, 7);
    }

    function cornerParity(state) {
        return CORNER_PARITY[Math.floor(state / CORNER_ORIS)];
    }


    // Consecutive permutation ranks 2k and 2k+1 have opposite parity.
    // This allows us to recover the missing bit in packed wing states.

    const EDGE_PAIR_PARITY = new Uint8Array(EDGE_PERMS / 2);

    for (let i = 0; i < EDGE_PAIR_PARITY.length; i++) {
        EDGE_PAIR_PARITY[i] = permutationParity(i * 2, 9);
    }


    // ========================================================================
    // 3. CUBE MOVE DEFINITIONS
    // ========================================================================
    //
    // Corner order:
    //     URF UFL ULB UBR DFR DLF DBL DRB
    //
    // Edge order:
    //     UR UF UL UB DR DF DL DB FR FL BL BR
    //
    // cp = corner permutation
    // co = corner orientation
    // ep = edge permutation
    // eo = edge orientation
    //
    // Permutations use destination-to-source notation.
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


    // Apply move a, followed by move b.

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


    // Generate all nine legal moves from the three quarter turns.

    const MOVES = [];

    for (const quarterTurn of BASE_MOVES) {
        let move = quarterTurn;

        for (let power = 1; power <= 3; power++) {
            MOVES.push(compressMove(move));
            move = composeMoves(move, quarterTurn);
        }
    }


    // ========================================================================
    // 4. WING ORIENTATIONS AND CENTER ROTATIONS
    // ========================================================================

    // Eight wing flips are stored explicitly.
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


    // Center rotations occupy six bits:
    //
    //     U: bits 0–1
    //     R: bits 2–3
    //     F: bits 4–5
    //
    // Each rotation is added independently modulo four.

    function addCenters(a, b) {
        return (
            ((a + b) & 3) |
            ((((a >>> 2) + (b >>> 2)) & 3) << 2) |
            ((((a >>> 4) + (b >>> 4)) & 3) << 4)
        );
    }


    // ========================================================================
    // 5. DATABASE STORAGE
    // ========================================================================

    // Main corner database.

    let parent;
    let selectedTransform;

    let loopWords;
    let loopBits;

    // Corner-preserving loop library.

    let loopOffsets;
    let loopMoves;

    // Move transition tables.

    let cornerPermMove;
    let cornerOriMove;

    let edgePermMove;
    let edgeOriMove;

    let centerMove;

    // Decoded wing permutations accelerate transformation composition.

    let decodedPermutations;


    // ========================================================================
    // 6. OPTIONAL TRANSITION TABLE GENERATION
    // ========================================================================
    //
    // The primary database must exist, but optional wing transition
    // tables can be reconstructed if they were not saved.
    //
    // ========================================================================

    function buildEdgePermutationMoves() {
        const table = new Uint32Array(EDGE_PERMS * edgeStride);

        const current = new Uint8Array(9);
        const next = new Uint8Array(9);

        for (let rank = 0; rank < EDGE_PERMS; rank++) {
            unrankPermutation(rank, 9, current);

            for (let j = 0; j < edgeStride; j++) {
                const move = edgeStride === 3 ? j * 3 : j;
                const permutation = MOVES[move].ep;

                for (let i = 0; i < 9; i++) {
                    next[i] = current[permutation[i]];
                }

                table[rank * edgeStride + j] =
                    rankPermutation(next);
            }
        }

        return table;
    }


    function buildEdgeOrientationMoves() {
        const table = new Uint8Array(EDGE_ORIS * MOVE_COUNT);

        const current = new Uint8Array(9);
        const next = new Uint8Array(9);

        for (let rank = 0; rank < EDGE_ORIS; rank++) {
            unrankEdgeOrientation(rank, current);

            for (let m = 0; m < MOVE_COUNT; m++) {
                const move = MOVES[m];

                for (let i = 0; i < 9; i++) {
                    next[i] = current[move.ep[i]] ^ move.eo[i];
                }

                table[rank * MOVE_COUNT + m] =
                    rankEdgeOrientation(next);
            }
        }

        return table;
    }


    // The center transition table is small enough to build directly.

    function buildCenterMoves() {
        const table = new Uint8Array(64 * MOVE_COUNT);

        for (let center = 0; center < 64; center++) {
            for (let m = 0; m < MOVE_COUNT; m++) {
                const rotation = powerOf(m) << (2 * faceOf(m));

                table[center * MOVE_COUNT + m] =
                    addCenters(center, rotation);
            }
        }

        return table;
    }


    // Decode every wing permutation once rather than during each search.

    function buildDecodedPermutations() {
        const table = new Uint8Array(EDGE_PERMS * 9);

        for (let p = 0; p < EDGE_PERMS; p++) {
            unrankPermutation(p, 9, table, p * 9);
        }

        return table;
    }


    // ========================================================================
    // 7. BROWSER DATABASE CACHE
    // ========================================================================
    //
    // IndexedDB is used only as a fallback when repository tables
    // are unavailable.
    //
    // Generated tables persist between visits, provided browser
    // storage is available.
    //
    // ========================================================================

    const CACHE_NAME = "shepherd-cube-tables-v2";
    const CACHE_STORE = "database";
    const CACHE_KEY = "tables";


    function openCache() {
        return new Promise((resolve, reject) => {
            const request = indexedDB.open(CACHE_NAME, 1);

            request.onupgradeneeded = () => {
                request.result.createObjectStore(CACHE_STORE);
            };

            request.onsuccess = () => {
                resolve(request.result);
            };

            request.onerror = () => {
                reject(request.error);
            };
        });
    }


    // Without an argument, read the cache.
    // With an argument, save the supplied database.

    async function cacheDatabase(database) {
        const db = await openCache();

        try {
            return await new Promise((resolve, reject) => {
                const mode = database ? "readwrite" : "readonly";

                const transaction = db.transaction(CACHE_STORE, mode);
                const store = transaction.objectStore(CACHE_STORE);

                const request = database
                    ? store.put(database, CACHE_KEY)
                    : store.get(CACHE_KEY);

                transaction.oncomplete = () => {
                    resolve(request.result);
                };

                transaction.onerror = transaction.onabort = () => {
                    reject(transaction.error);
                };
            });

        } finally {
            db.close();
        }
    }


    // ========================================================================
    // 8. LOAD OR GENERATE THE DATABASE
    // ========================================================================
    //
    // Loading order:
    //
    //   1. Repository tables.
    //   2. IndexedDB cache.
    //   3. Generate a new database.
    //
    // Repository files always take priority.
    //
    // ========================================================================

    async function loadDatabase() {

        // First try the precomputed repository files.

        progress("Loading repository tables...");

        try {
            return await installDatabase();

        } catch (error) {
            console.warn("Repository tables unavailable:", error);
        }


        // Next try previously generated browser tables.

        progress("Checking browser cache...");

        try {
            const cached = await cacheDatabase();

            if (cached) {
                return await installDatabase(cached);
            }

        } catch (error) {
            console.warn("Browser cache unavailable:", error);
        }


        // Neither source was usable. Generate a new database.

        progress("Tables unavailable. Generating database...");

        try {
            const url = new URL(GENERATOR_FILE, self.location.href);

            importScripts(url.href);

        } catch (error) {
            throw new Error(
                "Cannot load create_tables.js. " +
                "Check that it is beside solver.js. " +
                error.message
            );
        }

        assert(
            typeof self.createTables === "function",
            "Database generator is missing createTables()."
        );

        const generated = self.createTables(progress);

        const manifest = await installDatabase(generated);


        // Saving the browser cache is optional.
        // The solver can continue if browser storage fails.

        try {
            progress("Saving generated tables to browser cache...");

            await cacheDatabase(generated);

        } catch (error) {
            console.warn("Could not save browser cache:", error);

            progress("Tables available for this session only.");
        }

        return manifest;
    }


    // ========================================================================
    // 9. INSTALL AND VALIDATE DATABASE TABLES
    // ========================================================================
    //
    // With no argument, fetch the binary files from the repository.
    //
    // With a database argument, use the supplied typed arrays.
    // Both sources use exactly the same version 2 binary format.
    //
    // ========================================================================

    async function installDatabase(database = null) {

        // Resolve relative paths correctly on GitHub Pages.

        function tableURL(filename) {
            return new URL(
                `${TABLE_DIRECTORY}/${filename}`,
                self.location.href
            );
        }


        // Fetch a required or optional repository file.

        async function fetchFile(filename, optional = false) {
            const response = await fetch(tableURL(filename));

            if (
                optional &&
                (response.status === 404 || response.status === 410)
            ) {
                return null;
            }

            if (!response.ok) {
                throw new Error(
                    `${filename}: HTTP ${response.status}`
                );
            }

            return response;
        }


        // Read and validate the database manifest.

        const manifest = database
            ? database.manifest
            : await (await fetchFile("manifest.json")).json();

        assert(
            manifest.version === 2,
            "Unsupported database version."
        );

        assert(
            manifest.cornerCount === CORNER_COUNT,
            "Incorrect corner database size."
        );

        assert(
            JSON.stringify(manifest.moveNames) ===
                JSON.stringify(MOVE_NAMES),
            "Database move numbering does not match."
        );

        assert(
            new Uint8Array(new Uint16Array([1]).buffer)[0] === 1,
            "Little-endian host required."
        );

        edgeStride = manifest.edgeTransitionStride;

        assert(
            [3, 9].includes(edgeStride),
            "Invalid edge transition stride."
        );


        // Read a binary table and verify its exact size.

        async function read(filename, Type, count, optional = false) {

            // Cached or newly generated database.

            if (database) {
                const array = database.tables[filename];

                if (!array && optional) {
                    return null;
                }

                assert(
                    array instanceof Type && array.length === count,
                    `${filename}: incorrect table format or size.`
                );

                return array;
            }


            // Repository database.

            const response = await fetchFile(filename, optional);

            if (!response) {
                return null;
            }

            const buffer = await response.arrayBuffer();

            assert(
                buffer.byteLength === count * Type.BYTES_PER_ELEMENT,
                `${filename}: incorrect file size.`
            );

            return new Type(buffer);
        }


        // Load the main corner database.

        parent = await read(
            "parent_distance.u8",
            Uint8Array,
            CORNER_COUNT
        );

        selectedTransform = await read(
            "transform.u32",
            Uint32Array,
            CORNER_COUNT
        );


        // Load the packed loop indices.

        loopBits = manifest.loopIndexBits;

        assert(
            Number.isInteger(loopBits) &&
            loopBits >= 1 &&
            loopBits <= 16,
            "Invalid packed loop index width."
        );

        assert(
            Number.isInteger(manifest.loopCount) &&
            manifest.loopCount >= 10 &&
            manifest.loopCount <= 2 ** loopBits,
            "Invalid loop count."
        );

        loopWords = await read(
            "selected_loop_packed.u32",
            Uint32Array,
            Math.ceil(CORNER_COUNT * loopBits / 32)
        );


        // Load the corner-preserving loop library.

        loopOffsets = await read(
            "loop_offsets.u32",
            Uint32Array,
            manifest.loopCount + 1
        );

        loopMoves = await read(
            "loop_moves.u8",
            Uint8Array,
            loopOffsets[manifest.loopCount]
        );


        // Load the required corner transition tables.

        cornerPermMove = await read(
            "corner_perm_move.u16",
            Uint16Array,
            CORNER_PERMS * MOVE_COUNT
        );

        cornerOriMove = await read(
            "corner_ori_move.u16",
            Uint16Array,
            CORNER_ORIS * MOVE_COUNT
        );


        // Load optional wing transition tables.
        // Reconstruct them when they are absent.

        edgePermMove = await read(
            "edge_perm_move.u32",
            Uint32Array,
            EDGE_PERMS * edgeStride,
            true
        );

        if (!edgePermMove) {
            progress("Building wing permutation transitions...");

            edgePermMove = buildEdgePermutationMoves();
        }


        edgeOriMove = await read(
            "edge_ori_move.u8",
            Uint8Array,
            EDGE_ORIS * MOVE_COUNT,
            true
        );

        if (!edgeOriMove) {
            edgeOriMove = buildEdgeOrientationMoves();
        }


        // Construct small runtime support tables.

        centerMove = buildCenterMoves();

        decodedPermutations = buildDecodedPermutations();

        return manifest;
    }


    // ========================================================================
    // 10. APPLY INDIVIDUAL MOVES
    // ========================================================================

    // Corner state = permutation rank * 729 + orientation rank.

    function nextCorner(state, move) {
        const p = Math.floor(state / CORNER_ORIS);
        const o = state % CORNER_ORIS;

        return (
            cornerPermMove[p * MOVE_COUNT + move] * CORNER_ORIS +
            cornerOriMove[o * MOVE_COUNT + move]
        );
    }


    // Wing state = permutation rank * 256 + orientation bits.

    function nextWing(state, move) {
        let p = state >>> 8;
        const o = state & 255;

        if (edgeStride === 9) {

            // All nine transitions are available.

            p = edgePermMove[p * 9 + move];

        } else {

            // Only quarter turns are stored.
            // Repeat the quarter turn as necessary.

            const face = faceOf(move);
            const power = powerOf(move);

            for (let i = 0; i < power; i++) {
                p = edgePermMove[p * 3 + face];
            }
        }

        return p * 256 + edgeOriMove[o * MOVE_COUNT + move];
    }


    function nextCenter(state, move) {
        return centerMove[state * MOVE_COUNT + move];
    }


    // ========================================================================
    // 11. WING TRANSFORMATION COMPOSITION
    // ========================================================================

    // Reuse scratch storage to avoid allocations during the search.

    const permutationScratch = new Uint8Array(9);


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


    // ========================================================================
    // 12. UNPACK STORED TRANSFORMATIONS
    // ========================================================================
    //
    // Packed 32-bit format:
    //
    //     Bits  0–7  : wing orientations
    //     Bits  8–25 : compressed wing permutation
    //     Bits 26–31 : center rotations
    //
    // The missing permutation bit is recovered using corner parity.
    //
    // ========================================================================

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
    // 13. MOVE SEQUENCE UTILITIES
    // ========================================================================

    // Combine consecutive turns of the same face.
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


    // Reverse a sequence and invert every move.

    function inverseSequence(sequence) {
        return Array.from(sequence)
            .reverse()
            .map(move => INVERSE_MOVE[move]);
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


    // ========================================================================
    // 14. RECONSTRUCT CORNER SOLUTIONS
    // ========================================================================

    // Each parent byte contains:
    //
    //     Low four bits  : move toward solved
    //     High four bits : shortest distance

    function parentMove(state) {
        return parent[state] & 15;
    }


    function cornerDistance(state) {
        return parent[state] >>> 4;
    }


    // Follow parent moves until the corners are solved.

    function shortestCornerSolution(state) {
        const sequence = [];

        while (state !== 0) {
            const move = parentMove(state);
            const distance = cornerDistance(state);

            assert(
                move < MOVE_COUNT,
                "Invalid corner parent move."
            );

            sequence.push(move);

            state = nextCorner(state, move);

            // Prevent invalid parent chains from looping indefinitely.

            assert(
                cornerDistance(state) === distance - 1,
                "Invalid corner parent transition."
            );
        }

        return sequence;
    }


    // Extract a packed loop index.
    // The value may cross a 32-bit word boundary.

    function selectedLoopIndex(state) {
        const position = state * loopBits;

        const word = Math.floor(position / 32);
        const shift = position % 32;

        let value = loopWords[word] >>> shift;

        if (shift + loopBits > 32) {
            value |= loopWords[word + 1] << (32 - shift);
        }

        return value & ((1 << loopBits) - 1);
    }


    // Obtain a view of a stored corner-preserving loop.

    function getLoop(index) {
        assert(
            index >= 0 && index < loopOffsets.length - 1,
            "Invalid loop index."
        );

        return loopMoves.subarray(
            loopOffsets[index],
            loopOffsets[index + 1]
        );
    }


    // A selected corner solution consists of:
    //
    //     Shortest corner solution + corner-preserving loop

    function getCornerSolution(state) {
        const sequence = shortestCornerSolution(state);

        const loop = getLoop(selectedLoopIndex(state));

        for (const move of loop) {
            sequence.push(move);
        }

        return simplifySequence(sequence);
    }


    // ========================================================================
    // 15. CORNER-NORMALIZED STATE
    // ========================================================================
    //
    // Apply the precomputed corner-solving transformation without
    // explicitly replaying its move sequence.
    //
    // Once the corners are solved, only the wings and centers
    // remain. Together they form the residual search key.
    //
    // ========================================================================

    function residualKey(corner, wing, center) {
        const packed = selectedTransform[corner];

        const wingTransform = unpackWing(
            packed,
            cornerParity(corner)
        );

        const centerTransform = unpackCenter(packed);

        const residualWing = composeWings(wing, wingTransform);
        const residualCenter = addCenters(center, centerTransform);

        // Use arithmetic rather than bitwise shifts.
        // The combined key can exceed 32 bits.

        return residualWing * 64 + residualCenter;
    }


    // ========================================================================
    // 16. VALIDATE CUBE COORDINATES
    // ========================================================================

    function validateState(state) {
        assert(state, "Missing cube state.");

        assert(
            Number.isInteger(state.corner) &&
            state.corner >= 0 &&
            state.corner < CORNER_COUNT,
            "Invalid corner coordinate."
        );

        assert(
            Number.isInteger(state.wing) &&
            state.wing >= 0 &&
            state.wing < EDGE_COUNT,
            "Invalid wing coordinate."
        );

        assert(
            Number.isInteger(state.center) &&
            state.center >= 0 &&
            state.center < 64,
            "Invalid center coordinate."
        );


        // Corner and wing permutation parity must agree.

        const cp = cornerParity(state.corner);
        const ep = permutationParity(state.wing >>> 8, 9);

        assert(cp === ep, "Corner and wing parity mismatch.");


        // Total center rotation parity must also agree.

        const centerParity = (
            state.center ^
            (state.center >>> 2) ^
            (state.center >>> 4)
        ) & 1;

        assert(centerParity === cp, "Center parity mismatch.");
    }


    // ========================================================================
    // 17. BIDIRECTIONAL SEARCH
    // ========================================================================
    //
    // Search from both the solved and scrambled states.
    //
    // At each terminal node, normalize the corners using the
    // precomputed database and compare the remaining wing/center
    // configuration.
    //
    // When two normalized states match, reconstruct the solution.
    //
    // This is not an optimal solver. Search depth limits the
    // explored prefixes, not the complete solution length.
    //
    // ========================================================================

    function solve(
        initial,
        {
            maxDepth = MAX_DEPTH,
            maxNodes = MAX_NODES
        } = {}
    ) {
        assert(parent, "Database has not been loaded.");

        validateState(initial);

        assert(
            Number.isInteger(maxDepth) && maxDepth >= 0,
            "Invalid maximum search depth."
        );

        assert(
            Number.isSafeInteger(maxNodes) && maxNodes > 0,
            "Invalid maximum node count."
        );

        const start = performance.now();

        let nodes = 0;
        let depth = 0;

        let answer = null;
        let stopped = false;

        // Maps normalized states to solved-side search paths.

        const index = new Map();

        // Reusable current depth-first search path.

        const trail = [];


        // --------------------------------------------------------------------
        // Recursive depth-first search
        // --------------------------------------------------------------------

        function walk(
            corner,
            wing,
            center,
            remaining,
            lastFace,
            visit
        ) {
            if (nodes >= maxNodes) {
                stopped = true;

                return true;
            }

            nodes++;

            // Evaluate a terminal node.

            if (remaining === 0) {
                return visit(corner, wing, center);
            }


            // Explore all legal next moves.

            for (let move = 0; move < MOVE_COUNT; move++) {
                const face = faceOf(move);

                // Consecutive same-face moves are redundant.

                if (face === lastFace) {
                    continue;
                }

                trail.push(move);

                const stop = walk(
                    nextCorner(corner, move),
                    nextWing(wing, move),
                    nextCenter(center, move),
                    remaining - 1,
                    face,
                    visit
                );

                trail.pop();

                if (stop) {
                    return true;
                }
            }

            return false;
        }


        // Start a depth-first search from a complete cube state.

        function run(state, searchDepth, visit) {
            return walk(
                state.corner,
                state.wing,
                state.center,
                searchDepth,
                -1,
                visit
            );
        }


        // --------------------------------------------------------------------
        // Solved-side search
        // --------------------------------------------------------------------

        function store(corner, wing, center) {
            const key = residualKey(corner, wing, center);

            if (!index.has(key)) {
                index.set(key, {
                    corner,
                    moves: trail.slice()
                });
            }

            return false;
        }


        // --------------------------------------------------------------------
        // Scrambled-side search
        // --------------------------------------------------------------------

        function probe(corner, wing, center) {

            // The search prefix may already solve the cube.

            if (corner === 0 && wing === 0 && center === 0) {
                answer = trail.slice();

                return true;
            }


            // Look for a matching corner-normalized state.

            const key = residualKey(corner, wing, center);
            const hit = index.get(key);

            if (!hit) {
                return false;
            }


            // Reconstruct the four parts of the solution:
            //
            //     P = path from scrambled state
            //     A = scrambled-side corner solution
            //     B = solved-side corner solution
            //     Q = path from solved state
            //
            // Complete solution:
            //
            //     P A inverse(B) inverse(Q)

            const P = trail.slice();
            const A = getCornerSolution(corner);

            const B = getCornerSolution(hit.corner);
            const Q = hit.moves;

            answer = simplifySequence(
                P.concat(
                    A,
                    inverseSequence(B),
                    inverseSequence(Q)
                )
            );

            return true;
        }


        // --------------------------------------------------------------------
        // Iterative deepening
        // --------------------------------------------------------------------

        for (depth = 0; depth <= maxDepth; depth++) {

            // Extend the solved-side index.

            if (run(SOLVED, depth, store)) {
                break;
            }


            // Search from the scrambled side.

            for (let d = 0; d <= depth; d++) {
                if (run(initial, d, probe)) {
                    break;
                }
            }


            // Stop when a solution is found or the node limit is reached.

            if (answer !== null || stopped) {
                break;
            }
        }


        // Return the solution and search statistics.

        return {
            solved: answer !== null,

            moves: answer,

            solvePath: answer === null
                ? null
                : answer.map(move => MOVE_NAMES[move]).join(" "),

            moveCount: answer === null
                ? null
                : answer.length,

            timeMs: performance.now() - start,

            nodes,

            depth: Math.min(depth, maxDepth),

            indexedStates: index.size,

            reason: answer !== null
                ? null
                : stopped
                    ? "node limit"
                    : "depth limit"
        };
    }


    // ========================================================================
    // 18. RANDOM SCRAMBLE GENERATION
    // ========================================================================

    function randomCube(length = SCRAMBLE_LENGTH) {
        assert(
            Number.isInteger(length) && length >= 0,
            "Invalid scramble length."
        );

        const scramble = [];

        let previousFace = -1;

        for (let i = 0; i < length; i++) {

            // Avoid consecutive turns of the same face.

            const face = previousFace === -1
                ? Math.floor(Math.random() * 3)
                : (previousFace + 1 + Math.floor(Math.random() * 2)) % 3;

            const power = Math.floor(Math.random() * 3);

            scramble.push(face * 3 + power);

            previousFace = face;
        }

        return {
            scramble,
            state: evaluateSequence(scramble)
        };
    }


    // ========================================================================
    // 19. WEB WORKER MESSAGE HANDLER
    // ========================================================================
    //
    // The browser sends one request at a time.
    //
    // Supported requests:
    //
    //     load     : load or generate the database
    //     scramble : generate a random reachable state
    //     solve    : search for a solution
    //
    // Only encoded cube coordinates are supplied to solve().
    // The solver does not use the original scramble sequence.
    //
    // ========================================================================

    self.onmessage = async ({ data }) => {
        try {
            let result;

            switch (data.type) {

                case "load":
                    result = await loadDatabase();
                    break;

                case "scramble":
                    assert(parent, "Database has not been loaded.");
                    result = randomCube(data.length);
                    break;

                case "solve":
                    result = solve(data.state, data.options);
                    break;

                default:
                    throw new Error("Unknown worker request.");
            }

            self.postMessage({ result });

        } catch (error) {
            self.postMessage({
                error: error.message
            });
        }
    };
}


// ============================================================================
// PART TWO — BROWSER INTERFACE
// ============================================================================

function initializeInterface() {

    // ========================================================================
    // 20. INTERFACE CONFIGURATION
    // ========================================================================

    // Must match the sticker size defined in style.css.

    const STICKER_PITCH = 48;

    const ORBIT_SPEED = 0.55;
    const KEYBOARD_STEP = 10;

    const $ = id => document.getElementById(id);


    // Cache frequently accessed HTML elements.

    const scene = $("scene");
    const view = $("view");
    const cube = $("cube");

    const scrambleButton = $("scramble");
    const solveButton = $("solve");
    const resetButton = $("reset");

    const speed = $("speed");
    const speedValue = $("speedValue");

    const status = $("status");
    const stats = $("stats");

    const scrambleText = $("scrambleText");
    const solutionText = $("solutionText");


    // Interface state.

    let stickers = [];

    let state = null;

    let ready = false;
    let busy = false;

    // Initial viewing angle.

    let rx = -27;
    let ry = -35;


    // ========================================================================
    // 21. CUBE FACE DEFINITIONS
    // ========================================================================
    //
    // Coordinates follow the CSS coordinate system:
    //
    //     +X = right
    //     +Y = down
    //     +Z = toward the viewer
    //
    // Each face defines its axis, outward direction and initial
    // arrow orientation.
    //
    // ========================================================================



    // Traditional Shepherd's Cube arrow arrangement.
    //
    // CSS coordinates:
    //     +X = right
    //     +Y = down
    //     +Z = front
    //
    // Arrows follow two cycles:
    //
    //     U -> L -> F -> U
    //     D -> R -> B -> D

    const FACES = {

        U: {
            axis: 1,
            side: -1,
            up: [-1, 0, 0]
        },

        D: {
            axis: 1,
            side: 1,
            up: [1, 0, 0]
        },

        F: {
            axis: 2,
            side: 1,
            up: [0, -1, 0]
        },

        B: {
            axis: 2,
            side: -1,
            up: [0, 1, 0]
        },

        R: {
            axis: 0,
            side: 1,
            up: [0, 0, -1]
        },

        L: {
            axis: 0,
            side: -1,
            up: [0, 0, 1]
        }
    };


    // ========================================================================
    // 22. VECTOR OPERATIONS
    // ========================================================================

    function cross(a, b) {
        return [
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0]
        ];
    }


    // Rotate an integer vector by a signed 90-degree turn.
    //
    // Integer coordinates prevent floating-point drift after
    // repeated cube rotations.

    function rotate(vector, axis, sign) {
        const out = [...vector];

        const a = (axis + 1) % 3;
        const b = (axis + 2) % 3;

        out[a] = -sign * vector[b];
        out[b] = sign * vector[a];

        return out;
    }


    // ========================================================================
    // 23. STICKER RENDERING
    // ========================================================================
    //
    // Each sticker stores:
    //
    //     pos    : cubie position
    //     normal : outward-facing direction
    //     up     : direction of the printed arrow
    //     el     : corresponding HTML element
    //
    // CSS matrix columns describe the local right, down and
    // outward-facing directions.
    //
    // ========================================================================

    function renderSticker(sticker) {
        const down = sticker.up.map(x => -x);
        const right = cross(down, sticker.normal);

        const position = sticker.pos.map((x, i) =>
            STICKER_PITCH * (x + sticker.normal[i]) / 2
        );

        const matrix = [
            ...right, 0,
            ...down, 0,
            ...sticker.normal, 0,
            ...position, 1
        ];

        sticker.el.style.transform =
            `matrix3d(${matrix.join(",")})`;
    }


    // ========================================================================
    // 24. CREATE THE SOLVED CUBE
    // ========================================================================
    //
    // The cube has six faces, each containing sixteen stickers.
    //
    // Sticker coordinates use the integer positions:
    //
    //     -3, -1, 1, 3
    //
    // ========================================================================

    function initializeCube() {
        cube.replaceChildren();

        stickers = [];

        for (const face of Object.values(FACES)) {
            const normal = [0, 0, 0];

            normal[face.axis] = face.side;

            const a = (face.axis + 1) % 3;
            const b = (face.axis + 2) % 3;

            for (let i = -3; i <= 3; i += 2) {
                for (let j = -3; j <= 3; j += 2) {

                    // Position the sticker on its face.

                    const pos = normal.map(x => x * 3);

                    pos[a] = i;
                    pos[b] = j;


                    // Create the sticker element.

                    const el = document.createElement("div");

                    el.className = "sticker";
                    el.textContent = "↑";

                    el.setAttribute("aria-hidden", "true");


                    // Store its exact position and orientation.

                    const sticker = {
                        pos,
                        normal: [...normal],
                        up: [...face.up],
                        el
                    };

                    stickers.push(sticker);

                    cube.append(el);

                    renderSticker(sticker);
                }
            }
        }
    }


    // ========================================================================
    // 25. DECODE AND APPLY CUBE MOVES
    // ========================================================================

    // Convert a move such as R, U2 or F' into rotation parameters.

    function decodeMove(move) {
        const face = FACES[move[0]];

        return {
            axis: face.axis,

            side: face.side,

            sign: face.side * (
                move.endsWith("'") ? -1 : 1
            ),

            count: move.endsWith("2") ? 2 : 1
        };
    }


    // Commit a turn to the exact integer sticker coordinates.

    function commitTurn(group, move) {
        for (const sticker of group) {
            for (let i = 0; i < move.count; i++) {
                sticker.pos = rotate(
                    sticker.pos,
                    move.axis,
                    move.sign
                );

                sticker.normal = rotate(
                    sticker.normal,
                    move.axis,
                    move.sign
                );

                sticker.up = rotate(
                    sticker.up,
                    move.axis,
                    move.sign
                );
            }

            cube.append(sticker.el);

            renderSticker(sticker);
        }
    }


    // ========================================================================
    // 26. ANIMATE A CUBE TURN
    // ========================================================================
    //
    // Move the affected stickers into a temporary 3D container.
    //
    // Animate that container as a single rigid layer, then commit
    // the final rotation to each sticker's integer coordinates.
    //
    // ========================================================================

    async function turn(notation, animate = true) {
        const move = decodeMove(notation);

        const group = stickers.filter(sticker =>
            sticker.pos[move.axis] === move.side * 3
        );


        // Scrambling does not require animation.

        if (!animate) {
            commitTurn(group, move);

            return;
        }


        // Create the temporary rotating layer.

        const layer = document.createElement("div");

        layer.className = "turn-layer";

        cube.append(layer);

        for (const sticker of group) {
            layer.append(sticker.el);
        }


        // Determine the CSS rotation axis and angle.

        const axis = "XYZ"[move.axis];

        const angle = move.sign * move.count * 90;


        // Read the speed before every turn.
        // Respect the user's reduced-motion preference.

        const reducedMotion = matchMedia(
            "(prefers-reduced-motion: reduce)"
        ).matches;

        const duration = reducedMotion
            ? 0
            : Number(speed.value);


        // Animate the layer.

        const animation = layer.animate(
            [
                {
                    transform: `rotate${axis}(0deg)`
                },
                {
                    transform: `rotate${axis}(${angle}deg)`
                }
            ],
            {
                duration,
                easing: "ease-in-out",
                fill: "forwards"
            }
        );

        await animation.finished;


        // Apply the final coordinates and remove the temporary layer.

        commitTurn(group, move);

        layer.remove();
    }


    // ========================================================================
    // 27. WEB WORKER COMMUNICATION
    // ========================================================================
    //
    // The worker performs all expensive database and search work.
    // The browser window remains responsible for rendering.
    //
    // ========================================================================

    const worker = new Worker("solver.js");


    function request(message) {
        return new Promise((resolve, reject) => {

            worker.onmessage = ({ data }) => {

                // Progress messages do not complete the request.

                if (data.progress) {
                    status.textContent = data.progress;

                    return;
                }

                if (data.error) {
                    reject(new Error(data.error));

                } else {
                    resolve(data.result);
                }
            };


            worker.onerror = event => {
                reject(
                    new Error(event.message || "Solver worker failed.")
                );
            };


            worker.postMessage(message);
        });
    }


    // ========================================================================
    // 28. INTERFACE CONTROLS
    // ========================================================================

    // Prevent conflicting actions during generation or animation.

    function updateControls() {
        scrambleButton.disabled = busy || !ready;

        solveButton.disabled = busy || !ready || !state;

        resetButton.disabled = busy;
    }


    // Execute an asynchronous interface action safely.

    async function action(fn) {
        if (busy) {
            return;
        }

        busy = true;

        updateControls();

        try {
            await fn();

        } catch (error) {
            status.textContent = error.message;

            console.error(error);

        } finally {
            busy = false;

            updateControls();
        }
    }


    // Clear previous scramble and solution information.

    function clearMoveText() {
        scrambleText.textContent = "—";
        solutionText.textContent = "—";

        stats.textContent = "";
    }


    // Display the solution and highlight the current move.

    function showSolution(moves, index = -1) {
        solutionText.replaceChildren();

        if (moves.length === 0) {
            solutionText.textContent = "Already solved.";

            return;
        }

        moves.forEach((move, i) => {
            const span = document.createElement("span");

            span.textContent = move;

            if (i === index) {
                span.className = "current";

            } else if (i < index) {
                span.className = "done";
            }

            solutionText.append(
                span,
                document.createTextNode(" ")
            );
        });
    }


    // ========================================================================
    // 29. SCRAMBLE BUTTON
    // ========================================================================

    scrambleButton.onclick = () => action(async () => {
        status.textContent = "Generating scramble...";

        const result = await request({
            type: "scramble",
            length: SCRAMBLE_LENGTH
        });


        // Start from a solved visual cube.

        initializeCube();

        state = result.state;

        const moves = result.scramble.map(
            move => MOVE_NAMES[move]
        );


        // Apply the scramble immediately without animation.

        for (const move of moves) {
            await turn(move, false);
        }


        // Update the interface.

        clearMoveText();

        scrambleText.textContent = moves.join(" ");

        status.textContent = "Scrambled. Ready to solve.";
    });


    // ========================================================================
    // 30. SOLVE BUTTON
    // ========================================================================

    solveButton.onclick = () => action(async () => {
        status.textContent = "Searching for a solution...";

        const result = await request({
            type: "solve",

            state,

            options: {
                maxDepth: MAX_DEPTH,
                maxNodes: MAX_NODES
            }
        });


        // Display search statistics.

        stats.textContent = [
            `${result.timeMs.toFixed(0)} ms`,
            `${result.nodes.toLocaleString()} nodes`,
            `depth ${result.depth}`,
            `${result.indexedStates.toLocaleString()} indexed states`
        ].join(" · ");


        // The search may exhaust its configured limits.

        if (!result.solved) {
            status.textContent =
                `No solution within ${result.reason}.`;

            return;
        }


        // Convert numeric moves into standard notation.

        const moves = result.moves.map(
            move => MOVE_NAMES[move]
        );


        // Animate the solution one move at a time.

        for (let i = 0; i < moves.length; i++) {
            showSolution(moves, i);

            status.textContent =
                `Move ${i + 1}/${moves.length}: ${moves[i]}`;

            await turn(moves[i]);
        }


        // The solution is complete.

        state = null;

        showSolution(moves, moves.length);

        status.textContent = `Solved (${moves.length} moves).`;
    });


    // ========================================================================
    // 31. RESET BUTTON
    // ========================================================================

    resetButton.onclick = () => {
        if (busy) {
            return;
        }

        initializeCube();

        state = null;

        clearMoveText();

        status.textContent = ready
            ? "Solved. Ready to scramble."
            : "Database unavailable.";

        updateControls();
    };


    // ========================================================================
    // 32. ANIMATION SPEED
    // ========================================================================

    function updateSpeed() {
        speedValue.textContent = `${speed.value} ms`;
    }

    speed.addEventListener("input", updateSpeed);


    // ========================================================================
    // 33. CUBE VIEW AND ORBIT CONTROLS
    // ========================================================================
    //
    // Rotating the view does not change the actual puzzle state.
    //
    // Mouse, touch and keyboard controls all modify the viewing
    // angles independently of the cube's sticker coordinates.
    //
    // ========================================================================

    function orbit() {
        view.style.transform =
            `rotateX(${rx}deg) rotateY(${ry}deg)`;
    }


    // Allow keyboard focus on the cube scene.

    scene.tabIndex = 0;

    let drag = null;


    // Begin dragging.

    scene.addEventListener("pointerdown", event => {
        if (drag) {
            return;
        }

        drag = {
            id: event.pointerId,
            x: event.clientX,
            y: event.clientY
        };

        scene.setPointerCapture(event.pointerId);
    });


    // Update the viewing angle while dragging.

    scene.addEventListener("pointermove", event => {
        if (!drag || drag.id !== event.pointerId) {
            return;
        }

        ry += (event.clientX - drag.x) * ORBIT_SPEED;
        rx -= (event.clientY - drag.y) * ORBIT_SPEED;

        drag.x = event.clientX;
        drag.y = event.clientY;

        orbit();
    });


    // End dragging.

    for (const eventName of [
        "pointerup",
        "pointercancel",
        "lostpointercapture"
    ]) {
        scene.addEventListener(eventName, event => {
            if (drag?.id === event.pointerId) {
                drag = null;
            }
        });
    }


    // Keyboard orbit controls.

    const KEY_ROTATIONS = {
        ArrowLeft:  [0, -KEYBOARD_STEP],
        ArrowRight: [0, KEYBOARD_STEP],
        ArrowUp:    [-KEYBOARD_STEP, 0],
        ArrowDown:  [KEYBOARD_STEP, 0]
    };


    scene.addEventListener("keydown", event => {
        const delta = KEY_ROTATIONS[event.key];

        if (!delta) {
            return;
        }

        event.preventDefault();

        rx += delta[0];
        ry += delta[1];

        orbit();
    });


    // ========================================================================
    // 34. APPLICATION STARTUP
    // ========================================================================

    // Display the solved cube immediately.

    initializeCube();

    orbit();

    updateSpeed();

    updateControls();


    // Load or generate the database in the background.
    // Enable the puzzle controls only when the solver is ready.

    action(async () => {
        status.textContent = "Initializing solver...";

        await request({
            type: "load"
        });

        ready = true;

        status.textContent =
            "Database loaded. Ready to scramble.";
    });
}