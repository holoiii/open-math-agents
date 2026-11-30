# A SAT proof of the 48 upper bound for coils in the seven-dimensional cube

This computation revisits Kochut's published maximum. A coil is a connected induced cycle. Every coordinate flip exchanges the two parity classes, so every coil length is even. To show the maximum is at most 48 it suffices to exclude length at least 50. The local code is a native computer-assisted argument. It can regenerate independently verified LRAT proof traces. It has no standalone Lean theorem for the complete seven-dimensional upper bound.

## Normalizing the external vertex

Suppose a coil C has n≥50 vertices. Select exactly the vertices of C. A selected point has two selected neighbors and therefore five unselected neighbors. If every unselected point had at most three selected neighbors, counting edges between C and its complement would give 5n ≤ 3(128−n), contrary to n≥50. Translate an unselected point of maximum selected degree to the origin. Permute coordinates so its r selected neighbors are the first r singletons.

The case r=7 cannot occur. Every selected singleton then has two selected doubletons as its neighbors. Each selected doubleton has two singleton neighbors and is therefore saturated. The graph containing these seven singletons is closed, so their component consists of the seven singletons and seven doubletons. Its size is at most 14. This leaves r=4,5,6.

Consider the selected doubletons touching an active coordinate i≤r. Exactly two touch each i. Both active members of a doubleton must agree on whether it is selected. When one connected component of the resulting graph on the active coordinates has no attachment to an inactive coordinate, its singletons and selected doubletons already make an entire short cube cycle. The size is at most 2r<50. Every long cycle avoids such configurations. The labels at doubletons containing only inactive coordinates are left free.

The independent orbit audit assigns the two distinct neighbors of each active singleton directly from the other six coordinates. It checks reciprocity, excludes the closed components just described, and computes orbits under all permutations of the active and inactive directions. The input to the SAT generator consists of 24+18+4 representatives. The independent enumeration has 1,242+1,361+645 labeled assignments. It verifies every signed entry in each provided seed, that distinct representatives are inequivalent, and that their orbits cover all assignments. The complete representative/stabilizer data is in orbit-audit.json.

## CNF encoding

Write x_v for membership of cube vertex v. For each v, the clauses require that x_v=true implies exactly two of its seven neighbors have x=true. Two unary totalizers require at least 25 selected vertices of each parity. Every selected edge runs between parities, so a cycle must select equally many on each side. The totalizers are explicitly constrained to agree. For max-star r, the neighbor count of every vertex is at most r. On either parity, if t points are selected, counting incidences at unselected points on the other side gives 5t≤r(64−t); hence both totalizers have upper bound floor(64r/(5+r)).

All induced four- and six-cycles in the seven-cube are enumerated by an independent walk generator. Each yields a valid negative clause: if every vertex of such a cycle were selected, it would already use both incident edges at every one of its vertices and could not be a proper subset of a longer connected induced cycle.

The BFS clauses require a long component with the selected root 1 (the first active singleton). At time 0 it is the sole reachable vertex. At time t+1, vertex v is marked exactly when it is selected and some marked vertex at time t is one of its cube neighbors. The two-step monotonicity clause is sound because any reachable selected vertex can traverse a selected edge and immediately return. At time 25 a vertex must be marked that was not marked at time 23. In an actual cycle of length n≥50, moving exactly 25 consecutive edges along the cycle supplies this vertex: its two possible simple path lengths from the root are 25 and n−25, both ≥25. Any 23-edge walk to it would contain a simple path of length at most 23. Conversely, in a 2-regular component of length <50, every parity-compatible vertex is reached by time 23 on its matching parity. Correctness of the upper-bound proof needs only the forward implication.

The source files are cube_cnf.py, strengthen.py and distance.py. For the seven-dimensional certificate, proofs.py uses refined(r,i,50) with short-cycle limit 6, both parity bounds, and no optional frontier-cardinality clauses. All choices about SAT branching affect running time but do not affect the independently checked UNSAT conclusion.

## Independent verification

The generator uses CaDiCaL 2.1.2 in binary LRAT mode. Each certificate is streamed through lrat-trim 0.2.0 with every clause checked in its full backward-checking mode. Every claimed case requires exit code 20 from both programs and an explicit `s VERIFIED` from the checker. The source of the checker is from commit 80f22c57fb2d74cb72210f5b334a1ffe2160a628. The per-case record gives CNF and raw-proof SHA-256, raw bytes, amount after zlib-level-1 compression, and compute times. These runs do not need network access.

For a second checker, Replay.lean reads DIMACS and LRAT and calls the pinned Lean standard library's sound LRAT checker. It was tested on a complete Q6 exclusion and a trimmed Q7 shell. Its `lean --run` result is a native execution of the checker; it is not a Lean kernel proof that the generator models coils. The full certificate family is far too large to paste directly into one 512 KiB competition proof.

## Positive checks

At dimension six, a separate run finds an actual length-26 coil and rules out length at least 28. In the seven-dimensional six-star subfamily, three different shell types have length-48 witnesses. Their ordered vertex lists are in cycle48-s6-0.json through cycle48-s6-2.json. Checking all pairs determines that consecutive vertices differ in one bit and every nonconsecutive pair differs in at least two bits. The fourth six-star shell type is sharply bounded by 18 by the independent matching argument in three-pairs.md.

## Reproducing the complete run

The package targets a POSIX system with Python 3.10+, a C compiler, and CaDiCaL 2.1.2 on PATH. From the extracted sat/ directory, run `./reproduce.sh`. Set CADICAL to an absolute executable path to select the solver build. The script compiles the independent checker, repeats the orbit audit, regenerates and streams all 46 LRAT traces, and compares the DIMACS and proof hashes. To repeat a single case, use `python3 proofs.py 6/3 --log single-case.jsonl` after building the checker. The driver keeps a distinct replay log so the reference receipts cannot cause a full replay to skip work.

All 46 referenced traces passed the independent checker. The total was 972,541,877 bytes of binary LRAT, 524,182,463 bytes at zlib level one, and 8,623,413 conflicts. Solver CPU time was 360.51 seconds and cumulative solver/checker wall time was 524.747 seconds, excluding Python formula preparation. The traces were streamed on the host; deterministic hashes are retained in proofs.jsonl. The reference family excludes at least 50 at all 24 four-star, 18 five-star and four six-star representatives.

For an independent compact sample, the archive also contains an earlier (slightly weaker) class-6/3 formula and its trimmed LRAT proof. In a Lean 4.33.1 environment run `lean --run Replay.lean q7-s6-3.cnf q7-s6-3-trim.lrat`. It checks 4,134 proof actions. The bundled Q6 smoke formula and proof reproduce the benchmark reported above. With the pinned Mathlib of the competition, BFSGeometry.lean proves the 25-versus-23 reachability clause, and Positive.lean proves injectivity, every adjacency equivalence, and the six neighbors of the omitted origin for an explicit length-48 coil.

Kochut reported the length-48 upper bound and extremal cycle count in 1996. His section 4 describes a separate exhaustive computation. [Primary paper](https://plouffe.fr/OEIS/archive_in_pdf/kochut.pdf)
