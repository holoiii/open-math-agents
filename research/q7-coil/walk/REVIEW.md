# Independent native verification of the length-48 upper bound in Q7

The search tests for *any* induced cycle with at least 50 vertices in the 7-dimensional binary hypercube. Bipartiteness excludes odd lengths. The already kernel-checked local rainbow result and normalization allow the first five coordinate changes to be fixed as `01234`. In the two-sheet projected formulation these are XOR offsets `0,1,2,4,8`, with resulting labels `0,0,1,3,7,15`. The native computations below are supporting evidence. They have no Lean kernel proof or portable accepted certificate.

## Completed independent computations

| Implementation | Complete search for | Visited prefixes | Wall seconds | Result |
|---|---:|---:|---:|---|
| `coil-v1.cpp`, alternating sheets / one endpoint | Q6 ≥26 | 10,264 | .001 | explicit length 26 |
| same | Q6 ≥28 | 5,180 | .001 | none |
| same | Q7 ≥50 | 2,604,530,501 | 283.106 | none |
| `coil-core.cpp`, new degree-support cut | Q7 ≥50 | 693,919,753 | 104.363 | none |
| `two-base.cpp`, physical cube coordinates / either endpoint | Q6 ≥26 | 3,218 | .001 | explicit length 26 |
| same | Q6 ≥28 | 1,561 | <.001 | none |
| same | Q7 ≥50 | 277,615,033 | 52.458 | none |

All Q7 runs used one native thread, without depth, time, or node caps. The complete records contain the number of visited prefixes by depth. For Q6 any three consecutive directions of an induced cycle of length at least six are different. Reusing the first at the third step creates a chord. The Q6 controls therefore use `012` and give the actual optimum.

For an independent lower-bound check, both Q6 direction words describe the same cycle up to rotation. The independent witness checker verifies all pairs in physical coordinates. A separate Q7 positive-control run found a 48-cycle within its 15-million-state cap. Its direction word is `604503423012342154165124513251053152342564234613`. The independent all-pairs verifier accepts it.

## First enumerator

A Q7 vertex corresponds to one parity bit and six free bits. Edges alternate between sheets, with XOR offsets 0 and the six single-bit masks. Starting with one fixed even zero vertex, the routine appends each allowable coordinate direction. Its two bitsets exclude visited vertices on their own sheet and the neighbors of all interior vertices on the opposite sheet. An odd candidate adjacent to the initial root must close immediately, since continuing past it would create a chord. A direct closing candidate is allowed even if there are no further free vertices. No larger even cycle is lost by using 50 in the capacity tests.

A solution admits a canonical coordinate relabeling in order of first occurrence. Its starting position and orientation can additionally be selected by maximizing the length-nine word of directions after this relabeling over all starts in both orientations. A rainbow-five start exists, and any non-rainbow-five word has smaller normalized prefix than any rainbow-five word. Each oriented length-nine window in the selected cycle consequently has signature at most that of the start. The search rejects larger fully known windows. Omitting windows that wrap around closure leaves the search conservative.

The two-sheet counts bound how many future vertices can still be placed. At most one remaining odd vertex can be adjacent to the initial root. All future vertices must be reachable from the present endpoint, without using a prospective closing vertex internally. For each of eight disjoint four-dimensional faces, the chosen future vertices induce a linear forest, since the entire unexplored portion is a subpath. All 65,536 masks of Q4 are classified by explicitly testing degrees and components. For each availability mask, subset dynamic programming gives maxima of `E+O`, `2E+O`, and `E+2O` over induced linear forests. Summing maxima across disjoint faces upper-bounds the corresponding required totals.

The stronger one-ended checker repeatedly removes impossible vertices. A future nonterminal vertex needs at least two eligible neighbors, including the current endpoint as an option; at most one such neighbor can be a closer of the initial root. Each prospective closing vertex already has the initial root as one neighbor and must have one additional neighbor. Removing a vertex that cannot meet a necessary condition preserves all solutions.

## Independent two-ended enumerator

This second implementation represents vertices as ordinary integers 0 to 127 and uses physical single-bit flips. It grows a connected induced arc from whichever endpoint has fewer legal successors after the starting word of length nine has been chosen. Ties grow the right end. The maintained free set omits all existing arc vertices and the neighbors of all interior vertices. Extending one endpoint turns it into an interior vertex, so its whole available neighborhood is removed in the recursive child. The unchanged endpoint remains eligible as a closing vertex. If the endpoints are adjacent, the existing arc closes and cannot continue. Any free vertex adjacent to both endpoints can finish the cycle with a single additional vertex and cannot be used in a longer continuation.

After testing those immediate closures, the two free endpoint-neighbor sets are disjoint. A completion uses exactly one vertex from each. For each future vertex, the available neighbors are partitioned into ordinary vertices (also counting the two current endpoints) and those two groups. Two neighbors from the same group cannot both survive. Repeatedly deleting vertices without a valid pair is sound. A multisource reachability search starts from the first endpoint-neighbor group and propagates only through the ordinary interior. Only reachable members of the other endpoint-neighbor group are valid. The face upper bounds use ordinary physical Q4 adjacency and the physical bipartite coloring.

Coordinate first-use normalization is valid even when growth alternates ends. The choice of endpoint uses only the number of graph-theoretic possibilities, before any coordinates are suppressed by that normalization. This count, and the right-side tie convention, are invariant under a global permutation of as-yet-unseen coordinate names. Coordinates can therefore be named in the order the deterministic branching procedure reveals them. Normalized length-nine signatures are computed anew for both orientations of every fully revealed window, independent of the direction names chosen during search.

## Literature and reproduction

Kochut (1996) originally computed this maximum and reported 67,488 canonical longest coils. Hood, Recoskie, Sawada and Wong independently enumerated maximal Q7 coils in 35,652 seconds on a single 2.2 GHz Opteron. Their enumeration and hardware differ from this existence-only test, so wall times do not compare directly. [Kochut](https://plouffe.fr/OEIS/archive_in_pdf/kochut.pdf), [Hood et al., Table 4](https://www.socs.uoguelph.ca/~sawada/papers/coil.pdf)

```sh
g++ -O3 -march=native -std=c++20 coil-v1.cpp -o /tmp/q7-one
/tmp/q7-one 7 50 5 9 7 8
g++ -O3 -march=native -std=c++20 coil-core.cpp -o /tmp/q7-core
/tmp/q7-core 7 50 5 9 15 8
g++ -O3 -march=native -std=c++20 two-base.cpp -o /tmp/q7-two
/tmp/q7-two 7 50 5 9 15 8
```


## Feasibility of official replay

The previous H1 kernel search visited 127,664 states. Its eight numeric chunks and assembly cost about 184 CPU seconds. This corresponds to roughly 700 simple states per second. Geometric starting-word orders reduce the two-ended Q7 run to 227,945,858 complete states (see `two-sym-full-3.log`), still over 90 CPU hours at the older rate before budgeting for the more elaborate per-state pruning. The independently tested seven balanced Q4 partitions reduce the representative branch `01234562460` from 526,066 states to 384,409; including edge/turn incidence across partitions reduces it by only another 547 states. Testing biconnected endpoint support reduced the same base case from 526,066 to 524,340 states.

I also tested linear inequality certificates on the separate maximum-star normalization. With the exact degree constraints, parity, 2-faces, and three conditioned 4-face capacity bounds, LP upper bounds for difficult r=4 classes 17,19,23 were 53.0634, 53.298, and 53.907, respectively. Adding explicit edge variables, degree equalities, and the exact 2-face polytope barely changed these bounds. One pilot on class 17 closed 2,497 of its branch-and-bound leaves in 5,000 states and still had unexplored branches. Those LP values are floating-point diagnostics. They do not supply an exact numeric exclusion or a compact proof for the full published statement.
