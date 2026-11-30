# Q7 coil bound from opposite facets

This is a native C++20 verification of the known seven-cube maximum 48, distinct from the search and SAT implementations in the earlier research archive. To reproduce the endpoint orbits, the opposite-facet search, and the 48-vertex positive witness, run `python3 verify.py` on an x86-64 machine with a C++20 compiler and POPCNT. The script compiles temporary executables. The complete output is in `multicut-receipt.json`.

## Cutting the least-used coordinate

Suppose an induced cycle in Q7 has length at least 50. Its even length is n. Every coordinate occurs an even number of times, since it must return to its starting value. A coordinate used zero times would place the cycle in a Q6 facet. Counting its boundary edges there gives 4n ≤ 6(64−n), impossible.

Every unselected vertex has at most six selected neighbors. If all seven of its neighbors were selected, each would need two selected neighbors at distance two from that vertex. A selected distance-two vertex is adjacent to exactly two of the selected distance-one vertices, exhausting its required two incident cycle edges. The distance-one and selected distance-two vertices therefore already form a union of cycles with 14 vertices, which cannot be a component of a longer single cycle. The edge boundary in Q7 now gives 5n ≤ 6(128−n), so n ≤ 68. Thus the least-used coordinate has 2, 4, 6, or 8 crossings. If it has eight, every coordinate is used at least eight times and the cycle has at least 56 vertices.

Split along that coordinate. The shared low-coordinate set D consists precisely of the crossings. No two of its members are adjacent, as the corresponding four vertices would otherwise form an isolated square. The selected vertices in each facet form an induced path forest whose degree-one vertices are exactly D. All other selected vertices have degree two. The two forests are disjoint off D. Each pairs the endpoints according to its path components, and the overlay is one cycle exactly when the two pairings form a single alternating cycle. Conversely, compatible forests with these properties reassemble to an induced cycle.

Each vertex in the neighborhood N(D) that occurs in either forest accounts for at least one of the 2k endpoint incidences used by the two facets. The remaining vertices outside the closed neighborhood can occur in at most one facet each. If k=|D|, the total size is at most 2k+2k+(64−k−|N(D)|). This bound discards 3,996 of the 6,714 eight-endpoint orbits at the required threshold 56.

## Exhaustion

`ranksets.cpp` generates every independent k-set containing zero by increasing vertex index. Each orbit has such a representative, by translating through any one of its members. The symmetries used to mark equivalents consist of all 6! coordinate permutations and translations taking any marked member to zero. Subsets have a collision-free combinatorial index: for sorted positive labels x₁,…,xᵣ the index is Σⱼ binomial(xⱼ−1,j). The generator checks that the number of distinct indices marked equals the number of independent anchored sets enumerated. For k=8 it visits 26,683,030 anchored sets.

`forests.cpp` starts each path at the least unused endpoint. It extends through unused vertices, permanently blocking neighborhoods of saturated path vertices to prevent chords and intercomponent edges. An interior vertex adjacent to an unused endpoint must finish its current path there, since it already has a predecessor. Two such endpoints would give degree at least three. This enumerates every permitted forest, without a length pruning rule. In particular the largest side size is established before any restriction on stored partner candidates. Matching tests disjoint interiors and the alternating cycle of endpoint pairings. The replay asserts for every orbit that even the largest forest cannot reach the target together with an omitted smaller partner.

| Crossings | All endpoint orbits | Orbits requiring search | Largest side | Matching pairs reaching threshold |
|---:|---:|---:|---:|---:|
| 2 | 5 | 5 | 27 | 0 at 50 |
| 4 | 56 | 56 | 28 | 0 at 50 |
| 6 | 742 | 742 | 28 | 0 at 50 |
| 8 | 6,714 | 2,718 | 28 | 0 at 56 |

The script also checks a concrete 48-transition cycle by testing injectivity, closure and all pairwise cube adjacencies. These native enumerations do not constitute a Lean proof of the complete Q7 upper bound.
