# Search from a maximum external star

The SAT argument fixes a maximum-degree vertex outside the proposed cycle and classifies its radius-two neighborhood. That classification also gives finite starting positions for a third computational check. Two 128-bit words track vertices forced to be selected or omitted. The search propagates the required degree of each vertex, bounds the available vertices of each parity, tests reachability, and branches on an undecided vertex. For maximum external degree four or five it also bounds occupancy on disjoint four-dimensional faces. The face tables use the fact that the intersection of a long induced cycle with a proper four-dimensional face is a disjoint union of induced paths.

| Maximum external degree | Representatives | Search states | Cycle of length at least 50 |
| --- | ---: | ---: | --- |
| 4 | 24 | 713,586,790 | None |
| 5 | 18 | 195,546,194 | None |
| 6 | 4 | 29,895,744 | None |

This test uses the same outer classification as the SAT proof and a different search inside each representative. For the four-star and five-star runs, the first argument after the representative interval chooses the conditioned face bound, and the second sets the maximum number of face partitions. The code uses 128-bit unsigned integers and BMI2 intrinsics. On x86-64 supporting BMI2, compile with GCC or Clang and run

```sh
c++ -std=c++20 -O3 -march=native faces.cpp -o q7-faces
c++ -std=c++20 -O3 -march=native star.cpp -o q7-star
./q7-faces 7 50 4 1600000000 0 24 2 35
./q7-faces 7 50 5 1600000000 0 18 2 35
./q7-star 7 50 6 1600000000 0 4
```

Each run reports a completed representative count and the combined search result. The expected final completed counts are 24, 18, and 4 respectively, all with an empty result. The search budget is a guard. Reaching it yields an incomplete representative count, so an empty result by itself would be insufficient.
