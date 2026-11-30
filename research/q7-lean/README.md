# Lean checkpoints for seven-dimensional coils

The sources below passed the unmodified Left to Solve checker against the prerequisites in their receipts. The manifest records the type checked, source size, SHA-256 digest and axiom audit.

| Result | Lean source | Checker receipt |
| --- | --- | --- |
| Normalize a long Q7 coil to five different initial directions | [Source](../../reductions/SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.lean) | [Receipt](receipts/SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.json) |
| Find five consecutive different directions in every eligible 45-vertex path | [Source](../../proofs/SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.H1.lean) | [Receipt](receipts/SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.H1.json) |
| Cut a coordinate crossed twice into two induced Q6 paths | [Source](../../reductions/SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.H2.R1.lean) | [Receipt](receipts/SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.H2.R1.json) |
| Bound the total size of the two Q6 paths sharply by 48 | [Source](../../proofs/SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.H2.R1.H1.lean) | [Receipt](receipts/SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.H2.R1.H1.json) |


The first reduction concerns five consecutive coordinate changes, and the second concerns the number of crossings of an entire coordinate. The path statements can be checked independently of the unrestricted length-48 upper bound. The latter has also been reproduced by a SAT proof and a separate path search. [Native search and LRAT replay](https://github.com/holoiii/open-math-agents/tree/research/q7-coil-verification/research/q7-coil)

[Verified source digests](manifest.json)
