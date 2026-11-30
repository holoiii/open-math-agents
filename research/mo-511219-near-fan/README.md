# Distances from a near-fan in the associahedron

In a convex polygon, let F be the triangulation whose diagonals all meet vertex 0. Fix an interior spoke (0,j) and flip it to the ear diagonal (j−1,j+1). Call the resulting triangulation T. For every triangulation U, let h be its number of diagonals that do not meet vertex 0. The flip distance from F to U is h. The distance from T to U is given by the following table.

| Diagonals of U incident to j | Distance to T |
| --- | --- |
| None | h−1 |
| Exactly one, and it is not (0,j) | h |
| All other cases | h+1 |

Sudharsan Rajendiran gave the ordinary fan coefficient formula and its log-concavity in the original question. The one-flip distance classification and the ear correction extend that calculation.

Every flip creates at most one spoke. If U has a diagonal outside the fan, choose one of maximal width. Its endpoints are neighbors of 0, and flipping it creates a new spoke. Iterating reaches F in exactly h flips. If U already contains the specified ear, protect it during these flips. The ear has width two, the minimum possible. As long as another nonspoke remains, a maximal-width nonspoke can be chosen other than the ear. This reaches T in h−1 flips. If exactly one oblique diagonal is incident to j, flip it to the ear and then apply this construction. The remaining cases have a route through F of length h+1.

For the lower bound, assign discounts 2, 1, and 0 to the rows of the table respectively. The function h+1 minus the discount is zero at T and changes by at most one at each flip. In particular, if a flip inserts a spoke (0,c), both endpoints of the diagonal it removes must already be neighbors of 0. If j currently has no spoke and c differs from j, the flip leaves every incident diagonal at j in place. If c equals j, the new discount is zero. A flip between two nonspokes changes the incident count by at most one. The Lean proof derives these claims from the registered maximal-noncrossing-set definition of a triangulation.

The distance formula gives a way to count shells without constructing the flip graph. Write Fᵥ(z) for the ordinary fan shell polynomial on v vertices, with F₂(z)=1. For n≥4 and 2≤j≤n−2 the resulting polynomial for T is

    z Fₙ(z) + (1+z−2z²) Fₙ₋₁(z) + (z²−z) Fⱼ(z) Fₙ₋ⱼ(z).

To see the correction to the baseline z Fₙ, delete the ear at j. Ear-containing triangulations correspond to all triangulations of the (n−1)-gon and lose one nonspoke under deletion. Flipping this ear pairs each of them with a triangulation having a unique diagonal incident to j. The pairs to exclude are precisely those in which the flip inserts (0,j). In the smaller polygon their distinguished boundary edge belongs to a triangle at 0, which leaves two independent polygons of sizes j and n−j.

The unmodified project checker accepted the parent reduction and all three near-fan proofs locally. H1 establishes the flip distances, H2 counts the shells, and H3 proves the coefficient inequalities. The Lean corollary in [Family.lean](Family.lean) combines them to prove shell log-concavity at every fan and every one-flip neighbor, for every polygon size. The H3 check used the exact proposed parent staged on upstream main. The conjecture for arbitrary triangulations remains open. [Original problem](https://mathoverflow.net/questions/511219)

The theorem in [family/Complete.lean](family/Complete.lean) imports the three proofs and states the family result directly, with no unproved mathematical hypotheses. Its [axiom audit](family/Complete.log) records the Lean kernel result.

For every starting triangulation, [sparse/Universal.lean](sparse/Universal.lean) proves strict log-concavity of the shell sizes at each index k ≥ 1 satisfying 100,000(k+1)³ ≤ n−3. This includes all polygon and shell sizes in that growing range. The proof charges an interaction only when two removed diagonals border a common triangle. @manolosake established the growing cubic range with constant 1,000,000 in project desk note 470228, extending note 469337. The nonisolated-diagonal weight and sampling argument are theirs. Our proof establishes the unconditional binomial lower bound, improves the sufficient constant to 100,000, and verifies the full argument in Lean. [Mathematical argument](sparse/RANGE.md) · [Lean axiom audit](sparse/universal.log)

A separate [pentagon packing argument](sparse/PENTAGONS.md) shows that every triangulation has at least 2^ceil((n−4)/5) targets at exactly n−3 flips for n ≥ 4. Its coefficientwise bound was checked independently by graph enumeration at every root through the decagon. This last argument is a paper proof.

The unmodified contest checker accepted the proposed reduction of H4 and its cubic-range proof with the prerequisite reductions staged locally. The remaining step concerns roots outside the fan family at shell indices satisfying n−3 < 100,000(k+1)³. The files are archived for submission in prerequisite order. [Checker receipts and exact file hashes](sparse/release/receipt.json)

A subsequent [square-root range argument](sparse/QUADRATIC.md) proves strict log-concavity for every starting triangulation whenever 100,000(k+1)² ≤ n−3. It couples the minimum-distance target counts at adjacent subset sizes. The [unconditional Lean theorem](sparse/UniversalQuadratic.lean) gives this square-root range. Both its proposed nested reduction and its full child proof passed the unmodified checker with their prerequisites staged locally. This is the stronger candidate to submit once the parent lands. [Quadratic-range checker receipts](sparse/quadratic_release/receipt.json)
