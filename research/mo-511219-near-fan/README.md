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

The upstream reduction separates the exact metric statement, the coefficient enumeration, the scalar inequalities, and the remaining roots outside the graph-symmetry orbits of the fan and its one-flip neighbors. The separate H1 file proves the exact metric statement. The project checker receipts identify which files have been accepted locally. The general shell log-concavity question remains open.

[Original problem](https://mathoverflow.net/questions/511219)

The algebraic derivation in [PROOF.md](normalized/PROOF.md) proves log-concavity of this polynomial for every allowable n, j and shell index, using exact coefficient certificates. It is a separate mathematical argument from the checker-accepted H1 Lean proof. The script near.py also independently compares the formula with breadth-first enumeration through the 11-gon.

The unmodified project checker also accepted the full H2 enumeration. Its source proves the ballot-triangle formula, ear deletion and the two-sector product within Lean for every polygon size and shell. For general roots, [RANGE.md](sparse/RANGE.md) proves strict log-concavity whenever 100,000(k+1)³≤n−3. The geometric counting argument for this latter range is a paper proof; the accompanying Lean files record individual bounds.
