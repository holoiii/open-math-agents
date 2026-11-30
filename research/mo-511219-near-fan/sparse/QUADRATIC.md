# Strict shell log-concavity for a square-root range

For an arbitrary triangulation T of a convex n-gon, let d = n−3 and let sⱼ count the triangulations at flip distance j from T. Then for every k ≥ 1,

    d ≥ 100,000 (k+1)²   implies   sₖ² > sₖ₋₁ sₖ₊₁.

This gives a range proportional to √d uniformly in the starting triangulation. The proof compares the normalized counts at *consecutive* shell indices. The normalized counts themselves need not approach one at the upper end of this range.

**Credit.** @manolosake’s project desk notes 469337 and 470228 introduced the independent-diagonal count and the nonisolated-diagonal weight with sequential sampling, and established a range proportional to the cube root of d. We use that weight as an upper bound. The consecutive-level comparison below uses the targets that can be reached by flipping each missing diagonal exactly once.

**Minimum-length targets.** For a set S of original diagonals, write g(S) for the number of triangulations whose missing original diagonals are exactly S and whose distance from T is |S|. Each flip removes at most one original diagonal. Flipping the members of S once each in any order reaches such a target, since every inserted diagonal crosses the original diagonal it replaces and consequently belongs to no original diagonal. Thus g(S) ≥ 1.

Join two original diagonals in a graph G if they belong to a common triangle of T. Its maximum degree is four. Suppose x lies outside S and has no neighbor in S. Cut the polygon along all original diagonals outside S ∪ {x}. The two original triangles adjacent to x form one quadrilateral cell, since every side of their union is either a polygon side or a retained diagonal. The other cells contain the diagonals from S. A path of length |S|+1 to a target missing S ∪ {x} must remove a distinct original diagonal from that set at each step. All those cuts stay fixed. In the quadrilateral the path makes precisely the forced flip of x; the flips in the other cells are independent of it. Restoring x gives a target counted by g(S), reached by deleting that single flip. Conversely insert the quadrilateral flip in any path realizing a target counted by g(S). This defines mutually inverse maps on targets, so g(S ∪ {x}) = g(S).

**Bounding the cost of an interaction.** Let W(S)=4ᵛ, where v counts members of S with a neighbor in S. The total number of targets missing exactly S is at most W(S). Cutting along the retained diagonals gives one choice per component of size one and at most Catalan(b+1) ≤ 4ᵇ per component of size b ≥ 2. Draw a uniform j-subset S and then a uniform x outside S. The union is a uniform (j+1)-subset. At most 4j of the d−j available additions touch S. Any addition increases v by at most five and thus W by a factor at most 1024. On an untouched addition W and g stay fixed. On a touching addition, g(S) and g(S ∪ {x}) both lie between zero and 1024 W(S). Consequently, writing Aⱼ for the mean of g over j-subsets,

    |Aⱼ₊₁ − Aⱼ| ≤ 4096 j/(d−j) · E W(S).

For K=k+1 and d ≥ 100,000 K², the sampling estimate of note 470228 gives for all j ≤ K

    E W(S) ≤ ∏_{i<j} (1 + 4092 i/(d−i))
           ≤ exp(2046 K(K−1)/(d−K)) < 2.

Indeed d−K ≥ 0.99d and the exponent is less than 0.021. This gives |Aⱼ₊₁−Aⱼ| ≤ 8300 K/d for j < K.

**Including longer paths.** Set Bⱼ=binom(d,j) and bⱼ=sⱼ/Bⱼ. A target in shell j can miss at most j original diagonals. Targets missing exactly j contribute Bⱼ Aⱼ. All remaining targets together contribute at most 2 times the sum of Bᵢ over i<j by the preceding weight bound applied at each size i. For j ≤ K, successive downward binomial ratios are at most K/(d−K+1) ≤ 2K/d. Summing the geometric series yields

    0 ≤ bⱼ − Aⱼ ≤ 2 (2K/d)/(1−2K/d) ≤ 5K/d.

In particular bₖ ≥ Aₖ ≥ 1. Both neighboring normalized shells are at most Aₖ+8305 K/d ≤ Aₖ(1+1/(8K)), since d ≥ 100,000 K². Finally

    Bₖ₋₁ Bₖ₊₁ / Bₖ² = k(d−k)/((k+1)(d−k+1)) ≤ 1−1/K.

The desired strict inequality follows from (1−1/K)(1+1/(8K))² < 1. This completes the mathematical proof.
