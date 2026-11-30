# A growing range of strict log-concavity for every root

Let d=n−3. For every triangulation T of an n-gon, write sₖ for the number of triangulations at flip distance k from T. For **every** k≥1 with **100,000(k+1)³≤d**, one has sₖ²>sₖ₋₁sₖ₊₁. The estimate is uniform over the shape of T. The constant is chosen to keep the inequalities elementary.

@manolosake established the fixed-index argument in project desk note 469337 and the growing range d ≥ 1,000,000(k+1)³ in note 470228. The nonisolated-diagonal weight, the conditional sampling bound and the cubic scaling below are from note 470228. Here we prove the stronger lower bound sⱼ ≥ binom(d,j) for every root and every index, obtain the sufficient constant 100,000, and formalize the argument in Lean.

**Counting missing diagonals.** Let G have the d diagonals of T as vertices, joined if they border a common triangle. Its maximum degree is at most four. For a j-subset S write m(S) for the number of its vertices having a neighbor in S. The number of targets whose set of missing original diagonals is precisely S is at most W(S)=4^m(S). Indeed, cutting along the retained diagonals separates the nontrivial pieces according to the connected components of G[S]. A component of size b merges b+1 triangles into a (b+3)-gon. For b=1 the original diagonal must be absent, so there is just one choice. For b≥2 there are at most Catalan(b+1)≤4^b choices. The last inequality follows from Catalan(1)=1 and the ratio Catalan(t+1)/Catalan(t)<4.

In the opposite direction, each S gives at least one target at distance exactly j. Flip each member of S once, in any fixed order. Each inserted diagonal crosses the original diagonal just removed, so it belongs to none of T. The untouched members remain available to flip. At the end precisely S is missing. Each flip removes at most one original diagonal, so no shorter route exists. This proves sⱼ≥binom(d,j), including for interacting diagonals.

**Growing the sample.** Sample an ordered j-tuple without replacement. If the first i vertices form A, at most 4i of the d−i remaining choices touch A. An untouched choice leaves W unchanged. A touching choice makes at most five new vertices nonisolated, so multiplies W by at most 4⁵=1024. The conditional mean multiplier is at most 1+4092i/(d−i). Thus

    mean W(S) ≤ ∏_{i<j} (1+4092i/(d−i)).

An endpoint at distance t loses at most t original diagonals. Put K=k+1. For every 0≤t≤K, multiply the preceding bound for j≤t by binom(d,j) and sum over j. Write x=K²/d. The sum of the product's nonnegative increments is at most 2046K(K−1)/(d−K) ≤ 2050x, since d≥100,000K³ and K≥2. A product ∏(1+uᵢ) with nonnegative increments of sum b<1 is at most 1/(1−b), by expansion and comparison with ∑ bʳ. Also binom(d,j−1)/binom(d,j)≤K/(d−K+1)≤2x. Therefore

    sₜ ≤ binom(d,t) / [(1−2050x)(1−2x)]
       ≤ binom(d,t) (1+5000x).

For the final inequality, the denominator is at least 1−2052x, and 1/(1−2052x)≤1+4104x when 2052x≤1/2. This holds throughout the stated range.

**Comparison.** The product of the two adjacent binomial coefficients divided by binom(d,k)² equals k(d−k)/[(k+1)(d−k+1)]≤1−1/K. Here 5000x≤1/(20K). Hence the ratio sₖ₋₁sₖ₊₁/sₖ² is at most (1−1/K)(1+1/(20K))²<1. This proves strict log-concavity in the claimed growing range.

The unconditional Lean theorem `AssociaSparse.cubic_range` in [Universal.lean](Universal.lean) gives the stated result. Its axiom audit lists propext, Classical.choice, and Quot.sound.
