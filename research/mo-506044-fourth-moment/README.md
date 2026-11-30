# McKay’s fourth-moment question

Assign real weights to the pairs of a set of v vertices. For each k-subset W, let y(W) be the sum of its pair weights. Brendan McKay asks whether the maximum of the ratio ∑y⁴/(∑y²)² always occurs at a weighting determined by two vertex classes. The merged statement was contributed by @SantaDemolisher. [Original problem](https://mathoverflow.net/questions/506044)

The sharp constant is 1 for k=2 and for v−k≤2. Fix a k-set A. Give a pair weight 1 if it lies inside A, −(k−2)/2 if it crosses A, and (k−1)(k−2)/2 if it lies outside. When t vertices of W lie outside A, the sum is binom(k,2)(t−1)(t−2)/2. Here t is at most two, so only W=A contributes. The general upper bound ∑y⁴≤(∑y²)² proves sharpness.

For triples of six vertices, the sharp constant is **71/124**. Group the twenty triple sums into ten complementary pairs and write each pair as e+o and e−o. The odd part o is the sum of three centered half-degrees. Its largest squared value is at most half its total squared norm O, and its fourth moment is at most 5O²/18. If E is the squared norm of the even part, the full fourth moment is at most 2(E²+3EO+5O²/18). Subtracting this upper bound from (71/124) times the squared second moment gives (9E−22O)²/279. Equality is attained by splitting the vertices 3+3. With the first within-class weight fixed to 1, the other within-class weight is β=(√44−3)/(√44+3), and the crossing weight is −(1+β)/4.

For the other sizes with 3≤k≤v−3, the reduction restricts the search to pair-sum arrays of unit squared norm. Compactness gives a maximizer on the unit sphere of the pair-incidence image. If its fourth moment is C, then for each pair e the sum of y³ over k-sets containing e equals C times the sum of y over those k-sets. In every tangent direction z in the image, 3∑y²z²≤C∑z². The last inequality follows by perturbing in both directions and taking the quadratic term.

The upstream reduction does not settle McKay’s conjecture in the interior. The archived H1 proof settles the boundary sizes. H2 proves the exact sharp six-vertex value. The checker receipts refer to the exact source files listed in checked.sha256.
