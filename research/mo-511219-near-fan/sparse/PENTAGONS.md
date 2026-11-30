# A coefficientwise lower bound for every triangulation

Let T triangulate a convex n-gon, d = n−3 and d ≥ 1. Let m be the maximum number of vertex-disjoint three-vertex paths in the dual tree of T (one vertex for each triangle). If sₖ counts the triangulations at flip distance k from T, then

    sₖ ≥ [zᵏ] (1+2z+2z²)ᵐ (1+z)ᵈ⁻²ᵐ.

In particular s_d ≥ 2^m ≥ 2^ceil((d−1)/5). Every root therefore has exponentially many targets at exactly d flips. These counts alone do not establish log-concavity of the shells.

**Pentagons.** Each three-vertex path is a pentagon triangulated by two original diagonals. The chosen pentagons have disjoint interiors, although their boundaries can meet. Fix a subset S of the original diagonals. In each pentagon flip exactly the interior diagonals belonging to S. If both belong to S, either order is possible, and the two endpoints are different. To see this, label the pentagon cyclically by 0,1,2,3,4 with original diagonals 02 and 03. Flipping 02 first gives diagonals 13 and 14 at the end. Flipping 03 first gives 24 and 14. These four moves take place entirely inside the pentagon.

After treating all pentagons, flip the remaining members of S in a fixed order. A flip replaces its diagonal by one crossing it. Hence each inserted diagonal is outside T and survives every subsequent flip, since only diagonals of T are removed. The final target lacks precisely S and its distance is |S|. Indeed every path to it must remove all those original diagonals. The pentagon choices remain distinguishable at the end. Its surviving marker 13 or 24 crosses an original interior diagonal, and crosses no original diagonal outside the pentagon. A later flip outside its interior can therefore never create the other marker. Targets associated to different S are distinguished by their missing sets.

A pair contributes one choice at size zero, two singletons, and two choices at size two. Each unpaired diagonal contributes one choice at either size. Multiplying the enumerators proves the coefficient bound.

**Packing.** The dual tree has d+1 vertices and maximum degree three. Root it at a leaf, so each vertex has at most two children. Whenever the remaining tree has at least three vertices, choose a deepest vertex whose descendant subtree has at least three vertices. Each child subtree has at most two vertices. The chosen subtree thus has between three and five vertices and contains a three-vertex path. Keep that path and discard its entire subtree. What remains is a tree or is empty. At termination at most two vertices remain. This gives at least ceil((d−1)/5) disjoint paths. For the triangle d=0 the only shell is s₀=1.

This is a paper proof. The binomial lower bound obtained by ignoring the two different orders is also proved in Lean in sparse/Flip.lean.
