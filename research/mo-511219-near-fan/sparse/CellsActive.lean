import sparse.CellsCut

namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

theorem split_active (o u : BT) (a k : ℕ) (hk : k < width o) (S : Finset Arc) :
    (active o a (outerMissing o a (a+k) (width u-1) S)).card +
    (active u (a+k) (S ∩ arcs u (a+k))).card ≤
    (active (plug o k u) a S).card := by
  classical
  let p := a+k
  let emb := stretchArc p (width u-1)
  let A := active o a (outerMissing o a p (width u-1) S)
  let B := active u p (S ∩ arcs u p)
  change A.card+B.card ≤ _
  have dis : Disjoint (A.map emb) B := by
    apply disjoint_left.mpr
    intro e he hb
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    have of := (mem_filter.mp (mem_filter.mp hf).1).1
    exact stretched_outside of (mem_inter.mp (mem_filter.mp hb).1).2
  rw [← card_map (f:=emb) (s:=A),← card_union_of_disjoint dis]
  apply card_le_card
  intro e he
  rcases mem_union.mp he with h|h
  · obtain ⟨e,hactive,ee⟩ := mem_map.mp h
    subst ee
    obtain ⟨oe,f,of,touch⟩ := mem_filter.mp hactive
    exact mem_filter.mpr ⟨(mem_filter.mp oe).2,emb f,(mem_filter.mp of).2,touch_outer hk touch⟩
  · obtain ⟨ie,f,if',touch⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_inter.mp ie).1,f,(mem_inter.mp if').1,touch_inner hk touch⟩

end AssociaCells
