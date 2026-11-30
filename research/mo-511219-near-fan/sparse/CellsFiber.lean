import sparse.CellsBase

namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

noncomputable def active (t : BT) (a : ℕ) (S : Finset Arc) :=
  S.filter (fun e => ∃ f ∈ S, touches t a e f)

noncomputable def fiber (t : BT) (a : ℕ) (S : Finset Arc) :=
  (treesOfNumNodesEq t.numNodes).filter (fun v => arcs t a \ arcs v a = S)

@[simp] theorem mem_fiber {t v : BT} {a S} : v ∈ fiber t a S ↔
    width v = width t ∧ arcs t a \ arcs v a = S := by
  simp [fiber,width]

end AssociaCells
