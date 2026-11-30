import fan.TreeArcs

namespace AssociaCells
open AssociaTrees BinaryTree Finset

def faceTriples : BT → ℕ → List (Finset Arc)
  | .nil,_ => []
  | .node () l r,a =>
    {(a,a+width l+width r),(a,a+width l),(a+width l,a+width l+width r)} ::
      (faceTriples l a ++ faceTriples r (a+width l))

def touches (t : BT) (a : ℕ) (e f : Arc) : Prop :=
  e ≠ f ∧ ∃ C ∈ faceTriples t a, e ∈ C ∧ f ∈ C

theorem touches_symm {t a e f} : touches t a e f → touches t a f e := by
  rintro ⟨ne,C,h,he,hf⟩;exact ⟨ne.symm,C,h,hf,he⟩

end AssociaCells
