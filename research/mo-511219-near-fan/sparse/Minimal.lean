import sparse.CellsTri

namespace AssociaSparse
open OMA.S_mo_511219 Finset
open scoped Classical

def Tight {n : ℕ} (T U : Tri n) : Prop :=
  ∃ p : (assoc n).Walk T U, p.length = (missing T U).card

noncomputable def minFiber {n : ℕ} (T : Tri n) (S : Finset ↥T.val) : ℕ :=
  Set.ncard {U : Tri n | missing T U = S ∧ Tight T U}

@[simp] theorem mem_missing {n} (T U : Tri n) (x : ↥T.val) :
    x ∈ missing T U ↔ x.val ∉ U.val := by simp [missing]

@[simp] theorem missing_self {n} (T : Tri n) : missing T T = ∅ := by
  ext x
  simp [x.prop]

end AssociaSparse
