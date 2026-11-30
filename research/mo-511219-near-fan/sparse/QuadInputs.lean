import sparse.IsolatedExtension
import sparse.CellsUncut
import sparse.ShellSplit

namespace AssociaSparse
open OMA.S_mo_511219 AssociaTrees AssociaCells AssociaGrowth
open scoped Classical

theorem all_missing_bound {n} (hn : 3 ≤ n) (t : BT) (w : width t+1=n)
    (S : Finset ↥(triOf t w).val) :
    ((Set.ncard {U : Tri n | missing (triOf t w) U=S} : ℕ):ℝ) ≤ weight (cellGraph (triOf t w) t) S :=
  triangulation_cell_bound hn t w (fiber_bound_of_uncut uncut_bound t 0) S

theorem minFiber_le_weight {n} (hn : 3 ≤ n) (t : BT) (w : width t+1=n)
    (S : Finset ↥(triOf t w).val) :
    (minFiber (triOf t w) S : ℝ) ≤ weight (cellGraph (triOf t w) t) S := by
  classical
  let : Finite (Tri n) := inferInstanceAs (Finite {u : Finset (Fin n × Fin n) // IsTriangulation n u})
  apply le_trans _ (all_missing_bound hn t w S)
  exact_mod_cast (Set.ncard_le_ncard (s:={U : Tri n | missing (triOf t w) U=S ∧ Tight (triOf t w) U})
    (fun U h => h.1) (Set.toFinite {U : Tri n | missing (triOf t w) U=S}))

end AssociaSparse
