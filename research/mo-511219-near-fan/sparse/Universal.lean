import sparse.CellsTri
import sparse.CellsUncut

namespace AssociaSparse
noncomputable section
open OMA.S_mo_511219 AssociaTrees AssociaCells
open scoped Classical

theorem cubic_range {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (k : ℕ)
    (hk : 1 ≤ k) (large : 100000*(k+1)^3 ≤ n-3) :
    s n T (k-1)*s n T (k+1) < s n T k ^ 2 := by
  classical
  obtain ⟨t,w,rfl⟩ := surj_triOf hn T
  let : DecidableRel (cellGraph (triOf t w) t).Adj :=
    inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun d e : ↥(triOf t w).val => touches t 0 (natPair d.val) (natPair e.val)).Adj)
  apply strict_of_cell_bound hn _ (cellGraph _ t) (triangulation_degree _ t) _ k hk large
  exact triangulation_cell_bound hn t w (fiber_bound_of_uncut uncut_bound t 0)

end
end AssociaSparse
#print axioms AssociaSparse.cubic_range
