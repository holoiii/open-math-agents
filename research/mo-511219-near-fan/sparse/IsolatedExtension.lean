import sparse.Isolated
import sparse.IsolatedPartner

namespace AssociaSparse
open AssociaCells AssociaTrees OMA.S_mo_511219

/-- Adding a diagonal isolated from the current deletion set leaves the number
of minimum-length endpoints with precisely that deletion set unchanged. -/
theorem minFiber_insert_isolated {n} (hn : 3 ≤ n) (t : BT) (w : width t+1=n)
    (S : Finset ↥(triOf t w).val) (x : ↥(triOf t w).val) (hx : x∉S)
    (iso : ¬∃ y∈S, (cellGraph (triOf t w) t).Adj x y) :
    minFiber (triOf t w) (insert x S) = minFiber (triOf t w) S := by
  obtain ⟨b,nb,part⟩ := isolated_partner t w S x hx (fun y hy adj => iso ⟨y,hy,adj⟩)
  exact minFiber_insert_of_partner hn _ _ _ hx b nb part

end AssociaSparse
#print axioms AssociaSparse.minFiber_insert_isolated
