import sparse.QuadInputs
import sparse.Quadratic

namespace AssociaSparse
noncomputable section
open OMA.S_mo_511219 AssociaTrees AssociaCells AssociaGrowth
open scoped Classical

theorem quadratic_range {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (k : ℕ)
    (hk : 1 ≤ k) (large : 100000*(k+1)^2 ≤ n-3) :
    s n T (k-1)*s n T (k+1) < s n T k ^ 2 := by
  classical
  obtain ⟨t,w,rfl⟩ := surj_triOf hn T
  let T := triOf t w
  let G := cellGraph T t
  let : DecidableRel (cellGraph T t).Adj :=
    inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun d e : ↥T.val => touches t 0 (natPair d.val) (natPair e.val)).Adj)
  let g : Finset ↥T.val → ℝ := fun S => minFiber T S
  have card : Fintype.card ↥T.val = n-3 := by
    rw [Fintype.card_coe,AssociaPurity.triangulation_card hn T]
  have nonneg (S) : 0 ≤ g S := Nat.cast_nonneg _
  have bound (S) : g S ≤ weight G S := minFiber_le_weight hn t w S
  have stable (S) (x) (hx : x ∉ S) (iso : ¬∃ y∈S, G.Adj x y) :
      g (insert x S)=g S := by
    unfold g
    exact_mod_cast minFiber_insert_isolated hn t w S x hx iso
  have split (j : ℕ) : layer g j ≤ s n T j ∧
      (s n T j : ℝ) ≤ layer g j + ∑ i ∈ Finset.range j, mass G i :=
    shell_split hn T G (all_missing_bound hn t w) j
  have lower : (Fintype.card ↥T.val).choose k ≤ s n T k := by
    rw [card]
    exact shell_binomial_lower hn T k
  have size : 100000*(k+1)^2 ≤ Fintype.card ↥T.val := card ▸ large
  exact quadratic_of_shells G (triangulation_degree T t) g nonneg bound stable (s n T) k hk size lower (fun j _ => split j)

end
end AssociaSparse
#print axioms AssociaSparse.quadratic_range
