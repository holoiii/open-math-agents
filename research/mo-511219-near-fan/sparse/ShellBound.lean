import sparse.Flip
import sparse.Growth
import sparse.Upper
namespace AssociaSparse
open OMA.S_mo_511219 Finset AssociaGrowth
open scoped Classical

noncomputable def missing {n : ℕ} (T U : Tri n) : Finset ↥T.val :=
  univ.filter fun x => x.val ∉ U.val

theorem missing_card {n} (T U : Tri n) : (missing T U).card = (T.val \ U.val).card := by
  let f : ↥T.val ↪ Fin n × Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  suffices he : (missing T U).map f = T.val \ U.val by rw [←he,card_map]
  ext d
  simp only [mem_map, missing, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨y,hm,rfl⟩; exact ⟨y.prop,hm⟩
  · rintro ⟨h,m⟩; exact ⟨⟨d,h⟩,m,rfl⟩

theorem shell_upper_of_fibers {n} (hn : 3 ≤ n) (T : Tri n)
    (G : SimpleGraph ↥T.val)
    (fiber : ∀ S, ((Set.ncard {U : Tri n | missing T U = S} : ℕ):ℝ) ≤ weight G S)
    (k : ℕ) : (s n T k : ℝ) ≤ ∑ j ∈ range (k+1), mass G j := by
  classical
  let : Fintype (Tri n) := Fintype.ofEquiv {u : Finset (Fin n × Fin n) // IsTriangulation n u} (Equiv.refl _)
  let Q := univ.filter (fun U : Tri n => (assoc n).Reachable T U ∧ (assoc n).dist T U = k)
  have card : s n T k = Q.card := by
    rw [←Set.ncard_coe_finset]
    unfold s
    congr 1
    ext; simp [Q]
  have le (U) (hu : U ∈ Q) : (missing T U).card ≤ k := by
    obtain ⟨p,hp⟩ := (mem_filter.mp hu).2.1.exists_walk_length_eq_dist
    have h := missed_le_length hn T p
    simpa [missing_card,hp,(mem_filter.mp hu).2.2] using h
  have level := Finset.card_eq_sum_card_fiberwise (s:=Q) (t:=range (k+1))
    (f:=fun U => (missing T U).card) (fun U hu => mem_range.mpr (Nat.lt_succ_of_le (le U hu)))
  rw [card, level,Nat.cast_sum]
  apply sum_le_sum
  intro j _
  let Qj := Q.filter (fun U => (missing T U).card=j)
  have finer := Finset.card_eq_sum_card_fiberwise (s:=Qj)
    (t:=(univ : Finset ↥T.val).powersetCard j) (f:=missing T)
    (fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩)
  change (Qj.card:ℝ) ≤ _
  rw [finer,Nat.cast_sum]
  apply sum_le_sum
  intro S _
  apply le_trans _ (fiber S)
  exact_mod_cast (show (Qj.filter (fun U => missing T U=S)).card ≤ _ by
    rw [←Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun u hu => (mem_filter.mp hu).2) (Set.toFinite _))

theorem strict_of_cell_bound {n} (hn : 3 ≤ n) (T : Tri n)
    (G : SimpleGraph ↥T.val) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (fiber : ∀ S, ((Set.ncard {U : Tri n | missing T U = S} : ℕ):ℝ) ≤ weight G S)
    (k : ℕ) (hk : 1≤k) (large : 100000*(k+1)^3 ≤ n-3) :
    s n T (k-1)*s n T (k+1) < s n T k ^ 2 := by
  apply strict_of_counts (n-3) k (s n T) hk large (shell_binomial_lower hn T k)
  intro t ht
  apply (shell_upper_of_fibers hn T G fiber t).trans
  apply sum_le_sum
  intro j hj
  have card : Fintype.card ↥T.val = n-3 := by rw [Fintype.card_coe,AssociaPurity.triangulation_card hn T]
  have jt := mem_range.mp hj
  have big : k+1 ≤ n-3 := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (k+1)]
  have h := growth_bound G deg (j:=j) (by rw [card]; omega)
  simpa only [card,growth] using h
end AssociaSparse
#print axioms AssociaSparse.strict_of_cell_bound
