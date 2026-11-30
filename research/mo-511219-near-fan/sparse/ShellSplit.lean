import sparse.Minimal
namespace AssociaSparse
open OMA.S_mo_511219 Finset AssociaGrowth
open scoped Classical

theorem shell_split {n} (hn : 3 ≤ n) (T : Tri n) (G : SimpleGraph ↥T.val)
    (fiber : ∀ S, ((Set.ncard {U : Tri n | missing T U = S} : ℕ):ℝ) ≤ weight G S)
    (k : ℕ) :
    let tight := ∑ S ∈ (univ : Finset ↥T.val).powersetCard k, (minFiber T S : ℝ)
    tight ≤ (s n T k : ℝ) ∧ (s n T k : ℝ) ≤ tight + ∑ j ∈ range k, mass G j := by
  classical
  dsimp only
  let : Fintype (Tri n) := Fintype.ofEquiv {u : Finset (Fin n × Fin n) // IsTriangulation n u} (Equiv.refl _)
  let Q := univ.filter (fun U : Tri n => (assoc n).Reachable T U ∧ (assoc n).dist T U = k)
  let Qj (j : ℕ) := Q.filter (fun U => (missing T U).card=j)
  have card : s n T k = Q.card := by
    rw [←Set.ncard_coe_finset]
    unfold s
    congr 1
    ext; simp [Q]
  have sub (U) (hu : U ∈ Q) : (missing T U).card ≤ k := by
    obtain ⟨p,hp⟩ := (mem_filter.mp hu).2.1.exists_walk_length_eq_dist
    simpa [missing_card,hp,(mem_filter.mp hu).2.2] using missed_le_length hn T p
  have levels := Finset.card_eq_sum_card_fiberwise (s:=Q) (t:=range (k+1))
    (f:=fun U => (missing T U).card) (fun U hu => mem_range.mpr (Nat.lt_succ_of_le (sub U hu)))
  have slices (j) := Finset.card_eq_sum_card_fiberwise (s:=Qj j)
    (t:=(univ : Finset ↥T.val).powersetCard j) (f:=missing T)
    (fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩)
  have last : ((Qj k).card:ℝ) = ∑ S ∈ (univ : Finset ↥T.val).powersetCard k, (minFiber T S : ℝ) := by
    rw [slices,Nat.cast_sum]
    apply sum_congr rfl
    intro S hS
    have cs := (mem_powersetCard.mp hS).2
    congr 1
    rw [←Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext U
    change U ∈ (Qj k).filter (fun V => missing T V = S) ↔ missing T U = S ∧ Tight T U
    simp only [Qj,Q,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨⟨reach,dist⟩,size⟩,m⟩
      obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
      exact ⟨m,p,hp.trans (dist.trans size.symm)⟩
    · rintro ⟨m,p,hp⟩
      have size : (missing T U).card=k := m ▸ cs
      have reach : (assoc n).Reachable T U := ⟨p⟩
      obtain ⟨w,hw⟩ := reach.exists_walk_length_eq_dist
      have lb : (missing T U).card ≤ (assoc n).dist T U := by
        simpa [missing_card,hw] using missed_le_length hn T w
      exact ⟨⟨⟨reach, le_antisymm ((assoc n).dist_le p |>.trans_eq (hp.trans size)) (size ▸ lb)⟩,size⟩,m⟩
  have cap (j : ℕ) : ((Qj j).card:ℝ) ≤ mass G j := by
    rw [slices,Nat.cast_sum]
    apply sum_le_sum
    intro S _
    apply le_trans _ (fiber S)
    exact_mod_cast (show ((Qj j).filter (fun U => missing T U=S)).card ≤ _ by
      rw [←Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun u hu => (mem_filter.mp hu).2) (Set.toFinite _))
  rw [←last,card]
  change Q.card = ∑ j ∈ range (k+1), (Qj j).card at levels
  rw [levels, sum_range_succ, Nat.cast_add, Nat.cast_sum]
  constructor
  · exact le_add_of_nonneg_left (sum_nonneg (fun j _ => Nat.cast_nonneg _))
  · linarith [sum_le_sum (fun j (_ : j ∈ range k) => cap j)]
end AssociaSparse
#print axioms AssociaSparse.shell_split
