import Potential
import earmetric.Near
namespace AssocPivot
open OMA.S_mo_511219 Finset AssociaFan AssociaEarMetric

private theorem reachable_all {n} [NeZero n] (A B : Tri n) : (assoc n).Reachable A B :=
  (show (assoc n).Reachable A (theFan n) from ⟨(walk_to_fan A).choose⟩).trans
    (show (assoc n).Reachable B (theFan n) from ⟨(walk_to_fan B).choose⟩).symm

private theorem dist_via_edge {n} [NeZero n] {U V : Tri n} (adj : (assoc n).Adj U V) (T : Tri n) :
    (assoc n).dist U T ≤ (assoc n).dist V T + 1 := by
  obtain ⟨p,hp⟩ := (reachable_all V T).exists_walk_length_eq_dist
  simpa [hp] using (assoc n).dist_le (p.cons adj)

private theorem exchange_adj {n} {U V : Tri n} {p q : Fin n × Fin n}
    (fresh : q ∉ U.val) (ex : V.val = insert q (U.val.erase p)) : (assoc n).Adj U V := by
  have qq : q ∈ V.val := by simp [ex]
  refine ⟨fun eq => fresh (eq ▸ qq), Or.inr ?_⟩
  suffices h : V.val \ U.val = {q} by simp [h]
  ext d
  simp only [mem_sdiff, ex, mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro ⟨h|h,missing⟩
    · exact h
    · exact (missing h.2).elim
  · rintro rfl
    exact ⟨Or.inl rfl, fresh⟩

theorem dist_eq_level_of_ear_case {n : ℕ} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j))
    (ear_case : ∀ U : Tri n, (l,r) ∈ U.val →
      (assoc n).dist U (nearFan j l r hl hr hsp) = (nonspokes U).card - 1)
    (U : Tri n) :
    ((assoc n).dist U (nearFan j l r hl hr hsp) : ℤ) = level j U := by
  classical
  let T := nearFan j l r hl hr hsp
  have hj : 2 ≤ j.val := hsp.1
  have hn : 3 ≤ n := by omega
  have earT : (l,r) ∈ T.val := by simp [T,nearFan_val]
  have valid := T.property.1 _ earT
  have zero_inc (X : Tri n) (ear : (l,r) ∈ X.val) : X.val.filter (incident j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact (ear_mem_iff X j l r hl hr valid).mp ear _ (mem_filter.mp he).1 (mem_filter.mp he).2
  have no_spoke (X : Tri n) (ear : (l,r) ∈ X.val) : (0,j) ∉ X.val :=
    fun mem => (ear_mem_iff X j l r hl hr valid).mp ear _ mem (.inr rfl)
  have levelT : level j T = 0 := by
    simp [level,rebate,zero_inc T earT,no_spoke T earT,T,nonspokes_nearFan]
  have lower {X Y : Tri n} (p : (assoc n).Walk X Y) : level j X ≤ (p.length : ℤ) + level j Y := by
    induction p with
    | nil => simp
    | cons a w ih =>
      have := level_edge hn j hsp a
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  obtain ⟨w,hw⟩ := (reachable_all U T).exists_walk_length_eq_dist
  have lb := lower w
  rw [levelT,add_zero,hw] at lb
  change ((assoc n).dist U T : ℤ) = level j U
  apply le_antisymm _ lb
  have ordinary : (assoc n).dist U T ≤ (nonspokes U).card + 1 := by
    rw [SimpleGraph.dist_comm]
    simpa [SimpleGraph.dist_comm (G:=assoc n) (u:=theFan n) (v:=U), dist_to_fan hn] using
      dist_via_edge (nearFan_adj j l r hl hr hsp) U
  by_cases center : (0,j) ∈ U.val
  · simp only [level,rebate,center,if_true,Nat.cast_zero,sub_zero]
    exact_mod_cast ordinary
  by_cases empty : (l,r) ∈ U.val
  · have ec := ear_case U empty
    have nonzero : 0 < (nonspokes U).card := card_pos.mpr ⟨(l,r),mem_filter.mpr ⟨empty,show l.val ≠ 0 by omega⟩⟩
    simp only [level,rebate,center,if_false,zero_inc U empty,card_empty,Nat.sub_zero,Nat.cast_ofNat]
    change (assoc n).dist U T = _ at ec
    omega
  let S := U.val.filter (incident j)
  have spos : 0 < S.card := by
    obtain ⟨d,hd,hs⟩ := U.property.2.2 _ valid empty
    exact card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,(crosses_ear_iff j l r hl hr d (U.property.1 _ hd)).mp hs⟩⟩
  by_cases single : S.card = 1
  · obtain ⟨d,sd⟩ := card_eq_one.mp single
    have old := mem_filter.mp (show d ∈ S from sd ▸ mem_singleton_self _)
    have dn : d.1.val ≠ 0 := by
      intro dz
      have d0 : d.1 = 0 := Fin.ext dz
      rcases old.2 with h|h
      · have := congrArg Fin.val (d0.symm.trans h); simp at this; omega
      · have eqd : d = (0,j) := Prod.ext d0 h
        exact center (eqd ▸ old.1)
    obtain ⟨V,ex⟩ := unique_incident_flip U j l r hl hr valid (fun V => by
      rw [AssociaPurity.triangulation_card hn V,AssociaPurity.triangulation_card hn U]) d old.1 old.2 (by
      intro e he hit; exact mem_singleton.mp (sd ▸ (show e ∈ S from mem_filter.mpr ⟨he,hit⟩)))
    have ev : (l,r) ∈ V.val := by simp [ex]
    have sameN : (nonspokes V).card = (nonspokes U).card := by
      have ln : l.val ≠ 0 := by omega
      have h := filter_exchange U.val old.1 empty (fun e => e.1.val ≠ 0)
      simpa [nonspokes,ex,dn,ln] using h
    have step := dist_via_edge (exchange_adj empty ex) T
    have h := ear_case V ev
    change (assoc n).dist V T = _ at h
    have pos : 0 < (nonspokes U).card := card_pos.mpr ⟨d,mem_filter.mpr ⟨old.1,dn⟩⟩
    rw [h,sameN] at step
    change (U.val.filter (incident j)).card = 1 at single
    simp only [level,rebate,center,if_false,single]
    omega
  · have zero : rebate j U = 0 := by
      simp only [rebate,center,if_false]
      change 2-S.card=0
      omega
    simp only [level,zero,Nat.cast_zero,sub_zero]
    exact_mod_cast ordinary

/-- Exact flip distance to any single flip of the standard fan.
The discount is zero for a central spoke or at least two incident diagonals,
one for a single oblique diagonal, and two for an ear. -/
theorem distance_near_fan {n : ℕ} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j))
    (U : Tri n) :
    ((assoc n).dist U (nearFan j l r hl hr hsp) : ℤ) = level j U := by
  have hn : 3 ≤ n := by have := hsp.1; change 0+2 ≤ j.val at this; omega
  exact dist_eq_level_of_ear_case j l r hl hr hsp
    (dist_to_nearFan_of_ear hn j l r hl hr hsp) U
end AssocPivot
#print axioms AssocPivot.distance_near_fan
