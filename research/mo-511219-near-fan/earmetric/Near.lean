import Ear
import fan.Distance

namespace AssociaEarMetric
open OMA.S_mo_511219 AssociaFan AssocPivot Finset
open scoped Classical

theorem near_valid {n} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j)) :
    IsTriangulation n (insert (l,r) ((theFan n).val.erase (0,j))) := by
  let F := theFan n
  have hj : 2 ≤ j.val := hsp.1
  have hn : 3 ≤ n := by omega
  have valid : IsDiag n (l,r) := by dsimp [IsDiag]; omega
  have hj0 : (0:Fin n) ≠ j := by intro h; have he := congrArg Fin.val h; simp at he; omega
  have mem : (0,j) ∈ F.val := mem_filter.mpr ⟨mem_univ _,hsp,rfl⟩
  obtain ⟨V,hV⟩ := unique_incident_flip F j l r hl hr valid (fun V => by
    rw [AssociaPurity.triangulation_card hn V,AssociaPurity.triangulation_card hn F])
    (0,j) mem (.inr rfl) (by
      intro e he hit
      have z : e.1.val = 0 := (mem_filter.mp he).2.2
      have first : e.1=0 := Fin.ext z
      rcases hit with hi|hi
      · exact False.elim (hj0 (first.symm.trans hi))
      · exact Prod.ext first hi)
  rw [←hV]
  exact V.prop

noncomputable def nearFan {n} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j)) : Tri n :=
  ⟨_,near_valid j l r hl hr hsp⟩

theorem nearFan_val {n} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j)) :
    (nearFan j l r hl hr hsp).val = insert (l,r) ((theFan n).val.erase (0,j)) := rfl

theorem nonspokes_nearFan {n} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j)) :
    nonspokes (nearFan j l r hl hr hsp) = {(l,r)} := by
  have hj : 2 ≤ j.val := hsp.1
  have ln : l.val ≠ 0 := by omega
  ext e
  simp only [nonspokes, nearFan_val,mem_filter,mem_insert,mem_erase,mem_singleton]
  constructor
  · rintro ⟨(eq|⟨_,hf⟩),hz⟩
    · exact eq
    · exact False.elim (hz (mem_filter.mp hf).2.2)
  · rintro rfl
    exact ⟨.inl rfl,ln⟩

theorem nearFan_adj {n} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j)) :
    (assoc n).Adj (nearFan j l r hl hr hsp) (theFan n) := by
  let N := nearFan j l r hl hr hsp
  let F := theFan n
  have hj : 2 ≤ j.val := hsp.1
  have ln : l.val ≠ 0 := by omega
  have nm : (l,r) ∉ F.val := fun h => ln (mem_filter.mp h).2.2
  have hd : N.val \ F.val = {(l,r)} := by
    ext d
    simp only [N,nearFan_val,mem_sdiff,mem_insert,mem_erase,mem_singleton]
    constructor
    · rintro ⟨(h|⟨_,h⟩),no⟩
      · exact h
      · exact (no h).elim
    · rintro rfl; exact ⟨.inl rfl,nm⟩
  refine ⟨?_,Or.inl (by change (N.val \ F.val).card=1; rw [hd]; simp)⟩
  intro eq
  have : F.val \ F.val = {(l,r)} := by rwa [show N=F from eq] at hd
  simp at this

theorem nearFan_of_single {n} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j))
    (U : Tri n) (ear : (l,r) ∈ U.val) (only : ∀ d ∈ nonspokes U, d=(l,r)) :
    U = nearFan j l r hl hr hsp := by
  have hj : 2 ≤ j.val := hsp.1
  have hn : 3 ≤ n := by omega
  have valid : IsDiag n (l,r) := U.prop.1 _ ear
  have nope := (ear_mem_iff U j l r hl hr valid).mp ear
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (by rw [AssociaPurity.triangulation_card hn U,
    AssociaPurity.triangulation_card hn (nearFan j l r hl hr hsp)])
  intro e he
  by_cases ns : e.1.val ≠ 0
  · exact mem_insert.mpr (Or.inl (only e (mem_filter.mpr ⟨he,ns⟩)))
  · apply mem_insert_of_mem
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,U.prop.1 _ he,by simpa using ns⟩⟩
    rintro rfl
    exact nope _ he (.inr rfl)

theorem walk_to_nearFan_of_ear {n} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j))
    (U : Tri n) (ear : (l,r) ∈ U.val) :
    ∃ w : (assoc n).Walk U (nearFan j l r hl hr hsp),
      w.length + 1 = (nonspokes U).card := by
  classical
  by_cases done : U = nearFan j l r hl hr hsp
  · subst U
    exact ⟨.nil,by rw [nonspokes_nearFan]; simp⟩
  · let other := (nonspokes U).erase (l,r)
    have ne : other.Nonempty := by
      by_contra h
      apply done (nearFan_of_single j l r hl hr hsp U ear ?_)
      intro d hd
      by_contra diff
      exact h ⟨d,mem_erase.mpr ⟨diff,hd⟩⟩
    obtain ⟨⟨a,b⟩,hm,big⟩ := exists_max_image other (fun d : Fin n × Fin n => d.2.val-d.1.val) ne
    have ms := mem_erase.mp hm
    have ins : (a,b) ∈ nonspokes U := ms.2
    have hgap := (U.prop.1 _ (mem_filter.mp ins).1).1
    change a.val+2 ≤ b.val at hgap
    obtain ⟨V,k,adj,vals,nsp⟩ := step_at U ins (by
      intro e he
      by_cases eq : e=(l,r)
      · subst e; dsimp; omega
      · exact big _ (mem_erase.mpr ⟨eq,he⟩))
    have dec : (nonspokes V).card + 1 = (nonspokes U).card := by
      rw [nsp,card_erase_of_mem ins]
      have hp := card_pos.mpr ⟨_,ins⟩
      omega
    have kept : (l,r) ∈ V.val := by
      rw [vals]
      exact mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ms.1,ear⟩)
    obtain ⟨w,hw⟩ := walk_to_nearFan_of_ear j l r hl hr hsp V kept
    exact ⟨w.cons adj,by simp only [SimpleGraph.Walk.length_cons]; omega⟩
termination_by (nonspokes U).card
decreasing_by omega

theorem dist_to_nearFan_of_ear {n} [NeZero n] (hn : 3 ≤ n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j))
    (U : Tri n) (ear : (l,r) ∈ U.val) :
    (assoc n).dist U (nearFan j l r hl hr hsp) = (nonspokes U).card - 1 := by
  obtain ⟨w,hw⟩ := walk_to_nearFan_of_ear j l r hl hr hsp U ear
  have upper := (assoc n).dist_le w
  obtain ⟨q,hq⟩ := (show (assoc n).Reachable U (nearFan j l r hl hr hsp) from ⟨w⟩).exists_walk_length_eq_dist
  have h := (assoc n).dist_le (q.concat (nearFan_adj j l r hl hr hsp))
  rw [dist_to_fan hn U, SimpleGraph.Walk.length_concat,hq] at h
  omega

end AssociaEarMetric
#print axioms AssociaEarMetric.dist_to_nearFan_of_ear
