import fan.Fan
import purity.Purity

namespace AssociaFan
open OMA.S_mo_511219 Finset
open scoped Classical

noncomputable def nonspokes {n : ℕ} (T : Tri n) := T.val.filter fun e => e.1.val ≠ 0

noncomputable def theFan (n : ℕ) [NeZero n] : Tri n :=
  ⟨univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0), by
    constructor
    · exact fun d hd => (mem_filter.mp hd).2.1
    constructor
    · intro d hd e he hx
      have a := (mem_filter.mp hd).2.2
      have b := (mem_filter.mp he).2.2
      simp only [Crosses,Fin.lt_def] at hx
      omega
    · intro d dg hm
      have dp : d.1.val ≠ 0 := fun h => hm (mem_filter.mpr ⟨mem_univ _,dg,h⟩)
      have di := dg.1
      let mid : Fin n := ⟨d.1.val+1,by have := d.2.isLt; omega⟩
      have md : IsDiag n (0,mid) := by
        have := d.2.isLt
        dsimp [IsDiag,mid]
        omega
      refine ⟨(0,mid),mem_filter.mpr ⟨mem_univ _,md,rfl⟩,?_⟩
      right
      simp only [Fin.lt_def,Fin.val_zero]
      dsimp [mid]
      omega⟩

theorem empty_iff_fan {n} [NeZero n] (T : Tri n) : nonspokes T = ∅ ↔ T = theFan n := by
  constructor
  · intro empty
    have all (d) (hd : d ∈ T.val) : d.1.val = 0 := by
      by_contra hn
      have contra : d ∈ nonspokes T := mem_filter.mpr ⟨hd,hn⟩
      simp [empty] at contra
    apply Subtype.ext
    ext d
    constructor
    · intro h
      exact mem_filter.mpr ⟨mem_univ _,T.prop.1 _ h,all _ h⟩
    · intro h
      have ⟨dg,hz⟩ := (mem_filter.mp h).2
      by_contra hm
      obtain ⟨e,he,hc⟩ := T.prop.2.2 _ dg hm
      have ze := all _ he
      simp only [Crosses,Fin.lt_def] at hc
      omega
  · rintro rfl
    apply eq_empty_iff_forall_notMem.mpr
    intro d h
    obtain ⟨hd,hn⟩ := mem_filter.mp h
    exact hn (mem_filter.mp hd).2.2

private theorem present_side {n : ℕ} {T : Tri n} {a b : Fin n}
    (p : AssociaPurity.Present T a b) : Side T a b := by
  intro h
  rcases p with h'|h'
  · exact h'
  rcases h' with h'|h'
  · have hg := h.1
    change a.val + 2 ≤ b.val at hg
    change a.val + 1 = b.val at h'
    omega
  · exact False.elim (h.2 ⟨h'.1,h'.2.1⟩)

/-- A prescribed longest nonspoke is replaced by a spoke. -/
theorem step_at {n : ℕ} [NeZero n] (T : Tri n) {a b : Fin n}
    (hmem : (a,b) ∈ nonspokes T)
    (hm : ∀ e ∈ nonspokes T, e.2.val - e.1.val ≤ b.val-a.val) :
    ∃ (U : Tri n) (j : Fin n), (assoc n).Adj T U ∧
      U.val = insert (0,j) (T.val.erase (a,b)) ∧
      nonspokes U = (nonspokes T).erase (a,b) := by
  classical
  obtain ⟨hab,ha⟩ := mem_filter.mp hmem
  obtain ⟨j,aj,jb,s₁,s₂⟩ := AssociaPurity.split_point T (Or.inl hab) (T.prop.1 _ hab).1
  have hs := outside_sides hab (fun e he hz => hm e (mem_filter.mpr ⟨he,hz⟩))
  let U : Tri n := ⟨_,flip_at (Nat.pos_of_ne_zero ha) aj jb hab hs ⟨present_side s₁,present_side s₂⟩⟩
  have gone : (a,b) ∉ U.val := by
    have a0 : a ≠ 0 := fun he => ha (he ▸ rfl)
    simp [U,a0]
  have neq : T ≠ U := fun e => gone (e ▸ hab)
  have diff : T.val \ U.val = {(a,b)} := by
    ext e
    by_cases eq : e=(a,b)
    · subst e; simp [hab,gone]
    · simp [U,eq]; tauto
  refine ⟨U,j,⟨neq,Or.inl (show (T.val \ U.val).card=1 by rw [diff]; simp)⟩,rfl,?_⟩
  ext e
  simp [nonspokes,U,and_left_comm]
  aesop

/-- A flip from any nonfan deletes exactly one nonspoke and adds exactly one spoke. -/
theorem step {n : ℕ} [NeZero n] (T : Tri n) (h : T ≠ theFan n) :
    ∃ (U : Tri n) (a b j : Fin n), (assoc n).Adj T U ∧
      (a,b) ∈ nonspokes T ∧ U.val = insert (0,j) (T.val.erase (a,b)) ∧
      nonspokes U = (nonspokes T).erase (a,b) := by
  classical
  have ne : (nonspokes T).Nonempty := nonempty_iff_ne_empty.mpr ((empty_iff_fan T).not.mpr h)
  obtain ⟨⟨a,b⟩,hm,hmax⟩ := exists_max_image (nonspokes T)
    (fun e : Fin n × Fin n => e.2.val-e.1.val) ne
  obtain ⟨U,j,adj,val,ns⟩ := step_at T hm hmax
  exact ⟨U,a,b,j,adj,hm,val,ns⟩

end AssociaFan
