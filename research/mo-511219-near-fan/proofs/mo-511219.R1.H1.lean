import OMAReductions.R_mo_511219_R1
import Mathlib


namespace AssociaFan
open OMA.S_mo_511219

/-- The side is present whenever it is an interior diagonal. -/
def Side {n} (T : Tri n) (a b : Fin n) : Prop := IsDiag n (a,b) → (a,b) ∈ T.val

private theorem cross_symm {n} {p q : Fin n × Fin n} (h : Crosses p q) : Crosses q p :=
  h.symm

private theorem diag_if_crossed {n} {p q : Fin n × Fin n} (h : Crosses p q) :
    IsDiag n q := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  simp only [Crosses, Fin.lt_def] at h
  simp only [IsDiag]
  omega

private theorem no_cross_side {n} {T : Tri n} {e} (he : e ∈ T.val) {a b} (h : Side T a b) :
    ¬Crosses e (a,b) := fun hx => T.property.2.1 e he _ (h (diag_if_crossed hx)) hx

/-- The two outside corners of a longest nonspoke are visible from vertex zero. -/
theorem outside_sides {n} [NeZero n] {T : Tri n} {a b : Fin n}
    (hd : (a,b) ∈ T.val) (mx : ∀ d ∈ T.val, d.1.val ≠ 0 →
      d.2.val - d.1.val ≤ b.val-a.val) : Side T 0 a ∧ Side T 0 b := by
  have loop (v : Fin n) (hv : v=a ∨ v=b) : Side T 0 v := by
    intro diag
    by_contra absent
    obtain ⟨e,he,hx⟩ := T.property.2.2 _ diag absent
    have nc := T.property.2.1 _ hd _ he
    have ab := (T.property.1 _ hd).1
    simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx nc
    have mm := mx e he (by omega)
    rcases hv with rfl | rfl <;> omega
  exact ⟨loop a (Or.inl rfl), loop b (Or.inr rfl)⟩

/-- Flip the diagonal of a quadrilateral bounded by four present polygon sides. -/
theorem flip_at {n} [NeZero n] {T : Tri n} {a j b : Fin n}
    (ha : 0 < a.val) (aj : a < j) (jb : j < b)
    (hd : (a,b) ∈ T.val) (outside : Side T 0 a ∧ Side T 0 b)
    (inside : Side T a j ∧ Side T j b) :
    IsTriangulation n (insert (0,j) (T.val.erase (a,b))) := by
  classical
  have across : Crosses (0,j) (a,b) := Or.inl ⟨by exact ha,aj,jb⟩
  have absent : (0,j) ∉ T.val := fun h => T.property.2.1 _ h _ hd across
  have aj' := aj; have jb' := jb
  change a.val < j.val at aj'
  change j.val < b.val at jb'
  have cross_only {z : Fin n × Fin n} (hz : z ∈ T.val) (hx : Crosses (0,j) z) :
      z = (a,b) := by
    have h₁ := no_cross_side hz outside.1
    have h₂ := no_cross_side hz outside.2
    have h₃ := no_cross_side hz inside.1
    have h₄ := no_cross_side hz inside.2
    simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx h₁ h₂ h₃ h₄
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact diag_if_crossed (cross_symm across)
    · exact T.property.1 _ (Finset.mem_erase.mp hz).2
  constructor
  · intro z hz w hw hx
    rcases Finset.mem_insert.mp hz with rfl | hz <;> rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hx with h | h <;> exact lt_irrefl _ h.1
    · exact (Finset.mem_erase.mp hw).1 (cross_only (Finset.mem_erase.mp hw).2 hx)
    · exact (Finset.mem_erase.mp hz).1 (cross_only (Finset.mem_erase.mp hz).2 (cross_symm hx))
    · exact T.property.2.1 _ (Finset.mem_erase.mp hz).2 _ (Finset.mem_erase.mp hw).2 hx
  · intro z hdiag hmiss
    let U := insert (0,j) (T.val.erase (a,b))
    have zne : z ≠ (0,j) := fun h => hmiss (h ▸ Finset.mem_insert_self ..)
    have newmem : (0,j) ∈ U := Finset.mem_insert_self .. 
    by_cases removed : z = (a,b)
    · exact ⟨_,newmem,removed ▸ cross_symm across⟩
    have zold : z ∉ T.val := fun hz => hmiss (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨removed,hz⟩))
    obtain ⟨e,he,hx⟩ := T.property.2.2 z hdiag zold
    by_cases isold : e = (a,b)
    swap
    · exact ⟨e,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨isold,he⟩),hx⟩
    subst e
    by_cases hits : Crosses z (0,j)
    · exact ⟨_,newmem,hits⟩
    have side_conflict (u v : Fin n) (hs : Side T u v) (ne : (u,v) ≠ (a,b)) (hc : Crosses z (u,v)) :
        ∃ e ∈ U, Crosses z e :=
      ⟨(u,v),Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hs (diag_if_crossed hc)⟩),hc⟩
    have diffz : z.1.val ≠ 0 ∨ z.2.val ≠ j.val := by
      by_contra! h
      exact zne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    have quad : Crosses z (0,a) ∨ Crosses z (0,b) ∨ Crosses z (a,j) ∨ Crosses z (j,b) := by
      simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx hits ⊢
      omega
    rcases quad with h|h|h|h
    · exact side_conflict _ _ outside.1 (by intro q; have := congrArg (fun p : Fin n × Fin n => p.1.val) q; simp at this; omega) h
    · exact side_conflict _ _ outside.2 (by intro q; have := congrArg (fun p : Fin n × Fin n => p.1.val) q; simp at this; omega) h
    · exact side_conflict _ _ inside.1 (by simp [jb.ne]) h
    · exact side_conflict _ _ inside.2 (by simp [aj.ne']) h

end AssociaFan


namespace AssociaPurity
open scoped Classical
open OMA.S_mo_511219 Finset

def Side {n : ℕ} (u : Fin n × Fin n) : Prop :=
  u.1.val + 1 = u.2.val ∨ (u.1.val = 0 ∧ u.2.val + 1 = n ∧ u.1 < u.2)

def Present {n : ℕ} (T : Tri n) (a b : Fin n) : Prop :=
  (a,b) ∈ T.val ∨ Side (a,b)

theorem increasing {n : ℕ} {T : Tri n} {a b : Fin n} (h : Present T a b) : a < b := by
  rcases h with h|h
  · have d := (T.prop.1 _ h).1
    change a.val + 2 ≤ b.val at d
    exact Fin.lt_def.mpr (by omega)
  · rcases h with h|h
    · change a.val+1=b.val at h
      exact Fin.lt_def.mpr (by omega)
    · exact h.2.2

theorem compat {n : ℕ} {T : Tri n} {a b c d : Fin n}
    (ab : Present T a b) (cd : Present T c d) :
    ¬ (a<c ∧ c<b ∧ b<d) ∧ ¬ (c<a ∧ a<d ∧ d<b) := by
  rcases ab with ab|ab <;> rcases cd with cd|cd
  · have h := T.prop.2.1 _ ab _ cd
    exact ⟨fun z => h (.inl z), fun z => h (.inr z)⟩
  all_goals
    dsimp [Side] at *
    simp only [Fin.lt_def] at *
    omega

theorem split_point {n : ℕ} (T : Tri n) {a b : Fin n} (ab : Present T a b)
    (gap : a.val+2 ≤ b.val) :
    ∃ p : Fin n, a<p ∧ p<b ∧ Present T a p ∧ Present T p b := by
  classical
  let N := univ.filter (fun p : Fin n => p<b ∧ Present T a p)
  let u : Fin n := ⟨a.val+1,by omega⟩
  have hne : N.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (by dsimp [u]; omega), Or.inr (Or.inl rfl)⟩⟩
  let p := N.max' hne
  have hp := (mem_filter.mp (N.max'_mem hne)).2
  change p<b ∧ Present T a p at hp
  have pa := increasing hp.2
  refine ⟨p,pa,hp.1,hp.2,?_⟩
  by_contra hnot
  have diag : IsDiag n (p,b) := by
    have hs : ¬ Side (p,b) := fun h => hnot (Or.inr h)
    dsimp [Side] at hs
    dsimp [IsDiag]
    simp only [Fin.lt_def] at *
    omega
  obtain ⟨⟨c,d⟩,hm,hx⟩ := T.prop.2.2 _ diag (fun h => hnot (.inl h))
  have e : Present T c d := .inl hm
  have h₁ := compat ab e
  have h₂ := compat hp.2 e
  have maxed (hc : c = a) (hd : d<b) : d ≤ p := by
    apply N.le_max'
    exact mem_filter.mpr ⟨mem_univ _,hd,hc ▸ e⟩
  simp only [Crosses, Fin.lt_def] at hx
  simp only [Fin.lt_def] at h₁ h₂ hp pa
  by_cases ca : c=a
  · have hcd := increasing e
    by_cases db : d<b
    · have z := maxed ca db
      simp only [Fin.le_def] at z
      omega
    · simp only [Fin.lt_def] at db
      omega
  · have ne : c.val ≠ a.val := fun h => ca (Fin.ext h)
    omega

private def inside {n : ℕ} (a b : Fin n) (e : Fin n × Fin n) : Prop :=
  a ≤ e.1 ∧ e.2 ≤ b

private theorem interval_count {n : ℕ} (T : Tri n) :
    ∀ (a b : Fin n), Present T a b →
    (univ.filter (fun e : Fin n × Fin n => (e ∈ T.val ∨ Side e) ∧
      e.1.val+2 ≤ e.2.val ∧ inside a b e)).card = b.val-a.val-1 := by
  classical
  intro a b ab
  have lt := increasing ab
  by_cases gap : a.val+2 ≤ b.val
  · obtain ⟨p,ap,pb,lp,rp⟩ := split_point T ab gap
    let W (l r : Fin n) := univ.filter (fun e : Fin n × Fin n =>
      (e ∈ T.val ∨ Side e) ∧ e.1.val+2 ≤ e.2.val ∧ inside l r e)
    change (W a b).card = _
    have decomp : W a b = insert (a,b) (W a p ∪ W p b) := by
      apply Finset.ext; rintro ⟨c,d⟩
      dsimp only [W]
      simp only [mem_insert, mem_union, Finset.mem_filter, mem_univ, true_and, Prod.mk.injEq]
      simp only [inside]
      constructor
      · rintro ⟨e,gd,ac,db⟩
        have pe : Present T c d := e
        have z₁ := compat lp pe
        have z₂ := compat rp pe
        simp only [Fin.le_def,Fin.lt_def] at *
        by_cases ca : c = a <;> by_cases bd : d = b
        · exact Or.inl ⟨ca,bd⟩
        all_goals
          right
          by_cases dp : d.val ≤ p.val
          · exact Or.inl ⟨e,gd,ac,dp⟩
          · right; refine ⟨e,gd,?_,db⟩
            apply Fin.le_def.mpr
            first | have ne : d.val ≠ b.val := fun h => bd (Fin.ext h); omega
                  | have ne : c.val ≠ a.val := fun h => ca (Fin.ext h); omega
      · rintro (⟨rfl,rfl⟩|⟨e,gd,ac,dp⟩|⟨e,gd,pc,db⟩)
        · exact ⟨ab,gap,le_rfl,le_rfl⟩
        · exact ⟨e,gd,ac,dp.trans pb.le⟩
        · exact ⟨e,gd,ap.le.trans pc,db⟩
    have dis : Disjoint (W a p) (W p b) := by
      apply disjoint_left.mpr
      rintro ⟨c,d⟩ h k
      simp only [W,mem_filter,mem_univ,true_and,inside,Fin.le_def] at h k
      omega
    have absent : (a,b) ∉ W a p ∪ W p b := by
      simp only [W,mem_union,mem_filter,mem_univ,true_and,inside,Fin.le_def]
      simp only [Fin.lt_def] at ap pb; omega
    rw [decomp,card_insert_of_notMem absent,card_union_of_disjoint dis]
    change (W a p).card + (W p b).card + 1 = _
    rw [show (W a p).card = _ from interval_count T a p lp,
        show (W p b).card = _ from interval_count T p b rp]
    simp only [Fin.lt_def] at ap pb
    omega
  · rw [show (univ.filter _) = (∅ : Finset (Fin n × Fin n)) by
          apply Finset.ext; rintro ⟨c,d⟩; simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false,inside,Fin.le_def]; omega,
        card_empty]
    omega
termination_by a b _ => b.val-a.val
decreasing_by all_goals simp only [Fin.lt_def] at *; omega

/-- Every maximal noncrossing family of polygon diagonals has the same size. -/
theorem triangulation_card {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    T.val.card = n-3 := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have ab : Present T a b := by
    right; right; refine ⟨rfl, ?_, Fin.lt_def.mpr ?_⟩ <;> dsimp [a,b] <;> omega
  have cnt := interval_count T a b ab
  have same : (univ.filter (fun e : Fin n × Fin n =>
      (e ∈ T.val ∨ Side e) ∧ e.1.val+2 ≤ e.2.val ∧ inside a b e)) =
      insert (a,b) T.val := by
    apply Finset.ext; rintro ⟨c,d⟩
    simp only [mem_filter,mem_univ,true_and,mem_insert,Prod.mk.injEq]
    constructor
    · rintro ⟨h,gap,_⟩
      rcases h with h|h
      · exact Or.inr h
      · left; dsimp [Side] at h
        constructor <;> apply Fin.ext <;> dsimp [a,b] <;> omega
    · rintro (⟨rfl,rfl⟩|h)
      · refine ⟨ab, ?_, le_rfl, le_rfl⟩
        dsimp [a,b]; omega
      · refine ⟨Or.inl h,(T.prop.1 _ h).1,?_,?_⟩ <;>
          apply Fin.le_def.mpr <;> dsimp [a,b] <;> omega
  have hnot : (a,b) ∉ T.val := by
    intro h; have ha := (T.prop.1 _ h).2
    dsimp [a,b] at ha; omega
  rw [same,card_insert_of_notMem hnot] at cnt
  dsimp [a,b] at cnt
  omega

/-- A noncrossing family of the correct cardinality is automatically maximal. -/
theorem triangulation_of_card {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n × Fin n))
    (valid : ∀ e ∈ S, IsDiag n e)
    (nc : ∀ d ∈ S, ∀ e ∈ S, ¬Crosses d e)
    (size : S.card = n-3) : IsTriangulation n S := by
  classical
  let ok (A : Finset (Fin n × Fin n)) := S ⊆ A ∧
    (∀ e ∈ A, IsDiag n e) ∧ (∀ d ∈ A, ∀ e ∈ A, ¬Crosses d e)
  let candidates := univ.filter ok
  have init : S ∈ candidates := mem_filter.mpr ⟨mem_univ _,Subset.rfl,valid,nc⟩
  obtain ⟨A,hA,hmax⟩ := candidates.exists_max_image Finset.card ⟨S,init⟩
  obtain ⟨sub,vA,nA⟩ := (Finset.mem_filter.mp hA).2
  have tri : IsTriangulation n A := by
    refine ⟨vA,nA,?_⟩
    intro d hd hnA
    by_contra! bad
    have hnew : insert d A ∈ candidates := by
      refine mem_filter.mpr ⟨mem_univ _,sub.trans (subset_insert _ _),?_,?_⟩
      · simp only [mem_insert,forall_eq_or_imp]; exact ⟨hd,vA⟩
      · intro e he f hf
        rcases mem_insert.mp he with heq|heA
        · subst e
          rcases mem_insert.mp hf with hfq|hfA
          · subst f; simp [Crosses]
          · exact bad f hfA
        · rcases mem_insert.mp hf with hfq|hfA
          · subst f; intro cr
            exact bad e heA (cr.elim Or.inr Or.inl)
          · exact nA e heA f hfA
    have large := hmax _ hnew
    rw [card_insert_of_notMem hnA] at large
    omega
  have pure := triangulation_card hn (⟨A,tri⟩ : Tri n)
  have equal : S = A := eq_of_subset_of_card_le sub (by simpa [size] using pure.le)
  exact equal ▸ tri

end AssociaPurity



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


namespace AssociaFan
open OMA.S_mo_511219 Finset
open scoped Classical

theorem walk_to_fan {n : ℕ} [NeZero n] (T : Tri n) :
    ∃ p : (assoc n).Walk T (theFan n), p.length = (nonspokes T).card := by
  classical
  by_cases eq : T = theFan n
  · subst T
    refine ⟨.nil,?_⟩
    rw [(empty_iff_fan _).mpr rfl]
    rfl
  · obtain ⟨U,a,b,j,adj,hmem,_,hns⟩ := step T eq
    have dec : (nonspokes U).card + 1 = (nonspokes T).card := by
      rw [hns,card_erase_of_mem hmem]
      have pos := card_pos.mpr ⟨_,hmem⟩
      omega
    obtain ⟨p,hp⟩ := walk_to_fan U
    exact ⟨p.cons adj,by simp [hp,dec]⟩
termination_by (nonspokes T).card
decreasing_by omega

theorem adj_diff_one {n : ℕ} (hn : 3 ≤ n) {T U : Tri n} (adj : (assoc n).Adj T U) :
    (T.val \ U.val).card = 1 := by
  rcases adj.2 with h|h
  · exact h
  · exact (Finset.card_sdiff_comm (by rw [AssociaPurity.triangulation_card hn T,AssociaPurity.triangulation_card hn U])).trans h

theorem nonspokes_le_of_adj {n : ℕ} (hn : 3 ≤ n) {T U : Tri n} (adj : (assoc n).Adj T U) :
    (nonspokes T).card ≤ (nonspokes U).card + 1 := by
  have part : nonspokes T ⊆ nonspokes U ∪ (T.val \ U.val) := by
    intro e he
    obtain ⟨hT,hz⟩ := mem_filter.mp he
    by_cases hu : e ∈ U.val
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hz⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hT,hu⟩)
  exact (card_le_card part).trans ((card_union_le ..).trans_eq (by rw [adj_diff_one hn adj]))

theorem dist_to_fan {n : ℕ} [NeZero n] (hn : 3 ≤ n) (T : Tri n) :
    (assoc n).dist T (theFan n) = (nonspokes T).card := by
  obtain ⟨p,hp⟩ := walk_to_fan T
  apply le_antisymm ((assoc n).dist_le p |>.trans_eq hp)
  have lower {A B : Tri n} (w : (assoc n).Walk A B) :
      (nonspokes A).card ≤ w.length + (nonspokes B).card := by
    induction w with
    | nil => simp
    | cons adj w ih =>
      have h := nonspokes_le_of_adj hn adj
      simp only [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨w,hw⟩ := (show (assoc n).Reachable T (theFan n) from ⟨p⟩).exists_walk_length_eq_dist
  simpa [hw,(empty_iff_fan _).mpr rfl] using lower w

end AssociaFan

namespace AssocPivot
open OMA.S_mo_511219 Finset

theorem cross_symm {n} {d e : Fin n × Fin n} (h : Crosses d e) : Crosses e d := h.symm

private theorem cross_irrefl {n} (d : Fin n × Fin n) : ¬ Crosses d d := by
  rintro (h|h) <;> exact (lt_irrefl _ h.1)

/-- Every noncrossing collection of diagonals extends to a maximal one. -/
theorem extend {n : ℕ} (A : Finset (Fin n × Fin n))
    (valid : ∀ d ∈ A, IsDiag n d)
    (nc : ∀ d ∈ A, ∀ e ∈ A, ¬ Crosses d e) :
    ∃ U : Tri n, A ⊆ U.val := by
  classical
  let good (S : Finset (Fin n × Fin n)) := A ⊆ S ∧ (∀ d ∈ S, IsDiag n d) ∧
    ∀ d ∈ S, ∀ e ∈ S, ¬ Crosses d e
  let choices := univ.filter good
  have hm {S} : S ∈ choices ↔ good S := by simp [choices]
  obtain ⟨S,hS,best⟩ := choices.exists_max_image Finset.card ⟨A,hm.mpr ⟨Subset.rfl,valid,nc⟩⟩
  obtain ⟨sub,ok,noncross⟩ := hm.mp hS
  refine ⟨⟨S,ok,noncross,?_⟩,sub⟩
  intro d hd missing
  by_contra! h
  have enlarged : good (insert d S) := by
    refine ⟨sub.trans (subset_insert _ _),?_,?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | mem
      · exact hd
      · exact ok _ mem
    · intro e he f hf
      rcases mem_insert.mp he with heq | heS <;> rcases mem_insert.mp hf with hfq | hfS
      all_goals try subst e
      all_goals try subst f
      · exact cross_irrefl _
      · exact h _ hfS
      · exact fun z => h _ heS (cross_symm z)
      · exact noncross _ heS _ hfS
  have bound := best _ (hm.mpr enlarged)
  rw [card_insert_of_notMem missing] at bound
  omega

/-- A diagonal crossing exactly one member of a triangulation can replace it,
once the common cardinality of triangulations has been established. -/
theorem exchange {n : ℕ} (U : Tri n) (a b : Fin n × Fin n)
    (pure : ∀ V : Tri n, V.val.card = U.val.card)
    (ha : a ∈ U.val) (hb : IsDiag n b) (cross : Crosses b a)
    (only : ∀ c ∈ U.val, Crosses b c → c = a) :
    ∃ V : Tri n, V.val = insert b (U.val.erase a) := by
  classical
  have notin : b ∉ U.val := fun h => U.property.2.1 _ h _ ha cross
  let S := insert b (U.val.erase a)
  obtain ⟨V,hV⟩ := extend S (by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hb
    · exact U.property.1 _ (mem_of_mem_erase hc)) (by
    intro d hd e he
    rcases mem_insert.mp hd with hdq | hdS <;> rcases mem_insert.mp he with heq | heS
    all_goals try subst d
    all_goals try subst e
    · exact cross_irrefl _
    · exact fun z => (mem_erase.mp heS).1 (only _ (mem_of_mem_erase heS) z)
    · exact fun z => (mem_erase.mp hdS).1 (only _ (mem_of_mem_erase hdS) (cross_symm z))
    · exact U.property.2.1 _ (mem_of_mem_erase hdS) _ (mem_of_mem_erase heS))
  have eq : S.card = U.val.card := by
    simp [S, notin, card_erase_of_mem ha, Nat.sub_add_cancel (card_pos.mpr ⟨_,ha⟩)]
  exact ⟨V, (Finset.eq_of_subset_of_card_le hV (by rw [pure V,eq])).symm⟩

end AssocPivot

namespace AssocPivot
open OMA.S_mo_511219

/-- Inserting a spoke by a single exchange can only remove a diagonal between
two vertices that were already joined to its center. Perimeter edges are implicit. -/
theorem pivot_endpoints {n : ℕ} [NeZero n] (U V : Tri n) (a b c : Fin n)
    (old : (a,b) ∈ U.val) (new : (0,c) ∈ V.val) (fresh : (0,c) ∉ U.val)
    (keep : ∀ d ∈ U.val, d ≠ (a,b) → d ∈ V.val) :
    (0 < a ∧ a < c ∧ c < b) ∧
    (IsDiag n (0,a) → (0,a) ∈ U.val) ∧ (IsDiag n (0,b) → (0,b) ∈ U.val) := by
  obtain ⟨w,hw,hcross⟩ := U.property.2.2 _ (V.property.1 _ new) fresh
  have hw' : w = (a,b) := by
    by_contra neq
    exact V.property.2.1 _ new _ (keep _ hw neq) hcross
  subst w
  have inside : 0 < a ∧ a < c ∧ c < b := by
    rcases hcross with h | h
    · exact h
    · exact (Fin.not_lt_zero _ h.1).elim
  refine ⟨inside, ?_, ?_⟩
  · intro valid
    by_contra absent
    obtain ⟨⟨i,j⟩,hm,hc⟩ := U.property.2.2 _ valid absent
    have between : 0 < i ∧ i < a ∧ a < j := by
      rcases hc with h|h
      · exact h
      · exact (Fin.not_lt_zero _ h.1).elim
    have neq : (i,j) ≠ (a,b) := fun z => (ne_of_lt between.2.1) (congrArg Prod.fst z)
    have no := V.property.2.1 _ new _ (keep _ hm neq)
    have le : j ≤ c := by
      by_contra! h
      exact no (Or.inl ⟨between.1, lt_trans between.2.1 inside.2.1, h⟩)
    exact U.property.2.1 _ hm _ old (Or.inl ⟨between.2.1,between.2.2,lt_of_le_of_lt le inside.2.2⟩)
  · intro valid
    by_contra absent
    obtain ⟨⟨i,j⟩,hm,hc⟩ := U.property.2.2 _ valid absent
    have between : 0 < i ∧ i < b ∧ b < j := by
      rcases hc with h|h
      · exact h
      · exact (Fin.not_lt_zero _ h.1).elim
    have neq : (i,j) ≠ (a,b) := fun z => (ne_of_gt between.2.2) (congrArg Prod.snd z)
    have no := V.property.2.1 _ new _ (keep _ hm neq)
    have le : c ≤ i := by
      by_contra! h
      exact no (Or.inl ⟨between.1,h, lt_trans inside.2.2 between.2.2⟩)
    exact U.property.2.1 _ old _ hm (Or.inl ⟨lt_of_lt_of_le inside.2.1 le,between.2.1,between.2.2⟩)

end AssocPivot

namespace AssocPivot
open OMA.S_mo_511219 Finset

def incident {n} (j : Fin n) (d : Fin n × Fin n) : Prop := d.1 = j ∨ d.2 = j

instance {n} (j : Fin n) (d : Fin n × Fin n) : Decidable (incident j d) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- All registered diagonals which meet the open ear cut must have endpoint j. -/
theorem crosses_ear_iff {n : ℕ} (j l r : Fin n) (left : l.val+1 = j.val)
    (right : j.val+1 = r.val) (d : Fin n × Fin n) (valid : IsDiag n d) :
    Crosses (l,r) d ↔ incident j d := by
  rcases d with ⟨a,b⟩
  change a.val + 2 ≤ b.val ∧ _ at valid
  change (l.val < a.val ∧ a.val < r.val ∧ r.val < b.val ∨
    a.val < l.val ∧ l.val < b.val ∧ b.val < r.val) ↔ a = j ∨ b = j
  simp only [Fin.ext_iff]
  omega

theorem ear_mem_iff {n} (U : Tri n) (j l r : Fin n)
    (left : l.val+1 = j.val) (right : j.val+1 = r.val) (valid : IsDiag n (l,r)) :
    (l,r) ∈ U.val ↔ ∀ d ∈ U.val, ¬ incident j d := by
  constructor
  · intro hm d hd inc
    exact U.property.2.1 _ hm _ hd ((crosses_ear_iff j l r left right d (U.property.1 _ hd)).mpr inc)
  · intro empty
    by_contra absent
    obtain ⟨d,hd,h⟩ := U.property.2.2 _ valid absent
    exact empty _ hd ((crosses_ear_iff j l r left right d (U.property.1 _ hd)).mp h)

theorem unique_incident_flip {n} (U : Tri n) (j l r : Fin n)
    (left : l.val+1 = j.val) (right : j.val+1 = r.val) (valid : IsDiag n (l,r))
    (pure : ∀ V : Tri n, V.val.card = U.val.card)
    (d : Fin n × Fin n) (hd : d ∈ U.val) (hit : incident j d)
    (unique : ∀ e ∈ U.val, incident j e → e = d) :
    ∃ V : Tri n, V.val = insert (l,r) (U.val.erase d) := by
  apply exchange U d (l,r) pure hd valid
  · exact (crosses_ear_iff j l r left right d (U.property.1 _ hd)).mpr hit
  · intro e he cross
    exact unique e he ((crosses_ear_iff j l r left right e (U.property.1 _ he)).mp cross)

/-- Before the central spoke is present, growing another spoke cannot remove
any diagonal at j, provided j is an interior vertex of the fan's index range. -/
theorem spoke_exchange_preserves {n} [NeZero n] (U V : Tri n) (j c a b : Fin n)
    (valid : IsDiag n (0,j)) (absent : (0,j) ∉ U.val)
    (dropped : (a,b) ∈ U.val) (fresh : (0,c) ∉ U.val)
    (eq : V.val = insert (0,c) (U.val.erase (a,b))) (other : c ≠ j) :
    V.val.filter (incident j) = U.val.filter (incident j) := by
  have keep : ∀ d ∈ U.val, d ≠ (a,b) → d ∈ V.val := by
    intro d hd h
    rw [eq]; exact mem_insert_of_mem (mem_erase.mpr ⟨h,hd⟩)
  obtain ⟨_,pa,pb⟩ := pivot_endpoints U V a b c dropped (by simp [eq]) fresh keep
  have ja : a ≠ j := by rintro rfl; exact absent (pa valid)
  have jb : b ≠ j := by rintro rfl; exact absent (pb valid)
  have zj : (0:Fin n) ≠ j := by
    intro h
    have := valid.1
    simp [←h] at this
  ext d
  simp only [mem_filter]
  constructor
  · rintro ⟨hd,h⟩
    rw [eq,mem_insert] at hd
    rcases hd with rfl|hd
    · exact False.elim (h.elim zj other)
    · exact ⟨mem_of_mem_erase hd,h⟩
  · rintro ⟨hd,h⟩
    refine ⟨keep _ hd ?_,h⟩
    rintro rfl
    exact h.elim ja jb

end AssocPivot

namespace AssocPivot
open OMA.S_mo_511219 Finset AssociaFan

theorem edge_exchange {n} (hn : 3 ≤ n) {U V : Tri n} (adj : (assoc n).Adj U V) :
    ∃ p ∈ U.val, ∃ q ∉ U.val, V.val = insert q (U.val.erase p) := by
  classical
  have card : U.val.card = V.val.card := by rw [AssociaPurity.triangulation_card hn U,AssociaPurity.triangulation_card hn V]
  have eq := Finset.card_sdiff_comm card
  have ord : (U.val \ V.val).card = 1 := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_,h|h⟩
    · exact h
    · exact eq.trans h
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp ord
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (eq.symm.trans ord)
  have pp : p ∈ U.val ∧ p ∉ V.val := mem_sdiff.mp (hp ▸ mem_singleton_self p)
  have qq : q ∈ V.val ∧ q ∉ U.val := mem_sdiff.mp (hq ▸ mem_singleton_self q)
  refine ⟨p,pp.1,q,qq.2,?_⟩
  ext z
  by_cases zp : z=p
  · subst z; simp [pp.2,show p ≠ q from fun e => qq.2 (e ▸ pp.1)]
  by_cases zq : z=q
  · subst z; simp [qq.1]
  have hz : z ∈ V.val ↔ z ∈ U.val := by
    constructor
    · intro h
      by_contra neg
      exact zq (mem_singleton.mp (hq ▸ mem_sdiff.mpr ⟨h,neg⟩))
    · intro h
      by_contra neg
      exact zp (mem_singleton.mp (hp ▸ mem_sdiff.mpr ⟨h,neg⟩))
  simp [zp,zq,hz]

theorem filter_exchange {α} [DecidableEq α] (S : Finset α) {p q : α}
    (hp : p ∈ S) (hq : q ∉ S) (P : α → Prop) [DecidablePred P] :
    ((insert q (S.erase p)).filter P).card + (if P p then 1 else 0) =
      (S.filter P).card + (if P q then 1 else 0) := by
  have fresh : q ∉ (S.erase p).filter P := fun h => hq (mem_of_mem_erase (mem_filter.mp h).1)
  have old : P p → p ∈ S.filter P := fun h => mem_filter.mpr ⟨hp,h⟩
  rw [filter_insert,filter_erase]
  have positive : P p → 0 < (S.filter P).card := fun h => card_pos.mpr ⟨p,old h⟩
  by_cases a : P p <;> by_cases b : P q <;> simp [a,b,hq,hp] <;> have := positive a <;> omega

noncomputable def rebate {n} [NeZero n] (j : Fin n) (U : Tri n) : ℕ :=
  if (0,j) ∈ U.val then 0 else 2 - (U.val.filter (incident j)).card

noncomputable def level {n} [NeZero n] (j : Fin n) (U : Tri n) : ℤ :=
  ((nonspokes U).card : ℤ) + 1 - rebate j U

theorem level_edge {n} [NeZero n] (hn : 3 ≤ n) (j : Fin n) (vj : IsDiag n (0,j))
    {U V : Tri n} (adj : (assoc n).Adj U V) : level j U ≤ level j V + 1 := by
  classical
  obtain ⟨⟨a,b⟩,old,⟨z,c⟩,fresh,ex⟩ := edge_exchange hn adj
  have cnt (P : (Fin n × Fin n) → Prop) [DecidablePred P] :
      (V.val.filter P).card + (if P (a,b) then 1 else 0) =
      (U.val.filter P).card + (if P (z,c) then 1 else 0) := by
    rw [ex]; exact filter_exchange _ old fresh P
  have count := cnt (fun e => e.1.val ≠ 0)
  change (nonspokes V).card + (if a.val ≠ 0 then 1 else 0) =
      (nonspokes U).card + (if z.val ≠ 0 then 1 else 0) at count
  have bound (X : Tri n) : rebate j X ≤ 2 := by unfold rebate; split <;> omega
  have boundV := bound V
  unfold level
  by_cases hz : z = 0
  · subst z
    simp at count
    have qmem : (0,c) ∈ V.val := by simp [ex]
    by_cases same : c = j
    · subst c
      have zero : rebate j V = 0 := by simp [rebate,qmem]
      split_ifs at count <;> omega
    · by_cases mem : (0,j) ∈ U.val
      · have neq : (0,j) ≠ (a,b) := by
          obtain ⟨h,-⟩ := pivot_endpoints U V a b c old qmem fresh (by
            intro e he ne; rw [ex]; exact mem_insert_of_mem (mem_erase.mpr ⟨ne,he⟩))
          exact fun e => (ne_of_gt h.1) (congrArg Prod.fst e).symm
        have inV : (0,j) ∈ V.val := by rw [ex]; exact mem_insert_of_mem (mem_erase.mpr ⟨neq,mem⟩)
        simp only [rebate,mem,inV,if_true,Nat.cast_zero,sub_zero]
        split_ifs at count <;> omega
      · have sameCount := spoke_exchange_preserves U V j c a b vj mem old fresh ex same
        have notV : (0,j) ∉ V.val := by simp [ex,mem,Ne.symm same]
        have sameR : rebate j V = rebate j U := by simp [rebate,notV,mem,sameCount]
        split_ifs at count <;> omega
  · have hz0 : z.val ≠ 0 := by simpa using hz
    by_cases ha : a = 0
    · simp [ha,hz0] at count
      omega
    · have ha0 : a.val ≠ 0 := by simpa using ha
      simp [ha0,hz0] at count
      have notp : (0,j) ≠ (a,b) := fun e => ha (congrArg Prod.fst e).symm
      have notq : (0,j) ≠ (z,c) := fun e => hz (congrArg Prod.fst e).symm
      have fixed : (0,j) ∈ V.val ↔ (0,j) ∈ U.val := by simp [ex,notp,notq]
      by_cases center : (0,j) ∈ U.val
      · have mem := fixed.mpr center
        simp [rebate,center,mem,count]
      · have mem : (0,j) ∉ V.val := fun h => center (fixed.mp h)
        have inc := cnt (incident j)
        simp only [rebate,center,mem,if_false]
        split_ifs at inc <;> omega

end AssocPivot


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

theorem OMA.solution : OMA.R_mo_511219_R1.H1 := by
  classical
  intro n inst hn
  let fan := AssociaFan.theFan n
  have reach (A B : OMA.S_mo_511219.Tri n) :
      (OMA.S_mo_511219.assoc n).Reachable A B :=
    (show (OMA.S_mo_511219.assoc n).Reachable A fan from ⟨(AssociaFan.walk_to_fan A).choose⟩).trans
      (show (OMA.S_mo_511219.assoc n).Reachable B fan from ⟨(AssociaFan.walk_to_fan B).choose⟩).symm
  constructor
  · intro T root k
    have eq : T = fan := Subtype.ext root
    subst T
    apply congrArg Set.ncard
    ext U
    change ((_ ∧ (OMA.S_mo_511219.assoc n).dist fan U = k) ↔
        (AssociaFan.nonspokes U).card = k)
    rw [SimpleGraph.dist_comm,AssociaFan.dist_to_fan hn U]
    simp [reach]
  · intro T j l r hl hr hsp root k
    have eq : T = AssociaEarMetric.nearFan j l r hl hr hsp := Subtype.ext root
    subst T
    apply congrArg Set.ncard
    ext U
    change ((_ ∧ (OMA.S_mo_511219.assoc n).dist (AssociaEarMetric.nearFan j l r hl hr hsp) U = k)
      ↔ AssocPivot.level j U = (k : ℤ))
    rw [SimpleGraph.dist_comm,←AssocPivot.distance_near_fan j l r hl hr hsp U]
    simp [reach]

