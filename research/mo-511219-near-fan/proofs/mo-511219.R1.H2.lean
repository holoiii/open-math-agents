import OMAReductions.R_mo_511219_R1
import Mathlib

/-! The fan coefficient formula and log-concavity appear in Sudharsan Rajendiran’s original question. This formalization derives the one-flip correction using ear deletion and the complementary sectors. Source: https://mathoverflow.net/questions/511219 . -/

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


namespace AssocHist
open OMA.S_mo_511219 AssocPivot AssociaFan Finset
open scoped Classical

/-- Count the objects in class C at integer grade z; negative grades have count zero. -/
noncomputable def fiber {X : Type*} [Fintype X] (C : X → Prop) (h : X → ℕ) (z : ℤ) : ℤ :=
  ∑ x, if C x ∧ (h x : ℤ) = z then 1 else 0

theorem fiber_ncard {X : Type*} [Fintype X] (C : X → Prop) (h : X → ℕ) (z : ℤ) :
    fiber C h z = (Set.ncard {x | C x ∧ (h x : ℤ) = z} : ℤ) := by
  classical
  rw [fiber,Finset.sum_boole]
  congr 1
  rw [←Set.ncard_coe_finset]
  congr 1
  ext; simp

noncomputable def allAt {n : ℕ} (z : ℤ) : ℤ :=
  (Set.ncard {U : Tri n | ((nonspokes U).card : ℤ) = z} : ℤ)
noncomputable def earsAt {n : ℕ} (l r : Fin n) (z : ℤ) : ℤ :=
  (Set.ncard {U : Tri n | (l,r) ∈ U.val ∧ ((nonspokes U).card : ℤ) = z} : ℤ)
noncomputable def obliqueAt {n : ℕ} [NeZero n] (j : Fin n) (z : ℤ) : ℤ :=
  (Set.ncard {U : Tri n | ((0,j) ∉ U.val ∧ (U.val.filter (incident j)).card=1) ∧
    ((nonspokes U).card : ℤ) = z} : ℤ)

/-- Regrade the three disjoint classes by minus one, zero, or plus one. -/
theorem regrade {X : Type*} [Fintype X] (h : X → ℕ) (C D : X → Prop)
    (disjoint : ∀ x, C x → ¬D x) (s : X → ℤ)
    (spec : ∀ x, s x = (h x : ℤ) + (if C x then -1 else if D x then 0 else 1))
    (z : ℤ) : (Set.ncard {x | s x = z} : ℤ) =
      fiber (fun _ => True) h (z-1) + fiber C h (z+1) - fiber C h (z-1) +
      fiber D h z - fiber D h (z-1) := by
  classical
  have eq : (Set.ncard {x | s x = z} : ℤ) = ∑ x, if s x = z then 1 else 0 := by
    rw [Finset.sum_boole]; congr 1; rw [←Set.ncard_coe_finset]; congr 1; ext; simp
  rw [eq]
  simp only [fiber,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have hs := spec x
  have hx := disjoint x
  by_cases c : C x
  · have d := hx c
    simp only [c,d,hs,if_true,if_false,true_and,false_and]
    split_ifs <;> omega
  · by_cases d : D x
    · simp only [c,d,hs,if_false,if_true,true_and,false_and]
      split_ifs <;> omega
    · simp only [c,d,hs,if_false,true_and,false_and]
      split_ifs <;> omega

theorem near_hist {n : ℕ} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j)) (z : ℤ) :
    (Set.ncard {U : Tri n | level j U = z} : ℤ) =
      allAt (n:=n) (z-1) + earsAt l r (z+1) - earsAt l r (z-1) +
        obliqueAt j z - obliqueAt j (z-1) := by
  classical
  let : Finite (Tri n) := inferInstanceAs (Finite {s : Finset (Fin n × Fin n) // IsTriangulation n s})
  let : Fintype (Tri n) := Fintype.ofFinite _
  let C (U : Tri n) := (l,r) ∈ U.val
  let D (U : Tri n) := (0,j) ∉ U.val ∧ (U.val.filter (incident j)).card=1
  have valid : IsDiag n (l,r) := by
    have hj : 2 ≤ j.val := hsp.1
    change l.val + 2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n)
    omega
  have empty_iff (U : Tri n) : C U ↔ (U.val.filter (incident j)).card=0 := by
    rw [Finset.card_eq_zero,eq_empty_iff_forall_notMem]
    change (l,r) ∈ U.val ↔ _
    rw [ear_mem_iff U j l r hl hr valid]
    constructor
    · intro h e he; exact h e (mem_filter.mp he).1 (mem_filter.mp he).2
    · intro h e he hi; exact h e (mem_filter.mpr ⟨he,hi⟩)
  have disj (U : Tri n) (h : C U) : ¬D U := by
    have e := (empty_iff U).mp h
    rintro ⟨_,e'⟩; omega
  have spec (U : Tri n) : level j U =
      ((nonspokes U).card : ℤ) + (if C U then -1 else if D U then 0 else 1) := by
    have e := empty_iff U
    have forbid : C U → (0,j) ∉ U.val := fun h mem =>
      (ear_mem_iff U j l r hl hr valid).mp h _ mem (.inr rfl)
    unfold level rebate
    by_cases c : C U
    · have no := forbid c; have emp := e.mp c
      simp [c,no,emp]; omega
    · have pos : 0 < (U.val.filter (incident j)).card := by exact Nat.pos_of_ne_zero (fun h => c (e.mpr h))
      by_cases has : (0,j) ∈ U.val
      · have noD : ¬D U := fun h => h.1 has
        simp [c,has,noD]
      · by_cases one : (U.val.filter (incident j)).card=1
        · have d : D U := ⟨has,one⟩
          simp [c,has,one,d]
        · have noD : ¬ D U := fun h => one h.2
          simp [c,has,noD]; omega
  have R := regrade (fun U : Tri n => (nonspokes U).card) C D disj (level j) (fun x => by have hx := spec x; by_cases a : C x <;> by_cases b : D x <;> simpa [a,b] using hx) z
  simp only [fiber_ncard,true_and] at R
  exact R
end AssocHist


namespace AssociaEarMetric
open OMA.S_mo_511219 AssocPivot AssociaFan AssociaPurity Finset
open scoped Classical

def skip {m : ℕ} (j : Fin (m+1)) (a : Fin m) : Fin (m+1) :=
  ⟨if a.val < j.val then a.val else a.val+1, by split <;> omega⟩

private theorem skip_mono {m : ℕ} (j : Fin (m+1)) : StrictMono (skip j) := by
  intro a b h
  change a.val < b.val at h
  change (if a.val < j.val then a.val else a.val+1) <
    (if b.val < j.val then b.val else b.val+1)
  split_ifs <;> omega

private theorem skip_ne {m : ℕ} (j : Fin (m+1)) (a : Fin m) : skip j a ≠ j := by
  intro h; have e := congrArg Fin.val h
  dsimp [skip] at e; split_ifs at e <;> omega

private theorem exists_skip {m : ℕ} (j x : Fin (m+1)) (h : x ≠ j) :
    ∃ a : Fin m, skip j a = x := by
  have ne : x.val ≠ j.val := fun he => h (Fin.ext he)
  by_cases lt : x.val < j.val
  · exact ⟨⟨x.val,by omega⟩, Fin.ext (by simp [skip,lt])⟩
  · refine ⟨⟨x.val-1,by omega⟩, Fin.ext ?_⟩
    dsimp [skip]; split_ifs <;> omega

def skipEdge {m : ℕ} (j : Fin (m+1)) : (Fin m × Fin m) ↪ (Fin (m+1) × Fin (m+1)) :=
  (⟨skip j,(skip_mono j).injective⟩ : Fin m ↪ Fin (m+1)).prodMap
    ⟨skip j,(skip_mono j).injective⟩

private theorem skip_crosses {m : ℕ} (j : Fin (m+1)) (d e : Fin m × Fin m) :
    Crosses (skipEdge j d) (skipEdge j e) ↔ Crosses d e := by
  rcases d with ⟨a,b⟩;rcases e with ⟨c,d⟩
  change Crosses (skip j a, skip j b) (skip j c, skip j d) ↔ _
  simp only [Crosses,(skip_mono j).lt_iff_lt]

private theorem skip_diag {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j))
    (d : Fin m × Fin m) :
    IsDiag m d ↔ IsDiag (m+1) (skipEdge j d) ∧ skipEdge j d ≠ (l,r) := by
  rcases d with ⟨a,b⟩
  have hj := hsp.1; have hlast := hsp.2
  simp only [Fin.val_zero] at hj hlast
  change IsDiag m (a,b) ↔ IsDiag (m+1) (skip j a,skip j b) ∧ (skip j a,skip j b) ≠ (l,r)
  simp only [ne_eq,Prod.mk.injEq, Fin.ext_iff]
  dsimp [IsDiag,skip]
  split_ifs <;> simp_all only [true_and,false_and,not_false_eq_true,and_true] <;> omega

private theorem ear_not_map {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j))
    (S : Tri m) : (l,r) ∉ S.val.map (skipEdge j) := by
  intro mem
  obtain ⟨d,hd,eq⟩ := mem_map.mp mem
  exact ((skip_diag j l r hl hr hsp d).mp (S.prop.1 _ hd)).2 eq

def insertEar {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j))
    (S : Tri m) : Tri (m+1) :=
  ⟨insert (l,r) (S.val.map (skipEdge j)), by
    have hj : 2 ≤ j.val := hsp.1
    have hn : 3 ≤ m := by omega
    have v : IsDiag (m+1) (l,r) := by dsimp [IsDiag]; omega
    apply triangulation_of_card (by omega)
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · exact v
      · obtain ⟨a,ha,rfl⟩ := mem_map.mp he
        exact ((skip_diag j l r hl hr hsp a).mp (S.prop.1 _ ha)).1
    · have dis (e) (h : e ∈ S.val.map (skipEdge j)) : ¬Crosses (l,r) e := by
        obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_map.mp h
        rw [crosses_ear_iff j l r hl hr _ ((skip_diag j l r hl hr hsp _).mp (S.prop.1 _ hab)).1]
        exact fun h => h.elim (skip_ne j a) (skip_ne j b)
      intro d hd e he
      rcases mem_insert.mp hd with eq|hd
      · subst d; rcases mem_insert.mp he with eq|he
        · subst e; simp [Crosses]
        · exact dis _ he
      · rcases mem_insert.mp he with eq|he
        · subst e; exact fun h => dis _ hd h.symm
        · obtain ⟨a,ha,rfl⟩ := mem_map.mp hd
          obtain ⟨b,hb,rfl⟩ := mem_map.mp he
          exact fun h => S.prop.2.1 a ha b hb ((skip_crosses j a b).mp h)
    · rw [card_insert_of_notMem (ear_not_map j l r hl hr hsp S),card_map,triangulation_card hn S]
      omega⟩

/-- Adding a vertex at the prescribed site and clipping off its ear gives
a bijection from the smaller polygon onto precisely the ear-containing triangulations. -/
noncomputable def earEquiv {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j)) :
    Tri m ≃ {U : Tri (m+1) // (l,r) ∈ U.val} := by
  classical
  apply Equiv.ofBijective (fun S : Tri m => ⟨insertEar j l r hl hr hsp S,
    mem_insert_self _ _⟩)
  constructor
  · intro S T heq
    have h := congrArg (fun v : {U : Tri (m+1) // (l,r) ∈ U.val} => v.val.val.erase (l,r)) heq
    change (insert (l,r) (S.val.map (skipEdge j))).erase (l,r) =
      (insert (l,r) (T.val.map (skipEdge j))).erase (l,r) at h
    rw [erase_insert (ear_not_map j l r hl hr hsp _),erase_insert (ear_not_map j l r hl hr hsp _)] at h
    exact Subtype.ext ((map_injective (skipEdge j)) h)
  · rintro ⟨U,ear⟩
    let S := univ.filter (fun d : Fin m × Fin m => IsDiag m d ∧ skipEdge j d ∈ U.val)
    have hj : 2 ≤ j.val := hsp.1
    have hn : 3 ≤ m := by omega
    have decomp : U.val.erase (l,r) = S.map (skipEdge j) := by
      apply Finset.ext; rintro ⟨a,b⟩
      constructor
      · intro h
        obtain ⟨neq,hab⟩ := mem_erase.mp h
        have missing := (ear_mem_iff U j l r hl hr (U.prop.1 _ ear)).mp ear
        obtain ⟨x,rfl⟩ := exists_skip j a (fun eq => missing _ hab (.inl eq))
        obtain ⟨y,rfl⟩ := exists_skip j b (fun eq => missing _ hab (.inr eq))
        refine mem_map.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,?_,hab⟩,rfl⟩
        exact (skip_diag j l r hl hr hsp _).mpr ⟨U.prop.1 _ hab,neq⟩
      · intro h
        obtain ⟨d,hd,he⟩ := mem_map.mp h
        rw [←he]
        obtain ⟨dg,hm⟩ := (mem_filter.mp hd).2
        exact mem_erase.mpr ⟨((skip_diag j l r hl hr hsp d).mp dg).2,hm⟩
    have valid : IsTriangulation m S := by
      apply triangulation_of_card hn
      · exact fun d h => (mem_filter.mp h).2.1
      · intro d hd e he hc
        exact U.prop.2.1 _ (mem_filter.mp hd).2.2 _ (mem_filter.mp he).2.2 ((skip_crosses j d e).mpr hc)
      · have size := congrArg Finset.card decomp
        rw [card_erase_of_mem ear,card_map,triangulation_card (by omega) U] at size
        omega
    refine ⟨⟨S,valid⟩,Subtype.ext (Subtype.ext ?_)⟩
    change insert (l,r) (S.map (skipEdge j)) = _
    rw [← decomp, insert_erase ear]

theorem nonspokes_insertEar {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j)) (S : Tri m) :
    nonspokes (insertEar j l r hl hr hsp S) = insert (l,r) ((nonspokes S).map (skipEdge j)) := by
  have hj : 2 ≤ j.val := hsp.1
  have lpos : l.val ≠ 0 := by omega
  have skipPos (a : Fin m) : (skip j a).val ≠ 0 ↔ a.val ≠ 0 := by
    dsimp [skip]; split_ifs <;> simp_all; omega
  apply Finset.ext; intro d
  constructor
  · intro h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    rcases mem_insert.mp hm with h|h
    · exact mem_insert.mpr (Or.inl h)
    · obtain ⟨e,he,rfl⟩ := mem_map.mp h
      exact mem_insert_of_mem (mem_map.mpr ⟨e,mem_filter.mpr ⟨he,(skipPos e.1).mp hn⟩,rfl⟩)
  · intro h
    rcases mem_insert.mp h with eq|hm
    · subst d
      exact mem_filter.mpr ⟨mem_insert_self _ _,lpos⟩
    · obtain ⟨e,he,rfl⟩ := mem_map.mp hm
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_map.mpr ⟨e,(mem_filter.mp he).1,rfl⟩),
        (skipPos e.1).mpr (mem_filter.mp he).2⟩

theorem earEquiv_nonspokes {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j)) (S : Tri m) :
    (nonspokes ((earEquiv j l r hl hr hsp S).val)).card = (nonspokes S).card + 1 := by
  change (nonspokes (insertEar j l r hl hr hsp S)).card = _
  rw [nonspokes_insertEar,card_insert_of_notMem,card_map]
  intro h
  obtain ⟨e,he,eq⟩ := mem_map.mp h
  exact ear_not_map j l r hl hr hsp S (mem_map.mpr ⟨e,(mem_filter.mp he).1,eq⟩)

end AssociaEarMetric



namespace AssociaSectors
open OMA.S_mo_511219 AssociaFan AssociaPurity Finset
open scoped Classical

abbrev N (a b : ℕ) := a+b+3
def L (a b : ℕ) : Fin (N a b) := ⟨a+1,by dsimp [N];omega⟩
def R (a b : ℕ) : Fin (N a b) := ⟨a+2,by dsimp [N];omega⟩

def low (a b : ℕ) (i : Fin (a+2)) : Fin (N a b) := ⟨i.val,by dsimp [N];omega⟩
def high (a b : ℕ) (i : Fin (b+2)) : Fin (N a b) :=
  ⟨if i.val=0 then 0 else i.val+a+1,by dsimp [N];split <;> omega⟩

private theorem lm (a b : ℕ) : StrictMono (low a b) := fun _ _ h => h
private theorem hm (a b : ℕ) : StrictMono (high a b) := by
  intro i j h
  change i.val < j.val at h
  change (if i.val=0 then 0 else i.val+a+1) < (if j.val=0 then 0 else j.val+a+1)
  split_ifs <;> omega

def edgeMap {s n : ℕ} (f : Fin s → Fin n) (mon : StrictMono f) :
    (Fin s × Fin s) ↪ (Fin n × Fin n) :=
  (⟨f,mon.injective⟩ : Fin s ↪ Fin n).prodMap ⟨f,mon.injective⟩
abbrev loE (a b : ℕ) := edgeMap (low a b) (lm a b)
abbrev hiE (a b : ℕ) := edgeMap (high a b) (hm a b)

private theorem transported {s n} (f : Fin s → Fin n) (mon : StrictMono f)
    (d e : Fin s × Fin s) : Crosses (edgeMap f mon d) (edgeMap f mon e) ↔ Crosses d e := by
  rcases d with ⟨u,v⟩;rcases e with ⟨w,z⟩
  change Crosses (f u,f v) (f w,f z) ↔ _
  simp only [Crosses,mon.lt_iff_lt]

private theorem lo_diag (a b : ℕ) (d : Fin (a+2) × Fin (a+2)) :
    IsDiag (a+2) d ↔ IsDiag (N a b) (loE a b d) ∧ loE a b d ≠ (0,L a b) := by
  rcases d with ⟨u,v⟩
  change _ ↔ IsDiag _ (low a b u,low a b v) ∧ (low a b u,low a b v) ≠ (0,L a b)
  simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,IsDiag,low,L,N,Fin.val_zero]
  omega

private theorem hi_diag (a b : ℕ) (d : Fin (b+2) × Fin (b+2)) :
    IsDiag (b+2) d ↔ IsDiag (N a b) (hiE a b d) ∧ hiE a b d ≠ (0,R a b) := by
  rcases d with ⟨u,v⟩
  change _ ↔ IsDiag _ (high a b u,high a b v) ∧ (high a b u,high a b v) ≠ (0,R a b)
  simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,IsDiag,high,R,N,Fin.val_zero]
  split_ifs <;> simp_all <;> try omega
  have nz : v.val ≠ 0 := fun h => ‹v ≠ 0› (Fin.ext h)
  omega

noncomputable def bridge (a b : ℕ) : Finset (Fin (N a b) × Fin (N a b)) :=
  ({(0,L a b),(0,R a b)} : Finset _).filter (IsDiag _)

def Marked {a b : ℕ} (U : Tri (N a b)) : Prop := bridge a b ⊆ U.val

private theorem lohi (a b : ℕ) (d : Fin (a+2) × Fin (a+2)) (e : Fin (b+2) × Fin (b+2))
    (hd : IsDiag (a+2) d) (he : IsDiag (b+2) e) :
    loE a b d ≠ hiE a b e ∧ ¬Crosses (loE a b d) (hiE a b e) := by
  rcases d with ⟨u,v⟩;rcases e with ⟨w,z⟩
  change (low a b u,low a b v) ≠ (high a b w,high a b z) ∧
    ¬ Crosses (low a b u,low a b v) (high a b w,high a b z)
  have h := he.1
  have k := hd.1
  dsimp at h k
  simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,Crosses,Fin.lt_def,low,high]
  split_ifs <;> omega

private theorem loBridge (a b : ℕ) (d : Fin (a+2) × Fin (a+2))
    (hd : IsDiag (a+2) d) (e) (he : e ∈ bridge a b) :
    loE a b d ≠ e ∧ ¬Crosses (loE a b d) e := by
  rcases d with ⟨u,v⟩
  rcases (by simpa [bridge] using he : (e=(0,L a b) ∨ e=(0,R a b)) ∧ _) with ⟨(rfl|rfl),_⟩
  all_goals
    change (low a b u,low a b v) ≠ (_,_) ∧ ¬Crosses (low a b u,low a b v) (_,_)
    have h := hd.2
    simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,Crosses,Fin.lt_def,low,L,R,Fin.val_zero] at *
    omega

private theorem hiBridge (a b : ℕ) (d : Fin (b+2) × Fin (b+2))
    (hd : IsDiag (b+2) d) (e) (he : e ∈ bridge a b) :
    hiE a b d ≠ e ∧ ¬Crosses (hiE a b d) e := by
  rcases d with ⟨u,v⟩
  rcases (by simpa [bridge] using he : (e=(0,L a b) ∨ e=(0,R a b)) ∧ _) with ⟨(rfl|rfl),_⟩
  all_goals
    change (high a b u,high a b v) ≠ (_,_) ∧ ¬Crosses (high a b u,high a b v) (_,_)
    have h := hd.1; have k := hd.2
    simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,Crosses,Fin.lt_def,high,L,R,Fin.val_zero] at *
    split_ifs <;> simp_all <;> omega

private theorem partition {a b : ℕ} (U : Tri (N a b)) (mark : Marked U)
    (d) (hd : d ∈ U.val) : d ∈ bridge a b ∨
      (∃ e, IsDiag (a+2) e ∧ loE a b e=d) ∨ (∃ e, IsDiag (b+2) e ∧ hiE a b e=d) := by
  classical
  by_cases h : d ∈ bridge a b
  · exact Or.inl h
  right
  have dg := U.prop.1 _ hd
  have neL : d ≠ (0,L a b) := by rintro rfl; exact h (by simp [bridge,dg])
  have neR : d ≠ (0,R a b) := by rintro rfl; exact h (by simp [bridge,dg])
  rcases d with ⟨u,v⟩
  by_cases lo : v.val ≤ a+1
  · left
    have hu := dg.1
    let e : Fin (a+2) × Fin (a+2) := (⟨u.val,by dsimp at hu;omega⟩,⟨v.val,by omega⟩)
    exact ⟨e,(lo_diag a b e).mpr ⟨dg,neL⟩,rfl⟩
  right
  have hi : u.val = 0 ∨ a+2 ≤ u.val := by
    by_contra! z
    have gd := dg.1
    dsimp at gd
    have uv := v.isLt
    dsimp [N] at uv
    by_cases ul : u.val < a+1
    · have val : IsDiag (N a b) (0,L a b) := by dsimp [IsDiag,L,N]; omega
      have br : (0,L a b) ∈ U.val := mark (by simp [bridge,val])
      apply U.prop.2.1 _ br _ hd
      left
      simp only [Fin.lt_def,Fin.val_zero,L]
      omega
    · have val : IsDiag (N a b) (0,R a b) := by dsimp [IsDiag,R,N]; omega
      have br : (0,R a b) ∈ U.val := mark (by simp [bridge,val])
      apply U.prop.2.1 _ br _ hd
      left
      simp only [Fin.lt_def,Fin.val_zero,R]
      omega
  have pre (w : Fin (N a b)) (hw : w.val=0 ∨ a+2 ≤ w.val) :
      ∃ k : Fin (b+2), high a b k = w := by
    rcases hw with h|h
    · exact ⟨0,Fin.ext (by simp [high,h])⟩
    · have lim := w.isLt
      dsimp [N] at lim
      refine ⟨⟨w.val-(a+1),by omega⟩, Fin.ext ?_⟩
      dsimp [high]; split_ifs <;> omega
  obtain ⟨x,hx⟩ := pre u hi
  obtain ⟨y,hy⟩ := pre v (Or.inr (by omega))
  have eq : hiE a b (x,y)=(u,v) := Prod.ext hx hy
  exact ⟨(x,y),(hi_diag a b _).mpr (eq ▸ ⟨dg,neR⟩),eq⟩

private theorem card_small {n : ℕ} (hn : 2 ≤ n) (T : Tri n) :
    T.val.card = n-3 := by
  by_cases h : 3 ≤ n
  · exact triangulation_card h T
  · have emp : T.val = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v⟩ hd
      have dd := (T.prop.1 _ hd).1
      dsimp at dd; omega
    rw [emp,card_empty]; omega

private theorem count_bridge (a b : ℕ) :
    (bridge a b).card = (if a=0 then 0 else 1) + (if b=0 then 0 else 1) := by
  classical
  have ne : L a b ≠ R a b := by intro h; have := congrArg Fin.val h; dsimp [L,R] at this; omega
  have l : IsDiag (N a b) (0,L a b) ↔ a ≠ 0 := by dsimp [IsDiag,L,N]; omega
  have r : IsDiag (N a b) (0,R a b) ↔ b ≠ 0 := by dsimp [IsDiag,R,N]; omega
  unfold bridge
  rw [filter_insert,filter_singleton]
  split_ifs <;> simp_all

noncomputable def combine (a b : ℕ) (S : Tri (a+2)) (T : Tri (b+2)) : Tri (N a b) :=
  ⟨(S.val.map (loE a b) ∪ T.val.map (hiE a b)) ∪ bridge a b, by
    classical
    have ld (x) (h : x ∈ S.val.map (loE a b)) : IsDiag (N a b) x := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp h; exact ((lo_diag a b z).mp (S.prop.1 _ hz)).1
    have rd (x) (h : x ∈ T.val.map (hiE a b)) : IsDiag (N a b) x := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp h; exact ((hi_diag a b z).mp (T.prop.1 _ hz)).1
    have lr (x) (hx : x ∈ S.val.map (loE a b)) (y) (hy : y ∈ T.val.map (hiE a b)) :
        x ≠ y ∧ ¬Crosses x y := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx; obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
      exact lohi a b z w (S.prop.1 _ hz) (T.prop.1 _ hw)
    have lb (x) (hx : x ∈ S.val.map (loE a b)) (y) (hy : y ∈ bridge a b) :
        x ≠ y ∧ ¬Crosses x y := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact loBridge a b z (S.prop.1 _ hz) y hy
    have rb (x) (hx : x ∈ T.val.map (hiE a b)) (y) (hy : y ∈ bridge a b) :
        x ≠ y ∧ ¬Crosses x y := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact hiBridge a b z (T.prop.1 _ hz) y hy
    apply triangulation_of_card (by dsimp [N];omega)
    · intro d hd
      rcases mem_union.mp hd with h|h
      · exact (mem_union.mp h).elim (ld _) (rd _)
      · exact (mem_filter.mp h).2
    · intro d hd e he
      simp only [mem_union] at hd he
      rcases hd with (h|h)|h <;> rcases he with (k|k)|k
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp h; obtain ⟨w,hw,rfl⟩ := mem_map.mp k
        exact fun cr => S.prop.2.1 _ hz _ hw ((transported _ (lm a b) z w).mp cr)
      · exact (lr _ h _ k).2
      · exact (lb _ h _ k).2
      · exact fun cr => (lr _ k _ h).2 cr.symm
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp h; obtain ⟨w,hw,rfl⟩ := mem_map.mp k
        exact fun cr => T.prop.2.1 _ hz _ hw ((transported _ (hm a b) z w).mp cr)
      · exact (rb _ h _ k).2
      · exact fun cr => (lb _ k _ h).2 cr.symm
      · exact fun cr => (rb _ k _ h).2 cr.symm
      · have h' := (mem_filter.mp h).1; have k' := (mem_filter.mp k).1
        simp only [mem_insert,mem_singleton] at h' k'
        rcases h' with rfl|rfl <;> rcases k' with rfl|rfl <;> simp [Crosses]
    · rw [card_union_of_disjoint (disjoint_left.mpr (by
          intro x hx hy; rcases mem_union.mp hx with h|h
          · exact (lb _ h _ hy).1 rfl
          · exact (rb _ h _ hy).1 rfl)),
        card_union_of_disjoint (disjoint_left.mpr (fun x hx hy => (lr x hx x hy).1 rfl)),
        card_map,card_map, count_bridge,card_small (by omega) S,card_small (by omega) T]
      dsimp [N]
      split_ifs <;> omega⟩

theorem lo_mem {a b : ℕ} (S : Tri (a+2)) (T : Tri (b+2)) (e)
    (dg : IsDiag (a+2) e) : loE a b e ∈ (combine a b S T).val ↔ e ∈ S.val := by
  change _ ∈ (_ ∪ _) ∪ _ ↔ _
  simp only [mem_union]
  constructor
  · rintro ((h|h)|h)
    · exact mem_map.mp h |>.elim fun _ ⟨mem,eq⟩ => (loE a b).injective eq ▸ mem
    · obtain ⟨d,hd,eq⟩ := mem_map.mp h
      exact False.elim ((lohi a b e d dg (T.prop.1 _ hd)).1 eq.symm)
    · exact False.elim ((loBridge a b e dg _ h).1 rfl)
  · exact fun h => Or.inl (Or.inl (mem_map.mpr ⟨_,h,rfl⟩))

theorem hi_mem {a b : ℕ} (S : Tri (a+2)) (T : Tri (b+2)) (e)
    (dg : IsDiag (b+2) e) : hiE a b e ∈ (combine a b S T).val ↔ e ∈ T.val := by
  change _ ∈ (_ ∪ _) ∪ _ ↔ _
  simp only [mem_union]
  constructor
  · rintro ((h|h)|h)
    · obtain ⟨d,hd,eq⟩ := mem_map.mp h
      exact False.elim ((lohi a b d e (S.prop.1 _ hd) dg).1 eq)
    · exact mem_map.mp h |>.elim fun _ ⟨mem,eq⟩ => (hiE a b).injective eq ▸ mem
    · exact False.elim ((hiBridge a b e dg _ h).1 rfl)
  · exact fun h => Or.inl (Or.inr (mem_map.mpr ⟨_,h,rfl⟩))

/-- Splitting off the face at the marked boundary edge gives two independently
triangulated sectors. The factors of size two are interpreted as empty triangulations. -/
noncomputable def sectorEquiv (a b : ℕ) :
    Tri (a+2) × Tri (b+2) ≃ {U : Tri (N a b) // Marked U} := by
  classical
  apply Equiv.ofBijective (fun q => ⟨combine a b q.1 q.2, by
    intro x hx; exact mem_union_right _ hx⟩)
  constructor
  · rintro ⟨s,t⟩ ⟨u,v⟩ h
    have eq := congrArg (fun y : {U : Tri (N a b) // Marked U} => y.val) h
    change combine a b s t = combine a b u v at eq
    apply Prod.ext <;> apply Subtype.ext <;> apply Finset.ext <;> intro e
    · by_cases dg : IsDiag (a+2) e
      · rw [←lo_mem s t e dg,←lo_mem u v e dg,eq]
      · exact ⟨fun h => (dg (s.prop.1 _ h)).elim, fun h => (dg (u.prop.1 _ h)).elim⟩
    · by_cases dg : IsDiag (b+2) e
      · rw [←hi_mem s t e dg,←hi_mem u v e dg,eq]
      · exact ⟨fun h => (dg (t.prop.1 _ h)).elim, fun h => (dg (v.prop.1 _ h)).elim⟩
  · rintro ⟨U,mark⟩
    let left := univ.filter (fun e => IsDiag (a+2) e ∧ loE a b e ∈ U.val)
    let right := univ.filter (fun e => IsDiag (b+2) e ∧ hiE a b e ∈ U.val)
    obtain ⟨S,s⟩ := AssocPivot.extend left (fun _ h => (mem_filter.mp h).2.1) (by
      intro d hd e he hc
      exact U.prop.2.1 _ (mem_filter.mp hd).2.2 _ (mem_filter.mp he).2.2 ((transported _ (lm a b) d e).mpr hc))
    obtain ⟨T,t⟩ := AssocPivot.extend right (fun _ h => (mem_filter.mp h).2.1) (by
      intro d hd e he hc
      exact U.prop.2.1 _ (mem_filter.mp hd).2.2 _ (mem_filter.mp he).2.2 ((transported _ (hm a b) d e).mpr hc))
    refine ⟨(S,T),Subtype.ext (Subtype.ext (Eq.symm ?_))⟩
    change U.val = (combine a b S T).val
    apply eq_of_subset_of_card_le _ (by rw [triangulation_card (by dsimp [N];omega) U,
      triangulation_card (by dsimp [N];omega) (combine a b S T)])
    intro d hd
    rcases partition U mark d hd with h|⟨e,dg,rfl⟩|⟨e,dg,rfl⟩
    · exact mem_union_right _ h
    · exact (lo_mem _ _ _ dg).mpr (s (mem_filter.mpr ⟨mem_univ _,dg,hd⟩))
    · exact (hi_mem _ _ _ dg).mpr (t (mem_filter.mpr ⟨mem_univ _,dg,hd⟩))

theorem combine_nonspokes {a b : ℕ} (S : Tri (a+2)) (T : Tri (b+2)) :
    nonspokes (combine a b S T) =
      (nonspokes S).map (loE a b) ∪ (nonspokes T).map (hiE a b) := by
  classical
  have high_pos (x : Fin (b+2)) : (high a b x).val ≠ 0 ↔ x.val ≠ 0 := by
    dsimp [high]; split_ifs <;> simp_all
  apply Finset.ext; intro e
  constructor
  · intro h
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    change e ∈ (_ ∪ _) ∪ _ at hu
    simp only [mem_union] at hu ⊢
    rcases hu with (h|h)|h
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact .inl (mem_map.mpr ⟨d,mem_filter.mpr ⟨hd,hp⟩,rfl⟩)
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact .inr (mem_map.mpr ⟨d,mem_filter.mpr ⟨hd,(high_pos d.1).mp hp⟩,rfl⟩)
    · have he := (mem_filter.mp h).1
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl <;> exact (hp rfl).elim
  · intro he
    rcases mem_union.mp he with h|h
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(lo_mem _ _ _ (S.prop.1 _ (mem_filter.mp hd).1)).mpr (mem_filter.mp hd).1,
        (mem_filter.mp hd).2⟩
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(hi_mem _ _ _ (T.prop.1 _ (mem_filter.mp hd).1)).mpr (mem_filter.mp hd).1,
        (high_pos d.1).mpr (mem_filter.mp hd).2⟩

theorem sectorEquiv_nonspokes (a b : ℕ) (S : Tri (a+2)) (T : Tri (b+2)) :
    (nonspokes (sectorEquiv a b (S,T)).val).card =
      (nonspokes S).card + (nonspokes T).card := by
  change (nonspokes (combine a b S T)).card = _
  rw [combine_nonspokes,card_union_of_disjoint,card_map,card_map]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,he,rfl⟩ := mem_map.mp hx
  obtain ⟨d,hd,eq⟩ := mem_map.mp hy
  exact (lohi a b e d (S.prop.1 _ (mem_filter.mp he).1) (T.prop.1 _ (mem_filter.mp hd).1)).1 eq.symm

end AssociaSectors



namespace AssociaSectors
open OMA.S_mo_511219 AssocPivot AssociaFan AssociaEarMetric Finset
open scoped Classical

theorem sides_iff_origin_flip {n} [NeZero n] (T : Tri n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j))
    (ear : (l,r) ∈ T.val) :
    Side T 0 l ∧ Side T 0 r ↔ ∃ V : Tri n, V.val=insert (0,j) (T.val.erase (l,r)) := by
  have hj : 2 ≤ j.val := hsp.1
  constructor
  · intro hs
    refine ⟨⟨_,flip_at (by omega : 0 < l.val) (Fin.lt_def.mpr (by omega : l.val<j.val))
      (Fin.lt_def.mpr (by omega : j.val<r.val)) ear hs ?_⟩,rfl⟩
    constructor <;> intro dg <;> have h := dg.1 <;> dsimp at h <;> omega
  · rintro ⟨V,eq⟩
    have fresh : (0,j) ∉ T.val := fun h =>
      (ear_mem_iff T j l r hl hr (T.prop.1 _ ear)).mp ear _ h (.inr rfl)
    apply (pivot_endpoints T V l r j ear (by simp [eq]) fresh ?_).2
    intro d hd diff
    rw [eq]
    exact mem_insert_of_mem (mem_erase.mpr ⟨diff,hd⟩)

def J (a b : ℕ) : Fin (N a b+1) := ⟨a+2,by dsimp [N];omega⟩
def LL (a b : ℕ) : Fin (N a b+1) := ⟨a+1,by dsimp [N];omega⟩
def RR (a b : ℕ) : Fin (N a b+1) := ⟨a+3,by dsimp [N];omega⟩
theorem js (a b : ℕ) : IsDiag (N a b+1) (0,J a b) := by dsimp [IsDiag,J,N];omega

noncomputable abbrev earPolygon (a b : ℕ) (S : Tri (N a b)) : Tri (N a b+1) :=
  insertEar (J a b) (LL a b) (RR a b) rfl rfl (js a b) S

theorem marked_iff_sides (a b : ℕ) (S : Tri (N a b)) :
    Marked S ↔ Side (earPolygon a b S) 0 (LL a b) ∧ Side (earPolygon a b S) 0 (RR a b) := by
  have leq : skipEdge (J a b) (0,L a b) = (0,LL a b) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [skipEdge,Function.Embedding.prodMap,skip,L,LL,J] <;> split_ifs; all_goals omega
  have req : skipEdge (J a b) (0,R a b) = (0,RR a b) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [skipEdge,Function.Embedding.prodMap,skip,R,RR,J] <;> split_ifs; all_goals omega
  have neq (v : Fin (N a b+1)) : (0,v) ≠ (LL a b,RR a b) := by
    intro eq
    have h := congrArg (fun p : Fin (N a b+1) × Fin (N a b+1) => p.1.val) eq
    dsimp [LL] at h; omega
  have mem (e) (v : Fin (N a b+1)) (eq : skipEdge (J a b) e = (0,v)) :
      (0,v) ∈ (earPolygon a b S).val ↔ e ∈ S.val := by
    change _ ∈ insert _ (S.val.map _) ↔ _
    rw [mem_insert]
    rw [or_iff_right (neq v),←eq,mem_map]
    constructor
    · rintro ⟨d,hd,he⟩
      exact (skipEdge _).injective he ▸ hd
    · exact fun h => ⟨_,h,rfl⟩
  have dl : IsDiag (N a b+1) (0,LL a b) ↔ IsDiag (N a b) (0,L a b) := by
    dsimp [IsDiag,L,LL,N]; omega
  have dr : IsDiag (N a b+1) (0,RR a b) ↔ IsDiag (N a b) (0,R a b) := by
    dsimp [IsDiag,R,RR,N]; omega
  constructor
  · intro mark
    exact ⟨fun h => (mem _ _ leq).mpr (mark (by simp [bridge,dl.mp h])),
      fun h => (mem _ _ req).mpr (mark (by simp [bridge,dr.mp h]))⟩
  · intro side e he
    rcases (by simpa [bridge] using he : (e=(0,L a b) ∨ e=(0,R a b)) ∧ _) with ⟨(rfl|rfl),dg⟩
    · exact (mem _ _ leq).mp (side.1 (dl.mpr dg))
    · exact (mem _ _ req).mp (side.2 (dr.mpr dg))

theorem marked_iff_origin_flip (a b : ℕ) (S : Tri (N a b)) :
    Marked S ↔ ∃ V : Tri (N a b+1),
      V.val = insert (0,J a b) ((earPolygon a b S).val.erase (LL a b,RR a b)) := by
  rw [marked_iff_sides]
  exact sides_iff_origin_flip _ _ _ _ rfl rfl (js a b) (mem_insert_self ..)

end AssociaSectors


namespace AssociaTrees
open BinaryTree Finset
abbrev BT := BinaryTree Unit
abbrev Arc := ℕ × ℕ

def width (t : BT) := t.numNodes + 1
@[simp] theorem width_nil : width nil = 1 := rfl
@[simp] theorem width_node (l r : BT) : width (.node () l r) = width l + width r := by
  simp [width]; omega
theorem width_pos (t : BT) : 0 < width t := by simp [width]

def arcs : BT → ℕ → Finset Arc
  | .nil,_ => ∅
  | .node () l r,a => insert (a,a+width l+width r) (arcs l a ∪ arcs r (a+width l))

theorem bounds {t : BT} {a : ℕ} {e : Arc} (he : e ∈ arcs t a) :
    a ≤ e.1 ∧ e.1+2 ≤ e.2 ∧ e.2 ≤ a+width t := by
  induction t generalizing a with
  | nil => simp [arcs] at he
  | node v l r il ir =>
    cases v
    simp only [arcs,mem_insert,mem_union] at he
    rw [width_node]
    obtain rfl|h|h := he
    · have := width_pos l; have := width_pos r; dsimp; omega
    · obtain ⟨_,_,_⟩ := il h; omega
    · obtain ⟨_,_,_⟩ := ir h; omega

theorem separate (l r : BT) (a : ℕ) : Disjoint (arcs l a) (arcs r (a+width l)) := by
  apply disjoint_left.mpr
  intro x hl hr
  obtain ⟨_,_,_⟩ := bounds hl; obtain ⟨_,_,_⟩ := bounds hr; omega

theorem outer_absent (l r : BT) (a : ℕ) :
    (a,a+width l+width r) ∉ arcs l a ∪ arcs r (a+width l) := by
  intro h
  rcases mem_union.mp h with h | h <;> have bd := bounds h <;> dsimp at bd
  · have := width_pos r; omega
  · have := width_pos l; omega

theorem card_arcs (t : BT) (a : ℕ) : (arcs t a).card = t.numNodes := by
  induction t generalizing a with
  | nil => rfl
  | node v l r il ir =>
    cases v
    rw [arcs,card_insert_of_notMem (outer_absent l r a), card_union_of_disjoint (separate l r a),il,ir]
    rfl

def cross (e f : Arc) : Prop :=
  e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2 ∨ f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2

theorem no_cross (t : BT) (a : ℕ) {e f : Arc} (he : e ∈ arcs t a) (hf : f ∈ arcs t a) :
    ¬cross e f := by
  induction t generalizing a e f with
  | nil => simp [arcs] at he
  | node v l r il ir =>
    cases v
    simp only [arcs,mem_insert,mem_union] at he hf
    rcases he with rfl|e|e <;> rcases hf with rfl|f|f
    case inr.inl.inr.inl => exact il _ e f
    case inr.inr.inr.inr => exact ir _ e f
    all_goals
      unfold cross
      try have ⟨_,_,_⟩ := bounds e
      try have ⟨_,_,_⟩ := bounds f
      try dsimp
      omega

theorem outer_mem {t : BT} {a} (h : 2 ≤ width t) : (a,a+width t) ∈ arcs t a := by
  cases t with
  | nil => simp at h
  | node v l r => cases v; simp [arcs,add_assoc]

/-- Compatible encoded trees on the same interval have the same split at every node. -/
theorem unique (s t : BT) (a : ℕ) (w : width s=width t)
    (compat : ∀ x ∈ arcs s a, ∀ y ∈ arcs t a, ¬cross x y) : s=t := by
  induction s generalizing t a with
  | nil =>
    cases t with
    | nil => rfl
    | node v l r => cases v; simp at w; have := width_pos l; have := width_pos r; omega
  | node v l r il ir =>
    cases v
    cases t with
    | nil => simp at w; have := width_pos l; have := width_pos r; omega
    | node v p q =>
      cases v
      rw [width_node,width_node] at w
      have L := width_pos l; have R := width_pos r
      have P := width_pos p; have Q := width_pos q
      have split : width l=width p := by
        rcases lt_trichotomy (width l) (width p) with h|h|h
        · have hr := outer_mem (a:=a+width l) (t:=r) (by omega)
          have hp := outer_mem (a:=a) (t:=p) (by omega)
          have z := compat _ (mem_insert_of_mem (mem_union_right _ hr)) _
            (mem_insert_of_mem (mem_union_left _ hp))
          exact False.elim (z (Or.inr (by dsimp; omega)))
        · exact h
        · have hl := outer_mem (a:=a) (t:=l) (by omega)
          have hq := outer_mem (a:=a+width p) (t:=q) (by omega)
          have z := compat _ (mem_insert_of_mem (mem_union_left _ hl)) _
            (mem_insert_of_mem (mem_union_right _ hq))
          exact False.elim (z (Or.inl (by dsimp; omega)))
      congr 1
      · exact il _ a split (fun x hx y hy => compat _ (mem_insert_of_mem (mem_union_left _ hx)) _
            (mem_insert_of_mem (mem_union_left _ hy)))
      · apply ir _ (a+width l) (by omega)
        intro x hx y hy
        rw [split] at hy
        exact compat _ (mem_insert_of_mem (mem_union_right _ hx)) _ (mem_insert_of_mem (mem_union_right _ hy))

theorem maximal (t : BT) (a : ℕ) (z : Arc)
    (lo : a ≤ z.1) (hi : z.2 ≤ a+width t) (gap : z.1+2 ≤ z.2)
    (nc : ∀ x ∈ arcs t a, ¬cross z x) : z ∈ arcs t a := by
  induction t generalizing a with
  | nil => simp at hi; omega
  | node v l r il ir =>
    cases v
    rw [width_node] at hi
    rw [arcs] at nc ⊢
    by_cases left : z.2 ≤ a+width l
    · exact mem_insert_of_mem (mem_union_left _ (il a lo left (fun x hx => nc x (by simp [hx]))))
    by_cases right : a+width l ≤ z.1
    · exact mem_insert_of_mem (mem_union_right _ (ir _ right (by omega) (fun x hx => nc x (by simp [hx]))))
    have first : z.1=a := by
      by_contra ne
      have hx := outer_mem (a:=a) (t:=l) (by omega)
      exact nc _ (mem_insert_of_mem (mem_union_left _ hx)) (Or.inr (by dsimp; omega))
    have last : z.2=a+width l+width r := by
      by_contra ne
      have hx := outer_mem (a:=a+width l) (t:=r) (by omega)
      exact nc _ (mem_insert_of_mem (mem_union_right _ hx)) (Or.inl (by dsimp; omega))
    exact mem_insert.mpr (Or.inl (Prod.ext first last))

end AssociaTrees


namespace AssociaTrees

/-- Number of internal nodes encountered when always taking the left child. -/
def spine : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l _ => spine l + 1

@[simp] theorem spine_nil : spine .nil = 0 := rfl
@[simp] theorem spine_node (v : Unit) (l r : BinaryTree Unit) :
    spine (.node v l r) = spine l+1 := rfl

theorem spine_le_nodes (t : BinaryTree Unit) : spine t ≤ t.numNodes := by
  induction t with
  | nil => simp [BinaryTree.numNodes]
  | node _ l r hl _ => simp only [spine,BinaryTree.numNodes]; omega

end AssociaTrees


namespace AssociaTrees
open OMA.S_mo_511219 AssociaPurity Finset
open scoped Classical

def natPair {n : ℕ} : (Fin n × Fin n) ↪ Arc :=
  ⟨fun p => (p.1.val,p.2.val), fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h))
    (Fin.ext (congrArg Prod.snd h))⟩

private theorem ndiag {n : ℕ} {d e : Fin n × Fin n} (hc : Crosses d e) : IsDiag n e := by
  have := d.1.isLt; have := d.2.isLt
  simp only [Crosses,Fin.lt_def] at hc
  unfold IsDiag; omega

private noncomputable def diagSet {n : ℕ} (t : BT) : Finset (Fin n × Fin n) :=
  univ.filter fun d => IsDiag n d ∧ natPair d ∈ arcs t 0

noncomputable def triOf {n : ℕ} (t : BT) (w : width t + 1 = n) : Tri n :=
  ⟨diagSet t, by
    constructor
    · intro d h; exact (mem_filter.mp h).2.1
    constructor
    · intro d hd e he
      exact no_cross t 0 (mem_filter.mp hd).2.2 (mem_filter.mp he).2.2
    · intro d dg notin
      by_contra! bad
      apply notin
      apply mem_filter.mpr
      refine ⟨mem_univ _,dg,maximal t 0 (natPair d) (by simp [natPair]) ?_ dg.1 ?_⟩
      · have := d.2.isLt; change d.2.val ≤ 0+width t; omega
      · intro e he hc
        obtain ⟨_,gap,hi⟩ := bounds he
        let f : Fin n × Fin n := (⟨e.1,by omega⟩,⟨e.2,by omega⟩)
        have hits : Crosses d f := hc
        exact bad f (mem_filter.mpr ⟨mem_univ _,ndiag hits,he⟩) hits⟩

private theorem tree_fit {n : ℕ} (T : Tri n) (a b : Fin n) (ab : Present T a b) :
    ∃ t : BT, a.val+width t=b.val ∧ ∀ e ∈ arcs t a.val,
      ∃ i j : Fin n, Present T i j ∧ (i.val,j.val)=e := by
  have alt := increasing ab
  change a.val < b.val at alt
  by_cases gap : a.val+2 ≤ b.val
  · obtain ⟨k,ak,kb,ha,hb⟩ := split_point T ab gap
    obtain ⟨l,lw,il⟩ := tree_fit T a k ha
    obtain ⟨r,rw',ir⟩ := tree_fit T k b hb
    refine ⟨.node () l r,by rw [width_node];omega,?_⟩
    intro e he
    simp only [arcs,mem_insert,mem_union] at he
    rcases he with rfl|he|he
    · exact ⟨a,b,ab,Prod.ext rfl (by dsimp;omega)⟩
    · exact il _ he
    · rw [lw] at he; exact ir _ he
  · exact ⟨.nil,by simp;omega,by simp [arcs]⟩
termination_by b.val-a.val
decreasing_by all_goals simp only [Fin.lt_def] at *; omega

theorem surj_triOf {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    ∃ (t : BT) (w : width t + 1 = n), triOf t w = T := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have ab : Present T a b := Or.inr (Or.inr ⟨rfl,by dsimp [b];omega,by change 0<n-1;omega⟩)
  obtain ⟨t,hw,fit⟩ := tree_fit T a b ab
  dsimp [a,b] at hw
  have w : width t+1=n := by omega
  refine ⟨t,w,Subtype.ext ?_⟩
  have sub : (triOf t w).val ⊆ T.val := by
    intro d h
    obtain ⟨dg,hm⟩ := (mem_filter.mp h).2
    obtain ⟨i,j,p,hij⟩ := fit _ hm
    have eq : (i,j) = d := natPair.injective hij
    rcases p with p|p
    · exact eq ▸ p
    · have bad : IsDiag n (i,j) := eq ▸ dg
      rcases p with p|p
      · have bd := bad.1
        change i.val+2 ≤ j.val at bd
        change i.val+1 = j.val at p
        omega
      · exact False.elim (bad.2 ⟨p.1,p.2.1⟩)
  apply eq_of_subset_of_card_le sub
  rw [triangulation_card hn T,triangulation_card hn (triOf t w)]

theorem inj_triOf {n} {s t : BT} (hs : width s+1=n) (ht : width t+1=n)
    (eq : triOf s hs = triOf t ht) : s=t := by
  apply unique s t 0 (by omega)
  intro e he f hf hc
  have be := bounds he; have bf := bounds hf
  let E : Fin n × Fin n := (⟨e.1,by omega⟩,⟨e.2,by omega⟩)
  let F : Fin n × Fin n := (⟨f.1,by omega⟩,⟨f.2,by omega⟩)
  have hits : Crosses E F := hc
  have HE : E ∈ (triOf s hs).val := mem_filter.mpr ⟨mem_univ _,ndiag hits.symm,he⟩
  have HF : F ∈ (triOf t ht).val := mem_filter.mpr ⟨mem_univ _,ndiag hits,hf⟩
  rw [eq] at HE
  exact (triOf t ht).prop.2.1 _ HE _ HF hits

/-- The binary-tree encoding of the exact registered triangulations. -/
noncomputable def equivTri {n : ℕ} (hn : 3 ≤ n) :
    {t : BT // t.numNodes = n-2} ≃ Tri n :=
  Equiv.ofBijective (fun u => triOf u.val (by dsimp [width];have := u.prop;omega)) (by
    constructor
    · intro s t h; exact Subtype.ext (inj_triOf _ _ h)
    · intro T
      obtain ⟨t,w,h⟩ := surj_triOf hn T
      exact ⟨⟨t,by unfold width at w;omega⟩,h⟩)

end AssociaTrees


namespace AssociaTrees
open OMA.S_mo_511219 AssociaFan Finset
open scoped Classical

theorem count_left (t : BT) (a : ℕ) :
    ((arcs t a).filter (fun e => e.1 = a)).card = spine t := by
  induction t generalizing a with
  | nil => simp [arcs]
  | node v l r il ir =>
    cases v
    have right : (arcs r (a+width l)).filter (fun e => e.1=a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := bounds (mem_filter.mp he).1
      have eq := (mem_filter.mp he).2
      have pos := width_pos l
      omega
    simp only [arcs,filter_insert,ite_true,filter_union,right,union_empty,spine_node]
    rw [card_insert_of_notMem, il]
    intro h
    exact outer_absent l r a (mem_union_left _ (mem_filter.mp h).1)

theorem nonspoke_count {n : ℕ} (t : BT) (w : width t+1=n) :
    (nonspokes (triOf t w)).card = t.numNodes - spine t := by
  classical
  have map_eq : (nonspokes (triOf t w)).map natPair =
      (arcs t 0).filter fun e => e.1 ≠ 0 := by
    ext e
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      obtain ⟨mem,hn⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp mem).2.2,hn⟩
    · intro he
      obtain ⟨hm,hn⟩ := mem_filter.mp he
      have bd := bounds hm
      let d : Fin n × Fin n := (⟨e.1,by omega⟩,⟨e.2,by omega⟩)
      have dg : IsDiag n d := ⟨bd.2.1,fun h => hn h.1⟩
      exact mem_map.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dg,hm⟩,hn⟩,rfl⟩
  have h := congrArg Finset.card map_eq
  rw [card_map] at h
  have parts := card_filter_add_card_filter_not (s:=arcs t 0) (fun e => e.1=0)
  rw [count_left,card_arcs] at parts
  rw [h]; exact Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using parts)

/-- Fan shells of the registered flip graph are exactly binary trees with a
specified deficit between internal-node count and left-spine length. -/
theorem fan_shell {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) :
    s n (theFan n) k = ((BinaryTree.treesOfNumNodesEq (n-2)).filter
       (fun t => n-2 - spine t = k)).card := by
  classical
  let S := (BinaryTree.treesOfNumNodesEq (n-2)).filter (fun t => n-2 - spine t = k)
  have inS (t : BT) : t ∈ S ↔ t.numNodes = n-2 ∧ n-2-spine t=k := by simp [S]
  unfold s
  symm
  change S.card = _
  rw [← Set.ncard_coe_finset]
  let f (t : BT) (ht : t ∈ S) : Tri n :=
    triOf t (by have := ((inS _).mp ht).1;dsimp [width];omega)
  apply Set.ncard_congr (fun t ht => f t ht)
  · intro t ht
    obtain ⟨p,_⟩ := walk_to_fan (f t ht)
    refine ⟨(show (assoc n).Reachable (f t ht) _ from ⟨p⟩).symm,?_⟩
    rw [SimpleGraph.dist_comm,dist_to_fan hn,nonspoke_count,((inS _).mp ht).1]
    exact ((inS _).mp ht).2
  · intro a b ha hb he
    exact inj_triOf _ _ he
  · rintro U ⟨_,dist⟩
    obtain ⟨t,w,rfl⟩ := surj_triOf hn U
    have size : t.numNodes = n-2 := by unfold width at w;omega
    rw [SimpleGraph.dist_comm,dist_to_fan hn,nonspoke_count,size] at dist
    exact ⟨t,(inS t).mpr ⟨size,dist⟩,rfl⟩
end AssociaTrees


namespace AssociaTrees
open BinaryTree Finset

/-- Trees of spine length l and k additional internal nodes. -/
abbrev Family (l k : ℕ) := {t : BinaryTree Unit // t.numNodes = l+k ∧ spine t=l}

instance (l k : ℕ) : Fintype (Family l k) :=
  Fintype.ofFinset ((treesOfNumNodesEq (l+k)).filter (fun t => spine t=l)) (fun t => by simp only [Finset.mem_filter,mem_treesOfNumNodesEq]; rfl)

private def splitBallotFamily {l k : ℕ} : Family (l+1) (k+1) → Family l (k+1) ⊕ Family (l+2) k := by
  rintro ⟨t,h⟩
  have hn := h.1
  have hs := h.2
  cases t with
  | nil => simp at hs
  | node val L R =>
    cases R with
    | nil => exact .inl ⟨L, by simp at hn; omega, by simpa using hs⟩
    | node _ A B =>
      exact .inr ⟨.node () (.node () L A) B, by simp at hn ⊢; omega, by simp at hs ⊢; omega⟩

private def assemble {l k : ℕ} : Family l (k+1) ⊕ Family (l+2) k → Family (l+1) (k+1) := by
  rintro (⟨t,h⟩ | ⟨t,h⟩)
  · have hn := h.1
    have hs := h.2
    exact ⟨.node () t .nil, by simp [hn]; omega, by simp [hs]⟩
  · have hn := h.1
    have hs := h.2
    cases t with
    | nil => simp at hs
    | node _ L B =>
      cases L with
      | nil => simp at hs
      | node _ D A =>
        exact ⟨.node () D (.node () A B), by simp at hn ⊢; omega, by simp at hs ⊢; omega⟩

private def branching (l k : ℕ) : Family (l+1) (k+1) ≃ Family l (k+1) ⊕ Family (l+2) k where
  toFun := splitBallotFamily
  invFun := assemble
  left_inv := by
    rintro ⟨t,hn,hs⟩
    cases t with
    | nil => simp at hs
    | node v L R =>
      cases v
      cases R with
      | nil => rfl
      | node u A B => cases u; rfl
  right_inv := by
    rintro (⟨t,hn,hs⟩ | ⟨t,hn,hs⟩)
    · rfl
    · cases t with
      | nil => simp at hs
      | node v L B =>
        cases v
        cases L with
        | nil => simp at hs
        | node u D A => cases u; rfl

theorem count_recurrence (l k : ℕ) : Fintype.card (Family (l+1) (k+1)) =
    Fintype.card (Family l (k+1)) + Fintype.card (Family (l+2) k) := by
  simpa using Fintype.card_congr (branching l k)

private def combTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | l+1 => .node () (combTree l) .nil

private theorem combTree_data (l : ℕ) : (combTree l).numNodes=l ∧ spine (combTree l)=l := by
  induction l with
  | zero => simp [combTree]
  | succ l ih => simp [combTree,ih.1,ih.2]

private theorem forced_comb (t : BinaryTree Unit) (h : t.numNodes=spine t) : t=combTree (spine t) := by
  induction t with
  | nil => rfl
  | node v L R ih _ =>
    have hL := spine_le_nodes L
    simp only [numNodes,spine] at h
    have right : R=.nil := by
      cases R with
      | nil => rfl
      | node _ _ _ => simp only [numNodes] at h; omega
    subst R
    cases v
    simp only [numNodes] at h
    have eq := ih (by omega)
    simp only [spine,combTree]
    rw [← eq]

private theorem count_empty_excess (l : ℕ) : Fintype.card (Family l 0)=1 := by
  let t : Family l 0 := ⟨combTree l,by simpa using (combTree_data l).1,(combTree_data l).2⟩
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨t,?_⟩
  rintro ⟨u,hu,hs⟩
  apply Subtype.ext
  change u = combTree l
  have e : u.numNodes=spine u := by omega
  simpa only [hs] using forced_comb u e

private theorem count_empty_spine (k : ℕ) : Fintype.card (Family 0 (k+1))=0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  rintro ⟨t,hn,hs⟩
  cases t <;> simp_all

end AssociaTrees

namespace AssociaTrees
open BinaryTree Finset

/-- Ballot numbers, including the empty forest convention. -/
def ballot (l : ℕ) : ℕ → ℤ
  | 0 => 1
  | k+1 => (((l+2*k+1).choose (k+1) : ℕ) : ℤ) - (l+2*k+1).choose k

private theorem ballot_zero_succ (k : ℕ) : ballot 0 (k+1)=0 := by
  have eq := Nat.choose_symm (show k ≤ 2*k+1 by omega)
  rw [show 2*k+1-k=k+1 by omega] at eq
  simp [ballot,eq]

private theorem ballot_step (l k : ℕ) :
    ballot (l+1) (k+1) = ballot l (k+1) + ballot (l+2) k := by
  cases k with
  | zero => simp [ballot]
  | succ k =>
    let n := l+2*k+2
    have a : l+1+2*(k+1)+1 = n+2 := by dsimp [n]; omega
    have b : l+2*(k+1)+1 = n+1 := by dsimp [n]; omega
    have c : l+2+2*k+1 = n+1 := by dsimp [n]; omega
    simp only [ballot,a,b,c]
    rw [Nat.choose_succ_succ (n+1) (k+1), Nat.choose_succ_succ (n+1) k]
    push_cast
    ring

theorem card_family (l k : ℕ) : (Fintype.card (Family l k) : ℤ) = ballot l k := by
  induction k generalizing l with
  | zero => simp [count_empty_excess,ballot]
  | succ k ih =>
    induction l with
    | zero => simp [count_empty_spine,ballot_zero_succ]
    | succ l il =>
      rw [count_recurrence, Nat.cast_add, il, ih, ballot_step]

private theorem card_spine_filter (l k : ℕ) :
    ((treesOfNumNodesEq (l+k)).filter (fun t => spine t=l)).card = Fintype.card (Family l k) := by
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro t
  simp

/-- Multiplication form avoids any division convention at m=0. For positive m
it gives the standard ballot ratio (m-k)/m times choose(m+k-1,k). -/
theorem card_distance_mul {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    m * ((treesOfNumNodesEq m).filter (fun t => m-spine t=k)).card =
      (m-k) * (m+k-1).choose k := by
  let l := m-k
  have ml : l+k=m := Nat.sub_add_cancel hk
  have as_spine : (treesOfNumNodesEq m).filter (fun t => m-spine t=k) =
      (treesOfNumNodesEq (l+k)).filter (fun t => spine t=l) := by
    rw [ml]
    ext t
    simp only [mem_filter,mem_treesOfNumNodesEq]
    have sb := spine_le_nodes t
    dsimp [l]
    omega
  rw [as_spine,card_spine_filter]
  have ct := card_family l k
  cases k with
  | zero => simp [count_empty_excess]
  | succ k =>
    have nId : l+2*k+1=m+k := by omega
    simp only [ballot,nId] at ct
    have p := Nat.choose_succ_right_eq (m+k) k
    have sm : m+k-k = m := by omega
    rw [sm] at p
    have nn : m+(k+1)-1=m+k := by omega
    rw [nn]
    zify [hk] at p ⊢
    nlinarith [congrArg (fun z : ℤ => (m:ℤ)*z) ct]

theorem card_distance_eq {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    ((treesOfNumNodesEq m).filter (fun t => m-spine t=k)).card =
      ((m-k)*(m+k-1).choose k)/m := by
  rw [← card_distance_mul hm hk, Nat.mul_div_cancel_left _ hm]

end AssociaTrees


namespace AssociaTrees
open AssociaFan OMA.S_mo_511219 AssociaPurity Finset
open scoped Classical

theorem fan_formula {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) :
    ((Set.ncard {U : Tri n | (U.val.filter (fun d => d.1.val ≠ 0)).card = k} : ℕ) : ℤ) =
    (if n ≤ 2 then (if k=0 then 1 else 0) else if k ≤ n-3 then
       (((n-2-k) * (n-3+k).choose k / (n-2) : ℕ) : ℤ) else 0) := by
  rw [if_neg (by omega)]
  by_cases small : k ≤ n-3
  · have seteq : {U : Tri n | (U.val.filter (fun d => d.1.val ≠ 0)).card=k} =
        {U : Tri n | (assoc n).Reachable (theFan n) U ∧ (assoc n).dist (theFan n) U=k} := by
      ext U
      obtain ⟨p,_⟩ := walk_to_fan U
      have rr : (assoc n).Reachable (theFan n) U :=
        (show (assoc n).Reachable U (theFan n) from ⟨p⟩).symm
      simp [rr,SimpleGraph.dist_comm (u:=theFan n) (v:=U), dist_to_fan hn,nonspokes]
    rw [seteq,if_pos small]
    change ((s n (theFan n) k : ℕ):ℤ) = _
    rw [fan_shell hn,card_distance_eq (by omega) (by omega),show n-2+k-1=n-3+k by omega]
  · have empty : {U : Tri n | (U.val.filter (fun d => d.1.val ≠ 0)).card=k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U h
      change (U.val.filter _).card=k at h
      have b := card_le_card (filter_subset (fun d : Fin n × Fin n => d.1.val ≠ 0) U.val)
      rw [triangulation_card hn U,h] at b
      omega
    rw [empty,if_neg small];simp

end AssociaTrees


namespace NearFan
open Finset

/-- Negative binomial row, with its usual stars-and-bars convention. -/
def g (s k : ℕ) : ℚ := Nat.multichoose s k

/-- Extend the negative binomial row by zero for negative subscripts. -/
def gZ (s : ℕ) (k : ℤ) : ℚ := if k < 0 then 0 else g s k.toNat

@[simp] theorem gZ_nat (s k : ℕ) : gZ s k = g s k := by simp [gZ]
@[simp] theorem g_zero (s : ℕ) : g s 0 = 1 := by simp [g]
theorem g_step (s k : ℕ) (hs : 0<s) : ((k:ℚ)+1) * g s (k+1) = ((s:ℚ)+k)*g s k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have h := Nat.add_one_mul_choose_eq (s+k) k
  simp only [g,Nat.multichoose_eq]
  rw [show s.succ+(k+1)-1 = s+k+1 by omega,show s.succ+k-1 = s+k by omega]
  push_cast
  have hh : (((s+k+1:ℕ):ℚ))*((s+k).choose k:ℚ) = (((s+k+1).choose (k+1):ℕ):ℚ)*((k:ℚ)+1) := by exact_mod_cast h
  push_cast at hh
  linarith

theorem gZ_step (s : ℕ) (k : ℤ) (hs : 0<s) : ((k:ℚ)+1)*gZ s (k+1) = ((s:ℚ)+k)*gZ s k := by
  by_cases hk : 0≤k
  · lift k to ℕ using hk
    have h₁ : ¬ ((k:ℤ)+1<0) := by omega
    simpa [gZ,h₁, show ¬(k:ℤ)<0 by omega] using g_step s k hs
  · by_cases hx : k= -1
    · subst k; norm_num [gZ]
    · have h : k+1<0 := by omega
      simp [gZ,h,show k<0 by omega]

/-- Product of the two rows on the k-th antidiagonal, zero beyond its end. -/
def w (p q : ℕ) (k : ℤ) (i : ℕ) : ℚ := g p i * gZ q (k-i)

def tail (p q : ℕ) (k : ℤ) : ℚ := ∑ r ∈ Finset.range (k.toNat+1), w p q k (p+r)

def tailMoment (p q : ℕ) (k : ℤ) : ℚ := ∑ r ∈ Finset.range (k.toNat+1), ((p+r:ℕ):ℚ)*w p q k (p+r)

end NearFan


namespace NearFan
open Finset

def F (v k : ℕ) : ℤ :=
    if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
      (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0
def shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0
def P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)
def N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k

end NearFan


namespace AssociaFibers
open OMA.S_mo_511219 AssociaFan AssociaPurity AssociaSectors AssociaEarMetric Finset
open scoped Classical

noncomputable abbrev raw {n} (U : Tri n) := (nonspokes U).card

def Origin {a b} (U : Tri (AssociaSectors.N a b+1)) : Prop :=
  ∃ V : Tri (AssociaSectors.N a b+1), V.val = insert (0,J a b) (U.val.erase (LL a b, RR a b))

private theorem full (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ((Set.ncard {U : Tri n | raw U=k}:ℕ):ℤ) = NearFan.F n k := by
  have : NeZero n := ⟨by omega⟩
  by_cases large : 3 ≤ n
  · exact AssociaTrees.fan_formula large k
  · have eq : n=2 := by omega
    subst n
    have empty (U : Tri 2) : U.val = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ h
      have lt := (U.prop.1 _ h).1
      dsimp at lt; omega
    let U : Tri 2 := ⟨∅,by
      refine ⟨by simp,by simp,?_⟩
      rintro ⟨x,y⟩ dg
      have lt := dg.1
      dsimp at lt; omega⟩
    have zero (S : Tri 2) : raw S=0 := by simp [raw,nonspokes,empty S]
    by_cases hk : k=0
    · subst k; have he : {u : Tri 2 | raw u=0} = {U} := by
        apply Set.ext;intro v; simp only [Set.mem_ofPred_eq,zero,Set.mem_singleton_iff,true_iff]
        exact Subtype.ext ((empty v).trans (empty U).symm)
      rw [he];simp [NearFan.F]
    · have he : {u : Tri 2 | raw u=k} = ∅ := by ext u;simp [zero,Ne.symm hk]
      rw [he];simp [NearFan.F,hk]

private theorem pull {α β : Type*} {P : β → Prop} (e : α ≃ {b // P b}) (w : α→ℕ) (v : β→ℕ)
    (u : ℕ) (h : ∀ a, v (e a).val = w a + 1) :
    Set.ncard {b | P b ∧ v b=u} = Set.ncard {a | w a+1=u} := by
  let f : {a // w a+1=u} ≃ {b // P b ∧ v b=u} :=
    (e.subtypeEquiv (q:=fun b => v b.val=u) (fun a => by rw [h a])).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter P (fun b => v b=u))
  exact (Nat.card_congr f).symm

theorem ear_fiber (a b q : ℕ) :
    ((Set.ncard {U : Tri (AssociaSectors.N a b+1) |
      (LL a b,RR a b) ∈ U.val ∧ raw U=q} : ℕ):ℤ) =
      NearFan.shift (NearFan.F (AssociaSectors.N a b)) 1 q := by
  let e := earEquiv (J a b) (LL a b) (RR a b) rfl rfl (js _ _)
  rw [pull e raw raw q (earEquiv_nonspokes _ _ _ _ _ _)]
  by_cases h : 1 ≤ q
  · have he : {u : Tri (AssociaSectors.N a b) | raw u+1=q} = {u | raw u=q-1} := by apply Set.ext;intro u;change raw u+1=q ↔ raw u=q-1; omega
    rw [he,full _ (by dsimp [AssociaSectors.N];omega)]
    simp [NearFan.shift,h]
  · have he : {u : Tri (AssociaSectors.N a b) | raw u+1=q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro u h';change raw u+1=q at h';omega
    simp [he,NearFan.shift,h]

private noncomputable def markedEquiv (a b : ℕ) :
    Tri (a+2) × Tri (b+2) ≃ {U : Tri (AssociaSectors.N a b+1) // (LL a b,RR a b) ∈ U.val ∧ Origin (a:=a) (b:=b) U} :=
  (sectorEquiv a b).trans (((earEquiv (J a b) (LL a b) (RR a b) rfl rfl (js _ _)).subtypeEquiv
    (p:=@Marked a b) (q:=fun u : {U : Tri (N a b+1) // (LL a b,RR a b) ∈ U.val} => Origin (a:=a) (b:=b) u.val) (fun t => marked_iff_origin_flip a b t)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun U : Tri (N a b+1) => (LL a b,RR a b) ∈ U.val) (@Origin a b)))

private theorem markedWeight (a b : ℕ) (s : Tri (a+2) × Tri (b+2)) :
    raw (markedEquiv a b s).val = (raw s.1 + raw s.2) + 1 := by
  change raw ((earEquiv (J a b) (LL a b) (RR a b) rfl rfl (js _ _) (sectorEquiv a b s).val).val) = _
  rcases s with ⟨x,y⟩
  exact (earEquiv_nonspokes (J a b) (LL a b) (RR a b) rfl rfl (js a b) (sectorEquiv a b (x,y)).val).trans
    (congrArg (·+1) (sectorEquiv_nonspokes a b x y))

private noncomputable def convolutionEquiv {α β : Type*} (u : α→ℕ) (v : β→ℕ) (k : ℕ) :
    {s : α×β // u s.1 + v s.2=k} ≃
      (Σ i : Fin (k+1), {a // u a=i.val} × {b // v b=k-i.val}) where
  toFun s := ⟨⟨u s.val.1,by have := s.property;omega⟩, ⟨s.val.1,rfl⟩,⟨s.val.2,by change v s.val.2=k-u s.val.1;have := s.property;omega⟩⟩
  invFun s := ⟨(s.2.1.val,s.2.2.val),by rw [s.2.1.prop,s.2.2.prop]; have := s.1.isLt;omega⟩
  left_inv s := rfl
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨x,hx⟩,⟨y,hy⟩⟩
    change u x=i at hx
    subst i
    rfl

private theorem convolution (a b k : ℕ) :
    ((Set.ncard {s : Tri (a+2) × Tri (b+2) | raw s.1 + raw s.2 = k}:ℕ):ℤ) =
      NearFan.P (AssociaSectors.N a b+1) (a+2) k := by
  let inst (m : ℕ) : Finite (Tri m) := Finite.of_injective (fun t : Tri m => t.val) Subtype.val_injective
  have h := Nat.card_congr (convolutionEquiv (raw (n:=a+2)) (raw (n:=b+2)) k)
  rw [Nat.card_sigma] at h
  simp only [Nat.card_prod] at h
  change ((Nat.card {s : Tri (a+2) × Tri (b+2) // raw s.1+raw s.2=k}:ℕ):ℤ) = _
  rw [h,Nat.cast_sum]
  unfold NearFan.P
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  change ((Set.ncard {T : Tri (a+2) | raw T=i.val}:ℕ):ℤ) *
     ((Set.ncard {T : Tri (b+2) | raw T=k-i.val}:ℕ):ℤ) = _
  rw [full _ (by omega),full _ (by omega),show AssociaSectors.N a b+1-(a+2)=b+2 by dsimp [AssociaSectors.N];omega]

theorem marked_fiber (a b q : ℕ) :
    ((Set.ncard {U : Tri (AssociaSectors.N a b+1) |
      ((LL a b,RR a b) ∈ U.val ∧ Origin (a:=a) (b:=b) U) ∧ raw U=q} : ℕ):ℤ) =
      NearFan.shift (NearFan.P (AssociaSectors.N a b+1) (a+2)) 1 q := by
  rw [pull (markedEquiv a b) _ raw q (markedWeight a b)]
  by_cases h : 1 ≤ q
  · have he : {s : Tri (a+2) × Tri (b+2) | raw s.1+raw s.2+1=q} = {s | raw s.1+raw s.2=q-1} := by
      apply Set.ext;intro s;change raw s.1 + raw s.2 + 1 = q ↔ raw s.1 + raw s.2 = q-1;omega
    rw [he,convolution]
    simp [NearFan.shift,h]
  · have he : {s : Tri (a+2) × Tri (b+2) | raw s.1+raw s.2+1=q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro s h';change raw s.1+raw s.2+1=q at h';omega
    simp [he,NearFan.shift,h]

end AssociaFibers


namespace AssociaPartner
open OMA.S_mo_511219 AssociaPurity AssociaFan AssocPivot Finset
open scoped Classical

private theorem parent_triangle {n} (T : Tri n) {l r a b : Fin n}
    (ear : (l,r) ∈ T.val) (ab : Present T a b) (al : a ≤ l) (rb : r ≤ b)
    (diff : (a,b) ≠ (l,r)) :
    (∃ x<l, Present T x l ∧ Present T x r) ∨ (∃ x, r<x ∧ Present T l x ∧ Present T r x) := by
  have gap := (T.prop.1 _ ear).1
  change l.val+2 ≤ r.val at gap
  obtain ⟨p,ap,pb,lp,rp⟩ := split_point T ab (by
    simp only [Fin.le_def] at al rb;omega)
  by_cases left : p≤l
  · by_cases eq : (p,b)=(l,r)
    · have ⟨hp,hb⟩ := Prod.mk.inj eq
      subst p;subst b;exact Or.inl ⟨a,ap,lp,ab⟩
    · exact parent_triangle T ear rp left rb eq
  by_cases right : r≤p
  · by_cases eq : (a,p)=(l,r)
    · have ⟨ha,hp⟩ := Prod.mk.inj eq
      subst a;subst p;exact Or.inr ⟨b,pb,ab,rp⟩
    · exact parent_triangle T ear lp al right eq
  have c1 := compat lp (.inl ear)
  have c2 := compat rp (.inl ear)
  apply False.elim
  apply diff
  apply Prod.ext <;> dsimp <;> apply le_antisymm <;> grind
termination_by b.val-a.val
decreasing_by all_goals simp only [Fin.lt_def,Fin.le_def] at *;omega

private theorem noCross {n} {T : Tri n} {z : Fin n × Fin n} (hz : z ∈ T.val) {a b}
    (p : Present T a b) : ¬Crosses z (a,b) := by
  rcases z with ⟨x,y⟩
  have h := compat (.inl hz) p
  exact fun c => c.elim h.1 h.2

private theorem same_incident {n} {j : Fin n} {d f : Fin n × Fin n}
    (_hd : IsDiag n d) (_hf : IsDiag n f) (i : incident j d) (k : incident j f) : ¬Crosses d f := by
  dsimp [IsDiag,incident,Crosses] at *
  simp only [Fin.ext_iff, Fin.lt_def] at *
  omega

def partnerRel {n} (l r : Fin n) (U V : Tri n) (d : Fin n × Fin n) : Prop :=
  V.val = insert d (U.val.erase (l,r))

theorem exists_partner {n} [NeZero n] (hn : 3 ≤ n) (T : Tri n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (ear : (l,r) ∈ T.val) :
    ∃ d : Fin n × Fin n, incident j d ∧ IsDiag n d ∧ ∃ V : Tri n, partnerRel l r T V d := by
  let last : Fin n := ⟨n-1,by omega⟩
  have ab : Present T 0 last := Or.inr (Or.inr ⟨rfl,by dsimp [last];omega,by change 0 < n-1;omega⟩)
  have jpos : 2≤j.val := sp.1
  have diff : ((0:Fin n),last)≠(l,r) := by
    intro h
    have he := congrArg (fun d : Fin n × Fin n => d.1.val) h
    change 0=l.val at he;omega
  have h := parent_triangle T ear ab (Fin.zero_le _) (by change r.val ≤ n-1;omega) diff
  have pure (V : Tri n) : V.val.card=T.val.card := by rw [triangulation_card hn T,triangulation_card hn V]
  rcases h with ⟨x,hx,hxl,hxr⟩|⟨x,hx,hlx,hrx⟩
  · let d := (x,j)
    have valid : IsDiag n d := by
      change x.val+2 ≤ j.val ∧ ¬(x.val=0 ∧ j.val+1=n)
      have := r.isLt
      change x.val<l.val at hx
      omega
    have inc : incident j d := Or.inr rfl
    refine ⟨d,inc,valid,exchange _ _ _ pure ear valid ((crosses_ear_iff _ _ _ hl hr _ valid).mpr inc).symm ?_⟩
    intro z hz hit
    have h₁ := noCross hz hxl
    have h₂ := noCross hz hxr
    have h₃ := T.prop.2.1 _ hz _ ear
    have e := (T.prop.1 _ hz).1
    change Crosses (x,j) z at hit
    simp only [Crosses,Fin.lt_def] at h₁ h₂ h₃ hit
    change x.val<l.val at hx
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  · let d := (j,x)
    have valid : IsDiag n d := by
      change j.val+2 ≤ x.val ∧ ¬(j.val=0 ∧ x.val+1=n)
      change r.val<x.val at hx
      omega
    have inc : incident j d := Or.inl rfl
    refine ⟨d,inc,valid,exchange _ _ _ pure ear valid ((crosses_ear_iff _ _ _ hl hr _ valid).mpr inc).symm ?_⟩
    intro z hz hit
    have h₁ := noCross hz hlx
    have h₂ := noCross hz hrx
    have h₃ := T.prop.2.1 _ hz _ ear
    have e := (T.prop.1 _ hz).1
    change Crosses (j,x) z at hit
    simp only [Crosses,Fin.lt_def] at h₁ h₂ h₃ hit
    change r.val<x.val at hx
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private theorem unique_partner {n} {j l r : Fin n} (T V W : Tri n)
    {d f : Fin n × Fin n} (inc : incident j d) (inc' : incident j f)
    (rel : partnerRel l r T V d) (rel' : partnerRel l r T W f)
    (fresh : d ∉ T.val) : d=f ∧ V=W := by
  have dV : d ∈ V.val := rel ▸ mem_insert_self ..
  have fW : f ∈ W.val := rel' ▸ mem_insert_self ..
  have dW : d ∈ W.val := by
    by_contra miss
    obtain ⟨z,hz,hc⟩ := W.prop.2.2 d (V.prop.1 _ dV) miss
    rw [show W.val=_ from rel'] at hz
    rcases mem_insert.mp hz with rfl|hz
    · exact same_incident (V.prop.1 _ dV) (W.prop.1 _ fW) inc inc' hc
    · exact V.prop.2.1 d dV _ (rel ▸ mem_insert_of_mem hz) hc
  rw [show W.val=_ from rel'] at dW
  have eq : d=f := (mem_insert.mp dW).resolve_right (fun h => fresh (mem_of_mem_erase h))
  exact ⟨eq,Subtype.ext (rel.trans (eq ▸ rel'.symm))⟩

private theorem undo_swap {α : Type*} [DecidableEq α] (S : Finset α) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) : insert a ((insert b (S.erase a)).erase b) = S := by
  have no : b ∉ S.erase a := fun h => hb (mem_of_mem_erase h)
  rw [erase_insert no,insert_erase ha]

def unmarkedEar {n} [NeZero n] (j l r : Fin n) (T : Tri n) : Prop :=
  (l,r) ∈ T.val ∧ ¬∃ V : Tri n, partnerRel l r T V (0,j)

def oblique {n} [NeZero n] (j : Fin n) (U : Tri n) : Prop :=
  (0,j) ∉ U.val ∧ (U.val.filter (incident j)).card = 1

private theorem after_pair {n} [NeZero n] {T V : Tri n} {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j))
    (dg : IsDiag n (l,r)) (ear : (l,r) ∈ T.val) {d : Fin n × Fin n}
    (inc : incident j d) (rel : partnerRel l r T V d) (neq : d ≠ (0,j)) :
    oblique j V ∧ (nonspokes T).card = (nonspokes V).card := by
  have none := (ear_mem_iff T j l r hl hr dg).mp ear
  have fresh : d ∉ T.val := fun hm => none d hm inc
  have only : V.val.filter (incident j) = {d} := by
    ext x
    rw [show V.val = _ from rel,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,hinc⟩
      exact hx.resolve_right (fun he => none x (mem_of_mem_erase he) hinc)
    · rintro rfl; exact ⟨Or.inl rfl,inc⟩
  have noSp : (0,j) ∉ V.val := fun h => neq ((mem_singleton.mp
    (show (0,j) ∈ ({d} : Finset _) from only ▸ mem_filter.mpr ⟨h,Or.inr rfl⟩)).symm)
  have jpos : 2 ≤ j.val := sp.1
  have lpos : l.val ≠ 0 := by omega
  have dpos : d.1.val ≠ 0 := by
    intro z
    rcases inc with hin|hin
    · rw [hin] at z;omega
    · exact neq (Prod.ext (Fin.ext z) hin)
  have h := filter_exchange T.val ear fresh (fun e => e.1.val ≠ 0)
  change _ + (if l.val ≠ 0 then 1 else 0) = _ + (if d.1.val ≠ 0 then 1 else 0) at h
  rw [←show V.val=_ from rel,if_pos lpos,if_pos dpos] at h
  refine ⟨⟨noSp,by rw [only,card_singleton]⟩,?_⟩
  unfold nonspokes
  omega

private theorem from_oblique {n} [NeZero n] (hn : 3 ≤ n)
    (j l r : Fin n) (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    (dg : IsDiag n (l,r)) (V : Tri n) (ob : oblique j V) :
    ∃ T : Tri n, unmarkedEar j l r T ∧ ∃ d, incident j d ∧ partnerRel l r T V d := by
  obtain ⟨d,hd,unique⟩ := card_eq_one_iff_existsUnique.mp ob.2
  obtain ⟨mem,inc⟩ := mem_filter.mp hd
  have no : (l,r) ∉ V.val := fun he => (ear_mem_iff V j l r hl hr dg).mp he d mem inc
  obtain ⟨T,hT⟩ := unique_incident_flip V j l r hl hr dg (fun S => by
    rw [triangulation_card hn V,triangulation_card hn S]) d mem inc
    (fun e he hi => unique e (mem_filter.mpr ⟨he,hi⟩))
  have rel : partnerRel l r T V d := by
    unfold partnerRel
    rw [hT,undo_swap _ mem no]
  have ear : (l,r) ∈ T.val := hT ▸ mem_insert_self ..
  refine ⟨T,⟨ear,?_⟩,d,inc,rel⟩
  rintro ⟨W,p⟩
  have neq := (unique_partner T V W inc (Or.inr rfl : incident j (0,j)) rel p
    (fun he => (ear_mem_iff T j l r hl hr dg).mp ear _ he inc)).1
  exact ob.1 (neq ▸ mem)

theorem partner_card {n} [NeZero n] (hn : 3 ≤ n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (k : ℕ) :
    Set.ncard {T : Tri n | unmarkedEar j l r T ∧ (nonspokes T).card=k} =
    Set.ncard {V : Tri n | oblique j V ∧ (nonspokes V).card=k} := by
  classical
  have dg : IsDiag n (l,r) := by
    have jpos : 2 ≤ j.val := sp.1
    change l.val+2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n)
    omega
  let pick (T : Tri n) (h : unmarkedEar j l r T) := exists_partner hn T j l r hl hr sp h.1
  let d (T : Tri n) (h : unmarkedEar j l r T) := (pick T h).choose
  let U (T : Tri n) (h : unmarkedEar j l r T) := (pick T h).choose_spec.2.2.choose
  have inc (T) (h : unmarkedEar j l r T) : incident j (d T h) := (pick T h).choose_spec.1
  have rel (T) (h : unmarkedEar j l r T) : partnerRel l r T (U T h) (d T h) :=
    (pick T h).choose_spec.2.2.choose_spec
  have bits (T) (h : unmarkedEar j l r T) :=
    after_pair hl hr sp dg h.1 (inc T h) (rel T h) (fun eq => h.2 ⟨U T h,eq ▸ rel T h⟩)
  apply Set.ncard_congr (fun T ht => U T ht.1)
  · intro T ht
    exact ⟨(bits T ht.1).1,(bits T ht.1).2.symm.trans ht.2⟩
  · intro T S ht hs eq
    let V := U T ht.1
    have e1 := rel T ht.1
    have e2 := rel S hs.1
    have d1 : d T ht.1 ∈ V.val.filter (incident j) :=
      mem_filter.mpr ⟨e1 ▸ mem_insert_self ..,inc T ht.1⟩
    have d2 : d S hs.1 ∈ V.val.filter (incident j) :=
      mem_filter.mpr ⟨by dsimp [V]; rw [eq]; exact e2 ▸ mem_insert_self ..,inc S hs.1⟩
    obtain ⟨z,hz⟩ := card_eq_one.mp (bits T ht.1).1.2
    change V.val.filter _ = _ at hz
    rw [hz,mem_singleton] at d1 d2
    have undoT := undo_swap T.val ht.1.1 (fun hm => (ear_mem_iff T j l r hl hr dg).mp ht.1.1 _ hm (inc T ht.1))
    have undoS := undo_swap S.val hs.1.1 (fun hm => (ear_mem_iff S j l r hl hr dg).mp hs.1.1 _ hm (inc S hs.1))
    rw [←show (U T ht.1).val=_ from e1,eq,d1] at undoT
    rw [←show (U S hs.1).val=_ from e2,d2] at undoS
    exact Subtype.ext (undoT.symm.trans undoS)
  · rintro V ⟨ob,hk⟩
    obtain ⟨T,hT,f,hf,hrel⟩ := from_oblique hn j l r hl hr dg V ob
    have eq := (unique_partner T (U T hT) V (inc T hT) hf (rel T hT) hrel
      (fun hm => (ear_mem_iff T j l r hl hr dg).mp hT.1 _ hm (inc T hT))).2
    exact ⟨T,⟨hT,(bits T hT).2.trans (eq ▸ hk)⟩,eq⟩
theorem split_count {n} [NeZero n] (hn : 3 ≤ n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (k : ℕ) :
    Set.ncard {V : Tri n | oblique j V ∧ (nonspokes V).card=k} +
      Set.ncard {T : Tri n | (l,r)∈T.val ∧
        (∃ V : Tri n, V.val=insert (0,j) (T.val.erase (l,r))) ∧ (nonspokes T).card=k} =
      Set.ncard {T : Tri n | (l,r)∈T.val ∧ (nonspokes T).card=k} := by
  classical
  let _ : Finite (Tri n) := inferInstanceAs (Finite {s : Finset (Fin n × Fin n) // IsTriangulation n s})
  rw [←partner_card hn j l r hl hr sp k,←Set.ncard_union_eq]
  · congr 1
    ext T
    simp only [Set.mem_union,Set.mem_ofPred_eq,unmarkedEar,partnerRel]
    tauto
  · apply Set.disjoint_left.mpr
    intro T h₁ h₂
    exact h₁.1.2 h₂.2.1

end AssociaPartner


namespace AssociaH2
open OMA.S_mo_511219 AssocHist AssocPivot AssociaFan AssociaSectors AssociaFibers
open scoped Classical

private theorem all_nat {n} [NeZero n] (hn : 3 ≤ n) (q : ℕ) :
    allAt (n:=n) (q:ℤ) = NearFan.F n q := by
  simpa [allAt,nonspokes,NearFan.F] using AssociaTrees.fan_formula hn q

private theorem ear_nat (a b q : ℕ) :
    earsAt (LL a b) (RR a b) (q:ℤ) = NearFan.shift (NearFan.F (N a b)) 1 q := by
  simpa [earsAt,raw] using ear_fiber a b q

private theorem oblique_nat (a b q : ℕ) :
    obliqueAt (J a b) (q:ℤ) = NearFan.shift (NearFan.F (N a b)) 1 q -
      NearFan.shift (NearFan.P (N a b+1) (a+2)) 1 q := by
  let j := J a b;let l := LL a b;let r := RR a b
  have h := AssociaPartner.split_count (by dsimp [N];omega) j l r rfl rfl (js a b) q
  have hz := congrArg (fun t : ℕ => (t:ℤ)) h
  rw [Nat.cast_add] at hz
  have mark := marked_fiber a b q
  have ears := ear_fiber a b q
  change (Set.ncard {u : Tri (N a b+1) | AssociaPartner.oblique j u ∧ raw u=q}:ℤ) +
    (Set.ncard {u : Tri (N a b+1) | (l,r)∈u.val ∧ Origin u ∧ raw u=q}:ℤ) =
    (Set.ncard {u : Tri (N a b+1) | (l,r)∈u.val ∧ raw u=q}:ℤ) at hz
  have assocSet : {u : Tri (N a b+1) | (l,r)∈u.val ∧ Origin u ∧ raw u=q} =
      {u | ((LL a b,RR a b)∈u.val ∧ Origin u) ∧ raw u=q} := by ext; simp [l,r,and_assoc]
  rw [assocSet,mark,ears] at hz
  have claim : (Set.ncard {u : Tri (N a b+1) | AssociaPartner.oblique j u ∧ raw u=q}:ℤ) = _ :=
    eq_sub_of_add_eq hz
  simpa [obliqueAt,AssociaPartner.oblique,j,raw] using claim

private theorem minus_one (n : ℕ) [NeZero n] (j l r : Fin n) :
    allAt (n:=n) (-1)=0 ∧ earsAt l r (-1)=0 ∧ obliqueAt j (-1)=0 := by
  simp [allAt,earsAt,obliqueAt]

private theorem normalized (a b k : ℕ) :
    (Set.ncard {U : Tri (N a b+1) | level (J a b) U = (k:ℤ)} : ℤ) =
      NearFan.N (N a b+1) (a+2) k := by
  have h := near_hist (J a b) (LL a b) (RR a b) rfl rfl (js a b) (k:ℤ)
  rw [h]
  have hn : 3 ≤ N a b+1 := by dsimp [N];omega
  have diff : N a b + 1 - 1 = N a b := by omega
  cases k with
  | zero =>
    rw [Nat.cast_zero,zero_sub,zero_add]
    obtain ⟨base,ear,oblique⟩ := minus_one _ (J a b) (LL a b) (RR a b)
    change allAt (n:=_) (-1) + earsAt _ _ ((1:ℕ):ℤ) - earsAt _ _ (-1) +
      obliqueAt _ ((0:ℕ):ℤ) - obliqueAt _ (-1) = _
    rw [base,ear,oblique,ear_nat,oblique_nat]
    simp [NearFan.N,NearFan.shift,diff]
  | succ v =>
    rw [show ((v+1:ℕ):ℤ)-1=(v:ℤ) by omega, show ((v+1:ℕ):ℤ)+1=((v+2:ℕ):ℤ) by omega]
    rw [all_nat hn,ear_nat,ear_nat,oblique_nat,oblique_nat]
    cases v <;> simp [NearFan.N,NearFan.shift,diff] <;> ring

end AssociaH2

theorem OMA.solution : OMA.R_mo_511219_R1.H2 := by
  classical
  intro n _ hn
  constructor
  · exact AssociaTrees.fan_formula hn
  · intro j hsp k
    change (Set.ncard {U : OMA.S_mo_511219.Tri n | AssocPivot.level j U=(k:ℤ)} : ℤ) =
      NearFan.N n j.val k
    have hj : 2 ≤ j.val := hsp.1
    have last : j.val + 1 ≠ n := fun e => hsp.2 ⟨rfl,e⟩
    obtain ⟨a,b,eq,he⟩ : ∃ a b : ℕ, n = AssociaSectors.N a b+1 ∧ j.val=a+2 := by
      refine ⟨j.val-2,n-j.val-2,?_,by omega⟩
      dsimp [AssociaSectors.N]; omega
    subst n
    have je : j = AssociaSectors.J a b := Fin.ext he
    rw [je]
    exact AssociaH2.normalized a b k

