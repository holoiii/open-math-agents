import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Tactic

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
