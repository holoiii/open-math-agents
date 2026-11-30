import ballot.Spine
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

namespace AssociaTrees
open BinaryTree Finset

/-- Trees of spine length l and k additional internal nodes. -/
abbrev Family (l k : ℕ) := {t : BinaryTree Unit // t.numNodes = l+k ∧ spine t=l}

instance (l k : ℕ) : Fintype (Family l k) :=
  Fintype.ofFinset ((treesOfNumNodesEq (l+k)).filter (fun t => spine t=l)) (fun t => by simp only [Finset.mem_filter,mem_treesOfNumNodesEq]; rfl)

private def separate {l k : ℕ} : Family (l+1) (k+1) → Family l (k+1) ⊕ Family (l+2) k := by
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
  toFun := separate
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
#print axioms AssociaTrees.card_distance_eq
