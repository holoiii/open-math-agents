import sparse.Growth
import sparse.CouplingScalar

namespace AssociaGrowth

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def layer (g : Finset V → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset V).powersetCard j, g S

/-- Only vertices adjacent to the old set can contribute a nonzero change. -/
private theorem local_variation
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (g : Finset V → ℝ) (hn : ∀ S, 0 ≤ g S) (hb : ∀ S, g S ≤ weight G S)
    (stable : ∀ S x, x ∉ S → (¬ ∃ y ∈ S, G.Adj x y) → g (insert x S) = g S)
    (S : Finset V) :
    ∑ x ∈ univ \ S, |g (insert x S) - g S| ≤ 4096 * S.card * weight G S := by
  let D := univ \ S
  let B := D.filter (fun x => ∃ y ∈ S, G.Adj x y)
  have contain : B ⊆ S.biUnion (fun y => G.neighborFinset y) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,hy,(G.mem_neighborFinset _ _).mpr hxy.symm⟩
  have size : B.card ≤ 4 * S.card := calc
    _ ≤ _ := card_le_card contain
    _ ≤ ∑ y ∈ S, (G.neighborFinset y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 4 := sum_le_sum fun y _ => deg y
    _ = _ := by simp [mul_comm]
  have wpos : 0 ≤ weight G S := (hn S).trans (hb S)
  calc
    _ ≤ ∑ x ∈ D, if ∃ y ∈ S, G.Adj x y then 1024 * weight G S else 0 := by
      apply sum_le_sum
      intro x hx
      by_cases bad : ∃ y ∈ S, G.Adj x y
      · rw [if_pos bad, abs_le]
        have hext := (hb (insert x S)).trans (weight_insert_le G deg S x)
        constructor <;> linarith [hn (insert x S), hn S, hb S]
      · simp [bad, stable S x (mem_sdiff.mp hx).2 bad]
    _ = (B.card : ℝ) * (1024 * weight G S) := by
      rw [← sum_filter]; simp [B]
    _ ≤ _ := by
      have nb : (B.card : ℝ) ≤ 4 * S.card := by exact_mod_cast size
      calc
        _ ≤ (4*S.card:ℝ) * (1024*weight G S) :=
          mul_le_mul_of_nonneg_right nb (by positivity)
        _ = _ := by ring

theorem layer_coupling_raw
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (g : Finset V → ℝ) (hn : ∀ S, 0 ≤ g S) (hb : ∀ S, g S ≤ weight G S)
    (stable : ∀ S x, x ∉ S → (¬ ∃ y ∈ S, G.Adj x y) → g (insert x S) = g S)
    {j : ℕ} (hj : j < Fintype.card V) :
    |((j:ℝ)+1)*layer g (j+1) - ((Fintype.card V:ℝ)-j)*layer g j| ≤ 4096*j*mass G j := by
  let A := (univ : Finset V).powersetCard j
  have constSum : (∑ S ∈ A, ∑ _x ∈ univ \ S, g S) = ((Fintype.card V:ℝ)-j)*layer g j := by
    unfold layer; rw [mul_sum]; apply sum_congr rfl
    intro S hS
    have nd : (univ \ S).card = Fintype.card V - j := by
      simp [card_sdiff_of_subset, (mem_powersetCard.mp hS).2]
    simp [nd, Nat.cast_sub hj.le]
  have newSum : (∑ S ∈ A, ∑ x ∈ univ \ S, g (insert x S)) = ((j:ℝ)+1)*layer g (j+1) := by
    simpa only [layer, A, Nat.cast_add, Nat.cast_one] using sum_insert_layer j g
  rw [← constSum, ← newSum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ A, |(∑ x ∈ univ \ S, g (insert x S)) - ∑ _x ∈ univ \ S, g S| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ A, 4096*j*weight G S := by
      apply sum_le_sum
      intro S hS
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      simpa only [(mem_powersetCard.mp hS).2] using local_variation G deg g hn hb stable S
    _ = _ := (mul_sum ..).symm


/-- Uniformly sample a set of size `j` and one of its outside vertices.
The resulting extension is uniform on the next layer. -/
theorem layer_coupling
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (g : Finset V → ℝ) (hn : ∀ S, 0 ≤ g S) (hb : ∀ S, g S ≤ weight G S)
    (stable : ∀ S x, x ∉ S → (¬ ∃ y ∈ S, G.Adj x y) → g (insert x S) = g S)
    {j : ℕ} (hj : j < Fintype.card V) :
    |layer g (j+1) / ((Fintype.card V).choose (j+1) : ℝ) -
      layer g j / ((Fintype.card V).choose j : ℝ)| ≤
      4096*j/((Fintype.card V:ℝ)-j)*(mass G j / ((Fintype.card V).choose j : ℝ)) :=
  normalize_coupling hj (layer_coupling_raw G deg g hn hb stable hj)

end AssociaGrowth

#print axioms AssociaGrowth.layer_coupling
