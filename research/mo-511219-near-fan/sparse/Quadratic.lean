import sparse.Coupling
import sparse.QuadBudget
import sparse.QuadMargin

namespace AssociaSparse
open AssociaGrowth Finset
open scoped Classical

/-- For every degree-four interaction graph, an isolated-insertion invariant minimal
fiber controls adjacent shell means to order k/d throughout the quadratic range. -/
theorem quadratic_of_shells {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x,G.degree x ≤ 4)
    (g : Finset V → ℝ) (hn : ∀ S,0 ≤ g S) (hb : ∀ S,g S ≤ weight G S)
    (quiet : ∀ S x,x ∉ S → (¬∃ y∈S,G.Adj x y) → g (insert x S) = g S)
    (s : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (large : 100000*(k+1)^2 ≤ Fintype.card V)
    (middle : (Fintype.card V).choose k ≤ s k)
    (split : ∀ t ≤ k+1, layer g t ≤ (s t:ℝ) ∧
      (s t:ℝ) ≤ layer g t + ∑ i∈range t,mass G i) : s (k-1)*s (k+1) < (s k)^2 := by
  let d := Fintype.card V
  let u (j : ℕ) := layer g j / (d.choose j : ℝ)
  have rng : k+1 ≤ d := by change 100000*(k+1)^2 ≤ d at large; nlinarith [Nat.le_self_pow (by decide : 2≠0) (k+1)]
  have pos (j : ℕ) (hj : j≤k+1) : 0 < (d.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (hj.trans rng)
  have bounded (j : ℕ) (hj : j≤k+1) : mass G j ≤ (d.choose j:ℝ)*2 :=
    (growth_bound G deg (hj:=hj.trans rng)).trans
      (mul_le_mul_of_nonneg_left (quad_product d k j large hj) (by positivity))
  apply quadratic_comparison d k s u hk large middle
  · intro j hj; exact div_le_div_of_nonneg_right (split j hj).1 (pos j hj).le
  · intro j hj
    have tail := (sum_le_sum (s:=range j) (fun i hi => bounded i (by have := mem_range.mp hi; omega))).trans
      (quad_preceding d k j large hj)
    have bound := (split j hj).2.trans (add_le_add_right tail _)
    change (s j:ℝ)/d.choose j ≤ layer g j / d.choose j + _
    apply (div_le_iff₀ (pos j hj)).2
    rw [add_mul,div_mul_cancel₀ _ (pos j hj).ne',mul_comm (8*((k:ℝ)+1)/d)]
    exact bound
  · intro j hj
    have hjd : j<d := lt_of_lt_of_le hj rng
    have hpos : 0 ≤ 4096*(j:ℝ)/((d:ℝ)-j) := div_nonneg (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast hjd.le))
    have norm : mass G j/(d.choose j:ℝ) ≤ 2 := (div_le_iff₀ (pos j hj.le)).2 (by simpa only [mul_comm] using bounded j hj.le)
    exact (layer_coupling G deg g hn hb quiet hjd).trans
      ((mul_le_mul_of_nonneg_left norm hpos).trans (quad_growth_step large hj))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convenience form for shell decompositions known at every index. -/
theorem quadratic_of_layers (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x≤4)
    (g : Finset V → ℝ) (hn : ∀ S,0≤g S) (hb : ∀ S,g S≤weight G S)
    (stable : ∀ S x, x∉S → (¬∃ y∈S,G.Adj x y) → g (insert x S)=g S)
    (s : ℕ → ℕ) (k : ℕ) (hk : 1≤k) (big : 100000*(k+1)^2 ≤ Fintype.card V)
    (low : (Fintype.card V).choose k ≤ s k)
    (split : ∀ j, layer g j ≤ (s j : ℝ) ∧ (s j:ℝ) ≤ layer g j + ∑ i ∈ range j,mass G i) :
    s (k-1)*s (k+1)<(s k)^2 :=
  quadratic_of_shells G deg g hn hb stable s k hk big low (fun j _ => split j)

end AssociaSparse

#print axioms AssociaSparse.quadratic_of_shells
