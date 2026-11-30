import algebra.curvature.TailEval
import algebra.curvature.Basis
import algebra.curvature.Series

namespace AssociaCurvature
open NearFan Finset

theorem mass_nonnegative (p q : ℕ) (k : ℤ) (i : ℕ) : 0 ≤ w p q k i := by
  unfold w gZ g
  split_ifs <;> positivity

theorem tail_nonnegative (p q : ℕ) (k : ℤ) : 0 ≤ tail p q k :=
  sum_nonneg (fun _ _ => mass_nonnegative ..)

theorem mass_total (p q k : ℕ) :
    (∑ i ∈ range (k+1), w p q k i) = g (p+q) k := by
  rw [←NearFan.Series.J_coeff, NearFan.Series.J_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (NearFan.Series.J p) * PowerSeries.coeff j (NearFan.Series.J q))]
  apply sum_congr rfl
  intro i hi
  rw [NearFan.Series.J_coeff, NearFan.Series.J_coeff]
  have h : i ≤ k := by simpa [mem_range] using hi
  simp [w, gZ, show ¬ (k:ℤ)-i<0 by omega, show ((k:ℤ)-i).toNat=k-i by omega]

private theorem tail_truncated (p q k : ℕ) :
    tail p q k = ∑ i ∈ range (k+1-p), w p q k (p+i) := by
  unfold tail
  simp only [Int.toNat_natCast]
  symm
  apply sum_subset (range_mono (by omega))
  intro i h_i h_o
  apply w_vanish
  simp only [mem_range, not_lt] at h_o
  omega

theorem tail_reflect (p q k : ℕ) :
    tail q p k = ∑ i ∈ range (k+1-q), w p q k i := by
  rw [tail_truncated, ←sum_range_reflect (w p q k) (k+1-q)]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  have e : k+1-q-1-i=k-(q+i) := by omega
  rw [e]
  have ha : ((k:ℤ)-(q+i:ℕ))=(k-(q+i):ℕ) := by omega
  have hb : ((k:ℤ)-(k-(q+i):ℕ))=(q+i:ℕ) := by omega
  unfold w
  rw [ha,hb,gZ_nat,gZ_nat,mul_comm]

theorem tails_disjoint (p q k : ℕ) (h : k < p+q) :
    tail p q k + tail q p k ≤ g (p+q) k := by
  rw [tail_truncated,tail_reflect,←mass_total]
  by_cases hk : p ≤ k+1
  · have e : k+1=p+(k+1-p) := by omega
    conv_rhs => rw [e, sum_range_add]
    have sub : range (k+1-q) ⊆ range p := range_mono (by omega)
    have e' := sum_le_sum_of_subset_of_nonneg (f := w p q k) sub (by
      intro i hi ho
      exact mass_nonnegative ..)
    linarith only [e']
  · simp [show k+1-p=0 by omega]
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro i hi ho
    exact mass_nonnegative ..

theorem boundary_weight_bound (p q k : ℕ) (hp : 0 < p) (hq : 0 < q) :
    w p q k p ≤ (k:ℚ)*g (p+q) k/(p+q) := by
  by_cases hi : k < p
  · rw [w_vanish (by exact_mod_cast hi)]
    have : 0 ≤ g (p+q) k := by unfold g; positivity
    positivity
  have hu : 0 < k := by omega
  have H := g_cross hp p
  have hpq : 0 < (p:ℚ) := by exact_mod_cast hp
  have sub : g p p = g (p+1) (p-1) := by
    have e : (p:ℤ)-1=(p-1:ℕ) := by omega
    rw [e,gZ_nat] at H
    exact (mul_left_cancel₀ hpq.ne' H).symm
  have irr : w p q k p = w (p+1) q (k-1:ℕ) (p-1) := by
    unfold w
    rw [sub, show ((k-1:ℕ):ℤ)-(p-1:ℕ)=(k:ℤ)-p by omega]
  rw [irr]
  have bound := single_le_sum (s:=range (k-1+1)) (f:=w (p+1) q (k-1:ℕ))
    (fun _ _ => mass_nonnegative ..) (show p-1∈range (k-1+1) by simp; omega)
  rw [mass_total,show p+1+q=p+q+1 by omega] at bound
  have eq := g_cross (s:=p+q) (by omega) k
  rw [show (k:ℤ)-1=(k-1:ℕ) by omega, gZ_nat] at eq
  push_cast at eq
  apply (le_div_iff₀ (by positivity)).2
  linarith only [eq,mul_le_mul_of_nonneg_right bound (show 0≤(p:ℚ)+q by positivity)]

end AssociaCurvature
