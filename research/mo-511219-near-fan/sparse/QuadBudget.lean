import sparse.Upper

namespace AssociaSparse
open Finset

private theorem quad_params (d k : ℕ) (big : 100000*(k+1)^2 ≤ d) :
    0 < (d:ℝ) ∧ 4*((k:ℝ)+1) ≤ d ∧ 100000*((k:ℝ)+1)^2 ≤ d := by
  have h : 100000*((k:ℝ)+1)^2 ≤ d := by exact_mod_cast big
  have h' : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α:=ℝ) k]
  exact ⟨by nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α:=ℝ) k], by nlinarith, h⟩

private theorem quad_ratio {d k j : ℕ} (big : 100000*(k+1)^2 ≤ d) (hj : j<k+1) :
    ((j:ℝ)+1)/((d:ℝ)-j) ≤ 2*((k:ℝ)+1)/d := by
  obtain ⟨hd, h4, _⟩ := quad_params d k big
  have hj' : (j:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast (by omega : j+1≤k+1)
  calc
    _ ≤ ((k:ℝ)+1)/(d/2) :=
      div_le_div₀ (by positivity) hj' (by positivity) (by linarith)
    _ = _ := by ring

theorem quad_growth_step {d k j : ℕ} (big : 100000*(k+1)^2 ≤ d) (hj : j<k+1) :
    4096*(j:ℝ)/((d:ℝ)-j)*2 ≤ 16384*((k:ℝ)+1)/d := by
  obtain ⟨_,h4,_⟩ := quad_params d k big
  have jle : (j:ℝ) ≤ k := by exact_mod_cast (by omega : j≤k)
  have bound := (div_le_div_of_nonneg_right (show (j:ℝ) ≤ j+1 by linarith)
    (show 0≤(d:ℝ)-j by linarith)).trans (quad_ratio big hj)
  calc
    _ = 8192*((j:ℝ)/((d:ℝ)-j)) := by ring
    _ ≤ 8192*(2*((k:ℝ)+1)/d) := by linarith
    _ = _ := by ring

theorem quad_product (d k t : ℕ) (big : 100000*(k+1)^2 ≤ d) (ht : t≤k+1) :
    (∏ i ∈ range t, (1+growth d i)) ≤ 2 := by
  obtain ⟨hd,h4,hbig⟩ := quad_params d k big
  have htk : (t:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast ht
  have inc (i : ℕ) (hi : i ∈ range t) :
      0 ≤ growth d i ∧ growth d i ≤ 8192*((k:ℝ)+1)/d := by
    have hik : i<k+1 := lt_of_lt_of_le (mem_range.mp hi) ht
    have hi' : (i:ℝ) ≤ k := by exact_mod_cast (by omega : i≤k)
    have pos : 0 ≤ (i:ℝ)/((d:ℝ)-i) := div_nonneg (by positivity) (by linarith)
    have bound := quad_growth_step big hik
    unfold growth
    constructor
    · exact div_nonneg (by positivity) (by linarith)
    · linear_combination (norm:=(ring_nf;norm_num)) bound/2 + 4*pos
  have sum_bound : (∑ i ∈ range t, growth d i) ≤ 1/2 := calc
    _ ≤ ∑ _i ∈ range t, 8192*((k:ℝ)+1)/d := sum_le_sum (fun i hi => (inc i hi).2)
    _ = (t:ℝ)*(8192*((k:ℝ)+1)/d) := by simp
    _ ≤ ((k:ℝ)+1)*(8192*((k:ℝ)+1)/d) := mul_le_mul_of_nonneg_right htk (by positivity)
    _ ≤ _ := by rw [←mul_div_assoc,div_le_iff₀ hd]; nlinarith [sq_nonneg ((k:ℝ)+1)]
  calc
    _ ≤ ∏ i ∈ range t, Real.exp (growth d i) := prod_le_prod
      (fun i hi => by linarith [(inc i hi).1])
      (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (growth d i))
    _ = Real.exp (∑ i ∈ range t, growth d i) := (Real.exp_sum _ _).symm
    _ ≤ 2 := (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [Real.log_two_gt_d9])

theorem quad_preceding (d k t : ℕ) (big : 100000*(k+1)^2 ≤ d) (ht : t≤k+1) :
    (∑ j ∈ range t, (d.choose j:ℝ)*2) ≤ (d.choose t:ℝ)*(8*((k:ℝ)+1)/d) := by
  obtain ⟨hd,h4,_⟩ := quad_params d k big
  have small : 8*((k:ℝ)+1)/d ≤ 2 := by rw [div_le_iff₀ hd];linarith
  induction t with
  | zero => simp; positivity
  | succ t ih =>
    have ht' : t<k+1 := by omega
    have ti : (t:ℝ) ≤ k := by exact_mod_cast (by omega : t≤k)
    have tn : t≤d := by exact_mod_cast (by linarith : (t:ℝ) ≤ d)
    have pos : 0 < (d:ℝ)-t := by linarith
    have ratio : (d.choose t:ℝ) ≤ (2*((k:ℝ)+1)/d)*(d.choose (t+1):ℝ) := by
      have h : (d.choose (t+1):ℝ)*((t:ℝ)+1) = (d.choose t:ℝ)*((d:ℝ)-t) := by
        rw [←Nat.cast_sub tn];exact_mod_cast Nat.choose_succ_right_eq d t
      calc
        _ = (((t:ℝ)+1)/((d:ℝ)-t))*(d.choose (t+1):ℝ) := by field_simp; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (quad_ratio big ht') (by positivity)
    rw [sum_range_succ]
    calc
      _ ≤ (d.choose t:ℝ)*(8*((k:ℝ)+1)/d)+(d.choose t:ℝ)*2 :=
        add_le_add (ih (by omega)) le_rfl
      _ ≤ (d.choose t:ℝ)*2+(d.choose t:ℝ)*2 := by
        gcongr
      _ ≤ _ := by linear_combination (norm:=(ring_nf;norm_num)) 4*ratio

end AssociaSparse
#print axioms AssociaSparse.quad_product
#print axioms AssociaSparse.quad_preceding
