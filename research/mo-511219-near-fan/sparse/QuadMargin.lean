import sparse.Compare

namespace AssociaSparse

/-- Strict binomial curvature survives an additive error in consecutive normalized shells.
The central normalized count may be arbitrarily far above one. -/
theorem neighbor_margin (d k lo mid hi : ℕ) (hk : 1 ≤ k) (hkd : k+1 ≤ d)
    (middle : d.choose k ≤ mid) (e : ℝ) (he : 0 ≤ e) (budget : 4*((k:ℝ)+1)*e ≤ 1)
    (left : (lo:ℝ)/d.choose (k-1) ≤ (mid:ℝ)/d.choose k + e)
    (right : (hi:ℝ)/d.choose (k+1) ≤ (mid:ℝ)/d.choose k + e) : lo*hi < mid^2 := by
  have cp (j : ℕ) (hj : j≤d) : 0<(d.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  let H : ℝ := mid/d.choose k
  have hp := cp k (by omega)
  have one : 1≤H := (one_le_div hp).2 (by exact_mod_cast middle)
  have Hpos : 0<H := by linarith
  have shift : H+e ≤ H*(1+e) := by nlinarith [mul_nonneg (sub_nonneg.mpr one) he]
  have stepL : (lo:ℝ) ≤ (d.choose (k-1):ℝ)*(H*(1+e)) := by
    rw [mul_comm]; exact (div_le_iff₀ (cp _ (by omega))).1 (left.trans shift)
  have stepR : (hi:ℝ) ≤ (d.choose (k+1):ℝ)*(H*(1+e)) := by
    rw [mul_comm]; exact (div_le_iff₀ (cp _ hkd)).1 (right.trans shift)
  have pr : (lo:ℝ)*hi ≤ ((d.choose (k-1):ℝ)*d.choose (k+1))*(H*(1+e))^2 := by
    simpa only [sq,mul_mul_mul_comm] using
      mul_le_mul stepL stepR (Nat.cast_nonneg hi) (by positivity)
  have bin : ((k:ℝ)+1)*((d.choose (k-1):ℝ)*d.choose (k+1)) ≤ k*(d.choose k:ℝ)^2 := by
    exact_mod_cast choose_margin d k hk
  have ke : 0 ≤ (k:ℝ)*e := by positivity
  have ee : e ≤ 1 := by linarith
  have sq : (k:ℝ)*e^2 ≤ k*e := by
    have h := mul_nonneg ke (sub_nonneg.mpr ee); nlinarith
  have shape : (k:ℝ)*(1+e)^2 < k+1 := by nlinarith
  have eq : (d.choose k:ℝ)*H=mid := by dsimp [H]; field_simp
  have res : ((k:ℝ)+1)*((lo:ℝ)*hi) < ((k:ℝ)+1)*(mid:ℝ)^2 := calc
    _ ≤ ((k:ℝ)+1)*(((d.choose (k-1):ℝ)*d.choose (k+1))*(H*(1+e))^2) :=
      mul_le_mul_of_nonneg_left pr (by positivity)
    _ ≤ (k*(d.choose k:ℝ)^2)*(H*(1+e))^2 := by
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right bin (sq_nonneg _)
    _ = k*(1+e)^2*((d.choose k:ℝ)*H)^2 := by ring
    _ < ((k:ℝ)+1)*((d.choose k:ℝ)*H)^2 := mul_lt_mul_of_pos_right shape (by positivity)
    _ = _ := by rw [eq]
  exact_mod_cast (lt_of_mul_lt_mul_left res (by positivity : 0≤(k:ℝ)+1))

/-- Combining an adjacent-layer estimate and one-sided lower-layer tail. -/
theorem quadratic_comparison (d k : ℕ) (s : ℕ → ℕ) (u : ℕ → ℝ)
    (hk : 1≤k) (large : 100000*(k+1)^2 ≤ d) (middle : d.choose k ≤ s k)
    (lower : ∀ j ≤ k+1, u j ≤ (s j:ℝ)/d.choose j)
    (upper : ∀ j ≤ k+1, (s j:ℝ)/d.choose j ≤ u j+8*((k:ℝ)+1)/d)
    (adj : ∀ j < k+1, |u (j+1)-u j| ≤ 16384*((k:ℝ)+1)/d) :
    s (k-1)*s (k+1) < (s k)^2 := by
  let K : ℝ := (k:ℝ)+1
  have kpos : 0<K := by dsimp [K]; positivity
  have big : 100000*K^2 ≤ (d:ℝ) := by dsimp [K]; exact_mod_cast large
  have dp : (0:ℝ)<d := lt_of_lt_of_le (by positivity) big
  have rng : k+1≤d := by nlinarith [Nat.le_self_pow (by decide : 2≠0) (k+1)]
  have left := (abs_le.mp (adj (k-1) (by omega))).1
  rw [show k-1+1=k by omega] at left
  have right := (abs_le.mp (adj k (by omega))).2
  apply neighbor_margin d k _ _ _ hk rng middle (16392*K/d) (by positivity)
  · change 4*K*(16392*K/d) ≤ 1
    rw [←mul_div_assoc,div_le_iff₀ dp,one_mul]
    nlinarith [sq_nonneg K]
  · have de : 16392*K/d = 8*K/d + 16384*K/d := by ring
    rw [de]; dsimp only [K]
    linarith only [left,lower k (by omega),upper (k-1) (by omega)]
  · have de : 16392*K/d = 8*K/d + 16384*K/d := by ring
    rw [de]; dsimp only [K]
    linarith only [right,lower k (by omega),upper (k+1) le_rfl]

end AssociaSparse
