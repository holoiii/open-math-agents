import Mathlib

namespace AssociaSparse

/-- The adjacent binomial product loses at least the factor k/(k+1).
The inequality also holds in the truncated range above d. -/
theorem choose_margin (d k : ℕ) (hk : 1 ≤ k) :
    (k+1) * (d.choose (k-1) * d.choose (k+1)) ≤ k * d.choose k ^ 2 := by
  have prev := Nat.choose_succ_right_eq d (k-1)
  rw [show k-1+1=k by omega] at prev
  have low : d.choose (k-1)*(d-k) ≤ d.choose k*k := by
    rw [prev]
    exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ = d.choose (k-1)*(d.choose (k+1)*(k+1)) := by ring
    _ = (d.choose (k-1)*(d-k))*d.choose k := by rw [Nat.choose_succ_right_eq];ring
    _ ≤ (d.choose k*k)*d.choose k := Nat.mul_le_mul_right _ low
    _ = _ := by ring

/-- A relative error of at most 1/(8(k+1)) leaves the binomial
log-concavity inequality strict even if both neighboring shells gain and
the central shell loses that error. -/
theorem close_margin (d k lo mid hi : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d)
    (e : ℝ) (he : 0 ≤ e) (budget : 8*((k:ℝ)+1)*e ≤ 1)
    (left : (lo:ℝ) ≤ d.choose (k-1)*(1+e : ℝ))
    (right : (hi:ℝ) ≤ d.choose (k+1)*(1+e : ℝ))
    (center : d.choose k * (1-e : ℝ) ≤ mid) : lo*hi < mid^2 := by
  have kp : (0 : ℝ) < (k:ℝ)+1 := by positivity
  have ke : 0 ≤ (k:ℝ)*e := by positivity
  have one : 0 ≤ 1-e := by nlinarith
  have shape : (k:ℝ)*(1+e)^2 < ((k:ℝ)+1)*(1-e)^2 := by nlinarith [sq_nonneg e]
  have cm : ((k:ℝ)+1)*((d.choose (k-1):ℝ)*d.choose (k+1)) ≤ (k:ℝ)*(d.choose k:ℝ)^2 := by
    exact_mod_cast choose_margin d k hk
  have cp : 0 < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
  have product : (lo:ℝ)*hi ≤ ((d.choose (k-1):ℝ)*d.choose (k+1))*(1+e)^2 := by
    simpa only [sq, mul_mul_mul_comm] using
      (mul_le_mul left right (Nat.cast_nonneg hi) (show 0 ≤ (d.choose (k-1):ℝ)*(1+e) by positivity))
  have sqmid : ((d.choose k:ℝ)*(1-e))^2 ≤ (mid:ℝ)^2 :=
    pow_le_pow_left₀ (mul_nonneg cp.le one) center 2
  have full : ((k:ℝ)+1)*((lo:ℝ)*hi) < ((k:ℝ)+1)*(mid:ℝ)^2 := calc
    _ ≤ ((k:ℝ)+1)*(((d.choose (k-1):ℝ)*d.choose (k+1))*(1+e)^2) :=
      mul_le_mul_of_nonneg_left product kp.le
    _ ≤ ((k:ℝ)*(d.choose k:ℝ)^2)*(1+e)^2 := by
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right cm (sq_nonneg _)
    _ < ((k:ℝ)+1)*((d.choose k:ℝ)*(1-e))^2 := by
      calc
        _ = ((k:ℝ)*(1+e)^2)*(d.choose k:ℝ)^2 := by ring
        _ < (((k:ℝ)+1)*(1-e)^2)*(d.choose k:ℝ)^2 := mul_lt_mul_of_pos_right shape (sq_pos_of_pos cp)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sqmid kp.le
  exact_mod_cast (lt_of_mul_lt_mul_left full kp.le)

noncomputable def shellError (d k : ℕ) : ℝ := 5000*((k:ℝ)+1)^2 / d

theorem error_budget (d k : ℕ) (large : 100000*(k+1)^3 ≤ d) :
    20*((k:ℝ)+1)*shellError d k ≤ 1 := by
  have big : (100000:ℝ)*((k:ℝ)+1)^3 ≤ (d:ℝ) := by exact_mod_cast large
  have dp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) big
  unfold shellError
  rw [←mul_div_assoc, div_le_iff₀ dp,one_mul]
  nlinarith only [big]

/-- A uniform, explicit cubic threshold for strict log-concavity from
the relative estimates for the three shells centered at k. -/
theorem strict_shell (d k lo mid hi : ℕ) (hk : 1 ≤ k) (large : 100000*(k+1)^3 ≤ d)
    (left : (lo:ℝ) ≤ d.choose (k-1)*(1+shellError d k : ℝ))
    (right : (hi:ℝ) ≤ d.choose (k+1)*(1+shellError d k : ℝ))
    (center : d.choose k * (1-shellError d k : ℝ) ≤ mid) : lo*hi < mid^2 := by
  have ksmall : k ≤ d := by nlinarith [Nat.zero_le (k*k),Nat.zero_le (k*k*k)]
  have he : 0 ≤ shellError d k := by unfold shellError;positivity
  have bud := error_budget d k large
  exact close_margin d k lo mid hi hk ksmall _ he
    (by nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) he]) left right center

end AssociaSparse
#print axioms AssociaSparse.strict_shell
