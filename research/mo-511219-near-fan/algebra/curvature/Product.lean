import algebra.curvature.Series

namespace NearFan.Series
open Finset PowerSeries
open scoped PowerSeries

theorem D_neg (p : ℕ) (f : PS) : D p (-f) = -D p f := by simp [D]; ring

theorem D_I (p : ℕ) : D p (I p) = -J (p+1) := by
  have h := D_J (p+1)
  unfold D at h
  have d2 : derivative ℚ (2:PS) = 0 := (derivative ℚ).map_natCast 2
  unfold D I
  simp [Derivation.leibniz,smul_eq_mul,d2] at h ⊢
  linear_combination (1-2*X) * h

theorem D_xy : D 1 (X*(1-X))=(1-X)*(1-3*X) := by
  simp [D, Derivation.leibniz,smul_eq_mul]; ring

theorem D2_xy : D 2 (D 1 (X*(1-X)))= -6*(1-X)*(1-2*X) := by
  have d3 : derivative ℚ (3:PS) = 0 := (derivative ℚ).map_natCast 3
  have c2 : C (R:=ℚ) 2 = (2:PS) := map_ofNat _ 2
  rw [D_xy]; simp [D, Derivation.leibniz,smul_eq_mul,d3,c2]; ring

private theorem mono_X (p : ℕ) (s : ℚ) (hp : 0<p) : (X:PS)*monomial (p-1) s = C s*X^p := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  ext k
  cases k with
  | zero => simp
  | succ k =>
    rw [show (X:PS)*monomial (p+1-1) s=X^1*monomial (p+1-1) s by ring,coeff_X_pow_mul,coeff_monomial,coeff_C_mul_X_pow]
    simp

/-- Second derivative of one truncation tail multiplied by the other untruncated factor. -/
theorem atom_series (p q : ℕ) (hp : 0<p) :
    D (p+q+2) (D (p+q+1) ((X*(1-X))*(E p * I q))) =
      2*((C ((p:ℚ)*g p p)*X^p)*(1-2*X)*J q +
        (U p*(1-6*X+6*X^2)-E p*(4-15*X+12*X^2))*J q) := by
  rw [show p+q+2=1+(p+q)+1 by omega,show p+q+1=1+(p+q) by omega,D2_prod,D2_prod,D_prod]
  rw [D2_xy,D_xy,D_E p hp,D_U p hp,D_I,D_neg,D_J,neg_zero]
  have hz := J_shift q 1
  simp only [pow_one] at hz
  have hm := mono_X p (2*p*g p p) hp
  nth_rewrite 2 [show (2:ℚ)*p*g p p=2*((p:ℚ)*g p p) by ring] at hm
  rw [map_mul (C (R:=ℚ))] at hm
  unfold I
  rw [←hz]
  have eq : C (R:=ℚ) 2 = (2:PS) := map_ofNat _ 2
  rw [eq] at hm
  linear_combination (1-X) * (1-2*X) * J (q+1) * hm

end NearFan.Series
