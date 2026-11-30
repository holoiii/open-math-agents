import algebra.curvature.Tail

namespace NearFan.Series
open Finset PowerSeries
open scoped PowerSeries
abbrev PS := PowerSeries ℚ
noncomputable def J (p : ℕ) : PS := (PowerSeries.invOneSubPow ℚ p).val
noncomputable def I (p : ℕ) : PS := (1-2*X)*J (p+1)
noncomputable def E (p : ℕ) : PS := PowerSeries.mk fun i => if p ≤ i then ((i:ℚ)/p-1)*g p i else 0
noncomputable def U (p : ℕ) : PS := PowerSeries.mk fun i => if p ≤ i then (1+(i:ℚ)/p)*g p i else 0
noncomputable def D (p : ℕ) (f : PS) : PS := (1-X)*PowerSeries.derivative ℚ f - C (p:ℚ)*f

theorem J_coeff (p k : ℕ) : coeff k (J p) = g p k := by
  cases p with
  | zero => cases k <;> simp [J,g,invOneSubPow_zero]
  | succ p =>
    rw [J,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk,g,Nat.multichoose_eq,
      show p.succ+k-1 = p+k by omega]
    norm_cast
    exact Nat.choose_symm_of_eq_add rfl

theorem J_add (p q : ℕ) : J (p+q)=J p*J q := by simp [J,invOneSubPow_add]
theorem J_shift (p e : ℕ) : (1-X)^e*J (p+e)=J p := one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ p e

theorem D_coeff (p k : ℕ) (f : PS) : coeff k (D p f) = ((k:ℚ)+1)*coeff (k+1) f - ((p:ℚ)+k)*coeff k f := by
  simp only [D,sub_mul,one_mul,map_sub,coeff_C_mul,coeff_derivative]
  cases k with
  | zero => simp
  | succ k =>
    rw [show (X:PS)*derivative ℚ f=X^1*derivative ℚ f by ring,
      coeff_X_pow_mul,coeff_derivative]
    push_cast
    ring

theorem D_add (p : ℕ) (f h : PS) : D p (f+h) = D p f+D p h := by simp [D,mul_add]; ring
theorem D_sub (p : ℕ) (f h : PS) : D p (f-h) = D p f-D p h := by simp [D,mul_sub]; ring
theorem D_prod (p q : ℕ) (f h : PS) : D (p+q) (f*h) = D p f*h+f*D q h := by
  simp [D,Derivation.leibniz,smul_eq_mul]; ring

theorem D2_prod (p q : ℕ) (f h : PS) : D (p+q+1) (D (p+q) (f*h)) =
    D (p+1) (D p f)*h+2*D p f*D q h+f*D (q+1) (D q h) := by
  rw [D_prod,D_add,show p+q+1=(p+1)+q by omega,D_prod,
    show p+1+q=p+(q+1) by omega,D_prod]
  ring

theorem D_J (p : ℕ) : D p (J p)=0 := by
  ext k
  rw [D_coeff,J_coeff,J_coeff,map_zero]
  by_cases hp : p=0
  · subst p; cases k <;> simp [g]
  · linarith [g_step p k (by omega)]

theorem D_E (p : ℕ) (hp : 0<p) : D p (E p) = U p := by
  ext k
  rw [D_coeff]
  simp only [E,U,coeff_mk,Nat.cast_add,Nat.cast_one]
  have h0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  by_cases h : p ≤ k
  · simp only [if_pos h,if_pos (show p ≤ k+1 by omega)]
    field_simp [h0]
    linear_combination ((k:ℚ)+1-p)*g_step p k hp
  · by_cases e : p=k+1
    · subst p; simp [h,show ((k:ℚ)+1)≠0 by positivity]
    · simp [h,show ¬p ≤ k+1 by omega]

theorem D_U (p : ℕ) (hp : 0<p) : D (p+1) (U p) = monomial (p-1) (2*p*g p p) := by
  ext k
  rw [D_coeff,coeff_monomial]
  simp only [U,coeff_mk,Nat.cast_add,Nat.cast_one]
  have h0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  by_cases h : p ≤ k
  · simp only [if_pos h,if_pos (show p ≤ k+1 by omega),if_neg (show k≠p-1 by omega)]
    field_simp [h0]
    linear_combination ((p:ℚ)+k+1)*g_step p k hp
  · by_cases e : p=k+1
    · subst p; simp [h,show ((k:ℚ)+1)≠0 by positivity]; ring
    · simp [h,show ¬p ≤ k+1 by omega,show k≠p-1 by omega]

end NearFan.Series
