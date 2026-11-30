import algebra.Edge
import algebra.curvature.Coefficient
import algebra.curvature.Basis

namespace NearFan.Series
open Finset PowerSeries
open scoped PowerSeries

noncomputable def fan (v : ℕ) : PS := PowerSeries.mk (fun k => (F v k:ℚ))
noncomputable def near (v j : ℕ) : PS :=
    X*fan v + (1+X-2*X^2)*fan (v-1) - X*(1-X)*(fan j*fan (v-j))
noncomputable def ideal (p q : ℕ) : PS :=
    X*I (p+q+2)+(1+X-2*X^2)*I (p+q+1)-X*(1-X)*(I p*I q)

@[simp] theorem fan_coeff (v k : ℕ) : coeff k (fan v)=(F v k:ℚ) := coeff_mk _ _

theorem I_coeff (p k : ℕ) (hp : 0<p) : coeff k (I p) = (1-(k:ℚ)/p)*g p k := by
  have js := J_shift p 1
  simp only [pow_one] at js
  have e : I p = J p-X^1*J (p+1) := by unfold I; rw [←js]; ring
  rw [e,←coeffZ_nat]; simp only [coeffZ_sub,coeffZ_shift,coeffZ_J,Nat.cast_one,gZ_nat]
  have h := AssociaCurvature.g_cross hp k
  field_simp [show (p:ℚ)≠0 by exact_mod_cast hp.ne']
  linear_combination -h

theorem fan_split (p : ℕ) (hp : 0<p) : fan (p+2)=I p+E p := by
  ext k
  rw [fan_coeff,F_row hp k,map_add,I_coeff p k hp,E,coeff_mk]
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp
  by_cases h : p ≤ k
  · have h' : (1:ℚ)≤k/p := (le_div_iff₀ hp0).2 (by exact_mod_cast (by simpa using h : 1*p≤k))
    rw [if_pos h,max_eq_left (by linarith)]; ring
  · have h' : (k:ℚ)/p ≤ 1 := (div_le_iff₀ hp0).2 (by simpa using (show (k:ℚ)≤p by exact_mod_cast (by omega : k≤p)))
    rw [if_neg h,max_eq_right (by linarith)]; ring

theorem fan_conv (v j k : ℕ) : coeff k (fan j*fan (v-j))=(P v j k:ℚ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, P]
  push_cast
  simp only [fan_coeff]

private theorem sh_coeff (a : ℕ → ℤ) (f : PS) (hf : ∀ i,coeff i f=(a i:ℚ)) (l k : ℕ) :
    coeff k (X^l*f)=(shift a l k:ℚ) := by
  rw [coeff_X_pow_mul',shift]; split_ifs <;> simp [hf]

theorem near_coeff (n j k : ℕ) : coeff k (near n j)=(N n j k:ℚ) := by
  have e : near n j=X^1*fan n+fan (n-1)+X^1*fan (n-1)-C 2*(X^2*fan (n-1))-
      X^1*(fan j*fan (n-j))+X^2*(fan j*fan (n-j)) := by
    unfold near; rw [map_ofNat (C (R:=ℚ)) 2]; ring
  rw [e]
  simp only [map_add,map_sub,coeff_C_mul,sh_coeff (F _) (fan _) (fan_coeff _),
    sh_coeff (P _ _) _ (fan_conv _ _),fan_coeff,N,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]

end NearFan.Series
