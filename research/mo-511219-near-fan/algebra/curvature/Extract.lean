import algebra.curvature.Product
import algebra.curvature.Coefficient
import algebra.curvature.Boundary

namespace NearFan.Series
open Finset PowerSeries
open scoped PowerSeries
open AssociaCurvature

noncomputable def term (c : ℚ) (j : ℕ) (f : PS) : PS := C c*(X^j*f)
@[simp] theorem term_coeff (z : ℤ) (c : ℚ) (j : ℕ) (f : PS) : coeffZ z (term c j f)=c*coeffZ (z-j) f := by simp [term]

theorem atom_raw (p q k : ℕ) (hp : 0<p) (hq : 0<q) :
    coeff k (D (p+q+2) (D (p+q+1) ((X*(1-X))*(E p*I q)))) =
      2*tailRaw p q k (tail p q k) (tail p q (k-1)) (tail p q (k-2))
        (w p q k p) (w p q (k-1) p) (w p q (k-2) p) := by
  rw [←coeffZ_nat,atom_series p q hp]
  let Z := (p:ℚ)*g p p
  have eq : 2 * (C Z*X^p*(1-2*X)*J q+
      (U p*(1-6*X+6*X^2)-E p*(4-15*X+12*X^2))*J q) =
        term (2*Z) p (J q) - term (4*Z) (p+1) (J q)+
        term 2 0 (U p*J q)-term 12 1 (U p*J q)+term 12 2 (U p*J q)-
        term 8 0 (E p*J q)+term 30 1 (E p*J q)-term 24 2 (E p*J q) := by
    simp only [term,map_mul,pow_succ',pow_zero,one_mul,map_ofNat]
    norm_cast
    ring
  rw [eq]
  simp only [coeffZ_sub,coeffZ_add,term_coeff,coeffZ_J,coeffEJ,coeffUJ,
    Nat.cast_add,Nat.cast_zero,Int.sub_zero,Nat.cast_one,Nat.cast_ofNat]
  have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hS : ((p:ℚ)+q) ≠ 0 := by positivity
  have m0 := tail_moment p q (k:ℤ) hp hq
  have m1 := tail_moment p q ((k:ℤ)-1) hp hq
  have m2 := tail_moment p q ((k:ℤ)-2) hp hq
  push_cast at m0 m1 m2
  unfold tailRaw
  dsimp only [Z]
  rw [show (k:ℤ)-(p+1)=k-1-p by omega]
  simp only [w] at *
  field_simp
  linear_combination -6*m0 + 18*m1 - 12*m2

end NearFan.Series
