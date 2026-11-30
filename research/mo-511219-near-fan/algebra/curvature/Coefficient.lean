import algebra.curvature.Series

namespace NearFan.Series
open Finset PowerSeries
open scoped PowerSeries

noncomputable def coeffZ (z : ℤ) (f : PS) : ℚ := if z < 0 then 0 else coeff z.toNat f
@[simp] theorem coeffZ_nat (k : ℕ) (f : PS) : coeffZ k f=coeff k f := by simp [coeffZ]
@[simp] theorem coeffZ_add (z : ℤ) (f h : PS) : coeffZ z (f+h) = coeffZ z f+coeffZ z h := by
  by_cases hz:z<0 <;> simp [coeffZ,hz]
@[simp] theorem coeffZ_sub (z : ℤ) (f h : PS) : coeffZ z (f-h) = coeffZ z f-coeffZ z h := by
  by_cases hz:z<0 <;> simp [coeffZ,hz]
@[simp] theorem coeffZ_C (z : ℤ) (c : ℚ) (f : PS) : coeffZ z (C c*f) = c*coeffZ z f := by
  by_cases hz:z<0 <;> simp [coeffZ,hz,coeff_C_mul]
@[simp] theorem coeffZ_shift (z : ℤ) (a : ℕ) (f : PS) : coeffZ z (X^a*f) = coeffZ (z-a) f := by
  by_cases hz:z<0
  · simp [coeffZ,hz,show z-(a:ℤ)<0 by omega]
  · lift z to ℕ using (by omega : 0≤z)
    rw [coeffZ_nat,coeff_X_pow_mul']
    by_cases ha : a≤z
    · simp [ha,coeffZ,show ¬ (z:ℤ)-a<0 by omega]
    · simp [ha,coeffZ,show (z:ℤ)-a<0 by omega]
@[simp] theorem coeffZ_J (z : ℤ) (p : ℕ) : coeffZ z (J p) = gZ p z := by
  simp [coeffZ,gZ,J_coeff]

private theorem reindex {f : ℕ → ℚ} {p k : ℕ} (hz : ∀ i, k < i → f i=0) :
    ∑ i ∈ range (k+1), (if p ≤ i then f i else 0) = ∑ r ∈ range (k+1),f (p+r) := by
  calc
    _ = ∑ i ∈ range (p+(k+1)), (if p ≤ i then f i else 0) := by
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range,not_lt] at hi
      simp [hz i (by omega)]
    _ = _ := by
      rw [sum_range_add]
      have h0 : (∑ i ∈ range p, (if p ≤ i then f i else 0))=0 := by
        apply sum_eq_zero
        intro i hi
        simp [not_le.mpr (mem_range.mp hi)]
      simp [h0]

private theorem weighted_coeff (p q : ℕ) (z : ℤ) (v : ℕ → ℚ) :
    coeffZ z ((PowerSeries.mk fun i => if p ≤ i then v i*g p i else 0)*J q) =
      ∑ r ∈ range (z.toNat+1),v (p+r)* w p q z (p+r) := by
  by_cases hz : z<0
  · rw [coeffZ,if_pos hz]; symm; apply sum_eq_zero; intro i _; rw [w_vanish (show z < ↑(p+i) by omega),mul_zero]
  · lift z to ℕ using (by omega : 0≤z)
    rw [coeffZ_nat,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk,J_coeff,Int.toNat_natCast]
    rw [← reindex (p:=p) (k:=z) (f:=fun i => v i*w p q z i) (fun i hi => by simp [w_vanish (show (z:ℤ) < i by exact_mod_cast hi)])]
    apply sum_congr rfl
    intro i hi
    have hip : i≤z := by simpa only [mem_range,Nat.lt_add_one_iff] using hi
    have hzi : (z:ℤ)-i=(z-i:ℕ) := by omega
    have hgz : gZ q ((z:ℤ)-i)=g q (z-i) := by rw [hzi,gZ_nat]
    split_ifs <;> simp [w,hgz,mul_assoc]

theorem coeffEJ (p q : ℕ) (z : ℤ) : coeffZ z (E p * J q) = tailMoment p q z / p-tail p q z := by
  unfold E
  rw [weighted_coeff]
  unfold tailMoment tail
  simp only [sub_mul,one_mul,sum_sub_distrib]
  congr 1
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem coeffUJ (p q : ℕ) (z : ℤ) : coeffZ z (U p * J q) = tail p q z + tailMoment p q z /p := by
  unfold U
  rw [weighted_coeff]
  unfold tailMoment tail
  simp only [add_mul,one_mul,sum_add_distrib]
  congr 1
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  ring

end NearFan.Series
