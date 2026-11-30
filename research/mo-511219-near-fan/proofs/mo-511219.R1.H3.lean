import OMAReductions.R_mo_511219_R1
import Mathlib

/-! Log-concavity of the ballot coefficients for a fan and its one-flip correction.

Sudharsan Rajendiran gives the fan coefficients in the original question. For
the single-flip correction, we normalize the shell sizes by the multiset
coefficients, express their second difference using two disjoint tails of a
binomial convolution, and bound its endpoint terms. The first and last shells
and flips adjacent to the end of the fan are handled directly.

Source: https://mathoverflow.net/questions/511219 -/


section
namespace NearFan
open Finset

/-- Negative binomial row, with its usual stars-and-bars convention. -/
def g (s k : ℕ) : ℚ := Nat.multichoose s k

/-- Extend the negative binomial row by zero for negative subscripts. -/
def gZ (s : ℕ) (k : ℤ) : ℚ := if k < 0 then 0 else g s k.toNat

@[simp] theorem gZ_nat (s k : ℕ) : gZ s k = g s k := by simp [gZ]
@[simp] theorem g_zero (s : ℕ) : g s 0 = 1 := by simp [g]
theorem g_step (s k : ℕ) (hs : 0<s) : ((k:ℚ)+1) * g s (k+1) = ((s:ℚ)+k)*g s k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have h := Nat.add_one_mul_choose_eq (s+k) k
  simp only [g,Nat.multichoose_eq]
  rw [show s.succ+(k+1)-1 = s+k+1 by omega,show s.succ+k-1 = s+k by omega]
  push_cast
  have hh : (((s+k+1:ℕ):ℚ))*((s+k).choose k:ℚ) = (((s+k+1).choose (k+1):ℕ):ℚ)*((k:ℚ)+1) := by exact_mod_cast h
  push_cast at hh
  linarith

theorem gZ_step (s : ℕ) (k : ℤ) (hs : 0<s) : ((k:ℚ)+1)*gZ s (k+1) = ((s:ℚ)+k)*gZ s k := by
  by_cases hk : 0≤k
  · lift k to ℕ using hk
    have h₁ : ¬ ((k:ℤ)+1<0) := by omega
    simpa [gZ,h₁, show ¬(k:ℤ)<0 by omega] using g_step s k hs
  · by_cases hx : k= -1
    · subst k; norm_num [gZ]
    · have h : k+1<0 := by omega
      simp [gZ,h,show k<0 by omega]

/-- Product of the two rows on the k-th antidiagonal, zero beyond its end. -/
def w (p q : ℕ) (k : ℤ) (i : ℕ) : ℚ := g p i * gZ q (k-i)

def tail (p q : ℕ) (k : ℤ) : ℚ := ∑ r ∈ Finset.range (k.toNat+1), w p q k (p+r)

def tailMoment (p q : ℕ) (k : ℤ) : ℚ := ∑ r ∈ Finset.range (k.toNat+1), ((p+r:ℕ):ℚ)*w p q k (p+r)

end NearFan
end

section
namespace NearFan
open Finset

def F (v k : ℕ) : ℤ :=
    if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
      (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0
def shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0
def P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)
def N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k

end NearFan
end

section
namespace NearFan
open Finset

private theorem ballot_denom {p k : ℕ} (hp : 0<p) :
    p ∣ (p-k)*(p+k-1).choose k := by
  rw [Nat.sub_mul]
  apply Nat.dvd_sub (Nat.dvd_mul_right ..)
  cases k with
  | zero => simp
  | succ k =>
    have h := Nat.choose_succ_right_eq (p+k) k
    rw [show p+k-k=p by omega] at h
    refine ⟨(p+k).choose k,?_⟩
    rw [show p+(k+1)-1=p+k by omega]
    simpa [Nat.mul_comm] using h

/-- Denominator-free integer formula, including the zero tail. -/
theorem F_scaled {p : ℕ} (hp : 0<p) (k : ℕ) :
    (p:ℤ)*F (p+2) k = (((p-k)*(p+k-1).choose k : ℕ):ℤ) := by
  simp only [F, if_neg (show ¬p+2 ≤ 2 by omega),show p+2-2=p by omega,
    show p+2-3=p-1 by omega]
  by_cases hk : k ≤ p-1
  · simp only [if_pos hk]
    rw [show p-1+k=p+k-1 by omega]
    exact_mod_cast Nat.mul_div_cancel' (ballot_denom hp (k:=k))
  · have h0 : p-k=0 := by omega
    simp [hk,h0]

/-- The fan row is the negative-binomial row multiplied by a truncated
affine factor, including all terms beyond its support. -/
theorem F_row {p : ℕ} (hp : 0<p) (k : ℕ) :
    (F (p+2) k : ℚ)=max 0 (1-(k:ℚ)/p) * g p k := by
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have eq : (p:ℚ)*(F (p+2) k : ℚ)=((p-k:ℕ):ℚ)*g p k := by
    simp only [g,Nat.multichoose_eq]
    exact_mod_cast F_scaled hp k
  by_cases h : k ≤ p
  · have hh : (k:ℚ) ≤ p := by exact_mod_cast h
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one pp).mpr hh))]
    rw [Nat.cast_sub h] at eq
    apply (mul_left_cancel₀ (ne_of_gt pp))
    calc
      (p:ℚ)*(F (p+2) k : ℚ) = ((p:ℚ)-k)*g p k := eq
      _ = _ := by field_simp
  · have hh : (p:ℚ) ≤ k := by exact_mod_cast (Nat.le_of_not_ge h)
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div pp).mpr hh)),zero_mul]
    rw [show p-k=0 by omega] at eq
    simpa [ne_of_gt pp] using eq

theorem F_nonnegative (v k : ℕ) : 0 ≤ F v k := by
  unfold F; split_ifs <;> positivity

private theorem row_lc {p : ℕ} (hp : 0<p) (k : ℕ) :
    g p k * g p (k+2) ≤ (g p (k+1))^2 := by
  have eq := g_step p k hp
  have step := g_step p (k+1) hp
  push_cast at step
  have pp : 0 < (p:ℚ) := by exact_mod_cast hp
  have h1 : 0 < ((k:ℚ)+2)*((p:ℚ)+k) := by positivity
  apply le_of_mul_le_mul_left (a:=((k:ℚ)+2)*((p:ℚ)+k)) _ h1
  calc
    _ = (((k:ℚ)+1)*((p:ℚ)+k+1))*(g p (k+1))^2 := by
      linear_combination -(g p (k+2))*((k:ℚ)+2)*eq + (g p (k+1))*((k:ℚ)+1)*step
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have one : 1 ≤ (p:ℚ) := by exact_mod_cast hp
      nlinarith

/-- All fan rows are log-concave, including terminal comparisons with zero. -/
theorem fan_lc {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    F n (k-1)*F n (k+1) ≤ F n k ^ 2 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hp : 0<p := by omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  by_cases near : t+2 ≤ p
  · have H (i : ℕ) (h : i≤p) : (p:ℚ)*(F (p+2) i : ℚ)=((p:ℚ)-i)*g p i := by
      have eq : (p:ℚ)*(F (p+2) i : ℚ)=((p-i:ℕ):ℚ)*g p i := by
        simp only [g,Nat.multichoose_eq]
        exact_mod_cast F_scaled hp i
      rwa [Nat.cast_sub h] at eq
    have ll := H t (by omega)
    have mm := H (t+1) (by omega)
    have rr := H (t+2) near
    push_cast at mm rr
    have pg : (0:ℚ)<p := by exact_mod_cast hp
    have rpos : 0≤g p t * g p (t+2) := by unfold g; positivity
    have lc := row_lc hp t
    suffices z : (F (p+2) t : ℚ)*F (p+2) (t+2) ≤ (F (p+2) (t+1) : ℚ)^2 by exact_mod_cast z
    apply le_of_mul_le_mul_left (a:=(p:ℚ)^2) _ (by positivity)
    calc
      _ = ((p:ℚ) - t)*((p:ℚ)-(t+2))*(g p t*g p (t+2)) := by
        calc
          _ = ((p:ℚ)*F (p+2) t)*((p:ℚ)*F (p+2) (t+2)) := by ring
          _ = _ := by rw [ll,rr]; ring
      _ ≤ ((p:ℚ)-(t+1))^2*(g p (t+1))^2 := by
        exact mul_le_mul (by nlinarith) lc rpos (sq_nonneg _)
      _ = _ := by rw [← mul_pow]; rw [← mm]; ring
  · have zz : F (p+2) (t+2)=0 := by
      unfold F
      simp [show ¬p+2≤2 by omega,show ¬t+2≤p-1 by omega]
    rw [show t+1+1=t+2 by omega,zz,mul_zero]
    exact sq_nonneg _

end NearFan
end

section
namespace NearFan
open Finset

theorem w_vanish {p q i : ℕ} {k : ℤ} (h : k < i) : w p q k i = 0 := by
  simp [w,gZ,show k-(i:ℤ)<0 by omega]

private theorem horizontal (p q : ℕ) (k : ℤ) (i : ℕ) (hp : 0<p) (hq : 0<q) :
    ((i:ℚ)+1)*((q:ℚ)+k-(i+1))*w p q k (i+1) = ((p:ℚ)+i)*(k-i)*w p q k i := by
  have h₁ := g_step p i hp
  have h₂ := gZ_step q (k - (i+1:ℕ)) hq
  rw [show k-(↑(i+1):ℤ)+1=k-i by omega] at h₂
  push_cast at h₂
  unfold w
  calc
    _ = (((i:ℚ)+1)*g p (i+1)) * (((q:ℚ)+k-(i+1))*gZ q (k-(i+1:ℕ))) := by ring
    _ = (((p:ℚ)+i)*g p i) * ((k-i)*gZ q (k-i)) := by rw [h₁]; congr 1; push_cast; linear_combination -h₂
    _ = _ := by ring

private theorem telescope (f : ℕ → ℚ) (n : ℕ) : ∑ r ∈ range n,(f (r+1)-f r) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem tail_moment (p q : ℕ) (k : ℤ) (hp : 0<p) (hq : 0<q) :
    ((p:ℚ)+q)*tailMoment p q k = (p:ℚ)*k*tail p q k + p*(q+k-p)*w p q k p := by
  let f (r : ℕ) := ((p+r:ℕ):ℚ)*((q:ℚ)+k-(p+r))*w p q k (p+r)
  have hf (r : ℕ) : f (r+1)-f r = ((p:ℚ)*k-(p+q)*(p+r))*w p q k (p+r) := by
    dsimp only [f]
    rw [←Nat.add_assoc]
    push_cast
    have h := horizontal p q k (p+r) hp hq
    push_cast at h
    linear_combination h
  have ht := telescope f (k.toNat+1)
  simp_rw [hf] at ht
  have hz : w p q k (p+(k.toNat+1))=0 := w_vanish (by omega)
  simp [f,hz] at ht
  unfold tailMoment tail
  simp only [←mul_sum, sub_mul,Finset.sum_sub_distrib] at ht
  rw [mul_sum, mul_sum]
  calc
    _ = ∑ r ∈ range (k.toNat+1), ((p:ℚ)+q)*(p+r)*w p q k (p+r) := by apply sum_congr rfl; intro r hr; push_cast; ring
    _ = _ := by simp only [←mul_sum] at *; linarith

private theorem vertical (p q : ℕ) (k : ℤ) (i : ℕ) (hp : 0<p) (hq : 0<q) :
    ((p:ℚ)+q+k-1)*w p q (k-1) i = ((i:ℚ)+1)*w p q k (i+1)+(k-i)*w p q k i := by
  have h₁ := g_step p i hp
  have h₂ := gZ_step q (k-1-i) hq
  rw [show k-1-i+1=k-i by omega] at h₂
  push_cast at h₂
  unfold w
  rw [show k-↑(i+1:ℕ)=k-1-i by omega]
  linear_combination -(gZ q (k-1-i))*h₁ - (g p i)*h₂

private theorem tail_cap (p q : ℕ) (k : ℤ) (n : ℕ) (h : k.toNat+1≤n) :
    tail p q k = ∑ r ∈ range n,w p q k (p+r) := by
  unfold tail
  apply sum_subset (range_mono h)
  intro r _ hr
  apply w_vanish
  simp only [mem_range,not_lt] at hr
  omega

theorem tail_step (p q : ℕ) (k : ℤ) (hp : 0<p) (hq : 0<q) :
    ((p:ℚ)+q+k-1)*tail p q (k-1) = k*tail p q k - p*w p q k p := by
  let f (r : ℕ) := ((p+r:ℕ):ℚ)*w p q k (p+r)
  have hf (r : ℕ) : f (r+1)-f r = ((p:ℚ)+q+k-1)*w p q (k-1) (p+r)-k*w p q k (p+r) := by
    dsimp only [f]
    rw [←Nat.add_assoc]
    push_cast
    have h := vertical p q k (p+r) hp hq
    push_cast at h
    linear_combination -h
  have ht := telescope f (k.toNat+1)
  simp_rw [hf] at ht
  have hz : w p q k (p+(k.toNat+1))=0 := w_vanish (by omega)
  simp [f,hz] at ht
  rw [tail_cap p q (k-1) (k.toNat+1) (by omega),tail]
  simp only [←mul_sum] at ht
  linarith

end NearFan
end

section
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
end

section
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
end

section
namespace AssociaCurvature

open NearFan

private theorem basis_pos {s : ℕ} (hs : 0 < s) (k : ℕ) : 0 < g s k := by
  simp only [g, Nat.multichoose_eq]
  exact_mod_cast Nat.choose_pos (by omega : k ≤ s+k-1)

/-- Coefficient of the second normalized curvature operator. -/
def curv (s k A B C : ℚ) : ℚ :=
  (k+1)*(k+2)*C-2*(k+1)*(s+k+1)*B+(s+k)*(s+k+1)*A

theorem normalized_curv {s : ℕ} (hs : 0 < s) (k : ℕ) (A B C : ℚ) :
    curv s k A B C =
      ((s:ℚ)+k)*(s+k+1)*g s k*(C/g s (k+2)-2*B/g s (k+1)+A/g s k) := by
  have e := g_step s k hs
  have f := g_step s (k+1) hs
  push_cast at e f
  have h1 : g s (k+1) = ((s:ℚ)+k)*g s k / (k+1) := (eq_div_iff (by positivity)).2 (by linarith)
  have h2 : g s (k+2) = ((s:ℚ)+k+1)*g s (k+1) / (k+2) := (eq_div_iff (by positivity)).2 (by linarith)
  rw [h2,h1]
  unfold curv
  have hs' : (0:ℚ)<s := by exact_mod_cast hs
  have hg := basis_pos hs k
  field_simp

/-- A nonpositive normalized curvature implies ordinary log-concavity. -/
theorem lc_of_curv {s k A B C : ℚ} (hs : 1 ≤ s) (hk : 0 ≤ k)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (h : curv s k A B C ≤ 0) :
    A*C ≤ B^2 := by
  let X := (k+1)*(k+2)*C
  let Y := (s+k)*(s+k+1)*A
  let Z := (k+1)*(s+k+1)*B
  have x : 0 ≤ X := by dsimp [X]; positivity
  have y : 0 ≤ Y := by dsimp [Y]; positivity
  have h' : X+Y ≤ 2*Z := by unfold curv at h; dsimp [X,Y,Z]; linarith
  have sq : (X+Y)^2 ≤ (2*Z)^2 := pow_le_pow_left₀ (by positivity) h' 2
  have hmul : ((k+1)*(s+k+1))^2 * (A*C) ≤ ((k+1)*(s+k+1))^2 * B^2 := by
    have hsm : 0 ≤ s-1 := by linarith
    have pos : 0 ≤ (k+1)*(s+k+1)*(s-1)*A*C := by positivity
    dsimp [X,Y,Z] at sq
    have diff := sq_nonneg (X-Y)
    dsimp [X,Y] at diff
    nlinarith
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- Uniform bound on the negative curvature of the two unclipped fan terms. -/
theorem baseline_bound (S k : ℕ) (hS : 4 ≤ S) (hk : k < S) :
    2*(k:ℚ)/S ≤
    ((S:ℚ)+k)*(S+k+1)*(S+k+2)/(S*(S+1)*(S+2)) - 8 + 12*(S-1)/(S+k-1) := by
  have hs : (4:ℚ) ≤ S := by exact_mod_cast hS
  have hi : (k:ℚ)+1 ≤ S := by exact_mod_cast hk
  have hden : 0 < (S:ℚ)+k-1 := by linarith
  have hSN : 0 < (S:ℚ) := by linarith
  have castk : (0:ℚ) ≤ k := by positivity
  let z : ℚ := k
  let l : ℚ := S-z-1
  have hl : 0 ≤ l := by dsimp [l,z]; linarith
  have hz : 0 ≤ z := by positivity
  have st : (S:ℚ) = z+l+1 := by dsimp [l]; ring
  have hc : 0 ≤ 4*z*(2*z+1)*(z^2-3)+30*l := by
    rcases k with _ | k
    · dsimp [z,l]; norm_num; linarith
    rcases k with _ | k
    · dsimp [z,l]; norm_num; linarith
    have hz2 : 2 ≤ z := by dsimp [z]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) k]
    have hzz : 0 ≤ z^2-3 := by nlinarith [sq_nonneg (z-2)]
    positivity
  let P := 4*z*(2*z+1)*(z^2-3)+l*(14*z^3+18*z^2+32*z+30)
       +l^2*(16*z^2+50*z+55)+l^3*(14*z+30)+5*l^4
  have hp : 0 ≤ P := by
    have h1 : 0 ≤ l*(14*z^3+18*z^2+32*z) := by positivity
    have h2 : 0 ≤ l^2*(16*z^2+50*z+55) := by positivity
    have h3 : 0 ≤ l^3*(14*z+30) := by positivity
    dsimp [P]
    nlinarith only [hc,h1,h2,h3,show 0 ≤ 5*l^4 by positivity]
  have eq : ((S:ℚ)+z)*(S+z+1)*(S+z+2)/(S*(S+1)*(S+2))-8+12*(S-1)/(S+z-1)-2*z/S =
    P / (S*(S+1)*(S+2)*(S+z-1)) := by
    have hd : (S:ℚ)+z-1 ≠ 0 := by dsimp [z]; linarith
    dsimp [P]
    field_simp
    rw [st]
    ring
  have hden' : 0 < (S:ℚ)+z-1 := by dsimp [z]; linarith
  have hval : 0 ≤ P/(S*(S+1)*(S+2)*(S+z-1)) := by positivity
  rw [←eq] at hval
  change 2*z/S ≤ _
  linarith

/-- The two endpoint defects together cost at most the common curvature margin. -/
theorem mixture_sign {P Q A H U V B C μ a b : ℚ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P+Q ≤ 1) (hμ : 0 ≤ μ)
    (hA : A ≤ -4*μ) (hH : H ≤ -4*μ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : U ≤ μ) (hv : V ≤ μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 2)
    (hB : -a ≤ B) (hC : -b ≤ C) :
    (1-P-Q)*H+(P+Q)*A-2*U*B-2*V*C ≤ 0 := by
  have h0 : 0 ≤ 1-P-Q := by linarith
  have hm := mul_le_mul_of_nonneg_left hH h0
  have hn := mul_le_mul_of_nonneg_left hA (add_nonneg hP hQ)
  have he := mul_le_mul_of_nonneg_left hB hU
  have hf := mul_le_mul_of_nonneg_left hC hV
  have H1 := mul_le_mul_of_nonneg_right hu ha
  have H2 := mul_le_mul_of_nonneg_right hv hb
  have H3 := mul_le_mul_of_nonneg_left hab hμ
  linarith

end AssociaCurvature
end

section
namespace AssociaCurvature

/-- Half the curvature correction from the tail beginning in coordinate p. -/
def tailRaw (p q k T U V W X Y : ℚ) : ℚ :=
  p*(W-2*X)+(5-3*k/(p+q))*T-3*(q+k-p)/(p+q)*W
  +(-21+9*(k-1)/(p+q))*U+9*(q+k-1-p)/(p+q)*X
  +(18-6*(k-2)/(p+q))*V-6*(q+k-2-p)/(p+q)*Y

/-- Coefficient multiplying the surviving tail mass. -/
def tailBulk (s k : ℚ) : ℚ :=
  (5-3*k/s)+(-21+9*(k-1)/s)*(k/(s+k-1))+
  (18-6*(k-2)/s)*(k*(k-1)/((s+k-2)*(s+k-1)))

/-- Boundary correction in the ordinary (nonzero denominator) case. -/
def endpoint (p q k : ℚ) : ℚ :=
  ((p+q-k-1)/(q+k-p-1))*
    (p-3+24*p*(k+q-1)/((p+q+k-2)*(p+q+k-1)))

theorem tail_decompose {p q k T U V W X Y : ℚ} (hs : p+q ≠ 0)
    (hd : p+q+k-1 ≠ 0) (he : p+q+k-2 ≠ 0) (ho : q+k-p-1 ≠ 0)
    (hu : (p+q+k-1)*U=k*T-p*W) (hv : (p+q+k-2)*V=(k-1)*U-p*X)
    (hx : (q+k-p-1)*X=(k-p)*W) (hy : (q+k-p-2)*Y=(k-p-1)*X) :
    tailRaw p q k T U V W X Y = tailBulk (p+q) k*T+endpoint p q k*W := by
  have u := (eq_div_iff hd).2 (by simpa [mul_comm] using hu : U*(p+q+k-1)=k*T-p*W)
  have v := (eq_div_iff he).2 (by simpa [mul_comm] using hv : V*(p+q+k-2)=(k-1)*U-p*X)
  have x := (eq_div_iff ho).2 (by simpa [mul_comm] using hx : X*(q+k-p-1)=(k-p)*W)
  have y : 6*(q+k-2-p)/(p+q)*Y=6*((k-p-1)*X)/(p+q) := by
    rw [show q+k-2-p=q+k-p-2 by ring]
    rw [← hy]; ring
  unfold tailRaw tailBulk endpoint
  rw [y,v,u,x]
  field_simp
  ring

theorem tail_decompose_singular {p W : ℚ} (hp : 1 ≤ p) :
    tailRaw p 1 p W 0 0 W 0 0 =
      tailBulk (p+1) p*W + ((p+1)*(2*p+3)/(2*p-1))*W := by
  have h0 : p+1 ≠ 0 := by linarith
  have h1 : p+1+p-2 ≠ 0 := by linarith
  have h2 : p+1+p-1 ≠ 0 := by linarith
  have h3 : 2*p-1 ≠ 0 := by linarith
  unfold tailRaw tailBulk
  rw [show p+1+p-2=2*p-1 by ring, show p+1+p-1=2*p by ring]
  set u := 2*p-1 with hu
  set v := p+1 with hv
  set t := 2*p with ht
  have hu0 : u ≠ 0 := by dsimp [u]; linarith
  have hv0 : v ≠ 0 := by dsimp [v]; linarith
  have ht0 : t ≠ 0 := by dsimp [t]; linarith
  field_simp [hu0,hv0,ht0] 
  subst t v u
  ring

theorem endpoint_lower {p q k : ℚ} (hp : 1 ≤ p) (_hq : 1 ≤ q) (hk : p ≤ k)
    (hr : k+1 ≤ p+q) (ho : 0 < q+k-p-1) :
    -(max 0 (3-p)) ≤ endpoint p q k := by
  have h1 : 0 ≤ (p+q-k-1)/(q+k-p-1) := div_nonneg (by linarith) ho.le
  have h2 : (p+q-k-1)/(q+k-p-1) ≤ 1 := (div_le_one ho).2 (by linarith)
  have h3 : 0 < p+q+k-2 := by linarith
  have h4 : 0 < p+q+k-1 := by linarith
  have hkq : 0 ≤ k+q-1 := by linarith
  have hp0 : 0 ≤ p := by linarith
  have h5 : 0 ≤ 24*p*(k+q-1)/((p+q+k-2)*(p+q+k-1)) :=
    div_nonneg (by positivity) (mul_nonneg h3.le h4.le)
  have h6 := mul_nonneg h1 h5
  unfold endpoint
  rcases le_total 3 p with ha | ha
  · rw [max_eq_left (by linarith : 3-p ≤ 0)]
    have h7 := mul_nonneg h1 (show 0 ≤ p-3 by linarith)
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ 3-p)]
    have h7 := mul_le_mul_of_nonpos_right h2 (show p-3 ≤ 0 by linarith)
    linarith

theorem endpoint_allowance {p q : ℕ} (hp : 0<p) (hq : 0<q) (hs : 4 ≤ p+q) :
    max 0 (3-(p:ℚ))+max 0 (3-(q:ℚ)) ≤ 2 := by
  have h1 : (1:ℚ) ≤ p := by exact_mod_cast hp
  have h2 : (1:ℚ) ≤ q := by exact_mod_cast hq
  have h3 : (4:ℚ) ≤ p+q := by exact_mod_cast hs
  cases le_total (3:ℚ) p with
  | inl h =>
    rw [max_eq_left (by linarith : 3-(p:ℚ) ≤ 0)]
    rw [zero_add]
    exact max_le (by norm_num) (by linarith)
  | inr h =>
    rw [max_eq_right (by linarith : 0 ≤ 3-(p:ℚ))]
    rcases le_total (3:ℚ) q with hq' | hq'
    · rw [max_eq_left (by linarith : 3-(q:ℚ) ≤ 0)]
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ 3-(q:ℚ))]
      linarith

end AssociaCurvature
end

section
namespace AssociaCurvature
open NearFan

private theorem g_pos {s : ℕ} (hs : 0 < s) (k : ℕ) : 0 < g s k := by
  simp only [g,Nat.multichoose_eq]
  exact_mod_cast Nat.choose_pos (by omega : k ≤ s+k-1)

theorem g_param {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (s:ℚ)*g (s+1) k = (s+k)*g s k := by
  have h := Nat.choose_mul_succ_eq (s+k-1) k
  have a : s+k-1+1=s+k := by omega
  rw [a, show s+k-k=s by omega] at h
  simp only [g,Nat.multichoose_eq]
  rw [show s+1+k-1=s+k by omega]
  exact_mod_cast (by simpa [Nat.mul_comm] using h.symm :
    s*(s+k).choose k = (s+k)*(s+k-1).choose k)

theorem g_cross {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (s:ℚ)*gZ (s+1) ((k:ℤ)-1) = k*g s k := by
  cases k with
  | zero => simp [gZ]
  | succ k =>
    rw [show ((k+1:ℕ):ℤ)-1=k by omega, gZ_nat, g_param hs k]
    simpa using (g_step s k hs).symm

def baseFactor (s k : ℚ) : ℚ :=
  (s+k)*(s+k+1)*(s+k+2)/(s*(s+1)*(s+2))-8+12*(s-1)/(s+k-1)

def idealFactor (s k : ℚ) : ℚ :=
  k/s*((s+k)*(s+k+1)/((s+1)*(s+2))+(s+k)/(s+1)+1)
  +12*(2*k*(s-1)/((s+k-1)*(s+k-2))-k/(s+k-1))

theorem tailBulk_eq {s k : ℚ} (hs : 4 ≤ s) (hk : 0 ≤ k) :
    tailBulk s k = baseFactor s k - idealFactor s k := by
  have ha : 0 < s := by linarith
  have hb : 0 < s+k-1 := by linarith
  have hc : 0 < s+k-2 := by linarith
  unfold tailBulk idealFactor baseFactor
  field_simp
  ring

theorem idealFactor_bound (s k : ℕ) (hs : 4 ≤ s) (hk : k < s) :
    2*(k:ℚ)/s ≤ idealFactor s k := by
  have sp : (4:ℚ) ≤ s := by exact_mod_cast hs
  have kp : (k:ℚ)+1 ≤ s := by exact_mod_cast hk
  by_cases h0 : k=0
  · simp [h0,idealFactor]
  have kp0 : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have sos : 0 < (s:ℚ) := by linarith
  have e : 0 < (s:ℚ)+k-1 := by linarith
  have f : 0 < (s:ℚ)+k-2 := by linarith
  have a : 1 ≤ ((s:ℚ)+k)/(s+1) := (one_le_div (by positivity)).2 (by linarith)
  have b : 0 ≤ ((s:ℚ)+k)*(s+k+1)/((s+1)*(s+2)) := by positivity
  have c : (k:ℚ)/(s+k-1) ≤ 2*k*(s-1)/((s+k-1)*(s+k-2)) := by
    apply (div_le_div_iff₀ e (mul_pos e f)).2
    have H := mul_nonneg (by positivity : 0 ≤ (k:ℚ)*((s:ℚ)+k-1)) (show 0 ≤ (s:ℚ)-k by linarith)
    linarith
  have m := mul_le_mul_of_nonneg_left (show (2:ℚ) ≤ ((s:ℚ)+k)*(s+k+1)/((s+1)*(s+2))+
      (s+k)/(s+1)+1 by linarith) (by positivity : 0 ≤ (k:ℚ)/s)
  unfold idealFactor
  rw [show 2*(k:ℚ)/s=k/s*2 by ring]
  linarith

def baseCurvature (s k : ℕ) : ℚ := -2*(g (s+3) k-8*g s k+12*g (s-1) k)
def idealCurvature (s k : ℕ) : ℚ :=
  let h : ℤ := (k:ℤ)-1
  (-2)*(gZ (s+3) h+gZ (s+2) h+gZ (s+1) h+12*(2*gZ (s-1) h-gZ s h))

theorem basis_factors (s k : ℕ) (hs : 4 ≤ s) :
    baseCurvature s k = -2 * baseFactor s k * g s k ∧
    idealCurvature s k = -2 * idealFactor s k * g s k := by
  have hsp : 0 < s := by omega
  have sp : (4:ℚ) ≤ s := by exact_mod_cast hs
  have hn : 0 < s-1 := by omega
  have hp0 : (s:ℚ) ≠ 0 := by linarith
  have hkm : 0 < (s:ℚ)+k-2 := by have := Nat.cast_nonneg (α:=ℚ) k; linarith
  have hkm1 : 0 < (s:ℚ)+k-1 := by linarith
  have hsp1 : 0 < (s:ℚ)-1 := by linarith
  have hsp2 : 0 < (s:ℚ)-2 := by linarith
  have he1 : 0 < (s:ℚ)-1+k := by linarith
  have he2 : 0 < (s:ℚ)-2+k := by linarith
  have H (a : ℕ) (ha : 0 < a) : g (a+1) k = ((a:ℚ)+k)*g a k/a :=
    (eq_div_iff (by positivity)).2 (by rw [mul_comm, g_param ha k])
  have A1 := H s hsp
  have A2 := H (s+1) (by omega)
  have A3 := H (s+2) (by omega)
  have A0 := g_param hn k
  rw [show s-1+1=s by omega] at A0
  push_cast [show 1 ≤ s by omega] at A0 A1 A2 A3
  have sm (e : ℕ) (he : 0 < e) :
    gZ (e+1) ((k:ℤ)-1) = k*g e k / (e:ℚ) :=
    (eq_div_iff (by positivity)).2 (by rw [mul_comm, g_cross he k])
  have B1 := sm s hsp
  have B2 := sm (s+1) (by omega)
  have B3 := sm (s+2) (by omega)
  have B0 := sm (s-1) hn
  rw [show s-1+1=s by omega] at B0
  have Bm := sm (s-2) (by omega)
  rw [show s-2+1=s-1 by omega] at Bm
  have Am := g_param (s:=s-2) (by omega) k
  rw [show s-2+1=s-1 by omega] at Am
  push_cast [show 1 ≤ s by omega,show 2 ≤ s by omega] at B0 Bm B1 B2 B3 Am
  have E0 : g (s-1) k = ((s:ℚ)-1)*g s k/(s-1+k) :=
    (eq_div_iff (by linarith)).2 (by linarith only [A0])
  have Em : g (s-2) k = ((s:ℚ)-2)*g (s-1) k/(s-2+k) :=
    (eq_div_iff (by linarith)).2 (by linarith only [Am])
  constructor
  · unfold baseCurvature baseFactor
    rw [A3,A2,A1,E0]
    field_simp
    ring
  · unfold idealCurvature idealFactor
    dsimp only
    rw [B3,B2,B1,B0,Bm,Em,E0,A2,A1]
    field_simp
    ring
end AssociaCurvature
end

section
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
end

section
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
end

section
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
end

section
namespace AssociaCurvature
open NearFan

def splitEndpoint (p q k : ℕ) : ℚ :=
  if k < p then 0 else if q=1 then ((p:ℚ)+1)*(2*p+3)/(2*p-1) else endpoint p q k

def tailContribution (p q : ℕ) (k : ℤ) : ℚ :=
  tailRaw p q k (tail p q k) (tail p q (k-1)) (tail p q (k-2))
    (w p q k p) (w p q (k-1) p) (w p q (k-2) p)

theorem weight_inactive (p q i : ℕ) {k : ℤ} (h : k < i) : w p q k i = 0 := by
  simp [w, gZ,show k-(i:ℤ) < 0 by omega]

theorem tail_inactive (p q : ℕ) {k : ℤ} (h : k < p) : tail p q k = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply w_vanish
  omega

theorem above_cut (p q : ℕ) (hq : 0 < q) (k : ℤ) (i : ℕ) :
    ((q:ℚ)+k-i-1)*w p q (k-1) i = ((k:ℚ)-i)*w p q k i := by
  have he := gZ_step q (k-1-i) hq
  rw [show k-1-(i:ℤ)+1=k-i by omega] at he
  push_cast at he
  unfold w
  linear_combination -g p i*he

theorem eval_tail (p q k : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : k < p+q)
    (hs : 4 ≤ p+q) :
    tailContribution p q k = tailBulk (p+q) k*tail p q k + splitEndpoint p q k*w p q k p := by
  have pc : (1:ℚ) ≤ p := by exact_mod_cast hp
  have qc : (1:ℚ) ≤ q := by exact_mod_cast hq
  have sc : (4:ℚ) ≤ p+q := by exact_mod_cast hs
  have rc : (k:ℚ)+1 ≤ p+q := by exact_mod_cast hr
  have k0 : (0:ℚ) ≤ k := by positivity
  unfold tailContribution
  by_cases hi : k < p
  · unfold tailRaw
    simp [splitEndpoint,hi,tail_inactive _ _ (show (k:ℤ) < p by omega),
      tail_inactive _ _ (show (k:ℤ)-1 < p by omega),tail_inactive _ _ (show (k:ℤ)-2 < p by omega),
      weight_inactive _ _ p (show (k:ℤ) < p by omega),weight_inactive _ _ p (show (k:ℤ)-1 < p by omega),
      weight_inactive _ _ p (show (k:ℤ)-2 < p by omega)]
  rw [splitEndpoint, if_neg hi]
  by_cases hq1 : q=1
  · subst q
    have hkp : k=p := by omega
    subst k
    have last : tail p 1 p=w p 1 p p := by
      unfold tail
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hz
        apply w_vanish
        omega
      · simp
    simp only [if_true, Int.cast_natCast, last, tail_inactive p 1 (show (p:ℤ)-1 < p by omega),
      tail_inactive p 1 (show (p:ℤ)-2 < p by omega),weight_inactive _ _ p (show (p:ℤ)-1 < p by omega),
      weight_inactive _ _ p (show (p:ℤ)-2 < p by omega),Nat.cast_one]
    exact tail_decompose_singular pc
  rw [if_neg hq1]
  push_cast
  have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have kc : (p:ℚ) ≤ k := by exact_mod_cast (show p ≤ k by omega)
  apply tail_decompose (by linarith) (by linarith) (by linarith) (by linarith)
  · simpa using tail_step p q (k:ℤ) hp hq
  · have h := tail_step p q ((k:ℤ)-1) hp hq
    rw [show (k:ℤ)-1-1=k-2 by omega] at h
    push_cast at h
    linarith only [h]
  · simpa using above_cut p q hq k p
  · have h := above_cut p q hq ((k:ℤ)-1) p
    rw [show (k:ℤ)-1-1=k-2 by omega] at h
    push_cast at h
    linarith only [h]

theorem splitEndpoint_lower (p q k : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : k < p+q) :
    -(max 0 (3-(p:ℚ))) ≤ splitEndpoint p q k := by
  have pc : (1:ℚ) ≤ p := by exact_mod_cast hp
  have qc : (1:ℚ) ≤ q := by exact_mod_cast hq
  have rc : (k:ℚ)+1 ≤ p+q := by exact_mod_cast hr
  unfold splitEndpoint
  split_ifs with h j
  · linarith [le_max_left (0:ℚ) (3-p)]
  · have hd : 0 < 2*(p:ℚ)-1 := by linarith
    have he : 0 ≤ ((p:ℚ)+1)*(2*p+3)/(2*p-1) := by positivity
    linarith [le_max_left (0:ℚ) (3-p)]
  · have hh : (p:ℚ) ≤ k := by exact_mod_cast (show p ≤ k by omega)
    have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    exact endpoint_lower pc qc hh rc (by linarith)

end AssociaCurvature
end

section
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
end

section
namespace AssociaCurvature
open NearFan

/-- The exact normalized second difference is nonpositive throughout the interior. -/
theorem full_curvature_sign (p q k : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hS : 4 ≤ p+q) (hk : k < p+q) :
    idealCurvature (p+q) k - 2*tailContribution p q k - 2*tailContribution q p k ≤ 0 := by
  let s := p+q
  let z := g s k
  have sz : 0 < z := by
    dsimp [z,g]
    rw [Nat.multichoose_eq]
    exact_mod_cast Nat.choose_pos (by dsimp [s]; omega : k ≤ s+k-1)
  have s4 : (4:ℚ) ≤ s := by exact_mod_cast hS
  have s0 : 0 < (s:ℚ) := by linarith
  have kc : (0:ℚ) ≤ k := by positivity
  let mu := (k:ℚ)*z/s
  let P := tail p q k/z
  let Q := tail q p k/z
  have e := basis_factors s k hS
  have hA := baseline_bound s k hS hk
  have hH := idealFactor_bound s k hS hk
  change 2*(k:ℚ)/s ≤ baseFactor s k at hA
  have ab : baseCurvature s k ≤ -4*mu := by
    rw [e.1]
    dsimp only [mu,z]
    have h := mul_le_mul_of_nonneg_right hA sz.le
    dsimp only [z] at h
    ring_nf at h ⊢
    linarith
  have hb : idealCurvature s k ≤ -4*mu := by
    rw [e.2]
    dsimp only [mu,z]
    have h := mul_le_mul_of_nonneg_right hH sz.le
    dsimp only [z] at h
    ring_nf at h ⊢
    linarith
  have ppos : 0 ≤ P := div_nonneg (tail_nonnegative ..) sz.le
  have qpos : 0 ≤ Q := div_nonneg (tail_nonnegative ..) sz.le
  have pq : P+Q ≤ 1 := by
    dsimp [P,Q]
    rw [←add_div]
    exact (div_le_one sz).2 (tails_disjoint _ _ _ hk)
  have bound := boundary_weight_bound p q k hp hq
  have bound' := boundary_weight_bound q p k hq hp
  rw [Nat.add_comm q p, add_comm (q:ℚ) p] at bound'
  have hkr : k < q+p := by omega
  have signs := mixture_sign ppos qpos pq (show 0 ≤ mu by dsimp [mu]; positivity) ab hb
    (mass_nonnegative p q k p) (mass_nonnegative q p k q)
    (show w p q k p ≤ mu by dsimp [mu,s,z]; push_cast; exact bound)
    (show w q p k q ≤ mu by dsimp [mu,s,z]; push_cast; exact bound')
    (le_max_left (0:ℚ) (3-p)) (le_max_left (0:ℚ) (3-q)) (endpoint_allowance hp hq hS)
    (splitEndpoint_lower p q k hp hq hk) (splitEndpoint_lower q p k hq hp hkr)
  have ep := eval_tail p q k hp hq hk hS
  have eq := eval_tail q p k hq hp hkr (by omega)
  rw [add_comm (q:ℚ) p] at eq
  change idealCurvature s k-2*tailContribution p q k-2*tailContribution q p k ≤ 0
  rw [ep,eq]
  have et : tailBulk ((p:ℚ)+q) k = baseFactor s k-idealFactor s k := by
    have t := tailBulk_eq (s:=(s:ℚ)) (k:=(k:ℚ)) s4 kc
    simpa [s] using t
  rw [et]
  have iden : (1-P-Q)*idealCurvature s k+(P+Q)*baseCurvature s k =
    idealCurvature s k-2*(baseFactor s k-idealFactor s k)*(tail p q k+tail q p k) := by
    dsimp only [P,Q]
    rw [e.1,e.2]
    change (1-tail p q k/z-tail q p k/z)*(-2*idealFactor s k*z)+
      (tail p q k/z+tail q p k/z)*(-2*baseFactor s k*z)=
      -2*idealFactor s k*z-2*(baseFactor s k-idealFactor s k)*(tail p q k+tail q p k)
    field_simp
    ring
  rw [iden] at signs
  linarith

end AssociaCurvature
end

section
namespace NearFan.Series
open Finset PowerSeries
open scoped PowerSeries

def Vanish (f : PS) (l : ℕ) : Prop := ∀ i ≤ l, coeff i f=0

private theorem E_low (p l : ℕ) (hp : 0<p) (hl : l≤p) : Vanish (E p) l := by
  intro i hi; simp only [E,coeff_mk]
  by_cases e:i=p
  · subst i; simp [show (p:ℚ)≠0 by exact_mod_cast hp.ne']
  · simp [show ¬p ≤ i by omega]

private theorem vanish_mul_left {f : PS} {l : ℕ} (hf : Vanish f l) (h : PS) : Vanish (h*f) l := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hb
  have h' : a+b=i := mem_antidiagonal.mp hb
  rw [hf b (by omega),mul_zero]

private theorem E_prod_low (p q : ℕ) (hp : 0<p) (hq : 0<q) : Vanish (E p*E q) (p+q+1) := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hb
  have H : a+b=i := mem_antidiagonal.mp hb
  by_cases h:a≤p
  · rw [E_low p p hp le_rfl a h,zero_mul]
  · rw [E_low q q hq le_rfl b (by omega),mul_zero]

private noncomputable def corr (p q : ℕ) : PS := (X*(1-X))*(E p*I q)

private theorem near_agrees (p q : ℕ) (hp : 0<p) (hq : 0<q) {t : ℕ} (ht : t ≤ p+q+1) :
    coeff t (near (p+q+4) (p+2)) = coeff t (ideal p q-corr p q-corr q p) := by
  have eq : near (p+q+4) (p+2) = ideal p q-corr p q-corr q p
      + X*E (p+q+2) + (1+X-2*X^2)*E (p+q+1) - (X*(1-X))*(E p*E q) := by
    unfold near ideal corr
    rw [show p+q+4-1=p+q+1+2 by omega,show p+q+4-(p+2)=q+2 by omega,
      fan_split p hp,fan_split q hq, fan_split (p+q+2) (by omega),fan_split (p+q+1) (by omega)]
    ring
  have h1 := vanish_mul_left (E_low (p+q+2) (p+q+1) (by omega) (by omega)) X t ht
  have h2 := vanish_mul_left (E_low (p+q+1) (p+q+1) (by omega) le_rfl) (1+X-2*X^2) t ht
  have h3 := vanish_mul_left (E_prod_low p q hp hq) (X*(1-X)) t ht
  rw [eq]; simp [h1,h2,h3]

private theorem curv_coeff (d k : ℕ) (f : PS) : coeff k (D (d+1) (D d f)) =
    AssociaCurvature.curv d k (coeff k f) (coeff (k+1) f) (coeff (k+2) f) := by
  simp only [D_coeff,AssociaCurvature.curv,Nat.cast_add,Nat.cast_one]; ring

/-- Exact finite normalized curvature before the final comparison, in terms of the two beta-binomial tails. -/
theorem near_curvature (p q k : ℕ) (hp : 0<p) (hq : 0<q) (hk : k<p+q) :
    AssociaCurvature.curv (p+q+1:ℕ) k (N (p+q+4) (p+2) k) (N (p+q+4) (p+2) (k+1))
      (N (p+q+4) (p+2) (k+2)) = coeff k (D (p+q+2) (D (p+q+1) (ideal p q)))
       -2*AssociaCurvature.tailContribution p q k - 2*AssociaCurvature.tailContribution q p k := by
  symm
  rw [←near_coeff,←near_coeff,←near_coeff,near_agrees p q hp hq (show k≤p+q+1 by omega),
    near_agrees p q hp hq (show k+1≤p+q+1 by omega),near_agrees p q hp hq (show k+2≤p+q+1 by omega),←curv_coeff]
  simp only [D_sub,map_sub,corr]
  rw [atom_raw p q k hp hq,show p+q+2=q+p+2 by omega,show p+q+1=q+p+1 by omega,atom_raw q p k hq hp]
  rfl

end NearFan.Series
end

section
namespace NearFan.Series
open scoped PowerSeries
open Finset PowerSeries

private theorem factor_D (s c : ℕ) (f : PS) :
    D s (f*J (s+c)) = ((1-X)*derivative ℚ f+(c:PS)*f)*J (s+c) := by
  have ee := D_J (s+c)
  simp [D] at ee
  simp [D,Derivation.leibniz,smul_eq_mul]
  linear_combination f*ee

private noncomputable def poly : PS := -4*X^5+8*X^4-5*X^3+X^2-2*X+1
private noncomputable def poly1 : PS := 12*X^5-36*X^4+37*X^3-15*X^2
private noncomputable def poly2 : PS := -48*X^5+168*X^4-218*X^3+126*X^2-30*X

set_option maxRecDepth 4096 in
private theorem poly_first : (1-X)*derivative ℚ poly+2*poly=poly1 := by
  unfold poly poly1
  have hz (n:ℕ) : derivative ℚ (n:PS)=0 := (derivative ℚ).map_natCast n
  have h4 : derivative ℚ (4:PS)=0 := hz 4
  have h8 : derivative ℚ (8:PS)=0 := hz 8
  have h5 : derivative ℚ (5:PS)=0 := hz 5
  have h2 : derivative ℚ (2:PS)=0 := hz 2
  simp [Derivation.leibniz,smul_eq_mul,h4,h8,h5,h2]; ring

private theorem poly_second : (1-X)*derivative ℚ poly1+poly1=poly2 := by
  unfold poly1 poly2
  have hz (n:ℕ) : derivative ℚ (n:PS)=0 := (derivative ℚ).map_natCast n
  have ha : derivative ℚ (12:PS)=0 := hz 12
  have hb : derivative ℚ (36:PS)=0 := hz 36
  have hc : derivative ℚ (37:PS)=0 := hz 37
  have hd : derivative ℚ (15:PS)=0 := hz 15
  simp [Derivation.leibniz,smul_eq_mul,ha,hb,hc,hd]; ring

private theorem ideal_form (p q : ℕ) : ideal p q = poly*J (p+q+3) := by
  unfold ideal I poly
  have hj := J_shift (p+q+2) 1
  simp only [pow_one] at hj
  have hj' : J (p+1)*J (q+1)=J (p+q+2) := by rw [←J_add]; congr 1; omega
  rw [show ((1-2*X)*J (p+1))*((1-2*X)*J (q+1))=(1-2*X)^2*(J (p+1)*J (q+1)) by ring,hj',←hj]
  ring

theorem ideal_coeff (p q k : ℕ) (hs : 0 < p+q) :
    coeff k (D (p+q+2) (D (p+q+1) (ideal p q))) = AssociaCurvature.idealCurvature (p+q) k := by
  let s := p+q
  change coeff k (D (s+2) (D (s+1) (ideal p q)))=AssociaCurvature.idealCurvature s k
  have h₁ : D (s+1) (poly*J (s+3))=poly1*J (s+3) := by rw [factor_D (s+1) 2 poly,show ((2:ℕ):PS)=2 by norm_num,poly_first]
  have h₂ : D (s+2) (poly1*J (s+3))=poly2*J (s+3) := by rw [factor_D (s+2) 1 poly1,show ((1:ℕ):PS)=1 by norm_num,one_mul,poly_second]
  rw [ideal_form,show p+q+3=s+3 by rfl,h₁,h₂]
  have hshift (e : ℕ) (he:e ≤ s+3) : J (s+3-e)=(1-X)^e*J (s+3) := by simpa [Nat.sub_add_cancel he] using (J_shift (s+3-e) e).symm
  have E : poly2*J (s+3) = term (-2) 1 (J (s+3)+J (s+2)+J (s+1)+C 12*(C 2*J (s-1)-J s)) := by
    rw [show s+2=s+3-1 by omega,show s+1=s+3-2 by omega,show s-1=s+3-4 by omega,hshift 1 (by omega),hshift 2 (by omega),hshift 4 (by dsimp [s] at *; omega)]
    have e3 : J s=(1-X)^3*J (s+3) := by simpa using hshift 3 (by omega)
    rw [e3]
    simp only [term,map_neg,map_ofNat,pow_one,poly2]; ring
  rw [E,←coeffZ_nat]; simp [AssociaCurvature.idealCurvature]

end NearFan.Series
end

section
namespace AssociaCurvature
open NearFan

/-- A discretely concave sequence is nonnegative between nonnegative endpoints. -/
theorem nonneg_of_discrete_concavity (f : ℕ → ℚ) (n : ℕ)
    (h0 : 0 ≤ f 0) (hn : 0 ≤ f n)
    (hc : ∀ j, j+2 ≤ n → f j+f (j+2) ≤ 2*f (j+1)) :
    ∀ i, i ≤ n → 0 ≤ f i := by
  have desc : ∀ t j, j+1+t ≤ n → f (j+1)<0 → f (j+1)<f j → f (j+1+t)<0 := by
    intro t
    induction t with
    | zero => intro j hj hb hs; exact hb
    | succ t ih =>
      intro j hj hb hs
      have rise := hc j (by omega)
      have less : f (j+2) < f (j+1) := by linarith
      have tail := ih (j+1) (by omega) (lt_trans less hb) less
      rw [show j+1+(t+1)=j+1+1+t by omega]
      exact tail
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i hi =>
    intro he
    by_contra! bad
    have prev := hi (by omega)
    have neg := desc (n-(i+1)) i (by omega) bad (by linarith)
    rw [show i+1+(n-(i+1))=n by omega] at neg
    linarith

/-- Nonnegative endpoints of the unnormalized sequence suffice when normalized curvature
is nonpositive. This statement produces nonnegativity and ordinary log-concavity together. -/
theorem interval_lc (f : ℕ → ℚ) (s n : ℕ) (hs : 0<s)
    (h0 : 0 ≤ f 0) (hn : 0 ≤ f n)
    (hc : ∀ j, j+2 ≤ n → curv s j (f j) (f (j+1)) (f (j+2)) ≤ 0) :
    (∀ j, j ≤ n → 0 ≤ f j) ∧ (∀ j, j+2 ≤ n → f j*f (j+2) ≤ (f (j+1))^2) := by
  have gp (k : ℕ) : 0 < g s k := by
    simp only [g,Nat.multichoose_eq]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ s+k-1)
  let norm := fun j => f j/g s j
  have nc (j : ℕ) (hj : j+2 ≤ n) : norm j + norm (j+2) ≤ 2*norm (j+1) := by
    have h := hc j hj
    rw [normalized_curv hs] at h
    have sf : (0:ℚ) < s := by exact_mod_cast hs
    have pos : 0 < ((s:ℚ)+j)*(s+j+1)*g s j := by have := gp j; positivity
    have val := nonpos_of_mul_nonpos_right h pos
    dsimp [norm]
    ring_nf at val ⊢
    linarith
  have nneg := nonneg_of_discrete_concavity norm n (div_nonneg h0 (gp 0).le)
    (div_nonneg hn (gp n).le) nc
  have raw (j : ℕ) (hj : j ≤ n) : 0 ≤ f j := by
    apply (div_le_div_iff_of_pos_right (gp j)).mp
    simpa [norm] using nneg j hj
  refine ⟨raw, ?_⟩
  intro j hj
  exact lc_of_curv (by exact_mod_cast hs) (by positivity) (raw j (by omega)) (raw (j+2) hj) (hc j hj)

end AssociaCurvature
end

section
namespace NearFan
open AssociaCurvature

theorem all_curvature (p q k : ℕ) (hp : 0<p) (hq : 0<q) (hs : 4≤p+q) (hk : k<p+q) :
    curv (p+q+1:ℕ) k (N (p+q+4) (p+2) k) (N (p+q+4) (p+2) (k+1)) (N (p+q+4) (p+2) (k+2))≤0 := by
  rw [Series.near_curvature p q k hp hq hk,Series.ideal_coeff p q k (by omega)]
  exact full_curvature_sign p q k hp hq hs hk

private theorem Fzero (n : ℕ) : F n 0=1 := by
  by_cases h:n≤2
  · simp [F,h]
  · simp [F,h,Nat.div_self (show 0<n-2 by omega)]

theorem interior_lc (p q : ℕ) (hp : 0<p) (hq : 0<q) (hs : 4≤p+q)
    (last : 0 ≤ N (p+q+4) (p+2) (p+q+1)) {k : ℕ} (hk : 1≤k) (he : k≤p+q) :
    N (p+q+4) (p+2) (k-1)*N (p+q+4) (p+2) (k+1) ≤ N (p+q+4) (p+2) k^2 := by
  let f (j:ℕ) : ℚ := N (p+q+4) (p+2) j
  have h0 : 0 ≤ f 0 := by simp [f,N,shift,Fzero]
  have hn : 0 ≤ f (p+q+1) := by dsimp [f]; exact_mod_cast last
  have c := (interval_lc f (p+q+1) (p+q+1) (by omega) h0 hn
    (fun j hj => all_curvature p q j hp hq hs (by omega))).2 (k-1) (by omega)
  rw [show k-1+1=k by omega,show k-1+2=k+1 by omega] at c
  dsimp only [f] at c
  exact_mod_cast c

end NearFan
end

section
namespace NearFan
open Finset

theorem P_two (v k : ℕ) : P v 2 k = F (v-2) k := by
  unfold P
  rw [Finset.sum_eq_single 0]
  · simp [show F 2 0=1 by decide]
  · intro i _ hi
    simp [show F 2 i=0 by simp [F,hi]]
  · simp

theorem P_reflect {v j : ℕ} (hj : j ≤ v) (k : ℕ) : P v (v-j) k = P v j k := by
  unfold P
  rw [Nat.sub_sub_self hj]
  rw [←Finset.sum_range_reflect (f:=fun i => F j i * F (v-j) (k-i)) (k+1)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := by simpa using mem_range.mp hi
  rw [show k+1-1-i=k-i by omega,Nat.sub_sub_self h]
  ring

theorem N_reflect {v j : ℕ} (hj : j ≤ v) (k : ℕ) : N v (v-j) k = N v j k := by
  unfold N shift
  simp only [P_reflect hj]

private theorem F_out {v k : ℕ} (hk : v-2<k) : F v k=0 := by
  unfold F
  split_ifs <;> omega

theorem N_out {v j k : ℕ} (hj : 2≤j) (he : j+2≤v) (ho : v-2<k) : N v j k=0 := by
  have ff {u l : ℕ} (hu : 3≤u) (hl : u-3<l) : F u l=0 := by
    simp [F,show ¬u≤2 by omega,show ¬l≤u-3 by omega]
  have pp (l : ℕ) (hl : v-4<l) : P v j l=0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : j - 2 < i
    · rw [F_out h,zero_mul]
    · rw [F_out (show v-j-2<l-i by omega),mul_zero]
  unfold N shift
  rw [if_pos (show 1≤k by omega),if_pos (show 1≤k by omega),if_pos (show 2≤k by omega),
    if_pos (show 1≤k by omega),if_pos (show 2≤k by omega)]
  rw [ff (by omega) (by omega),ff (by omega) (by omega),ff (by omega) (by omega),
    ff (by omega) (by omega),pp _ (by omega),pp _ (by omega)]
  ring

private theorem g_dim (p k : ℕ) (hp : 0<p) : (p:ℚ)*g (p+1) k = ((p:ℚ)+k)*g p k := by
  have h:= Nat.choose_succ_right_eq (p+k) k
  rw [show p+k-k=p by omega] at h
  rw [←g_step p k hp]
  simp only [g,Nat.multichoose_eq,show p+1+k-1=p+k by omega,show p+(k+1)-1=p+k by omega]
  exact_mod_cast (by simpa [Nat.mul_comm] using h.symm :
      p*(p+k).choose k = (k+1)*(p+k).choose (k+1))

def rising (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | r+1 => rising x r * (x+r)

private theorem rising_add (x : ℚ) (h b : ℕ) :
    rising x (h+b) = rising x h * rising (x+h) b := by
  induction b with
  | zero => simp [rising]
  | succ b ih =>
    rw [Nat.add_succ,rising,ih,rising,Nat.cast_add]
    ring

private theorem shifted_row {p t : ℕ} (hp : 0<p) (h b : ℕ) :
    rising p h * rising ((t:ℚ)+1) b * g (p+h) (t+b) =
      rising ((p:ℚ)+t) (h+b)*g p t := by
  induction h with
  | zero =>
    simp only [rising,Nat.add_zero,zero_add,one_mul]
    induction b with
    | zero => simp [rising]
    | succ b ih =>
      rw [rising,rising,Nat.add_succ]
      have step:=g_step p (t+b) hp
      push_cast at step
      linear_combination (rising ((t:ℚ)+1) b)*step + ((p:ℚ)+t+b)*ih
  | succ h ih =>
    rw [rising,Nat.succ_add,rising,Nat.add_succ]
    have st:=g_dim (p+h) (t+b) (by omega)
    push_cast at st ⊢
    linear_combination (rising p h)*(rising ((t:ℚ)+1) b)*st+((p:ℚ)+t+h+b)*ih

def edgeScale (p t : ℕ) : ℚ := rising p 3 * rising ((t:ℚ)+1) 4

theorem edgeScale_pos {p t : ℕ} (hp : 0<p) : 0 < edgeScale p t := by
  have positive : (0:ℚ)<p := by exact_mod_cast hp
  dsimp [edgeScale,rising]
  positivity

/-- All fifteen coefficients needed for three neighboring edge shells share
one positive scale and one common baseline g(p,t). -/
theorem edge_cell {p t : ℕ} (hp : 0<p) {h b : ℕ} (hh : h≤2) (hb : b≤4) :
    edgeScale p t * (F (p+h+2) (t+b) : ℚ) =
      max 0 ((p:ℚ)+h-t-b) * rising ((p:ℚ)+t) (h+b) *
      rising ((p:ℚ)+h+1) (2-h) * rising ((t:ℚ)+b+1) (4-b) * g p t := by
  have t1 : rising (p:ℚ) 3 = rising p h * ((p:ℚ)+h) * rising ((p:ℚ)+h+1) (2-h) := by
    calc
      _ = rising (p:ℚ) ((h+1)+(2-h)) := by congr 1; omega
      _ = _ := by rw [rising_add,rising,Nat.cast_add,Nat.cast_one]; rw [add_assoc]
  have t2 : rising ((t:ℚ)+1) 4 = rising ((t:ℚ)+1) b * rising ((t:ℚ)+b+1) (4-b) := by
    calc
      _ = rising ((t:ℚ)+1) (b+(4-b)) := by congr 1; omega
      _ = _ := by rw [rising_add]; congr 2; ring
  have z:=shifted_row (t:=t) hp h b
  have f : ((p:ℚ)+h)*(F (p+h+2) (t+b):ℚ) =
      max 0 ((p:ℚ)+h-t-b)*g (p+h) (t+b) := by
    rw [F_row (by omega)]
    have pos : 0<((p:ℚ)+h) := by exact_mod_cast (show 0<p+h by omega)
    push_cast
    by_cases pos' : (t:ℚ)+b ≤ p+h
    · rw [max_eq_right (by apply sub_nonneg.mpr; exact (div_le_one pos).mpr pos'),
        max_eq_right (by linarith)]
      field_simp
      ring
    · rw [max_eq_left (by apply sub_nonpos.mpr; exact (one_le_div pos).mpr (by linarith)),
        max_eq_left (by linarith)]
      ring
  unfold edgeScale
  rw [t1,t2]
  calc
    _ = (rising p h*rising ((t:ℚ)+1) b) * (((p:ℚ)+h)*(F (p+h+2) (t+b):ℚ)) *
        rising ((p:ℚ)+h+1) (2-h)*rising ((t:ℚ)+b+1) (4-b) := by ring
    _ = _ := by
      rw [f]
      linear_combination (max 0 ((p:ℚ)+h-t-b))*rising ((p:ℚ)+h+1) (2-h)*rising ((t:ℚ)+b+1) (4-b)*z

end NearFan
end

section
namespace NearFan

private theorem small_near {n j k : ℕ} (hn : n≤7) (hk : 1≤k) (hj : 2≤j) (he : j+2≤n) :
    N n j (k-1)*N n j (k+1) ≤ N n j k^2 := by
  by_cases hx : n-2 < k+1
  · rw [N_out hj he hx,mul_zero]; exact sq_nonneg _
  have jh : j≤5 := by omega
  have kh : k≤4 := by omega
  interval_cases n <;> interval_cases j <;> interval_cases k <;> first | omega | decide +kernel

theorem finish_core
    (edge : ∀ {n k : ℕ}, 4≤n → 1≤k → N n 2 (k-1)*N n 2 (k+1) ≤ N n 2 k^2)
    (endpoint : ∀ (p q : ℕ), 0<p → 0<q → 4≤p+q →
      0≤N (p+q+4) (p+2) (p+q+1) ∧
      N (p+q+4) (p+2) (p+q)*N (p+q+4) (p+2) (p+q+2) ≤ N (p+q+4) (p+2) (p+q+1)^2) :
    ∀ n : ℕ, 3≤n → ∀ k : ℕ, 1≤k → F n (k-1)*F n (k+1)≤F n k^2 ∧
      ∀ j : ℕ, 2≤j → j+2≤n → N n j (k-1)*N n j (k+1) ≤ N n j k^2 := by
  intro n hn k hk
  refine ⟨fan_lc hn hk,?_⟩
  intro j hj he
  by_cases lo : n≤7
  · exact small_near lo hk hj he
  by_cases left : j=2
  · subst j; exact edge (by omega) hk
  by_cases right : n-j=2
  · have eq := edge (n:=n) (k:=k) (by omega) hk
    have e (u:ℕ) : N n 2 u = N n j u := by calc
      _ = N n (n-j) u := by rw [right]
      _ = _ := N_reflect (by omega) u
    simpa only [e] using eq
  obtain ⟨p,rfl⟩ : ∃ p:ℕ,j=p+2 := ⟨j-2,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q:ℕ,n=p+q+4 := ⟨n-p-4,by omega⟩
  have hp : 0<p := by omega
  have hq : 0<q := by omega
  have hs : 4≤p+q := by omega
  obtain ⟨h0,hl⟩ := endpoint p q hp hq hs
  by_cases ht : k≤p+q
  · exact interior_lc p q hp hq hs h0 hk ht
  by_cases ht' : k=p+q+1
  · subst k; simpa using hl
  rw [N_out hj he (by omega : p+q+4-2 < k+1),mul_zero]; exact sq_nonneg _

end NearFan
end

section
namespace NearFan

private def edgeNum (p t h b : ℕ) : ℚ :=
  max 0 ((p:ℚ)+h-t-b)*rising ((p:ℚ)+t) (h+b)*rising ((p:ℚ)+h+1) (2-h)*
    rising ((t:ℚ)+b+1) (4-b)

private def edgeTerm (p t h i b : ℕ) : ℚ :=
  if i≤b then edgeNum p t h (b-i) else 0

private def edgeValue (p t b : ℕ) : ℚ :=
  edgeTerm p t 2 1 b + edgeTerm p t 1 0 b + edgeTerm p t 1 1 b -
  2*edgeTerm p t 1 2 b - edgeTerm p t 0 1 b + edgeTerm p t 0 2 b

private theorem scaled0 {p : ℕ} (hp : 0<p) :
    edgeScale p 0*(N (p+4) 2 0:ℚ) = edgeValue p 0 0*g p 0 := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  norm_num
  have c10 : edgeScale p 0*(F (p+1+2) (0+0):ℚ)=edgeNum p 0 1 0*g p 0 := edge_cell (h:=1) (b:=0) hp (by decide) (by decide)
  simp only [g_zero,mul_one] at c10
  linear_combination (1)*c10

private theorem scaled1 {p : ℕ} (hp : 0<p) :
    edgeScale p 0*(N (p+4) 2 1:ℚ) = edgeValue p 0 1*g p 0 := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  norm_num
  have c20 : edgeScale p 0*(F (p+2+2) (0+0):ℚ)=edgeNum p 0 2 0*g p 0 := edge_cell (h:=2) (b:=0) hp (by decide) (by decide)
  have c11 : edgeScale p 0*(F (p+1+2) (0+1):ℚ)=edgeNum p 0 1 1*g p 0 := edge_cell (h:=1) (b:=1) hp (by decide) (by decide)
  have c10 : edgeScale p 0*(F (p+1+2) (0+0):ℚ)=edgeNum p 0 1 0*g p 0 := edge_cell (h:=1) (b:=0) hp (by decide) (by decide)
  have c00 : edgeScale p 0*(F (p+0+2) (0+0):ℚ)=edgeNum p 0 0 0*g p 0 := edge_cell (h:=0) (b:=0) hp (by decide) (by decide)
  simp only [g_zero,mul_one] at c20 c11 c10 c00
  linear_combination (1)*c20+(1)*c11+(1)*c10+(-1)*c00

private theorem scaled2 {p t : ℕ} (hp : 0<p) :
    edgeScale p t*(N (p+4) 2 (t+2):ℚ) = edgeValue p t 2*g p t := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  simp only [if_pos (show 1≤t+2 by omega),if_pos (show 2≤t+2 by omega),show t+2-1=t+1 by omega,show t+2-2=t+0 by omega]
  norm_num
  have c21 : edgeScale p t*(F (p+2+2) (t+1):ℚ)=edgeNum p t 2 1*g p t := edge_cell (h:=2) (b:=1) hp (by decide) (by decide)
  have c12 : edgeScale p t*(F (p+1+2) (t+2):ℚ)=edgeNum p t 1 2*g p t := edge_cell (h:=1) (b:=2) hp (by decide) (by decide)
  have c11 : edgeScale p t*(F (p+1+2) (t+1):ℚ)=edgeNum p t 1 1*g p t := edge_cell (h:=1) (b:=1) hp (by decide) (by decide)
  have c10 : edgeScale p t*(F (p+1+2) (t+0):ℚ)=edgeNum p t 1 0*g p t := edge_cell (h:=1) (b:=0) hp (by decide) (by decide)
  have c01 : edgeScale p t*(F (p+0+2) (t+1):ℚ)=edgeNum p t 0 1*g p t := edge_cell (h:=0) (b:=1) hp (by decide) (by decide)
  have c00 : edgeScale p t*(F (p+0+2) (t+0):ℚ)=edgeNum p t 0 0*g p t := edge_cell (h:=0) (b:=0) hp (by decide) (by decide)
  linear_combination (1)*c21+(1)*c12+(1)*c11+(-2)*c10+(-1)*c01+(1)*c00

private theorem scaled3 {p t : ℕ} (hp : 0<p) :
    edgeScale p t*(N (p+4) 2 (t+3):ℚ) = edgeValue p t 3*g p t := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  simp only [if_pos (show 1≤t+3 by omega),if_pos (show 2≤t+3 by omega),show t+3-1=t+2 by omega,show t+3-2=t+1 by omega]
  norm_num
  have c22 : edgeScale p t*(F (p+2+2) (t+2):ℚ)=edgeNum p t 2 2*g p t := edge_cell (h:=2) (b:=2) hp (by decide) (by decide)
  have c13 : edgeScale p t*(F (p+1+2) (t+3):ℚ)=edgeNum p t 1 3*g p t := edge_cell (h:=1) (b:=3) hp (by decide) (by decide)
  have c12 : edgeScale p t*(F (p+1+2) (t+2):ℚ)=edgeNum p t 1 2*g p t := edge_cell (h:=1) (b:=2) hp (by decide) (by decide)
  have c11 : edgeScale p t*(F (p+1+2) (t+1):ℚ)=edgeNum p t 1 1*g p t := edge_cell (h:=1) (b:=1) hp (by decide) (by decide)
  have c02 : edgeScale p t*(F (p+0+2) (t+2):ℚ)=edgeNum p t 0 2*g p t := edge_cell (h:=0) (b:=2) hp (by decide) (by decide)
  have c01 : edgeScale p t*(F (p+0+2) (t+1):ℚ)=edgeNum p t 0 1*g p t := edge_cell (h:=0) (b:=1) hp (by decide) (by decide)
  linear_combination (1)*c22+(1)*c13+(1)*c12+(-2)*c11+(-1)*c02+(1)*c01

private theorem scaled4 {p t : ℕ} (hp : 0<p) :
    edgeScale p t*(N (p+4) 2 (t+4):ℚ) = edgeValue p t 4*g p t := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  simp only [if_pos (show 1≤t+4 by omega),if_pos (show 2≤t+4 by omega),show t+4-1=t+3 by omega,show t+4-2=t+2 by omega]
  norm_num
  have c23 : edgeScale p t*(F (p+2+2) (t+3):ℚ)=edgeNum p t 2 3*g p t := edge_cell (h:=2) (b:=3) hp (by decide) (by decide)
  have c14 : edgeScale p t*(F (p+1+2) (t+4):ℚ)=edgeNum p t 1 4*g p t := edge_cell (h:=1) (b:=4) hp (by decide) (by decide)
  have c13 : edgeScale p t*(F (p+1+2) (t+3):ℚ)=edgeNum p t 1 3*g p t := edge_cell (h:=1) (b:=3) hp (by decide) (by decide)
  have c12 : edgeScale p t*(F (p+1+2) (t+2):ℚ)=edgeNum p t 1 2*g p t := edge_cell (h:=1) (b:=2) hp (by decide) (by decide)
  have c03 : edgeScale p t*(F (p+0+2) (t+3):ℚ)=edgeNum p t 0 3*g p t := edge_cell (h:=0) (b:=3) hp (by decide) (by decide)
  have c02 : edgeScale p t*(F (p+0+2) (t+2):ℚ)=edgeNum p t 0 2*g p t := edge_cell (h:=0) (b:=2) hp (by decide) (by decide)
  linear_combination (1)*c23+(1)*c14+(1)*c13+(-2)*c12+(-1)*c03+(1)*c02

private theorem deduce {D G z₀ z₁ z₂ v₀ v₁ v₂ : ℚ} (hd : 0<D)
    (a : D*z₀=v₀*G) (b : D*z₁=v₁*G) (c : D*z₂=v₂*G) (hv : 0≤v₁^2-v₀*v₂) :
    z₀*z₂≤z₁^2 := by
  apply le_of_mul_le_mul_left (a:=D^2) _ (sq_pos_of_pos hd)
  calc
    _ = (v₀*v₂)*G^2 := by calc
          D^2*(z₀*z₂) = (D*z₀)*(D*z₂) := by ring
          _ = _ := by rw [a,c];ring
    _ ≤ v₁^2*G^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by rw [←mul_pow,←b];ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem positive_inside (t y : ℕ) :
    0 ≤ (edgeValue (t+3+y) t 3)^2 - edgeValue (t+3+y) t 2 * edgeValue (t+3+y) t 4 := by
  have ht : (0:ℚ)≤t := by positivity
  have hy : (0:ℚ)≤y := by positivity
  have c00 : edgeNum (t+3+y) t 0 0 = ((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 3)*((t:ℚ) + (y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(0:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c01 : edgeNum (t+3+y) t 0 1 = ((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 2)*((t:ℚ) + (y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(1:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c02 : edgeNum (t+3+y) t 0 2 = ((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 1)*((t:ℚ) + (y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(2:ℕ)) = (y:ℚ) + 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c03 : edgeNum (t+3+y) t 0 3 = (y:ℚ)*((t:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(3:ℕ)) = (y:ℚ) := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c10 : edgeNum (t+3+y) t 1 0 = ((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(0:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c11 : edgeNum (t+3+y) t 1 1 = ((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 3)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(1:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c12 : edgeNum (t+3+y) t 1 2 = ((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 2)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(2:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c13 : edgeNum (t+3+y) t 1 3 = ((t:ℚ) + 4)*((y:ℚ) + 1)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 6) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(3:ℕ)) = (y:ℚ) + 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c14 : edgeNum (t+3+y) t 1 4 = (y:ℚ)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 6)*(2*(t:ℚ) + (y:ℚ) + 7) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(4:ℕ)) = (y:ℚ) := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c21 : edgeNum (t+3+y) t 2 1 = ((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(1:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c22 : edgeNum (t+3+y) t 2 2 = ((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 6) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(2:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c23 : edgeNum (t+3+y) t 2 3 = ((t:ℚ) + 4)*((y:ℚ) + 2)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 6)*(2*(t:ℚ) + (y:ℚ) + 7) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(3:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have identity : (edgeValue (t+3+y) t 3)^2 - edgeValue (t+3+y) t 2 * edgeValue (t+3+y) t 4 = ((t:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(450*(t:ℚ)^9 + 225*(t:ℚ)^8*(y:ℚ)^2 + 2475*(t:ℚ)^8*(y:ℚ) + 10812*(t:ℚ)^8 + 930*(t:ℚ)^7*(y:ℚ)^3 + 10440*(t:ℚ)^7*(y:ℚ)^2 + 52398*(t:ℚ)^7*(y:ℚ) + 114684*(t:ℚ)^7 + 1681*(t:ℚ)^6*(y:ℚ)^4 + 24574*(t:ℚ)^6*(y:ℚ)^3 + 148745*(t:ℚ)^6*(y:ℚ)^2 + 482528*(t:ℚ)^6*(y:ℚ) + 704880*(t:ℚ)^6 + 1728*(t:ℚ)^5*(y:ℚ)^5 + 32619*(t:ℚ)^5*(y:ℚ)^4 + 252150*(t:ℚ)^5*(y:ℚ)^3 + 1055373*(t:ℚ)^5*(y:ℚ)^2 + 2524434*(t:ℚ)^5*(y:ℚ) + 2766426*(t:ℚ)^5 + 1102*(t:ℚ)^4*(y:ℚ)^6 + 25914*(t:ℚ)^4*(y:ℚ)^5 + 253361*(t:ℚ)^4*(y:ℚ)^4 + 1353664*(t:ℚ)^4*(y:ℚ)^3 + 4338642*(t:ℚ)^4*(y:ℚ)^2 + 8205761*(t:ℚ)^4*(y:ℚ) + 7188804*(t:ℚ)^4 + 446*(t:ℚ)^3*(y:ℚ)^7 + 12640*(t:ℚ)^3*(y:ℚ)^6 + 152036*(t:ℚ)^3*(y:ℚ)^5 + 1017841*(t:ℚ)^3*(y:ℚ)^4 + 4182734*(t:ℚ)^3*(y:ℚ)^3 + 10865215*(t:ℚ)^3*(y:ℚ)^2 + 16967976*(t:ℚ)^3*(y:ℚ) + 12366600*(t:ℚ)^3 + 112*(t:ℚ)^2*(y:ℚ)^8 + 3722*(t:ℚ)^2*(y:ℚ)^7 + 53526*(t:ℚ)^2*(y:ℚ)^6 + 437414*(t:ℚ)^2*(y:ℚ)^5 + 2243386*(t:ℚ)^2*(y:ℚ)^4 + 7514784*(t:ℚ)^2*(y:ℚ)^3 + 16409044*(t:ℚ)^2*(y:ℚ)^2 + 21793388*(t:ℚ)^2*(y:ℚ) + 13577136*(t:ℚ)^2 + 16*(t:ℚ)*(y:ℚ)^9 + 610*(t:ℚ)*(y:ℚ)^8 + 10224*(t:ℚ)*(y:ℚ)^7 + 99264*(t:ℚ)*(y:ℚ)^6 + 618252*(t:ℚ)*(y:ℚ)^5 + 2581482*(t:ℚ)*(y:ℚ)^4 + 7313156*(t:ℚ)*(y:ℚ)^3 + 13772228*(t:ℚ)*(y:ℚ)^2 + 15892800*(t:ℚ)*(y:ℚ) + 8630208*(t:ℚ) + (y:ℚ)^10 + 43*(y:ℚ)^9 + 822*(y:ℚ)^8 + 9246*(y:ℚ)^7 + 68049*(y:ℚ)^6 + 343827*(y:ℚ)^5 + 1214456*(y:ℚ)^4 + 2985380*(y:ℚ)^3 + 4942656*(y:ℚ)^2 + 5037120*(y:ℚ) + 2419200) := by
    norm_num [edgeValue,edgeTerm,c00,c01,c02,c03,c10,c11,c12,c13,c14,c21,c22,c23]; ring
  rw [identity]
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem positive_endcap (t : ℕ) :
    0 ≤ (edgeValue (t+2) t 3)^2 - edgeValue (t+2) t 2 * edgeValue (t+2) t 4 := by
  have ht : (0:ℚ)≤t := by positivity
  have c00 : edgeNum (t+2) t 0 0 = 2*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)^2*((t:ℚ) + 4)^2 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(0:ℕ)) = 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c01 : edgeNum (t+2) t 0 1 = 2*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)^2*((t:ℚ) + 4)^2 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(1:ℕ)) = 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c02 : edgeNum (t+2) t 0 2 = 0 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(2:ℕ)) = 0 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]
  have c03 : edgeNum (t+2) t 0 3 = 0 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(3:ℕ)) = 0 := by
      rw [max_eq_left (by push_cast; linarith)]
    unfold edgeNum
    rw [cl]
    norm_num [rising]
  have c10 : edgeNum (t+2) t 1 0 = 6*((t:ℚ) + 1)^2*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)^2 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(0:ℕ)) = 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c11 : edgeNum (t+2) t 1 1 = 4*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)^2*(2*(t:ℚ) + 3) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(1:ℕ)) = 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c12 : edgeNum (t+2) t 1 2 = 4*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)^2*(2*(t:ℚ) + 3) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(2:ℕ)) = 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c13 : edgeNum (t+2) t 1 3 = 0 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(3:ℕ)) = 0 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]
  have c14 : edgeNum (t+2) t 1 4 = 0 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(4:ℕ)) = 0 := by
      rw [max_eq_left (by push_cast; linarith)]
    unfold edgeNum
    rw [cl]
    norm_num [rising]
  have c21 : edgeNum (t+2) t 2 1 = 12*((t:ℚ) + 1)*((t:ℚ) + 2)^2*((t:ℚ) + 3)*((t:ℚ) + 4)*(2*(t:ℚ) + 3) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(1:ℕ)) = 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c22 : edgeNum (t+2) t 2 2 = 8*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*(2*(t:ℚ) + 3)*(2*(t:ℚ) + 5) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(2:ℕ)) = 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c23 : edgeNum (t+2) t 2 3 = 8*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*(2*(t:ℚ) + 3)*(2*(t:ℚ) + 5) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(3:ℕ)) = 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have identity : (edgeValue (t+2) t 3)^2 - edgeValue (t+2) t 2 * edgeValue (t+2) t 4 = 12*((t:ℚ) + 1)^2*((t:ℚ) + 2)^2*((t:ℚ) + 3)^2*((t:ℚ) + 4)^3*(19*(t:ℚ)^3 + 106*(t:ℚ)^2 + 203*(t:ℚ) + 132) := by
    norm_num [edgeValue,edgeTerm,c00,c01,c02,c03,c10,c11,c12,c13,c14,c21,c22,c23]; ring
  rw [identity]
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem positive_first (y : ℕ) :
    0 ≤ (edgeValue (y+3) 0 1)^2 - edgeValue (y+3) 0 0 * edgeValue (y+3) 0 2 := by
  have hy : (0:ℚ)≤y := by positivity
  have c00 : edgeNum (y+3) 0 0 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c01 : edgeNum (y+3) 0 0 1 = 24*((y:ℚ) + 2)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c10 : edgeNum (y+3) 0 1 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c11 : edgeNum (y+3) 0 1 1 = 24*((y:ℚ) + 3)^2*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c12 : edgeNum (y+3) 0 1 2 = 12*((y:ℚ) + 2)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5)^2 := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(2:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c20 : edgeNum (y+3) 0 2 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 5 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c21 : edgeNum (y+3) 0 2 1 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)^2*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have identity : (edgeValue (y+3) 0 1)^2 - edgeValue (y+3) 0 0 * edgeValue (y+3) 0 2 = 288*((y:ℚ) + 3)^2*((y:ℚ) + 4)^2*((y:ℚ) + 5)^2*((y:ℚ)^2 + 7*(y:ℚ) + 14) := by
    norm_num [edgeValue,edgeTerm,c00,c01,c10,c11,c12,c20,c21]; ring
  rw [identity]
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem positive_second (y : ℕ) :
    0 ≤ (edgeValue (y+3) 0 2)^2 - edgeValue (y+3) 0 1 * edgeValue (y+3) 0 3 := by
  have hy : (0:ℚ)≤y := by positivity
  have c00 : edgeNum (y+3) 0 0 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c01 : edgeNum (y+3) 0 0 1 = 24*((y:ℚ) + 2)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c02 : edgeNum (y+3) 0 0 2 = 12*((y:ℚ) + 1)*((y:ℚ) + 3)*((y:ℚ) + 4)^2*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(2:ℕ)) = (y:ℚ) + 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c10 : edgeNum (y+3) 0 1 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c11 : edgeNum (y+3) 0 1 1 = 24*((y:ℚ) + 3)^2*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c12 : edgeNum (y+3) 0 1 2 = 12*((y:ℚ) + 2)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5)^2 := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(2:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c13 : edgeNum (y+3) 0 1 3 = 4*((y:ℚ) + 1)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5)^2*((y:ℚ) + 6) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(3:ℕ)) = (y:ℚ) + 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c20 : edgeNum (y+3) 0 2 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 5 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c21 : edgeNum (y+3) 0 2 1 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)^2*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c22 : edgeNum (y+3) 0 2 2 = 12*((y:ℚ) + 3)^2*((y:ℚ) + 4)*((y:ℚ) + 5)*((y:ℚ) + 6) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(2:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have identity : (edgeValue (y+3) 0 2)^2 - edgeValue (y+3) 0 1 * edgeValue (y+3) 0 3 = 48*((y:ℚ) + 3)^2*((y:ℚ) + 4)^2*((y:ℚ) + 5)^2*((y:ℚ)^4 + 16*(y:ℚ)^3 + 95*(y:ℚ)^2 + 272*(y:ℚ) + 348) := by
    norm_num [edgeValue,edgeTerm,c00,c01,c02,c10,c11,c12,c13,c20,c21,c22]; ring
  rw [identity]
  positivity

private theorem case_inside (t y : ℕ) :
    N ((t+3+y)+4) 2 (t+2)*N ((t+3+y)+4) 2 (t+4) ≤ N ((t+3+y)+4) 2 (t+3)^2 := by
  have hp : 0 < t+3+y := by omega
  have hh := deduce (edgeScale_pos hp) (scaled2 (t:=t) hp) (scaled3 (t:=t) hp) (scaled4 (t:=t) hp) (positive_inside t y)
  exact_mod_cast hh

private theorem case_endcap (t : ℕ) :
    N ((t+2)+4) 2 (t+2)*N ((t+2)+4) 2 (t+4) ≤ N ((t+2)+4) 2 (t+3)^2 := by
  have hp : 0 < t+2 := by omega
  have hh := deduce (edgeScale_pos hp) (scaled2 (t:=t) hp) (scaled3 (t:=t) hp) (scaled4 (t:=t) hp) (positive_endcap t)
  exact_mod_cast hh

private theorem case_first (y : ℕ) :
    N ((y+3)+4) 2 (0+0)*N ((y+3)+4) 2 (0+2) ≤ N ((y+3)+4) 2 (0+1)^2 := by
  have hp : 0 < y+3 := by omega
  have hh := deduce (edgeScale_pos hp) (scaled0 hp) (scaled1 hp) (scaled2 (t:=0) hp) (positive_first y)
  exact_mod_cast hh

private theorem case_second (y : ℕ) :
    N ((y+3)+4) 2 (0+1)*N ((y+3)+4) 2 (0+3) ≤ N ((y+3)+4) 2 (0+2)^2 := by
  have hp : 0 < y+3 := by omega
  have hh := deduce (edgeScale_pos hp) (scaled1 hp) (scaled2 (t:=0) hp) (scaled3 (t:=0) hp) (positive_second y)
  exact_mod_cast hh

/-- The entire shell row at either outermost flippable fan diagonal is log-concave. -/
theorem edge_lc {n k : ℕ} (hn : 4≤n) (hk : 1≤k) :
    N n 2 (k-1)*N n 2 (k+1) ≤ N n 2 k^2 := by
  by_cases tail : n-2 ≤ k
  · rw [N_out (by omega : 2≤2) (by omega : 2+2≤n) (by omega : n-2<k+1),mul_zero]
    exact sq_nonneg _
  by_cases small : n≤6
  · interval_cases n <;> interval_cases k <;> decide
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases h1 : k=1
  · subst k
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤p by omega)
    exact case_first y
  by_cases h2 : k=2
  · subst k
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤p by omega)
    exact case_second y
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤k by omega)
  by_cases last : p=t+2
  · subst p
    simpa only [show t+3-1=t+2 by omega] using case_endcap t
  · obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show t+3≤p by omega)
    rw [hy,show t+3-1=t+2 by omega]
    exact case_inside t y

theorem reflected_edge_lc {n k : ℕ} (hn : 4≤n) (hk : 1≤k) :
    N n (n-2) (k-1)*N n (n-2) (k+1) ≤ N n (n-2) k^2 := by
  simpa only [N_reflect (show 2≤n by omega)] using edge_lc hn hk

end NearFan
end

section
namespace NearFan
open Finset

theorem fan_top (r : ℕ) : F (r+3) r = (catalan r : ℤ) := by
  simp only [F, if_neg (show ¬ r+3≤2 by omega), if_pos (show r≤r+3-3 by omega),
    show r+3-3+r=2*r by omega,
    show r+3-2=r+1 by omega]
  rw [catalan_eq_centralBinom_div, Nat.centralBinom, show r+1-r=1 by omega, one_mul]

private theorem F_next {p k : ℕ} (hp : 0<p) (hk : k+1≤p) :
    ((k:ℤ)+1)*((p:ℤ)-k)*F (p+2) (k+1) =
      ((p:ℤ)+k)*((p:ℤ)-k-1)*F (p+2) k := by
  have H (i : ℕ) (hi : i ≤ p) :
      (p:ℚ)*F (p+2) i = ((p:ℚ)-i)*g p i := by
    rw [←Nat.cast_sub hi]
    simp only [g,Nat.multichoose_eq]
    exact_mod_cast F_scaled hp i
  have ha := H k (by omega)
  have hb := H (k+1) hk
  push_cast at hb
  have hr := g_step p k hp
  suffices z : ((k:ℚ)+1)*((p:ℚ)-k)*F (p+2) (k+1) =
      ((p:ℚ)+k)*((p:ℚ)-k-1)*F (p+2) k by exact_mod_cast z
  apply mul_left_cancel₀ (a:=(p:ℚ)) (by positivity)
  linear_combination ((k:ℚ)+1)*(p-k)*hb - ((p:ℚ)+k)*(p-k-1)*ha + ((p:ℚ)-k)*((p:ℚ)-k-1)*hr

private theorem catalan_next (r : ℕ) :
    ((r:ℤ)+2)*catalan (r+1) = (4*(r:ℤ)+2)*catalan r := by
  have eq := Nat.succ_mul_centralBinom_succ r
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at eq
  have e : ((r:ℤ)+1)*(((r:ℤ)+1+1)*catalan (r+1)) =
      2*(2*(r:ℤ)+1)*(((r:ℤ)+1)*catalan r) := by exact_mod_cast eq
  apply mul_left_cancel₀ (a:=(r:ℤ)+1) (by positivity)
  linear_combination e

theorem fan_penult (r : ℕ) : F (r+4) r = (catalan (r+1) : ℤ) := by
  have h := F_next (p:=r+2) (k:=r) (by omega) (by omega)
  rw [show r+2+2=r+1+3 by omega,fan_top,show r+1+3=r+4 by omega] at h
  push_cast at h
  apply mul_left_cancel₀ (a:=2*((r:ℤ)+1)) (by positivity)
  linear_combination -h

theorem fan_antepenult (r : ℕ) : F (r+5) r = (catalan (r+2) : ℤ) - catalan (r+1) := by
  have h := F_next (p:=r+3) (k:=r) (by omega) (by omega)
  rw [show r+3+2=r+1+4 by omega,fan_penult,show r+1+4=r+5 by omega] at h
  have e := catalan_next (r+1)
  push_cast at e h
  apply mul_left_cancel₀ (a:=4*(r:ℤ)+6) (by positivity)
  linear_combination -h - e

private theorem cat_between {r : ℕ} (h : 0<r) :
    2*(catalan r:ℤ) ≤ catalan (r+1) ∧ (catalan (r+1):ℤ) ≤ 4*catalan r := by
  have eq := catalan_next r
  have hp : 0<(r:ℤ)+2 := by positivity
  have hr : 1≤(r:ℤ) := by exact_mod_cast h
  have hc : 0≤(catalan r:ℤ) := by positivity
  constructor
  · apply le_of_mul_le_mul_left (a:=(r:ℤ)+2) _ hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hc]
  · apply le_of_mul_le_mul_left (a:=(r:ℤ)+2) _ hp
    nlinarith

private theorem cat_product (a b : ℕ) : (catalan a:ℤ)*catalan b ≤ catalan (a+b+1) := by
  rw [catalan_succ']
  exact_mod_cast (Finset.single_le_sum (f:=fun ij : ℕ×ℕ => catalan ij.1 * catalan ij.2)
    (fun i _ => Nat.zero_le _) (show (a,b) ∈ HasAntidiagonal.antidiagonal (a+b) by simp))

theorem last_numeric (a b : ℕ) :
    let A : ℤ := catalan (a+b+3)
    let B : ℤ := catalan (a+b+2)
    let C : ℤ := catalan (a+b+1)
    let Z : ℤ := (catalan a:ℤ)*catalan b
    0≤A-B ∧ (A-B+2*C+Z)*(A-2*B) ≤ (A-B)^2 := by
  dsimp only
  have ⟨h1,_⟩ := cat_between (r:=a+b+1) (by omega)
  have ⟨h2,h3⟩ := cat_between (r:=a+b+2) (by omega)
  have h4 := cat_product a b
  have hb : 0 ≤ (catalan (a+b+2):ℤ) := by positivity
  constructor
  · linarith
  · nlinarith only [mul_nonneg hb (sub_nonneg.mpr h3),
      mul_nonneg (sub_nonneg.mpr h2) (by linarith only [h1, h4] :
        0 ≤ 3*((catalan (a+b+2):ℤ)-2*catalan (a+b+1))+
          2*((catalan (a+b+1):ℤ)-(catalan a:ℤ)*catalan b))]

end NearFan
end

section
namespace NearFan
open Finset

private theorem F_hi (a i : ℕ) (h : a < i) : F (a+3) i = 0 := by
  simp [F,show ¬a+3 ≤ 2 by omega, not_le_of_gt h]

private theorem P_hi (a b k : ℕ) (h : a+b < k) : P (a+b+6) (a+3) k = 0 := by
  unfold P
  rw [show a+b+6-(a+3)=b+3 by omega]
  apply sum_eq_zero
  intro i _
  by_cases hi : a < i
  · rw [F_hi a i hi,zero_mul]
  · rw [F_hi b (k-i) (by omega),mul_zero]

private theorem P_hi_eq (a b : ℕ) : P (a+b+6) (a+3) (a+b) = F (a+3) a * F (b+3) b := by
  unfold P
  rw [show a+b+6-(a+3)=b+3 by omega,Finset.sum_eq_single a]
  · rw [Nat.add_sub_cancel_left]
  · intro i hi ne
    by_cases h : a < i
    · rw [F_hi a i h,zero_mul]
    · rw [F_hi b (a+b-i) (by omega),mul_zero]
  · intro h; exact False.elim (h (mem_range.mpr (by omega)))

/-- The last three near-fan coefficients, from the last three ballot coefficients. -/
theorem right_values
    (top : ∀r : ℕ,F (r+3) r=(catalan r:ℤ))
    (pen : ∀r : ℕ,F (r+4) r=(catalan (r+1):ℤ))
    (ante : ∀r : ℕ,F (r+5) r=(catalan (r+2):ℤ)-catalan (r+1)) (a b : ℕ) :
    let s := a+b
    let A : ℤ := catalan (s+3)
    let B : ℤ := catalan (s+2)
    let C : ℤ := catalan (s+1)
    let Z : ℤ := catalan a*catalan b
    N (s+6) (a+3) (s+2)=A-B+2*C+Z ∧
    N (s+6) (a+3) (s+3)=A-B ∧ N (s+6) (a+3) (s+4)=A-2*B := by
  dsimp only
  let s:=a+b
  change N (s+6) (a+3) (s+2)=_ ∧ N (s+6) (a+3) (s+3)=_ ∧ N (s+6) (a+3) (s+4)=_
  have h1 : P (s+6) (a+3) (s+1)=0 := P_hi a b _ (by dsimp [s]; omega)
  have h2 : P (s+6) (a+3) (s+2)=0 := P_hi a b _ (by dsimp [s]; omega)
  have h3 : P (s+6) (a+3) (s+3)=0 := P_hi a b _ (by dsimp [s]; omega)
  have he : P (s+6) (a+3) s = (catalan a:ℤ)*catalan b := by rw [P_hi_eq a b,top,top]
  have h4 : F (s+5) (s+3)=0 := F_hi (s+2) _ (by omega)
  have h5 : F (s+5) (s+4)=0 := F_hi (s+2) _ (by omega)
  simp only [N,shift,if_pos (by omega : 1 ≤ s+2),if_pos (by omega : 2 ≤ s+2),
    if_pos (by omega : 1 ≤ s+3),if_pos (by omega : 2 ≤ s+3),if_pos (by omega : 1 ≤ s+4),if_pos (by omega : 2 ≤ s+4),
    show s+6-1=s+5 by omega,show s+2-1=s+1 by omega,show s+2-2=s by omega,
    show s+3-1=s+2 by omega,show s+3-2=s+1 by omega,show s+4-1=s+3 by omega,show s+4-2=s+2 by omega,
    h1,h2,h3,he,h4,h5]
  rw [ante (s+1),top (s+2),pen (s+1),ante s,pen (s+2),top (s+3)]
  dsimp [s]
  constructor
  · ring
  constructor <;> ring

end NearFan
end

section
namespace NearFan

/-- The ballot row and the entire one-flip correction are log-concave at every distance. -/
theorem finished : ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 1 ≤ k → F n (k-1)*F n (k+1) ≤ F n k^2 ∧
      ∀ j : ℕ, 2 ≤ j → j+2 ≤ n → N n j (k-1)*N n j (k+1) ≤ N n j k^2 := by
  apply finish_core edge_lc
  intro p q hp hq _
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨lo,mid,hi⟩ := right_values fan_top fan_penult fan_antepenult a b
  rw [show a.succ+b.succ+4=a+b+6 by omega,show a.succ+2=a+3 by omega,
    show a.succ+b.succ+1=a+b+3 by omega,show a.succ+b.succ+2=a+b+4 by omega,show a.succ+b.succ=a+b+2 by omega,
    lo,mid,hi]
  exact last_numeric a b

end NearFan
end

theorem OMA.solution : OMA.R_mo_511219_R1.H3 := NearFan.finished
