import algebra.Edge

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

#print axioms NearFan.last_numeric
#print axioms NearFan.fan_antepenult
