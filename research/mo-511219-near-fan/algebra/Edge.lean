import algebra.Sequence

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
#print axioms NearFan.fan_lc
