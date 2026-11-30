import algebra.Core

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
