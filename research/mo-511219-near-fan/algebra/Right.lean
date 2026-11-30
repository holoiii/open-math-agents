import algebra.Sequence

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
