import Mathlib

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
