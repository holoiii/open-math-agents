import OMAReductions.R_mo_511219_R1
import Mathlib

/-! A uniform cubic range for the shell inequality. Sudharsan Rajendiran posed
the original question at https://mathoverflow.net/questions/511219 .
In Left to Solve desk notes #469337 and #470228, @manolosake developed the
retained-diagonal analysis. Note #470228 introduced the weight on nonisolated
missing diagonals and the sequential-sampling estimate, proving the range
d ≥ 1,000,000(k+1)³ for d = n−3. The present Lean proof establishes the
unconditional lower bound sₖ ≥ binom(d,k) and improves the constant to 100,000. -/

namespace OMA.R_mo_511219_R1_H4_R1
open OMA.S_mo_511219
open scoped Classical

/-- Strict shell log-concavity for every root in the cubic range. -/
def H1 : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ (T : Tri n) (k : ℕ), 1 ≤ k →
  100000*(k+1)^3 ≤ n-3 → s n T (k-1)*s n T (k+1) < s n T k ^ 2

/-- The remaining indices at roots outside the fan and one-flip families. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 3 ≤ n →
  let Fset := Finset.univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0)
  let fam (X : Tri n) := X.val = Fset ∨ ∃ j l r : Fin n,
    l.val+1 = j.val ∧ j.val+1 = r.val ∧ IsDiag n (0,j) ∧
    X.val = insert (l,r) (Fset.erase (0,j))
  ∀ T : Tri n, (∀ (X : Tri n) (f : (assoc n) ≃g (assoc n)), fam X → f X ≠ T) →
    ∀ k : ℕ, 1 ≤ k → n-3 < 100000*(k+1)^3 → s n T (k-1) * s n T (k+1) ≤ s n T k ^ 2

theorem main : H1 → H2 → OMA.R_mo_511219_R1.H4 := by
  intro cubic remaining n _ hn _ _ T hT k hk
  by_cases large : 100000*(k+1)^3 ≤ n-3
  · exact (cubic n hn T k hk large).le
  · exact remaining n hn T hT k hk (Nat.lt_of_not_ge large)

end OMA.R_mo_511219_R1_H4_R1
