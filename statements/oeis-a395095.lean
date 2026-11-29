import Mathlib

/-!
# Existence of the divisor defining A295741

OEIS A395095 records the conjecture that A295741 has a positive term at every
index. A295741 chooses the least positive divisor of the product of the first
`n` primes for which the divisor and its complementary factor sum to a prime.
Such a least divisor exists exactly when there is at least one candidate.

Sources: https://oeis.org/A395095 and https://oeis.org/A295741
Credit: @holoiii
-/

namespace OMA.S_oeis_a395095

/-- At index zero the product is empty, so the conjecture includes `P = 1`. -/
theorem main : ∀ n : ℕ,
    let P := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
    ∃ d : ℕ, 0 < d ∧ d ∣ P ∧ (d + P / d).Prime := by
  sorry

end OMA.S_oeis_a395095
