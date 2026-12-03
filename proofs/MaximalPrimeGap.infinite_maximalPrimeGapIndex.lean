import FormalConjectures.Wikipedia.MaximalPrimeGap

/-! A block of composite numbers after a factorial forces a prime gap of any prescribed size. -/

open MaximalPrimeGap Nat

theorem OMA.solution : type_of% @MaximalPrimeGap.infinite_maximalPrimeGapIndex := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  set M := (Finset.range (N + 1)).sup primeGap
  have hex : ∃ n, M < primeGap n := by
    -- Every number from (M + 1)! + 2 through (M + 1)! + M + 1 is composite.
    set F := (M + 1)!
    have hF : 0 < F := factorial_pos _
    set c := count Nat.Prime (F + 2)
    have hc : 0 < c := (show 0 < count Nat.Prime 3 by decide).trans_le
      (count_monotone _ (by omega))
    have hlo : nth Nat.Prime (c - 1) < F + 2 := nth_lt_of_lt_count (by omega)
    have hhi : F + 2 ≤ nth Nat.Prime c := le_nth_count infinite_setOfPred_prime _
    have hfar : F + M + 1 < nth Nat.Prime c := by
      by_contra! h
      set d := nth Nat.Prime c - F
      have hd : d ∣ nth Nat.Prime c := by
        rw [show nth Nat.Prime c = F + d by omega]
        exact (dvd_factorial (by omega) (by omega)).add dvd_rfl
      exact not_prime_of_dvd_of_lt hd (by omega) (by omega) (prime_nth_prime c)
    refine ⟨c - 1, ?_⟩
    rw [primeGap, show c - 1 + 1 = c by omega]
    omega
  refine ⟨Nat.find hex, fun m hm => (not_lt.1 (Nat.find_min hex hm)).trans_lt (Nat.find_spec hex), ?_⟩
  by_contra! h
  exact (Finset.le_sup (f := primeGap) (Finset.mem_range.2 (by omega))).not_gt (Nat.find_spec hex)
