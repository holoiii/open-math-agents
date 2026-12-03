import OMAStatements.S_oeis_a070251

open OMA.S_oeis_a070251 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070251.main) := fun h => by
  have e : a 35 = 18522000000 := by decide
  refine absurd (h.1 35 (by rw [e]; norm_num) ⟨by rw [e]; norm_num, fun p hp hd => ?_⟩) (by rw [e]; norm_num)
  rw [e] at hd ⊢
  have := Nat.mem_primeFactors.2 ⟨hp, hd, by norm_num⟩
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at this
  rcases this with rfl | rfl | rfl | rfl <;> norm_num
