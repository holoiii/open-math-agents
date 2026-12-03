import OMAReductions.R_Erdos359_erdos_359_parts_i_R1

-- Step Erdos359.erdos_359.parts.i.R1.H1
-- Credit: @xor2k

open Filter

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_i_R1.H1 := by
  intro h A hA
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max B 0)
  obtain ⟨m0, hm0⟩ := h A hA (2 * M₀)
  refine ⟨2 ^ m0, fun k hk => ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos m0) hk
  set m : ℕ := Nat.log 2 k
  have hm_ge : m0 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have h2m_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk_pos.ne'
  have hk_lt : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hA_mono : A (2 ^ m) ≤ A k := hA.2.1.monotone h2m_le
  have hA_ge : (2 * M₀) * 2 ^ m ≤ A (2 ^ m) := hm0 m hm_ge
  have hk_le : k ≤ 2 * 2 ^ m := by
    rw [pow_succ, mul_comm] at hk_lt
    omega
  have hprod : M₀ * k ≤ A k := by
    calc M₀ * k ≤ M₀ * (2 * 2 ^ m) := Nat.mul_le_mul_left M₀ hk_le
      _ = (2 * M₀) * 2 ^ m := by ring
      _ ≤ A (2 ^ m) := hA_ge
      _ ≤ A k := hA_mono
  have hprodR : (M₀ : ℝ) * (k : ℝ) ≤ (A k : ℝ) := by exact_mod_cast hprod
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hdiv : (M₀ : ℝ) ≤ (A k : ℝ) / (k : ℝ) := (le_div_iff₀ hkR).mpr hprodR
  exact le_trans (le_trans (le_max_left B 0) (le_of_lt hM₀)) hdiv
