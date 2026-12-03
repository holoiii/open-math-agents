import OMAReductions.R_oeis_a185023_R1_H2_R1
import Mathlib

/-! Per class `n = 3^j q + r`: the first `j` iterates are linear in `q` with fixed residues mod `3`,
so `s` is explicit, and `(4n + 1) 256 ≤ 1025 n` turns `1025^s < 3^j 256^s` into the claim. -/

lemma OMA.A185023.s0 {v w : ℕ} (h : v = 3 * w) : OMA.S_oeis_a185023.f v = w := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_pos (by omega)]; omega

lemma OMA.A185023.s1 {v w : ℕ} (h : v = 3 * w + 1) : OMA.S_oeis_a185023.f v = 4 * w + 1 := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_neg (by omega), if_pos (by omega)]; omega

lemma OMA.A185023.s2 {v w : ℕ} (h : v = 3 * w + 2) : OMA.S_oeis_a185023.f v = 4 * w + 3 := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_neg (by omega), if_neg (by omega)]; omega

lemma OMA.A185023.ineq (n s k : ℕ) (hn : 256 ≤ n) (h : 1025 ^ s < 3 ^ k * 256 ^ s) :
    (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  have h1 : (4 * n + 1) * 256 ≤ 1025 * n := by omega
  have h2 : ((4 * n + 1) * 256) ^ s ≤ (1025 * n) ^ s := Nat.pow_le_pow_left h1 s
  rw [mul_pow, mul_pow] at h2
  have h3 : 1025 ^ s * n ^ s < 3 ^ k * 256 ^ s * n ^ s :=
    Nat.mul_lt_mul_of_pos_right h (by positivity)
  have h4 : (4 * n + 1) ^ s * 256 ^ s < (3 ^ k * n ^ s) * 256 ^ s := by
    calc (4 * n + 1) ^ s * 256 ^ s ≤ 1025 ^ s * n ^ s := h2
      _ < 3 ^ k * 256 ^ s * n ^ s := h3
      _ = (3 ^ k * n ^ s) * 256 ^ s := by ring
  exact Nat.lt_of_mul_lt_mul_right h4


lemma OMA.A185023.c4_4 (n : ℕ) (hn : 256 ≤ n) (h : n % 81 = 4) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 81 * q + 4 := ⟨n / 81, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 81 * q + 4 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 108 * q + 5 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s1 (v := 81 * q + 4) (w := 27 * q + 1) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 144 * q + 7 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s2 (v := 108 * q + 5) (w := 36 * q + 1) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 192 * q + 9 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s1 (v := 144 * q + 7) (w := 48 * q + 2) (by ring)]; ring
  have e4 : OMA.S_oeis_a185023.f^[4] n = 64 * q + 3 := by
    rw [Function.iterate_succ_apply', e3, OMA.A185023.s0 (v := 192 * q + 9) (w := 64 * q + 3) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 1 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 2 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 1 := by rw [e2]; omega
  have m3 : OMA.S_oeis_a185023.f^[3] n % 3 = 0 := by rw [e3]; omega
  refine ⟨4, by norm_num, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 3 4 hn (by norm_num)

lemma OMA.A185023.c4_14 (n : ℕ) (hn : 256 ≤ n) (h : n % 81 = 14) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 81 * q + 14 := ⟨n / 81, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 81 * q + 14 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 108 * q + 19 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s2 (v := 81 * q + 14) (w := 27 * q + 4) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 144 * q + 25 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s1 (v := 108 * q + 19) (w := 36 * q + 6) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 192 * q + 33 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s1 (v := 144 * q + 25) (w := 48 * q + 8) (by ring)]; ring
  have e4 : OMA.S_oeis_a185023.f^[4] n = 64 * q + 11 := by
    rw [Function.iterate_succ_apply', e3, OMA.A185023.s0 (v := 192 * q + 33) (w := 64 * q + 11) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 2 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 1 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 1 := by rw [e2]; omega
  have m3 : OMA.S_oeis_a185023.f^[3] n % 3 = 0 := by rw [e3]; omega
  refine ⟨4, by norm_num, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 3 4 hn (by norm_num)

lemma OMA.A185023.c4_26 (n : ℕ) (hn : 256 ≤ n) (h : n % 81 = 26) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 81 * q + 26 := ⟨n / 81, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 81 * q + 26 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 108 * q + 35 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s2 (v := 81 * q + 26) (w := 27 * q + 8) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 144 * q + 47 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s2 (v := 108 * q + 35) (w := 36 * q + 11) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 192 * q + 63 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s2 (v := 144 * q + 47) (w := 48 * q + 15) (by ring)]; ring
  have e4 : OMA.S_oeis_a185023.f^[4] n = 64 * q + 21 := by
    rw [Function.iterate_succ_apply', e3, OMA.A185023.s0 (v := 192 * q + 63) (w := 64 * q + 21) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 2 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 2 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 2 := by rw [e2]; omega
  have m3 : OMA.S_oeis_a185023.f^[3] n % 3 = 0 := by rw [e3]; omega
  refine ⟨4, by norm_num, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 3 4 hn (by norm_num)

lemma OMA.A185023.c4_37 (n : ℕ) (hn : 256 ≤ n) (h : n % 81 = 37) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 81 * q + 37 := ⟨n / 81, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 81 * q + 37 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 108 * q + 49 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s1 (v := 81 * q + 37) (w := 27 * q + 12) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 144 * q + 65 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s1 (v := 108 * q + 49) (w := 36 * q + 16) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 192 * q + 87 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s2 (v := 144 * q + 65) (w := 48 * q + 21) (by ring)]; ring
  have e4 : OMA.S_oeis_a185023.f^[4] n = 64 * q + 29 := by
    rw [Function.iterate_succ_apply', e3, OMA.A185023.s0 (v := 192 * q + 87) (w := 64 * q + 29) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 1 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 1 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 2 := by rw [e2]; omega
  have m3 : OMA.S_oeis_a185023.f^[3] n % 3 = 0 := by rw [e3]; omega
  refine ⟨4, by norm_num, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 3 4 hn (by norm_num)

lemma OMA.A185023.c4_44 (n : ℕ) (hn : 256 ≤ n) (h : n % 81 = 44) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 81 * q + 44 := ⟨n / 81, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 81 * q + 44 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 108 * q + 59 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s2 (v := 81 * q + 44) (w := 27 * q + 14) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 144 * q + 79 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s2 (v := 108 * q + 59) (w := 36 * q + 19) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 192 * q + 105 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s1 (v := 144 * q + 79) (w := 48 * q + 26) (by ring)]; ring
  have e4 : OMA.S_oeis_a185023.f^[4] n = 64 * q + 35 := by
    rw [Function.iterate_succ_apply', e3, OMA.A185023.s0 (v := 192 * q + 105) (w := 64 * q + 35) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 2 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 2 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 1 := by rw [e2]; omega
  have m3 : OMA.S_oeis_a185023.f^[3] n % 3 = 0 := by rw [e3]; omega
  refine ⟨4, by norm_num, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 3 4 hn (by norm_num)

lemma OMA.A185023.c4_55 (n : ℕ) (hn : 256 ≤ n) (h : n % 81 = 55) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 81 * q + 55 := ⟨n / 81, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 81 * q + 55 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 108 * q + 73 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s1 (v := 81 * q + 55) (w := 27 * q + 18) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 144 * q + 97 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s1 (v := 108 * q + 73) (w := 36 * q + 24) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 192 * q + 129 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s1 (v := 144 * q + 97) (w := 48 * q + 32) (by ring)]; ring
  have e4 : OMA.S_oeis_a185023.f^[4] n = 64 * q + 43 := by
    rw [Function.iterate_succ_apply', e3, OMA.A185023.s0 (v := 192 * q + 129) (w := 64 * q + 43) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 1 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 1 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 1 := by rw [e2]; omega
  have m3 : OMA.S_oeis_a185023.f^[3] n % 3 = 0 := by rw [e3]; omega
  refine ⟨4, by norm_num, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 3 4 hn (by norm_num)

lemma OMA.A185023.c4_67 (n : ℕ) (hn : 256 ≤ n) (h : n % 81 = 67) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 81 * q + 67 := ⟨n / 81, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 81 * q + 67 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 108 * q + 89 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s1 (v := 81 * q + 67) (w := 27 * q + 22) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 144 * q + 119 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s2 (v := 108 * q + 89) (w := 36 * q + 29) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 192 * q + 159 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s2 (v := 144 * q + 119) (w := 48 * q + 39) (by ring)]; ring
  have e4 : OMA.S_oeis_a185023.f^[4] n = 64 * q + 53 := by
    rw [Function.iterate_succ_apply', e3, OMA.A185023.s0 (v := 192 * q + 159) (w := 64 * q + 53) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 1 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 2 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 2 := by rw [e2]; omega
  have m3 : OMA.S_oeis_a185023.f^[3] n % 3 = 0 := by rw [e3]; omega
  refine ⟨4, by norm_num, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 3 4 hn (by norm_num)

lemma OMA.A185023.c4_77 (n : ℕ) (hn : 256 ≤ n) (h : n % 81 = 77) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 81 * q + 77 := ⟨n / 81, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 81 * q + 77 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 108 * q + 103 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s2 (v := 81 * q + 77) (w := 27 * q + 25) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 144 * q + 137 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s1 (v := 108 * q + 103) (w := 36 * q + 34) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 192 * q + 183 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s2 (v := 144 * q + 137) (w := 48 * q + 45) (by ring)]; ring
  have e4 : OMA.S_oeis_a185023.f^[4] n = 64 * q + 61 := by
    rw [Function.iterate_succ_apply', e3, OMA.A185023.s0 (v := 192 * q + 183) (w := 64 * q + 61) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 2 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 1 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 2 := by rw [e2]; omega
  have m3 : OMA.S_oeis_a185023.f^[3] n % 3 = 0 := by rw [e3]; omega
  refine ⟨4, by norm_num, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 3 4 hn (by norm_num)

theorem OMA.solution : OMA.R_oeis_a185023_R1_H2_R1.H3 := by
  intro n hn _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h
  · exact OMA.A185023.c4_4 n hn h
  · exact OMA.A185023.c4_14 n hn h
  · exact OMA.A185023.c4_26 n hn h
  · exact OMA.A185023.c4_37 n hn h
  · exact OMA.A185023.c4_44 n hn h
  · exact OMA.A185023.c4_55 n hn h
  · exact OMA.A185023.c4_67 n hn h
  · exact OMA.A185023.c4_77 n hn h
