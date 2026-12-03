import OMAReductions.R_oeis_a401368_R1

namespace OMA.A401368Window

open OMA.S_oeis_a401368

private def Claim (n : ℕ) : Prop :=
  ∃ p q : ℕ, IsTwinPrime p ∧ IsCousinPrime q ∧ p + q = 2 * n

private theorem block3 (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 18) : Claim n := by
  interval_cases n
  · exact ⟨3, 3, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 3, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 7, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 7, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 11, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 13, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 13, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 17, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 19, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 19, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 23, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 23, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 23, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 19, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 23, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 23, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block19 (n : ℕ) (hl : 19 ≤ n) (hu : n ≤ 34) : Claim n := by
  interval_cases n
  · exact ⟨19, 19, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 37, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 37, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 41, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 43, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 43, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 47, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 47, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 47, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 43, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 47, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 47, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 43, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 47, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 47, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 37, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block35 (n : ℕ) (hl : 35 ≤ n) (hu : n ≤ 50) : Claim n := by
  interval_cases n
  · exact ⟨3, 67, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 67, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 71, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 71, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 71, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 67, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 79, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 79, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 83, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 83, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 83, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 79, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 83, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 83, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 79, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 97, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block51 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 66) : Claim n := by
  interval_cases n
  · exact ⟨5, 97, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 101, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 103, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 103, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 107, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 109, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 109, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 113, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 113, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 113, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 109, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 113, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 113, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 109, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 127, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 127, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block67 (n : ℕ) (hl : 67 ≤ n) (hu : n ≤ 82) : Claim n := by
  interval_cases n
  · exact ⟨3, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 127, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 127, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨43, 109, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨41, 113, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 127, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 127, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨61, 103, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block83 (n : ℕ) (hl : 83 ≤ n) (hu : n ≤ 98) : Claim n := by
  interval_cases n
  · exact ⟨3, 163, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 163, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 167, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 167, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 167, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 163, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 167, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 167, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 163, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 167, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 167, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨61, 127, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨59, 131, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 163, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 163, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 193, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block99 (n : ℕ) (hl : 99 ≤ n) (hu : n ≤ 114) : Claim n := by
  interval_cases n
  · exact ⟨5, 193, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 197, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 197, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 197, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 193, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 197, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 197, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 193, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 197, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 197, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨109, 109, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨107, 113, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 193, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 193, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 223, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 223, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block115 (n : ℕ) (hl : 115 ≤ n) (hu : n ≤ 130) : Claim n := by
  interval_cases n
  · exact ⟨3, 227, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 223, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 227, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block131 (n : ℕ) (hl : 131 ≤ n) (hu : n ≤ 146) : Claim n := by
  interval_cases n
  · exact ⟨29, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨43, 223, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨41, 227, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨41, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨43, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨41, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨43, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨151, 127, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 277, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 277, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 281, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 281, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 281, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 277, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 281, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block147 (n : ℕ) (hl : 147 ≤ n) (hu : n ≤ 162) : Claim n := by
  interval_cases n
  · exact ⟨13, 281, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 277, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 281, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 281, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨73, 229, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨71, 233, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 277, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 277, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 307, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 307, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 311, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block163 (n : ℕ) (hl : 163 ≤ n) (hu : n ≤ 178) : Claim n := by
  interval_cases n
  · exact ⟨13, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 307, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 311, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨43, 307, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 349, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 349, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 353, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block179 (n : ℕ) (hl : 179 ≤ n) (hu : n ≤ 194) : Claim n := by
  interval_cases n
  · exact ⟨5, 353, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 353, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 349, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 353, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 353, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 349, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 353, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 353, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨61, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨59, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 349, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 349, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 379, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 379, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 383, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 383, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block195 (n : ℕ) (hl : 195 ≤ n) (hu : n ≤ 210) : Claim n := by
  interval_cases n
  · exact ⟨7, 383, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 379, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 383, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 383, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 379, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 397, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 397, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 397, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 397, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block211 (n : ℕ) (hl : 211 ≤ n) (hu : n ≤ 226) : Claim n := by
  interval_cases n
  · exact ⟨43, 379, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨41, 383, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 397, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 397, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 401, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨241, 193, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨239, 197, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨41, 397, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨43, 397, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 439, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 439, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 443, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 443, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 443, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 439, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block227 (n : ℕ) (hl : 227 ≤ n) (hu : n ≤ 242) : Claim n := by
  interval_cases n
  · exact ⟨11, 443, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 443, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 439, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 457, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 457, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 461, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 463, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 463, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 463, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 463, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block243 (n : ℕ) (hl : 243 ≤ n) (hu : n ≤ 258) : Claim n := by
  interval_cases n
  · exact ⟨19, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 457, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 487, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 487, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 491, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 491, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 491, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 487, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨3, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨5, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨7, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨11, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨13, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block259 (n : ℕ) (hl : 259 ≤ n) (hu : n ≤ 274) : Claim n := by
  interval_cases n
  · exact ⟨19, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨17, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨19, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨61, 463, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨59, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨29, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨31, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨73, 463, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨71, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨41, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨43, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨41, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨43, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨61, 487, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block275 (n : ℕ) (hl : 275 ≤ n) (hu : n ≤ 290) : Claim n := by
  interval_cases n
  · exact ⟨59, 491, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨61, 491, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨241, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨239, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨59, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨61, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨59, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨61, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨103, 463, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨101, 467, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨71, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨73, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨71, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨73, 503, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨139, 439, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨137, 443, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

private theorem block291 (n : ℕ) (hl : 291 ≤ n) (hu : n ≤ 300) : Claim n := by
  interval_cases n
  · exact ⟨139, 443, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨271, 313, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨269, 317, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨101, 487, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨103, 487, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨101, 491, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨103, 491, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨109, 487, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨107, 491, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩
  · exact ⟨101, 499, by unfold IsTwinPrime; decide +kernel, by unfold IsCousinPrime; decide +kernel, by decide⟩

theorem solve : OMA.R_oeis_a401368_R1.H1 := by
  intro n hn hlo
  by_cases h3 : n ≤ 18
  · exact block3 n (by omega) h3
  by_cases h19 : n ≤ 34
  · exact block19 n (by omega) h19
  by_cases h35 : n ≤ 50
  · exact block35 n (by omega) h35
  by_cases h51 : n ≤ 66
  · exact block51 n (by omega) h51
  by_cases h67 : n ≤ 82
  · exact block67 n (by omega) h67
  by_cases h83 : n ≤ 98
  · exact block83 n (by omega) h83
  by_cases h99 : n ≤ 114
  · exact block99 n (by omega) h99
  by_cases h115 : n ≤ 130
  · exact block115 n (by omega) h115
  by_cases h131 : n ≤ 146
  · exact block131 n (by omega) h131
  by_cases h147 : n ≤ 162
  · exact block147 n (by omega) h147
  by_cases h163 : n ≤ 178
  · exact block163 n (by omega) h163
  by_cases h179 : n ≤ 194
  · exact block179 n (by omega) h179
  by_cases h195 : n ≤ 210
  · exact block195 n (by omega) h195
  by_cases h211 : n ≤ 226
  · exact block211 n (by omega) h211
  by_cases h227 : n ≤ 242
  · exact block227 n (by omega) h227
  by_cases h243 : n ≤ 258
  · exact block243 n (by omega) h243
  by_cases h259 : n ≤ 274
  · exact block259 n (by omega) h259
  by_cases h275 : n ≤ 290
  · exact block275 n (by omega) h275
  exact block291 n (by omega) hn

end OMA.A401368Window

theorem OMA.solution : OMA.R_oeis_a401368_R1.H1 :=
  OMA.A401368Window.solve
