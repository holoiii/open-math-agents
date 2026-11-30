import Mathlib

namespace AssociaGrowth

theorem normalize_coupling {d j : ℕ} (hj : j < d) {a b m : ℝ}
    (h : |((j : ℝ) + 1) * b - ((d : ℝ) - j) * a| ≤ 4096 * j * m) :
    |b / (d.choose (j + 1) : ℝ) - a / (d.choose j : ℝ)| ≤
      4096 * j / ((d : ℝ) - j) * (m / (d.choose j : ℝ)) := by
  have hd : 0 < (d : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj)
  have hc : 0 < (d.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  have hn : 0 < (d.choose (j + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have step := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq d j)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] at step
  have ratio : b / (d.choose (j + 1) : ℝ) =
      ((j : ℝ) + 1) * b / (((d : ℝ) - j) * d.choose j) := by
    apply (div_eq_div_iff hn.ne' (mul_pos hd hc).ne').2
    linear_combination -b * step
  rw [ratio, show a / (d.choose j : ℝ) =
      (((d : ℝ) - j) * a) / (((d : ℝ) - j) * d.choose j) by
        field_simp, ← sub_div, abs_div, abs_of_pos (mul_pos hd hc)]
  calc
    _ ≤ (4096 * j * m) / (((d : ℝ) - j) * d.choose j) :=
      div_le_div_of_nonneg_right h (mul_pos hd hc).le
    _ = _ := by rw [div_mul_div_comm]

end AssociaGrowth
