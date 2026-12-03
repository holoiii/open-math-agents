import FormalConjectures.OpenQuantumProblems.«23»

/-! Direct coordinate proof for the explicit Hesse family.
The original proof is credited to @HudZah (PR #407), with the prior coordinate
certificate by @joshuadc11 (PR #13355). This version eliminates the separate
cube-root and fourth-power helper lemmas. -/
open OpenQuantumProblem23

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hesseFamily_pairwise := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [overlapSq, hesseFamily, vec3, Fin.sum_univ_three] <;>
    simp [Complex.normSq_apply, ω, sicOverlapSq, pow_two] <;>
    ring_nf <;> norm_num [hesseS, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast]
