import OMAStatements.S_mo_237999

open Matrix

-- In dimension two the proper block split makes D diagonal, so the congruence is symmetric.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237999.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,-1;0,0]
  have b := h 2 A (by intro i; fin_cases i <;> simp [A, Fin.sum_univ_two]) (by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    fin_cases i <;> norm_num [A, Fin.sum_univ_two]) (by
    rintro ⟨R,D,S,-,hs,ht,hD,hA⟩
    have hsplit : ∀ T : Finset (Fin 2), T.Nonempty → T ≠ Finset.univ →
        ((0:Fin 2) ∈ T ↔ (1:Fin 2) ∉ T) ∧ ((1:Fin 2) ∈ T ↔ (0:Fin 2) ∉ T) := by decide
    obtain ⟨h01,h10⟩ := hsplit S hs ht
    have hDt : Dᵀ = D := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hD 0 1 h01, hD 1 0 h10]
    have hAt : Aᵀ = A := by
      rw [hA, transpose_mul, transpose_mul, transpose_transpose, hDt, Matrix.mul_assoc]
    have e := congrFun (congrFun hAt 0) 1
    simp [A] at e) ![1,2]
  norm_num [A,dotProduct,mulVec,Fin.sum_univ_two] at b
