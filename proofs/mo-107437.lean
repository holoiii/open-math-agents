import OMAStatements.S_mo_107437
import Mathlib

open Matrix OMA.S_mo_107437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107437.main) := by
  intro h
  have hM : ((blockM (0 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)) = 0 := by
    ext (i | i) (j | j) <;> simp [blockM]
  have h0 : (0 : ℂ) ∈ ((blockM (0 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)).charpoly.roots.erase 0 := by
    rw [hM, Matrix.charpoly_zero, Fintype.card_sum, Fintype.card_fin]
    simp [two_smul]
  simpa using h 1 0 (fun _ _ => .inl rfl) (fun u v => Subsingleton.elim u v ▸ .refl) 0 h0
