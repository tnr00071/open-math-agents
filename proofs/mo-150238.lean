import OMAStatements.S_mo_150238

open OMA.S_mo_150238

theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  constructor
  · intro t
    refine ⟨?_, ?_, by simp [N]⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
  · intro b
    refine ⟨max 0 (1 - b), le_max_left _ _, ?_⟩
    simp only [N, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    linarith [le_max_right (0 : ℝ) (1 - b)]
