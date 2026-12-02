import OMAStatements.S_mo_231973

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231973.main := by
  intro k l Q B hQtQ hQdet
  have hQt_det : Q.transpose.det = 1 := by
    rw [Matrix.det_transpose, hQdet]
  have hmul : Q.transpose * fromCols B (Q.submatrix id Sum.inr) =
      fromBlocks (Q.transpose.submatrix Sum.inl id * B) 0
        (Q.transpose.submatrix Sum.inr id * B) 1 := by
    ext (i | i) (j | j)
    · simp [Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromCols_apply_inl]
    · have h1 := congrFun (congrFun hQtQ (Sum.inl i)) (Sum.inr j)
      simpa [Matrix.mul_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inr,
        Matrix.one_apply] using h1
    · simp [Matrix.mul_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromCols_apply_inl]
    · have h1 := congrFun (congrFun hQtQ (Sum.inr i)) (Sum.inr j)
      simpa [Matrix.mul_apply, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inr,
        Matrix.one_apply] using h1
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hQt_det, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hdet
  exact hdet.symm
