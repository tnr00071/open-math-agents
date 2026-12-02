import OMAStatements.S_mo_54295

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_54295.main := by
  intro n X Y
  ext ⟨i, j⟩
  have hvec : ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
      ((A ⊗ₖ B) *ᵥ Y.vec) (i, j) = (B * Y * A.transpose) j i := by
    intro A B
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.vec,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type]
    trans ∑ k : Fin n, ∑ l : Fin n, B j l * Y l k * A i k
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
  rw [Matrix.add_mulVec, Pi.add_apply, hvec X X, hvec X.transpose X.transpose]
  simp only [Matrix.vec, Matrix.add_apply, Matrix.transpose_transpose]
