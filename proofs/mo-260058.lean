import OMAStatements.S_mo_260058

theorem OMA.solution : type_of% @OMA.S_mo_260058.main := by
  intro n k B u v
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply]
  trans ∑ i : Fin n, ∑ j : Fin n, u i * ((B ^ k) i j * v j)
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
