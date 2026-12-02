import OMAStatements.S_mo_344894

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hdet hdiv T
  choose U hU using fun i => hdiv P.det hdet (T i)
  refine ⟨OMA.S_mo_344894.matVecMul P.adjugate U, ?_⟩
  ext i
  simp only [OMA.S_mo_344894.matVecMul]
  trans (∑ k, (∑ j, P i j * P.adjugate j k) • U k)
  · have hmul := Matrix.mul_adjugate P
    have hdiag : ∀ k, ∑ j, P i j * P.adjugate j k = if i = k then P.det else 0 := by
      intro k
      have hk := congrFun (congrFun hmul i) k
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using hk
    simp only [hdiag]
    rw [Finset.sum_eq_single i]
    · simp [hU i]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
