import OMAStatements.S_mo_72250

theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  intro m n r s v w
  let M : Matrix (Fin m) (Fin n) ℝ :=
    fun i j => (if i = r then v j else 0) + (if i = s then w j else 0)
  let S : Submodule ℝ (Fin m → ℝ) :=
    Submodule.span ℝ ({Pi.single r (1 : ℝ), Pi.single s (1 : ℝ)} : Set (Fin m → ℝ))
  have hle : LinearMap.range M.mulVecLin ≤ S := by
    rintro _ ⟨x, rfl⟩
    have hmem_r : Pi.single r (1 : ℝ) ∈ S := Submodule.subset_span (by simp)
    have hmem_s : Pi.single s (1 : ℝ) ∈ S := Submodule.subset_span (by simp)
    have heq : M.mulVecLin x =
        (∑ j, v j * x j) • Pi.single r (1 : ℝ) + (∑ j, w j * x j) • Pi.single s (1 : ℝ) := by
      ext i
      rw [Matrix.mulVecLin_apply]
      simp only [Matrix.mulVec, dotProduct, M, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      · by_cases hi : i = r
        · subst hi; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hi, hi]
      · by_cases hi : i = s
        · subst hi; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hi, hi]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem_r) (Submodule.smul_mem _ _ hmem_s)
  calc M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ S := Submodule.finrank_mono hle
    _ ≤ ({Pi.single r (1 : ℝ), Pi.single s (1 : ℝ)} : Finset (Fin m → ℝ)).card := by
        simpa [S, Finset.coe_insert, Finset.coe_singleton] using
          finrank_span_le_card ({Pi.single r (1 : ℝ), Pi.single s (1 : ℝ)} : Set (Fin m → ℝ))
    _ ≤ 2 := Finset.card_le_two
