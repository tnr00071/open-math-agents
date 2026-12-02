import OMAStatements.S_mo_68354

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro c₁₁ c₁₂ c₂₂
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl, rfl⟩
    refine ⟨sq_nonneg a, mul_nonneg ha hb, sq_nonneg b, by ring⟩
  · rintro ⟨h1, h2, h3, hsq⟩
    refine ⟨Real.sqrt c₁₁, Real.sqrt c₂₂, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sq_sqrt h1, ?_, Real.sq_sqrt h3⟩
    have hprod_sq : (Real.sqrt c₁₁ * Real.sqrt c₂₂) ^ 2 = c₁₂ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h3, hsq]
    nlinarith [mul_nonneg (Real.sqrt_nonneg c₁₁) (Real.sqrt_nonneg c₂₂)]
