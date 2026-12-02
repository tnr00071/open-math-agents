import OMAStatements.S_mo_437250

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb₁ h1 h2
  have hmul : b₁ * (w₁ ^ q ^ n * w₂ ^ q ^ m - w₁ ^ q ^ m * w₂ ^ q ^ n) =
      (b₁ * w₁ ^ q ^ n + b₂ * w₂ ^ q ^ n) * w₂ ^ q ^ m -
      (b₁ * w₁ ^ q ^ m + b₂ * w₂ ^ q ^ m) * w₂ ^ q ^ n := by ring
  rw [h1, h2] at hmul
  simp only [zero_mul, sub_self] at hmul
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd h hb₁
  · exact sub_eq_zero.mp h
