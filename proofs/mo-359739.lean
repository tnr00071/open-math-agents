import OMAStatements.S_mo_359739

theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => simp [OMA.S_mo_359739.u]
  | succ k ih =>
    simp only [OMA.S_mo_359739.u, Nat.cast_succ]
    have hu_nn : 0 ≤ OMA.S_mo_359739.u k := by linarith [show (0 : ℝ) ≤ (k : ℝ) / 4 by positivity]
    have hexp : 1 + OMA.S_mo_359739.u k + (OMA.S_mo_359739.u k) ^ 2 / 2 ≤ Real.exp (OMA.S_mo_359739.u k) := by
      have := Real.sum_le_exp_of_nonneg hu_nn 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hu_ge1 : 1 ≤ OMA.S_mo_359739.u k := by linarith [show (0 : ℝ) ≤ (k : ℝ) / 4 by positivity]
    nlinarith
