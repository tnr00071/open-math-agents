import OMAStatements.S_mo_65664

theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro hn
    lift n to ℕ using hn
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
    refine ⟨(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ), ?_⟩
    exact_mod_cast h.symm
  · rintro ⟨a, b, c, d, rfl⟩
    positivity
