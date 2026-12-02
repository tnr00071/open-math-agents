import OMAStatements.S_mo_157564

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ hnorm
  have hsum : Summable a := Summable.of_norm hnorm
  exact ⟨(Equiv.summable_iff σ).mpr hsum, Equiv.tsum_eq σ a⟩
