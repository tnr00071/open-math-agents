import OMAStatements.S_mo_434913

theorem OMA.solution : type_of% @OMA.S_mo_434913.main := by
  intro α _ h
  obtain ⟨m, hm⟩ := zorn_le (α := α) fun c hc => h c hc
  exact ⟨m, hm⟩
