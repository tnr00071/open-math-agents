import OMAStatements.S_mo_68950

theorem OMA.solution : type_of% @OMA.S_mo_68950.main :=
  fun K V _ _ _ => ⟨_, ⟨Module.Basis.ofVectorSpace K V⟩⟩
