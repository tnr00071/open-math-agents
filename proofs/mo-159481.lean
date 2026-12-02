import OMAStatements.S_mo_159481

theorem OMA.solution : type_of% @OMA.S_mo_159481.main :=
  fun _ _ _ _ hf hg => Function.Embedding.schroeder_bernstein hf hg
