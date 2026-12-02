import OMAStatements.S_mo_384150

theorem OMA.solution : type_of% @OMA.S_mo_384150.main := by
  intro f x x₀ n hx hf hd
  exact taylor_mean_remainder_lagrange hx hf hd
