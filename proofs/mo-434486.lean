import OMAStatements.S_mo_434486

theorem OMA.solution : type_of% @OMA.S_mo_434486.main := by
  intro f hf hdf h2
  exact convexOn_of_deriv2_nonneg convex_univ hf.continuous.continuousOn hf.differentiableOn
    hdf.differentiableOn (fun x _ => h2 x)
