import OMAStatements.S_mo_315624

theorem OMA.solution : type_of% @OMA.S_mo_315624.main :=
  fun μ ν _ _ h => MeasureTheory.Measure.withDensity_rnDeriv_eq μ ν h
