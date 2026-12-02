import OMAStatements.S_mo_423993

open InnerProductSpace OMA.S_mo_423993

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hlog_ne : Real.log R - Real.log r ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.log_lt_log hr hR))
  refine ⟨?_, ?_, ?_⟩
  · intro z hzr _hzR
    have hz_ne : z ≠ 0 := by
      intro h0
      subst h0
      simp at hzr
      linarith
    have hlog : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
      (analyticAt_id : AnalyticAt ℂ id z).harmonicAt_log_norm hz_ne
    have hsub : HarmonicAt (fun w : ℂ => Real.log ‖w‖ - Real.log r) z :=
      hlog.sub (harmonicAt_const (Real.log r))
    have hmul : HarmonicAt
        (fun w : ℂ => ((b - a) / (Real.log R - Real.log r)) * (Real.log ‖w‖ - Real.log r)) z := by
      convert hsub.const_smul (c := (b - a) / (Real.log R - Real.log r)) using 1
      ext w
      rfl
    exact (harmonicAt_const a).add hmul
  · intro z hz
    simp [OMA.S_mo_423993.solution, hz]
  · intro z hz
    simp only [OMA.S_mo_423993.solution, hz]
    field_simp [hlog_ne]
    ring
