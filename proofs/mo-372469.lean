import OMAStatements.S_mo_372469

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hne : ‖v‖ * ‖v‖ ≠ 0 := mul_ne_zero hpos.ne' hpos.ne'
  constructor
  · rw [real_inner_self_eq_norm_mul_norm, div_self hne, Real.arccos_one]
  · rw [inner_neg_right, real_inner_self_eq_norm_mul_norm, norm_neg, neg_div, div_self hne,
      Real.arccos_neg_one]
