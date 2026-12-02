import OMAStatements.S_mo_324762

theorem OMA.solution : type_of% @OMA.S_mo_324762.main := by
  intro A _ B I
  let f : B →+* A ⧸ I := (Ideal.Quotient.mk I).comp B.subtype
  have hker : RingHom.ker f = I.comap B.subtype := by
    ext x
    simp [f, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivRange f)⟩
