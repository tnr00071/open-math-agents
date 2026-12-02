import OMAStatements.S_mo_347216

theorem OMA.solution : type_of% @OMA.S_mo_347216.main :=
  fun _ A => Matrix.mul_adjugate A
