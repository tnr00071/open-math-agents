import OMAStatements.S_mo_279946

theorem OMA.solution : type_of% @OMA.S_mo_279946.main := by
  intro n v
  rw [Matrix.det_vandermonde]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, Finset.mem_Ioi, forall_const,
    sub_ne_zero]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij.symm (h i j hlt)
    · rfl
    · exact absurd hij (h j i hgt)
  · intro hinj i j hlt heq
    exact hlt.ne (hinj heq).symm
