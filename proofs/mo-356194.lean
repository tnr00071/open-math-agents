import OMAStatements.S_mo_356194

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨hM⟩
    refine ⟨{
      toFun := fun r => r • (1 : ℤ)
      map_one' := one_smul R (1 : ℤ)
      map_mul' := fun r s => by
        rw [mul_smul]
        have h : ∀ n : ℤ, r • n = n * (r • (1 : ℤ)) := by
          intro n
          have hn : n = n • (1 : ℤ) := by simp
          conv_lhs => rw [hn]
          rw [smul_comm]
          simp
        rw [h (s • (1 : ℤ)), mul_comm]
      map_zero' := zero_smul R (1 : ℤ)
      map_add' := fun r s => add_smul r s (1 : ℤ)
    }⟩
  · rintro ⟨φ⟩
    exact ⟨Module.compHom ℤ φ⟩
