import OMAStatements.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have he0_x : OMA.S_mo_124923.e0 x = (1 - x)⁻¹ := by
    unfold OMA.S_mo_124923.e0
    exact (hasSum_geometric_of_abs_lt_one hx).tsum_eq
  have he0_0 : OMA.S_mo_124923.e0 0 = 1 := by
    unfold OMA.S_mo_124923.e0
    have h := hasSum_geometric_of_abs_lt_one (by norm_num : |(0 : ℝ)| < 1)
    simpa using h.tsum_eq
  have hprod : HasProd (fun i : ℕ => OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ i))
      (∏ i ∈ ({0} : Finset ℕ), OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ i)) := by
    apply hasProd_prod_of_ne_finset_one
    intro i hi
    have hi0 : i ≠ 0 := by simpa using hi
    simp [zero_pow hi0, he0_0]
  simpa [he0_x] using hprod
