import OMAStatements.S_mo_319719

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hk_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have hhar_nonneg : (0 : ℚ) ≤ harmonic k := by
      rw [harmonic_eq_sum_Icc]
      exact Finset.sum_nonneg fun i _ => by positivity
    rw [harmonic_succ]
    push_cast
    have hmul : ((k : ℚ) + 1 + 1) * (harmonic k + ((k : ℚ) + 1)⁻¹) =
        ((k : ℚ) + 1) * harmonic k + harmonic k + ((k : ℚ) + 2) / ((k : ℚ) + 1) := by
      field_simp [hk_pos.ne']
      ring
    rw [hmul]
    have hdiv_pos : (0 : ℚ) < ((k : ℚ) + 2) / ((k : ℚ) + 1) := by positivity
    linarith
  refine ⟨hmono, fun c n m hn hm => ?_⟩
  apply hmono.injective
  have hn_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hm_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  have h1 : ((n : ℚ) + 1) * harmonic n = c := by
    rw [hn]
    field_simp [hn_pos.ne']
  have h2 : ((m : ℚ) + 1) * harmonic m = c := by
    rw [hm]
    field_simp [hm_pos.ne']
  exact h1.trans h2.symm
