import OMAStatements.S_mo_177396

theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  constructor
  · rintro ⟨C, hC⟩
    by_contra hgt
    push Not at hgt
    have hge : ∃ n : ℕ, C < ‖z‖ ^ n := by
      have h := tendsto_pow_atTop_atTop_of_one_lt hgt
      rw [Filter.tendsto_atTop] at h
      obtain ⟨n, hn⟩ := (h (C + 1)).exists
      exact ⟨n, by linarith⟩
    rcases hge with ⟨n, hn⟩
    have hle := hC n
    rw [norm_pow] at hle
    linarith
  · intro hle
    refine ⟨1, fun n => ?_⟩
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hle
