import OMAStatements.S_mo_393090

theorem OMA.solution : type_of% @OMA.S_mo_393090.main := by
  intro f a b x hf hf0 hax hxb hcross
  rcases hcross with hlt | hgt
  · have hmem : x - a ∈ Set.Icc (f 0) (f 1) := by
      rw [hf0]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf hmem
    exact ⟨t, ht, Or.inl (by linarith)⟩
  · have hmem : x - b ∈ Set.Icc (f 1) (f 0) := by
      rw [hf0]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf hmem
    exact ⟨t, ht, Or.inr (by linarith)⟩
