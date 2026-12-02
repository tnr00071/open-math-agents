import OMAStatements.S_mo_429496

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 : |x| + |x - 1| ≤ 1 := by simpa using h 0
    constructor <;> by_contra hc <;> push_neg at hc
    · rw [abs_of_neg hc, abs_of_neg (by linarith)] at h0
      linarith
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h0
      linarith
  · rintro ⟨hx0, hx1⟩ z
    have h1 : |x| + |x - 1| = 1 := by
      rw [abs_of_nonneg hx0, abs_of_nonpos (by linarith)]
      ring
    rw [h1]
    have htri : |1 - z + z| ≤ |1 - z| + |z| := abs_add_le (1 - z) z
    have habs : |1 - z| = |z - 1| := abs_sub_comm 1 z
    simpa [habs, add_comm] using htri
