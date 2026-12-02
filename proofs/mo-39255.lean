import OMAStatements.S_mo_39255

theorem OMA.solution : type_of% @OMA.S_mo_39255.main := by
  intro n B v hB
  let col : Matrix (Fin n) Unit ℂ := Matrix.replicateCol Unit (fun _ : Fin n => (1 : ℂ))
  let row : Matrix Unit (Fin n) ℂ := Matrix.replicateRow Unit v
  have hmul : B + col * row = B * (1 + B⁻¹ * col * row) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
  rw [hmul, Matrix.det_mul]
  congr 1
  simpa [Matrix.mul_assoc] using Matrix.det_one_add_mul_comm (B⁻¹ * col) row
