import OMAStatements.S_mo_204206

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_204206.main := by
  intro n
  simpa [Fintype.card_fin] using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin n))
