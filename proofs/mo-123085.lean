import OMAStatements.S_mo_123085

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd _hSii hR l u
  have hrow : ∀ i : Fin n,
      (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i / d i := by
    intro i
    change ∑ j, R i j * (diagonal d *ᵥ u) j = (∑ j, S i j * u j) / d i
    simp only [Matrix.mulVec_diagonal, hR]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdj : d j ≠ 0 := (hd j).ne'
    have hdi : d i ≠ 0 := (hd i).ne'
    field_simp [hdi, hdj]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    rw [hrow i] at hi
    simp only [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul] at hi ⊢
    have hdi : d i ≠ 0 := (hd i).ne'
    field_simp [hdi] at hi
    linarith
  · intro h
    ext i
    have hi := congrFun h i
    rw [hrow i]
    simp only [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul] at hi ⊢
    have hdi : d i ≠ 0 := (hd i).ne'
    field_simp [hdi]
    linarith
