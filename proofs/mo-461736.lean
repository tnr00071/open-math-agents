import OMAStatements.S_mo_461736

theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro K _ _ x y B hy hcurve
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  constructor
  · intro h
    have hmul : (3 * x ^ 2) ^ 2 = 3 * x * (2 * y) ^ 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 h2y)] at h
      exact h
    have hzero : 3 * x * (x ^ 3 + 4 * B) =
        (3 * x * (2 * y) ^ 2 - (3 * x ^ 2) ^ 2) - 12 * x * (y ^ 2 - (x ^ 3 + B)) := by ring
    rw [hzero, hmul, hcurve]
    ring
  · intro h
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h2y)]
    have hdiff : (3 * x ^ 2) ^ 2 - 3 * x * (2 * y) ^ 2 =
        -(3 * x * (x ^ 3 + 4 * B)) - 12 * x * (y ^ 2 - (x ^ 3 + B)) := by ring
    have heq0 : (3 * x ^ 2) ^ 2 - 3 * x * (2 * y) ^ 2 = 0 := by
      rw [hdiff, h, hcurve]
      ring
    exact sub_eq_zero.mp heq0
