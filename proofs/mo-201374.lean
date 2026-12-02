import OMAStatements.S_mo_201374

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_201374.main := by
  intro s a b c hdiam
  rcases hdiam with ⟨ha, hmid⟩
  set u := a - s.center
  set v := b - s.center
  have hca : c - s.center = -u := by
    have hm : s.center = (1 / 2 : ℝ) • (a + c) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv] at hmid
      simpa [one_div] using hmid.symm
    have hsum : (a - s.center) + (c - s.center) = 0 := by
      rw [hm]
      ext i
      simp
      ring
    exact eq_neg_of_add_eq_zero_right hsum
  have ha_norm : ‖u‖ ^ 2 = s.radius ^ 2 := by
    have h := EuclideanGeometry.mem_sphere.mp ha
    rw [dist_eq_norm] at h
    rw [h]
  have hinner_eq : ⟪a - b, c - b⟫ = ‖v‖ ^ 2 - s.radius ^ 2 := by
    have h1 : a - b = u - v := by simp only [u, v]; abel
    have h2 : c - b = -u - v := by
      have : c - b = (c - s.center) - v := by simp only [v]; abel
      rw [this, hca]
    rw [h1, h2, inner_sub_left, inner_sub_right u (-u) v, inner_sub_right v (-u) v,
      inner_neg_right u u, inner_neg_right v u, real_inner_comm v u,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha_norm]
    ring
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, hinner_eq, sub_eq_zero,
    EuclideanGeometry.mem_sphere, dist_eq_norm]
  have hr : 0 ≤ s.radius := by
    have h := EuclideanGeometry.mem_sphere.mp ha
    rw [← h]
    exact dist_nonneg
  constructor
  · intro hsq
    nlinarith [norm_nonneg v]
  · intro h
    rw [h]
