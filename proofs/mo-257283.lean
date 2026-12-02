import OMAStatements.S_mo_257283

open OMA.S_mo_257283

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  let S : Set (EuclideanSpace ℂ (Fin n)) := {x | ‖x‖ ≤ b}
  have hS_eq : S = Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) b := by
    ext x
    simp [S, Metric.mem_closedBall, dist_zero_right]
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact isCompact_closedBall _ _
  have hS_ne : S.Nonempty := ⟨0, by simp [S, hb]⟩
  have hcont : Continuous (outputNorm A) := by
    unfold outputNorm
    refine continuous_finset_sum _ fun i _ => ?_
    refine Continuous.norm ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum _ fun j _ => ?_
    exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) j))
  obtain ⟨x₀, hx₀S, hx₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
  have hzero : outputNorm A 0 = 0 := by
    simp [outputNorm]
  have hnonneg : ∀ x, 0 ≤ outputNorm A x := fun x =>
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hscale : ∀ (s : ℝ) (x : EuclideanSpace ℂ (Fin n)), 0 ≤ s →
      outputNorm A ((s : ℂ) • x) = s * outputNorm A x := by
    intro s x hs
    simp only [outputNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : (A.mulVec (WithLp.ofLp ((s : ℂ) • x))) i =
        (s : ℂ) * (A.mulVec (WithLp.ofLp x)) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change A i j * ((s : ℂ) * x.ofLp j) = (s : ℂ) * (A i j * x.ofLp j)
      ring
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  refine ⟨x₀, hx₀S, ?_⟩
  ext t
  constructor
  · rintro ⟨x, hxS, rfl⟩
    exact ⟨hnonneg x, hx₀_max hxS⟩
  · rintro ⟨ht0, htle⟩
    by_cases hM : outputNorm A x₀ = 0
    · refine ⟨0, by simp [hb], ?_⟩
      rw [hzero]
      linarith
    · have hM_pos : 0 < outputNorm A x₀ :=
        lt_of_le_of_ne (hnonneg x₀) (Ne.symm hM)
      let s : ℝ := t / outputNorm A x₀
      have hs0 : 0 ≤ s := div_nonneg ht0 hM_pos.le
      have hs1 : s ≤ 1 := (div_le_one hM_pos).mpr htle
      refine ⟨(s : ℂ) • x₀, ?_, ?_⟩
      · show ‖(s : ℂ) • x₀‖ ≤ b
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
        calc
          s * ‖x₀‖ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg x₀)
          _ = ‖x₀‖ := one_mul _
          _ ≤ b := hx₀S
      · rw [hscale s x₀ hs0]
        exact div_mul_cancel₀ t hM
