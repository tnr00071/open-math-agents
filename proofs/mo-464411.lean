import OMAStatements.S_mo_464411
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

namespace OMA.P_mo_464411
open OMA.S_mo_464411
open Filter MeasureTheory Set
open scoped ContDiff Topology

-- ============================================================================
-- Section 1: Continuous-kernel integral Gronwall lemma
-- ============================================================================

private lemma gronwall_continuous {a b C : ℝ} (hab : a ≤ b) (_hC : 0 ≤ C)
    {K f : ℝ → ℝ} (hK_cont : ContinuousOn K (Icc a b)) (hK_nn : ∀ t ∈ Icc a b, 0 ≤ K t)
    (hf_cont : ContinuousOn f (Icc a b)) (_hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hineq : ∀ x ∈ Icc a b, f x ≤ C + ∫ t in a..x, K t * f t) :
    ∀ x ∈ Icc a b, f x ≤ C * Real.exp (∫ t in a..x, K t) := by
  let H : ℝ → ℝ := fun x => ∫ t in a..x, K t
  let G : ℝ → ℝ := fun x => C + ∫ t in a..x, K t * f t
  let Q : ℝ → ℝ := fun x => G x * Real.exp (-H x)
  have hK_int : ∀ x ∈ Icc a b, IntervalIntegrable K volume a x := fun x hx =>
    (hK_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab) hx)).intervalIntegrable
  have hKf_cont : ContinuousOn (fun t => K t * f t) (Icc a b) := hK_cont.mul hf_cont
  have hKf_int : ∀ x ∈ Icc a b, IntervalIntegrable (fun t => K t * f t) volume a x := fun x hx =>
    (hKf_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab) hx)).intervalIntegrable
  have hH_cont : ContinuousOn H (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) (f := K) (μ := volume)
      (by rw [uIcc_of_le hab]; exact hK_cont.integrableOn_Icc)
    rwa [uIcc_of_le hab] at h
  have hG_cont : ContinuousOn G (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) (f := fun t => K t * f t) (μ := volume)
      (by rw [uIcc_of_le hab]; exact hKf_cont.integrableOn_Icc)
    rw [uIcc_of_le hab] at h
    exact continuousOn_const.add h
  have hQ_cont : ContinuousOn Q (Icc a b) :=
    hG_cont.mul (Real.continuous_exp.comp_continuousOn hH_cont.neg)
  have hQ_deriv : ∀ x ∈ Ioo a b, HasDerivAt Q ((K x * f x - K x * G x) * Real.exp (-H x)) x := by
    intro x hx
    have hx_icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hH_d : HasDerivAt H (K x) x :=
      intervalIntegral.integral_hasDerivAt_right (hK_int x hx_icc)
        ⟨Icc a b, hnhds, hK_cont.aestronglyMeasurable measurableSet_Icc⟩
        (hK_cont.continuousAt hnhds)
    have hG_d : HasDerivAt G (K x * f x) x := by
      have := intervalIntegral.integral_hasDerivAt_right (hKf_int x hx_icc)
        ⟨Icc a b, hnhds, hKf_cont.aestronglyMeasurable measurableSet_Icc⟩
        (hKf_cont.continuousAt hnhds)
      simpa [G] using this.const_add C
    have hE_d : HasDerivAt (fun t => Real.exp (-H t)) (Real.exp (-H x) * (-K x)) x :=
      (hH_d.neg).exp
    have hmul_eq : K x * f x * Real.exp (-H x) + G x * (Real.exp (-H x) * -K x) =
        (K x * f x - K x * G x) * Real.exp (-H x) := by ring
    exact hmul_eq ▸ hG_d.mul hE_d
  have hQ_anti : AntitoneOn Q (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hQ_cont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hQ_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hQ_deriv x hx).deriv]
      have hx_icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
      have h1 : K x * f x - K x * G x ≤ 0 := by
        have hfg : f x ≤ G x := hineq x hx_icc
        have hK0 : 0 ≤ K x := hK_nn x hx_icc
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
  intro x hx
  have hQx : Q x ≤ Q a := hQ_anti (left_mem_Icc.mpr hab) hx hx.1
  have hQa : Q a = C := by simp [Q, G, H]
  rw [hQa] at hQx
  have hGx : G x ≤ C * Real.exp (H x) := by
    have hmul := mul_le_mul_of_nonneg_right hQx (Real.exp_pos (H x)).le
    have hcancel : Q x * Real.exp (H x) = G x := by
      dsimp only [Q]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  exact le_trans (hineq x hx) hGx

-- ============================================================================
-- Section 2: Norm bounds on `system` and L² → L¹ convergence helpers
-- ============================================================================

private noncomputable def sysCoeff (u : ℝ → ℂ) (lam : ℂ) (t : ℝ) : ℝ :=
  1 + ‖lam‖ + ‖u t‖ + ‖u t‖ ^ 2

private lemma sysCoeff_nonneg (u : ℝ → ℂ) (lam : ℂ) (t : ℝ) : 0 ≤ sysCoeff u lam t := by
  unfold sysCoeff; positivity

private lemma norm_system_le (u : ℝ → ℂ) (lam : ℂ) (t : ℝ) (v : Eigenstate) :
    ‖system u lam t v‖ ≤ sysCoeff u lam t * ‖v‖ := by
  unfold system sysCoeff
  rw [Prod.norm_def]
  have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hv2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  apply max_le
  · calc ‖u t * v.1 + v.2‖ ≤ ‖u t * v.1‖ + ‖v.2‖ := norm_add_le _ _
      _ = ‖u t‖ * ‖v.1‖ + ‖v.2‖ := by rw [norm_mul]
      _ ≤ ‖u t‖ * ‖v‖ + ‖v‖ := by nlinarith [norm_nonneg (u t)]
      _ ≤ (1 + ‖lam‖ + ‖u t‖ + ‖u t‖ ^ 2) * ‖v‖ := by nlinarith [norm_nonneg lam, sq_nonneg ‖u t‖]
  · calc ‖-(lam + u t ^ 2) * v.1 - u t * v.2‖
        ≤ ‖-(lam + u t ^ 2) * v.1‖ + ‖u t * v.2‖ := norm_sub_le _ _
      _ = ‖lam + u t ^ 2‖ * ‖v.1‖ + ‖u t‖ * ‖v.2‖ := by rw [norm_mul, norm_neg, norm_mul]
      _ ≤ (‖lam‖ + ‖u t‖ ^ 2) * ‖v‖ + ‖u t‖ * ‖v‖ := by
          have h1 : ‖lam + u t ^ 2‖ ≤ ‖lam‖ + ‖u t‖ ^ 2 :=
            le_trans (norm_add_le lam (u t ^ 2)) (by rw [norm_pow])
          have h2 : 0 ≤ ‖lam‖ + ‖u t‖ ^ 2 := by positivity
          nlinarith [norm_nonneg (u t), norm_nonneg (v.1), norm_nonneg (v.2), norm_nonneg (lam + u t ^ 2)]
      _ ≤ (1 + ‖lam‖ + ‖u t‖ + ‖u t‖ ^ 2) * ‖v‖ := by nlinarith

private lemma system_sub_v (u : ℝ → ℂ) (lam : ℂ) (t : ℝ) (v w : Eigenstate) :
    system u lam t v - system u lam t w = system u lam t (v - w) := by
  ext <;> simp only [system, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma norm_system_sub_param_le (u₁ u₂ : ℝ → ℂ) (lam₁ lam₂ : ℂ) (t : ℝ) (v : Eigenstate) :
    ‖system u₁ lam₁ t v - system u₂ lam₂ t v‖ ≤
      (‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * (1 + ‖u₁ t‖ + ‖u₂ t‖)) * ‖v‖ := by
  have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hv2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  rw [Prod.norm_def]
  apply max_le
  · have h1 : (system u₁ lam₁ t v - system u₂ lam₂ t v).1 = (u₁ t - u₂ t) * v.1 := by
      simp only [system, Prod.fst_sub]; ring
    rw [h1, norm_mul]
    have hdu : 0 ≤ ‖u₁ t - u₂ t‖ := norm_nonneg _
    have h1v : ‖u₁ t - u₂ t‖ * ‖v.1‖ ≤ ‖u₁ t - u₂ t‖ * ‖v‖ := mul_le_mul_of_nonneg_left hv1 hdu
    have hrest : 0 ≤ (‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * (‖u₁ t‖ + ‖u₂ t‖)) * ‖v‖ := by positivity
    linarith
  · have h2 : (system u₁ lam₁ t v - system u₂ lam₂ t v).2 =
        -((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)) * v.1 - (u₁ t - u₂ t) * v.2 := by
      simp only [system, Prod.snd_sub]; ring
    rw [h2]
    have hdu : 0 ≤ ‖u₁ t - u₂ t‖ := norm_nonneg _
    have hA : ‖-((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t))‖ ≤
        ‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * (‖u₁ t‖ + ‖u₂ t‖) := by
      rw [norm_neg]
      calc ‖(lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)‖
          ≤ ‖lam₁ - lam₂‖ + ‖(u₁ t - u₂ t) * (u₁ t + u₂ t)‖ := norm_add_le _ _
        _ = ‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * ‖u₁ t + u₂ t‖ := by rw [norm_mul]
        _ ≤ ‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * (‖u₁ t‖ + ‖u₂ t‖) := by
            gcongr; exact norm_add_le _ _
    calc ‖-((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)) * v.1 - (u₁ t - u₂ t) * v.2‖
        ≤ ‖-((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)) * v.1‖ + ‖(u₁ t - u₂ t) * v.2‖ :=
          norm_sub_le _ _
      _ = ‖-((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t))‖ * ‖v.1‖ + ‖u₁ t - u₂ t‖ * ‖v.2‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * (‖u₁ t‖ + ‖u₂ t‖)) * ‖v‖ + ‖u₁ t - u₂ t‖ * ‖v‖ := by
          have h0 : 0 ≤ ‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * (‖u₁ t‖ + ‖u₂ t‖) := by positivity
          nlinarith [norm_nonneg (v.1), norm_nonneg (v.2)]
      _ = (‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * (1 + ‖u₁ t‖ + ‖u₂ t‖)) * ‖v‖ := by ring

private lemma memLp_two_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : Integrable (fun t => ‖f t‖ ^ 2) μ := by
  have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma integral_sq_eq_eLpNorm_sq {a b : ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    ∫ t in Icc a b, ‖f t‖ ^ 2 = (eLpNorm f 2 (volume.restrict (Icc a b))).toReal ^ 2 := by
  let μ := volume.restrict (Icc a b)
  have h1 : eLpNorm f 2 μ = (∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp
  have h2 : (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [h1, ← ENNReal.rpow_mul]
    norm_num
  have h3 : ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ) := by
    have heq : (fun t => ‖f t‖ₑ ^ (2 : ℝ)) = fun t => ENNReal.ofReal (‖f t‖ ^ 2) := by
      funext t
      rw [← Real.rpow_two ‖f t‖, ← ofReal_norm,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (memLp_two_integrable_sq hf)
      (Eventually.of_forall fun t => sq_nonneg _)]
  have h4 : ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ) = (eLpNorm f 2 μ) ^ (2 : ℝ) := h3.symm.trans h2.symm
  have h5 : (ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ)).toReal = ((eLpNorm f 2 μ) ^ (2 : ℝ)).toReal :=
    congrArg ENNReal.toReal h4
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), ← ENNReal.toReal_rpow,
    Real.rpow_two] at h5
  exact h5

private lemma integrable_mul_of_memLp_two {a b : ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    Integrable (fun t => ‖f t‖ * ‖g t‖) (volume.restrict (Icc a b)) := by
  refine (((memLp_two_integrable_sq hf).add (memLp_two_integrable_sq hg)).div_const 2).mono'
    (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm) ?_
  filter_upwards with t
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)]

private lemma integral_mul_le_amgm {a b c : ℝ} (hc : 0 < c) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    ∫ t in Icc a b, ‖f t‖ * ‖g t‖ ≤
      (1 / (2 * c)) * (∫ t in Icc a b, ‖f t‖ ^ 2) + (c / 2) * (∫ t in Icc a b, ‖g t‖ ^ 2) := by
  have hpt : ∀ t, ‖f t‖ * ‖g t‖ ≤ (1 / (2 * c)) * ‖f t‖ ^ 2 + (c / 2) * ‖g t‖ ^ 2 := by
    intro t
    have hsq : 0 ≤ (‖f t‖ / Real.sqrt c - ‖g t‖ * Real.sqrt c) ^ 2 := sq_nonneg _
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hexp : (‖f t‖ / Real.sqrt c - ‖g t‖ * Real.sqrt c) ^ 2 =
        ‖f t‖ ^ 2 / c - 2 * (‖f t‖ * ‖g t‖) + c * ‖g t‖ ^ 2 := by
      field_simp [hsc]; rw [hsqc]; ring
    have hdiv : (1 / (2 * c)) * ‖f t‖ ^ 2 = ‖f t‖ ^ 2 / c / 2 := by
      field_simp [hc.ne']
    linarith
  have hsum_int : Integrable (fun t => (1 / (2 * c)) * ‖f t‖ ^ 2 + (c / 2) * ‖g t‖ ^ 2)
      (volume.restrict (Icc a b)) :=
    ((memLp_two_integrable_sq hf).const_mul (1 / (2 * c))).add
      ((memLp_two_integrable_sq hg).const_mul (c / 2))
  have hle := integral_mono (integrable_mul_of_memLp_two hf hg) hsum_int hpt
  rw [integral_add ((memLp_two_integrable_sq hf).const_mul _)
    ((memLp_two_integrable_sq hg).const_mul _),
    integral_const_mul, integral_const_mul] at hle
  exact hle

private lemma tendsto_integral_param_diff {a b : ℝ} (hab : a < b)
    {u : ℝ → ℂ} {U : ℕ → ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Icc a b)))
    (hU : ∀ n, MemLp (U n) 2 (volume.restrict (Icc a b)))
    (hUtend : Tendsto (fun n => eLpNorm (U n - u) 2 (volume.restrict (Icc a b))) atTop (𝓝 0))
    {lam : ℂ} {Λ : ℕ → ℂ} (hΛ : Tendsto Λ atTop (𝓝 lam)) :
    Tendsto (fun n => ∫ t in Icc a b,
      (‖Λ n - lam‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖))) atTop (𝓝 0) := by
  let μ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hdiff_sq : Tendsto (fun n => ∫ t in Icc a b, ‖U n t - u t‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (eLpNorm (U n - u) 2 μ).toReal ^ 2) atTop (𝓝 0) := by
      have htr : Tendsto (fun n => (eLpNorm (U n - u) 2 μ).toReal) atTop (𝓝 0) := by
        have hcomp := (ENNReal.tendsto_toReal (by simp)).comp hUtend
        simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
      simpa using htr.pow 2
    refine h1.congr fun n => ?_
    exact (integral_sq_eq_eLpNorm_sq ((hU n).sub hu)).symm
  -- Uniform bound on ∫ ‖U n‖^2
  have hUn_sq_bdd : ∃ B : ℝ, 0 < B ∧ ∀ n, ∫ t in Icc a b, ‖U n t‖ ^ 2 ≤ B := by
    have hbdd := hdiff_sq.bddAbove_range
    rcases hbdd with ⟨D, hD⟩
    refine ⟨max 1 (2 * D + 2 * ∫ t in Icc a b, ‖u t‖ ^ 2), by positivity, fun n => ?_⟩
    have hpt : ∀ t, ‖U n t‖ ^ 2 ≤ 2 * ‖U n t - u t‖ ^ 2 + 2 * ‖u t‖ ^ 2 := by
      intro t
      have htri : ‖U n t‖ ≤ ‖U n t - u t‖ + ‖u t‖ := by
        simpa using norm_add_le (U n t - u t) (u t)
      nlinarith [sq_nonneg (‖U n t - u t‖ - ‖u t‖), norm_nonneg (U n t)]
    have hsum_int : Integrable (fun t => 2 * ‖U n t - u t‖ ^ 2 + 2 * ‖u t‖ ^ 2) μ :=
      ((memLp_two_integrable_sq ((hU n).sub hu)).const_mul 2).add
        ((memLp_two_integrable_sq hu).const_mul 2)
    have hint := integral_mono (memLp_two_integrable_sq (hU n)) hsum_int hpt
    change ∫ x in Icc a b, ‖U n x‖ ^ 2 ≤ ∫ x in Icc a b, 2 * ‖(U n - u) x‖ ^ 2 + 2 * ‖u x‖ ^ 2 at hint
    rw [integral_add ((memLp_two_integrable_sq ((hU n).sub hu)).const_mul 2)
      ((memLp_two_integrable_sq hu).const_mul 2),
      integral_const_mul, integral_const_mul] at hint
    dsimp only [Pi.sub_apply] at hint
    have hDn : ∫ t in Icc a b, ‖U n t - u t‖ ^ 2 ≤ D := hD ⟨n, rfl⟩
    have : 2 * (∫ t in Icc a b, ‖U n t - u t‖ ^ 2) + 2 * (∫ t in Icc a b, ‖u t‖ ^ 2) ≤
        2 * D + 2 * (∫ t in Icc a b, ‖u t‖ ^ 2) := by linarith
    exact le_trans (le_trans hint this) (le_max_right _ _)
  rcases hUn_sq_bdd with ⟨B, hBpos, hB⟩
  have h1_memLp : MemLp (fun _ : ℝ => (1 : ℂ)) 2 μ := memLp_const (1 : ℂ)
  -- Squeeze the integral using Metric.tendsto_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (b - a) + B + ∫ t in Icc a b, ‖u t‖ ^ 2
  have hMpos : 0 < M := by
    have h1 : 0 < b - a := by linarith
    have h2 : 0 ≤ ∫ t in Icc a b, ‖u t‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith
  let c : ℝ := ε / (4 * M)
  have hcpos : 0 < c := by positivity
  have hΛ_ev : ∀ᶠ n in atTop, ‖Λ n - lam‖ < ε / (2 * (b - a)) := by
    have h := (Metric.tendsto_atTop.mp hΛ) (ε / (2 * (b - a))) (by positivity)
    rcases h with ⟨N, hN⟩
    exact eventually_atTop.mpr ⟨N, fun n hn => by simpa [Complex.dist_eq] using hN n hn⟩
  have hsq_ev : ∀ᶠ n in atTop, ∫ t in Icc a b, ‖U n t - u t‖ ^ 2 < (ε / 4) * (2 * c) / 3 := by
    have h := (Metric.tendsto_atTop.mp hdiff_sq) ((ε / 4) * (2 * c) / 3) (by positivity)
    rcases h with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hle := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hle
    exact hle
  rcases (hΛ_ev.and hsq_ev).exists_forall_of_atTop with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hΛn, hsqn⟩
  have hnonneg : 0 ≤ ∫ t in Icc a b, (‖Λ n - lam‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖)) :=
    integral_nonneg fun t => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hint_const : Integrable (fun _ : ℝ => ‖Λ n - lam‖) μ := integrable_const _
  have hint_t1 : Integrable (fun t => ‖U n t - u t‖ * ‖(1 : ℂ)‖) μ :=
    integrable_mul_of_memLp_two ((hU n).sub hu) h1_memLp
  have hint_t2 : Integrable (fun t => ‖U n t - u t‖ * ‖U n t‖) μ :=
    integrable_mul_of_memLp_two ((hU n).sub hu) (hU n)
  have hint_t3 : Integrable (fun t => ‖U n t - u t‖ * ‖u t‖) μ :=
    integrable_mul_of_memLp_two ((hU n).sub hu) hu
  have hsplit : (fun t => ‖Λ n - lam‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖)) =
      fun t => ‖Λ n - lam‖ + (‖U n t - u t‖ * ‖(1 : ℂ)‖ +
        (‖U n t - u t‖ * ‖U n t‖ + ‖U n t - u t‖ * ‖u t‖)) := by
    funext t; simp only [norm_one]; ring
  have hint_t23 : Integrable (fun t => ‖U n t - u t‖ * ‖U n t‖ + ‖U n t - u t‖ * ‖u t‖) μ :=
    hint_t2.add hint_t3
  have hint_t123 : Integrable (fun t => ‖U n t - u t‖ * ‖(1 : ℂ)‖ +
      (‖U n t - u t‖ * ‖U n t‖ + ‖U n t - u t‖ * ‖u t‖)) μ :=
    hint_t1.add hint_t23
  change ∫ t, (‖Λ n - lam‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖)) ∂μ < ε
  rw [hsplit, integral_add hint_const hint_t123,
    integral_add hint_t1 hint_t23, integral_add hint_t2 hint_t3]
  have hI0 : ∫ _t in Icc a b, ‖Λ n - lam‖ = (b - a) * ‖Λ n - lam‖ := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
  have hI1 := integral_mul_le_amgm hcpos ((hU n).sub hu) h1_memLp
  have hI2 := integral_mul_le_amgm hcpos ((hU n).sub hu) (hU n)
  have hI3 := integral_mul_le_amgm hcpos ((hU n).sub hu) hu
  have h1sq : ∫ _t in Icc a b, ‖(1 : ℂ)‖ ^ 2 = b - a := by
    simp only [norm_one, one_pow, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
    exact max_eq_left (by linarith)
  rw [h1sq] at hI1
  have hterm0 : (b - a) * ‖Λ n - lam‖ < ε / 2 := by
    have hba : 0 < b - a := by linarith
    have := mul_lt_mul_of_pos_left hΛn hba
    have heq : (b - a) * (ε / (2 * (b - a))) = ε / 2 := by field_simp [hba.ne']
    linarith
  have hterm1 : 3 * ((1 / (2 * c)) * ∫ t in Icc a b, ‖U n t - u t‖ ^ 2) < ε / 4 := by
    have hpos2c : 0 < 2 * c := by positivity
    have := mul_lt_mul_of_pos_left hsqn (show (0 : ℝ) < 3 * (1 / (2 * c)) by positivity)
    have heq : 3 * (1 / (2 * c)) * (ε / 4 * (2 * c) / 3) = ε / 4 := by field_simp [hpos2c.ne']
    linarith
  have hterm2 : (c / 2) * M = ε / 8 := by
    dsimp only [c]; field_simp [hMpos.ne']; ring
  have hUnB := hB n
  rw [hI0]
  have hsum_c : (c / 2) * (b - a) + (c / 2) * (∫ t in Icc a b, ‖U n t‖ ^ 2) +
      (c / 2) * (∫ t in Icc a b, ‖u t‖ ^ 2) ≤ (c / 2) * M := by
    dsimp only [M]; nlinarith
  dsimp only [μ, Pi.sub_apply] at hI1 hI2 hI3 ⊢
  linarith

-- ============================================================================
-- Section 3: Main convergence proof (2nd conjunct first, then 1st conjunct)
-- ============================================================================

private lemma second_conjunct (a b : ℝ) (hab : a < b) (B : BoundaryMap)
    (u : ℝ → ℂ) (U : ℕ → ℝ → ℂ)
    (hu : MemLp u 2 (volume.restrict (Icc a b)))
    (hU_smooth : ∀ n, ContDiff ℝ ∞ (U n))
    (hU_lp : ∀ n, MemLp (U n) 2 (volume.restrict (Icc a b)))
    (hUtend : Tendsto (fun n => eLpNorm (U n - u) 2 (volume.restrict (Icc a b))) atTop (𝓝 0))
    (eigenvalue : ℂ) (Λ : ℕ → ℂ) (hΛ : Tendsto Λ atTop (𝓝 eigenvalue))
    (V : ℕ → ℝ → Eigenstate) (hV : ∀ n, IsNormalizedEigenstate a b B (U n) (Λ n) (V n))
    (v₀ : Eigenstate) (hv₀ : Tendsto (fun n => V n a) atTop (𝓝 v₀)) :
    ∃ v : ℝ → Eigenstate,
      v a = v₀ ∧ IsNormalizedEigenstate a b B u eigenvalue v ∧ ConvergesOn a b V v := by
  let μ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  -- Step 1: Uniform bound M on ∫_{Icc a b} sysCoeff (U n) (Λ n) t
  have hU_cont : ∀ n, Continuous (U n) := fun n => (hU_smooth n).continuous
  have hK_cont : ∀ n, Continuous (sysCoeff (U n) (Λ n)) := fun n => by
    unfold sysCoeff; exact (continuous_const.add (hU_cont n).norm).add ((hU_cont n).norm.pow 2)
  have hK_int_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∫ t in a..b, sysCoeff (U n) (Λ n) t ≤ M := by
    have hdiff_sq : Tendsto (fun n => ∫ t in Icc a b, ‖U n t - u t‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (eLpNorm (U n - u) 2 μ).toReal ^ 2) atTop (𝓝 0) := by
        have htr : Tendsto (fun n => (eLpNorm (U n - u) 2 μ).toReal) atTop (𝓝 0) := by
          have hcomp := (ENNReal.tendsto_toReal (by simp)).comp hUtend
          simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
        simpa using htr.pow 2
      exact h1.congr fun n => (integral_sq_eq_eLpNorm_sq ((hU_lp n).sub hu)).symm
    rcases hdiff_sq.bddAbove_range with ⟨D1, hD1⟩
    rcases (hΛ.norm).bddAbove_range with ⟨D2, hD2⟩
    let M : ℝ := (b - a) * (2 + max 0 D2) + 2 * (2 * max 0 D1 + 2 * ∫ t in Icc a b, ‖u t‖ ^ 2)
    have hM0 : 0 ≤ M := by
      have : 0 ≤ b - a := by linarith
      have : 0 ≤ ∫ t in Icc a b, ‖u t‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have : 0 ≤ max 0 D1 := le_max_left _ _
      have : 0 ≤ max 0 D2 := le_max_left _ _
      positivity
    refine ⟨M, hM0, fun n => ?_⟩
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    have hpt : ∀ t, sysCoeff (U n) (Λ n) t ≤
        (2 + max 0 D2) + 2 * (2 * ‖U n t - u t‖ ^ 2 + 2 * ‖u t‖ ^ 2) := by
      intro t
      unfold sysCoeff
      have hlam : ‖Λ n‖ ≤ max 0 D2 := le_trans (hD2 ⟨n, rfl⟩) (le_max_right _ _)
      have h1 : ‖U n t‖ ≤ 1 + ‖U n t‖ ^ 2 := by nlinarith [sq_nonneg (‖U n t‖ - 1)]
      have h2 : ‖U n t‖ ^ 2 ≤ 2 * ‖U n t - u t‖ ^ 2 + 2 * ‖u t‖ ^ 2 := by
        have htri : ‖U n t‖ ≤ ‖U n t - u t‖ + ‖u t‖ := by
          simpa using norm_add_le (U n t - u t) (u t)
        nlinarith [sq_nonneg (‖U n t - u t‖ - ‖u t‖), norm_nonneg (U n t)]
      linarith
    have hint1 : Integrable (sysCoeff (U n) (Λ n)) μ :=
      (hK_cont n).continuousOn.integrableOn_Icc
    have hint_diff2 : Integrable (fun t => 2 * ‖U n t - u t‖ ^ 2) μ :=
      (memLp_two_integrable_sq ((hU_lp n).sub hu)).const_mul 2
    have hint_u2 : Integrable (fun t => 2 * ‖u t‖ ^ 2) μ :=
      (memLp_two_integrable_sq hu).const_mul 2
    have hint_inner : Integrable (fun t => 2 * ‖U n t - u t‖ ^ 2 + 2 * ‖u t‖ ^ 2) μ :=
      hint_diff2.add hint_u2
    have hint_outer : Integrable (fun t => 2 * (2 * ‖U n t - u t‖ ^ 2 + 2 * ‖u t‖ ^ 2)) μ :=
      hint_inner.const_mul 2
    have hint2 : Integrable (fun t => (2 + max 0 D2) + 2 * (2 * ‖U n t - u t‖ ^ 2 + 2 * ‖u t‖ ^ 2)) μ :=
      (integrable_const _).add hint_outer
    have hle := integral_mono hint1 hint2 hpt
    rw [integral_add (integrable_const _) hint_outer,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab.le),
      integral_const_mul, integral_add hint_diff2 hint_u2,
      integral_const_mul, integral_const_mul] at hle
    have hD1n : ∫ t in Icc a b, ‖U n t - u t‖ ^ 2 ≤ max 0 D1 :=
      le_trans (hD1 ⟨n, rfl⟩) (le_max_right _ _)
    dsimp only [M]
    linarith
  rcases hK_int_bdd with ⟨M, hM0, hM⟩
  -- Step 2: Uniform bound ‖V n x‖ ≤ exp M on [a, b] via continuous Gronwall
  have hV_bdd : ∀ n, ∀ x ∈ Icc a b, ‖V n x‖ ≤ Real.exp M := by
    intro n x hx
    have hVn := hV n
    have hgron : ∀ y ∈ Icc a b, ‖V n y‖ ≤ 1 * Real.exp (∫ t in a..y, sysCoeff (U n) (Λ n) t) := by
      apply gronwall_continuous hab.le (by norm_num) (hK_cont n).continuousOn
        (fun t _ => sysCoeff_nonneg _ _ _) hVn.1.norm (fun t _ => norm_nonneg _)
      intro y hy
      rw [hVn.2.2.2 y hy]
      calc ‖V n a + ∫ t in a..y, system (U n) (Λ n) t (V n t)‖
          ≤ ‖V n a‖ + ‖∫ t in a..y, system (U n) (Λ n) t (V n t)‖ := norm_add_le _ _
        _ = 1 + ‖∫ t in a..y, system (U n) (Λ n) t (V n t)‖ := by rw [hVn.2.1]
        _ ≤ 1 + ∫ t in a..y, ‖system (U n) (Λ n) t (V n t)‖ := by
            gcongr; exact intervalIntegral.norm_integral_le_integral_norm hy.1
        _ ≤ 1 + ∫ t in a..y, sysCoeff (U n) (Λ n) t * ‖V n t‖ := by
            gcongr
            have hsys_cont : ContinuousOn (fun t => system (U n) (Λ n) t (V n t)) (Icc a b) := by
              unfold system
              exact (((hU_cont n).continuousOn.mul (continuous_fst.comp_continuousOn hVn.1)).add
                (continuous_snd.comp_continuousOn hVn.1)).prodMk
                ((((continuousOn_const.add ((hU_cont n).continuousOn.pow 2)).neg).mul
                  (continuous_fst.comp_continuousOn hVn.1)).sub
                  ((hU_cont n).continuousOn.mul (continuous_snd.comp_continuousOn hVn.1)))
            exact intervalIntegral.integral_mono_on hy.1
              ((hsys_cont.norm.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy)).intervalIntegrable)
              (((hK_cont n).continuousOn.mul hVn.1.norm).mono
                (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy) |>.intervalIntegrable)
              (fun t _ => norm_system_le _ _ _ _)
    have hle_exp : ∫ t in a..x, sysCoeff (U n) (Λ n) t ≤ M := by
      have hsplit : ∫ t in a..b, sysCoeff (U n) (Λ n) t =
          (∫ t in a..x, sysCoeff (U n) (Λ n) t) + ∫ t in x..b, sysCoeff (U n) (Λ n) t :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hK_cont n).intervalIntegrable a x) ((hK_cont n).intervalIntegrable x b)).symm
      have htail : 0 ≤ ∫ t in x..b, sysCoeff (U n) (Λ n) t :=
        intervalIntegral.integral_nonneg hx.2 (fun t _ => sysCoeff_nonneg _ _ _)
      linarith [hM n]
    calc ‖V n x‖ ≤ 1 * Real.exp (∫ t in a..x, sysCoeff (U n) (Λ n) t) := hgron x hx
      _ = Real.exp (∫ t in a..x, sysCoeff (U n) (Λ n) t) := one_mul _
      _ ≤ Real.exp M := Real.exp_le_exp.mpr hle_exp
  -- Step 3: Uniform Cauchy estimate for V n - V m via continuous Gronwall
  let errParam : ℕ → ℝ := fun n =>
    ∫ t in Icc a b, (‖Λ n - eigenvalue‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖))
  have herr_tend : Tendsto errParam atTop (𝓝 0) :=
    tendsto_integral_param_diff hab hu hU_lp hUtend hΛ
  have herr_nn : ∀ n, 0 ≤ errParam n := fun n => integral_nonneg fun t => by positivity
  have hsys_cont : ∀ n, ContinuousOn (fun t => system (U n) (Λ n) t (V n t)) (Icc a b) := by
    intro n
    unfold system
    have hVn := (hV n).1
    exact (((hU_cont n).continuousOn.mul (continuous_fst.comp_continuousOn hVn)).add
      (continuous_snd.comp_continuousOn hVn)).prodMk
      ((((continuousOn_const.add ((hU_cont n).continuousOn.pow 2)).neg).mul
        (continuous_fst.comp_continuousOn hVn)).sub
        ((hU_cont n).continuousOn.mul (continuous_snd.comp_continuousOn hVn)))
  have hsys_mixed_cont : ∀ n m, ContinuousOn (fun t => system (U n) (Λ n) t (V m t)) (Icc a b) := by
    intro n m
    unfold system
    have hVm := (hV m).1
    exact (((hU_cont n).continuousOn.mul (continuous_fst.comp_continuousOn hVm)).add
      (continuous_snd.comp_continuousOn hVm)).prodMk
      ((((continuousOn_const.add ((hU_cont n).continuousOn.pow 2)).neg).mul
        (continuous_fst.comp_continuousOn hVm)).sub
        ((hU_cont n).continuousOn.mul (continuous_snd.comp_continuousOn hVm)))
  have hdiff_bound : ∀ n m, ∀ x ∈ Icc a b,
      ‖V n x - V m x‖ ≤
        (‖V n a - V m a‖ + Real.exp M * (errParam n + errParam m)) * Real.exp M := by
    intro n m x hx
    let Cnm : ℝ := ‖V n a - V m a‖ + Real.exp M * (errParam n + errParam m)
    have hCnm : 0 ≤ Cnm := by have := herr_nn n; have := herr_nn m; positivity
    have hgron : ∀ y ∈ Icc a b, ‖V n y - V m y‖ ≤
        Cnm * Real.exp (∫ t in a..y, sysCoeff (U n) (Λ n) t) := by
      apply gronwall_continuous hab.le hCnm (hK_cont n).continuousOn
        (fun t _ => sysCoeff_nonneg _ _ _) ((hV n).1.sub (hV m).1).norm
        (fun t _ => norm_nonneg _)
      intro y hy
      dsimp only [Pi.sub_apply]
      rw [(hV n).2.2.2 y hy, (hV m).2.2.2 y hy]
      have hsub_eq : (V n a + ∫ t in a..y, system (U n) (Λ n) t (V n t)) -
          (V m a + ∫ t in a..y, system (U m) (Λ m) t (V m t)) =
          (V n a - V m a) +
          (∫ t in a..y, (system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (V m t))) +
          (∫ t in a..y, (system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t))) := by
        have h1 : IntervalIntegrable (fun t => system (U n) (Λ n) t (V n t)) volume a y :=
          ((hsys_cont n).mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy)).intervalIntegrable
        have h2 : IntervalIntegrable (fun t => system (U n) (Λ n) t (V m t)) volume a y :=
          ((hsys_mixed_cont n m).mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy)).intervalIntegrable
        have h3 : IntervalIntegrable (fun t => system (U m) (Λ m) t (V m t)) volume a y :=
          ((hsys_cont m).mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy)).intervalIntegrable
        rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h2 h3]
        abel
      rw [hsub_eq]
      have hT1 : ‖∫ t in a..y, (system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (V m t))‖ ≤
          ∫ t in a..y, sysCoeff (U n) (Λ n) t * ‖V n t - V m t‖ := by
        calc ‖∫ t in a..y, (system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (V m t))‖
            ≤ ∫ t in a..y, ‖system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (V m t)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hy.1
          _ ≤ ∫ t in a..y, sysCoeff (U n) (Λ n) t * ‖V n t - V m t‖ := by
              refine intervalIntegral.integral_mono_on hy.1
                ((((hsys_cont n).sub (hsys_mixed_cont n m)).norm.mono
                  (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy)).intervalIntegrable)
                ((((hK_cont n).continuousOn.mul ((hV n).1.sub (hV m).1).norm).mono
                  (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy)).intervalIntegrable) ?_
              intro t _
              rw [system_sub_v]
              exact norm_system_le _ _ _ _
      have hT2 : ‖∫ t in a..y, (system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t))‖ ≤
          Real.exp M * (errParam n + errParam m) := by
        have hint_lhs : IntegrableOn
            (fun t => ‖system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t)‖) (Icc a b) volume :=
          ((hsys_mixed_cont n m).sub (hsys_cont m)).norm.integrableOn_Icc
        have hint_p : ∀ k, IntegrableOn
            (fun t => ‖Λ k - eigenvalue‖ + ‖U k t - u t‖ * (1 + ‖U k t‖ + ‖u t‖)) (Icc a b) volume := by
          intro k
          have h1 : Integrable (fun _ : ℝ => ‖Λ k - eigenvalue‖) μ := integrable_const _
          have h2 : Integrable (fun t => ‖U k t - u t‖ * ‖(1 : ℂ)‖) μ :=
            integrable_mul_of_memLp_two ((hU_lp k).sub hu) (memLp_const (1 : ℂ))
          have h3 : Integrable (fun t => ‖U k t - u t‖ * ‖U k t‖) μ :=
            integrable_mul_of_memLp_two ((hU_lp k).sub hu) (hU_lp k)
          have h4 : Integrable (fun t => ‖U k t - u t‖ * ‖u t‖) μ :=
            integrable_mul_of_memLp_two ((hU_lp k).sub hu) hu
          have heq : (fun t => ‖Λ k - eigenvalue‖ + ‖U k t - u t‖ * (1 + ‖U k t‖ + ‖u t‖)) =
              fun t => ‖Λ k - eigenvalue‖ + (‖U k t - u t‖ * ‖(1 : ℂ)‖ +
                (‖U k t - u t‖ * ‖U k t‖ + ‖U k t - u t‖ * ‖u t‖)) := by
            funext t; simp only [norm_one]; ring
          rw [IntegrableOn, heq]
          exact h1.add (h2.add (h3.add h4))
        calc ‖∫ t in a..y, (system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t))‖
            ≤ ∫ t in a..y, ‖system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hy.1
          _ = ∫ t in Ioc a y, ‖system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t)‖ :=
              intervalIntegral.integral_of_le hy.1
          _ ≤ ∫ t in Icc a b, ‖system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t)‖ :=
              setIntegral_mono_set hint_lhs (Eventually.of_forall fun _ => norm_nonneg _)
                (Eventually.of_forall fun t ht => ⟨ht.1.le, le_trans ht.2 hy.2⟩)
          _ ≤ ∫ t in Icc a b, Real.exp M *
                ((‖Λ n - eigenvalue‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖)) +
                 (‖Λ m - eigenvalue‖ + ‖U m t - u t‖ * (1 + ‖U m t‖ + ‖u t‖))) := by
              refine setIntegral_mono_on hint_lhs
                (((hint_p n).add (hint_p m)).const_mul (Real.exp M)) measurableSet_Icc ?_
              intro t ht
              have htri : ‖system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t)‖ ≤
                  ‖system (U n) (Λ n) t (V m t) - system u eigenvalue t (V m t)‖ +
                  ‖system (U m) (Λ m) t (V m t) - system u eigenvalue t (V m t)‖ := by
                have heq : system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t) =
                    (system (U n) (Λ n) t (V m t) - system u eigenvalue t (V m t)) -
                    (system (U m) (Λ m) t (V m t) - system u eigenvalue t (V m t)) := by abel
                rw [heq]; exact norm_sub_le _ _
              have hb1 := norm_system_sub_param_le (U n) u (Λ n) eigenvalue t (V m t)
              have hb2 := norm_system_sub_param_le (U m) u (Λ m) eigenvalue t (V m t)
              have hVm_le := hV_bdd m t ht
              have hp1 : 0 ≤ ‖Λ n - eigenvalue‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖) := by positivity
              have hp2 : 0 ≤ ‖Λ m - eigenvalue‖ + ‖U m t - u t‖ * (1 + ‖U m t‖ + ‖u t‖) := by positivity
              nlinarith
          _ = Real.exp M * (errParam n + errParam m) := by
              rw [integral_const_mul, integral_add (hint_p n) (hint_p m)]
      have htri : ‖(V n a - V m a) +
            (∫ t in a..y, (system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (V m t))) +
            (∫ t in a..y, (system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t)))‖ ≤
          ‖V n a - V m a‖ +
          ‖∫ t in a..y, (system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (V m t))‖ +
          ‖∫ t in a..y, (system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t))‖ := by
        calc _ ≤ ‖(V n a - V m a) +
                (∫ t in a..y, (system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (V m t)))‖ +
                ‖∫ t in a..y, (system (U n) (Λ n) t (V m t) - system (U m) (Λ m) t (V m t))‖ :=
              norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      dsimp only [Cnm]
      linarith
    have hle_exp : ∫ t in a..x, sysCoeff (U n) (Λ n) t ≤ M := by
      have hsplit : ∫ t in a..b, sysCoeff (U n) (Λ n) t =
          (∫ t in a..x, sysCoeff (U n) (Λ n) t) + ∫ t in x..b, sysCoeff (U n) (Λ n) t :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hK_cont n).intervalIntegrable a x) ((hK_cont n).intervalIntegrable x b)).symm
      have htail : 0 ≤ ∫ t in x..b, sysCoeff (U n) (Λ n) t :=
        intervalIntegral.integral_nonneg hx.2 (fun t _ => sysCoeff_nonneg _ _ _)
      linarith [hM n]
    calc ‖V n x - V m x‖ ≤ Cnm * Real.exp (∫ t in a..x, sysCoeff (U n) (Λ n) t) := hgron x hx
      _ ≤ Cnm * Real.exp M := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_exp) hCnm
  -- Step 4: Uniform Cauchy → limit v : ℝ → Eigenstate
  have hcauchy_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ Icc a b, ‖V n x - V m x‖ < ε := by
    intro ε hε
    have hc1 := Metric.cauchySeq_iff.mp hv₀.cauchySeq (ε / (3 * Real.exp M)) (by positivity)
    rcases hc1 with ⟨N1, hN1⟩
    have hc2 := (Metric.tendsto_atTop.mp herr_tend) (ε / (3 * Real.exp M * Real.exp M)) (by positivity)
    rcases hc2 with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun n hn m hm x hx => ?_⟩
    have h1 : ‖V n a - V m a‖ < ε / (3 * Real.exp M) := by
      simpa [dist_eq_norm] using hN1 n (le_trans (le_max_left _ _) hn) m (le_trans (le_max_left _ _) hm)
    have h2 : errParam n < ε / (3 * Real.exp M * Real.exp M) := by
      have := hN2 n (le_trans (le_max_right _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nn n)] at this
    have h3 : errParam m < ε / (3 * Real.exp M * Real.exp M) := by
      have := hN2 m (le_trans (le_max_right _ _) hm)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nn m)] at this
    have hEM : 0 < Real.exp M := Real.exp_pos M
    calc ‖V n x - V m x‖
        ≤ (‖V n a - V m a‖ + Real.exp M * (errParam n + errParam m)) * Real.exp M :=
          hdiff_bound n m x hx
      _ < (ε / (3 * Real.exp M) + Real.exp M *
            (ε / (3 * Real.exp M * Real.exp M) + ε / (3 * Real.exp M * Real.exp M))) * Real.exp M := by
          gcongr
      _ = ε := by field_simp [hEM.ne']; ring
  have hcauchy_pt : ∀ x ∈ Icc a b, CauchySeq (fun n => V n x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hcauchy_unif ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn m hm => by rw [dist_eq_norm]; exact hN n hn m hm x hx⟩
  let v : ℝ → Eigenstate := fun x => if hx : x ∈ Icc a b then (cauchySeq_tendsto_of_complete (hcauchy_pt x hx)).choose else 0
  have hv_pt : ∀ x ∈ Icc a b, Tendsto (fun n => V n x) atTop (𝓝 (v x)) := by
    intro x hx
    simp only [v, dif_pos hx]
    exact (cauchySeq_tendsto_of_complete (hcauchy_pt x hx)).choose_spec
  have hv_unif : TendstoUniformlyOn V v atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases hcauchy_unif (ε / 2) (by positivity) with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
    have hlim2 : Tendsto (fun m => ‖V m x - V n x‖) atTop (𝓝 ‖v x - V n x‖) :=
      ((hv_pt x hx).sub tendsto_const_nhds).norm
    have hle : ‖v x - V n x‖ ≤ ε / 2 :=
      le_of_tendsto hlim2 (eventually_atTop.mpr ⟨N, fun m hm => (hN m hm n hn x hx).le⟩)
    rw [dist_eq_norm]
    linarith
  have hv_cont : ContinuousOn v (Icc a b) :=
    hv_unif.continuousOn (Frequently.of_forall fun n => (hV n).1)
  have hva : v a = v₀ := tendsto_nhds_unique (hv_pt a (left_mem_Icc.mpr hab.le)) hv₀
  have hv_norm_a : ‖v a‖ = 1 := by
    have h1 : Tendsto (fun n => ‖V n a‖) atTop (𝓝 ‖v a‖) := (hv_pt a (left_mem_Icc.mpr hab.le)).norm
    have h2 : (fun n => ‖V n a‖) = fun _ => (1 : ℝ) := funext fun n => (hV n).2.1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hv_B : B (v a, v b) = 0 := by
    have h1 : Tendsto (fun n => B (V n a, V n b)) atTop (𝓝 (B (v a, v b))) :=
      B.continuous.tendsto _ |>.comp ((hv_pt a (left_mem_Icc.mpr hab.le)).prodMk_nhds
        (hv_pt b (right_mem_Icc.mpr hab.le)))
    have h2 : (fun n => B (V n a, V n b)) = fun _ => (0 : Eigenstate) := funext fun n => (hV n).2.2.1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hv_bdd : ∀ x ∈ Icc a b, ‖v x‖ ≤ Real.exp M := fun x hx =>
    le_of_tendsto (hv_pt x hx).norm (Eventually.of_forall fun n => hV_bdd n x hx)
  -- Step 5: Integral equation for v by passing to the limit n → ∞
  have hv_int_eq : ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, system u eigenvalue t (v t) := by
    intro x hx
    -- Show ∫_a^x system (U n) (Λ n) t (V n t) → ∫_a^x system u eigenvalue t (v t)
    have hsys_v_int : IntegrableOn (fun t => system u eigenvalue t (v t)) (Icc a b) volume := by
      have haesm : AEStronglyMeasurable (fun t => system u eigenvalue t (v t)) μ := by
        unfold system
        have hu_m := hu.aestronglyMeasurable
        have hv_m : AEStronglyMeasurable v μ := hv_cont.aestronglyMeasurable measurableSet_Icc
        exact ((hu_m.mul (continuous_fst.comp_aestronglyMeasurable hv_m)).add
          (continuous_snd.comp_aestronglyMeasurable hv_m)).prodMk
          ((((aestronglyMeasurable_const.add (hu_m.pow 2)).neg).mul
            (continuous_fst.comp_aestronglyMeasurable hv_m)).sub
            (hu_m.mul (continuous_snd.comp_aestronglyMeasurable hv_m)))
      have hdom : Integrable (fun t => sysCoeff u eigenvalue t * Real.exp M) μ := by
        unfold sysCoeff
        have h1 : Integrable (fun _ : ℝ => 1 + ‖eigenvalue‖) μ := integrable_const _
        have h2 : Integrable (fun t => ‖u t‖) μ := (hu.integrable one_le_two).norm
        have h3 : Integrable (fun t => ‖u t‖ ^ 2) μ := memLp_two_integrable_sq hu
        exact ((h1.add h2).add h3).mul_const (Real.exp M)
      refine hdom.mono' haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      calc ‖system u eigenvalue t (v t)‖ ≤ sysCoeff u eigenvalue t * ‖v t‖ := norm_system_le _ _ _ _
        _ ≤ sysCoeff u eigenvalue t * Real.exp M :=
            mul_le_mul_of_nonneg_left (hv_bdd t ht) (sysCoeff_nonneg _ _ _)
    have hint_tend : Tendsto (fun n => ∫ t in a..x, system (U n) (Λ n) t (V n t)) atTop
        (𝓝 (∫ t in a..x, system u eigenvalue t (v t))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1 := (Metric.tendstoUniformlyOn_iff.mp hv_unif) (ε / (2 * (M + 1))) (by positivity)
      rcases eventually_atTop.mp h1 with ⟨N1, hN1⟩
      have h2 := (Metric.tendsto_atTop.mp herr_tend) (ε / (2 * Real.exp M)) (by positivity)
      rcases h2 with ⟨N2, hN2⟩
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
      have hint_UnVn : IntervalIntegrable (fun t => system (U n) (Λ n) t (V n t)) volume a x :=
        ((hsys_cont n).mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hx)).intervalIntegrable
      have hint_uv : IntervalIntegrable (fun t => system u eigenvalue t (v t)) volume a x :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          (hsys_v_int.mono_set (Icc_subset_Icc_right hx.2))
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_UnVn hint_uv]
      have hint_Unv : IntegrableOn (fun t => system (U n) (Λ n) t (v t)) (Icc a b) volume := by
        have hdom : Integrable (fun t => sysCoeff (U n) (Λ n) t * Real.exp M) μ :=
          ((hK_cont n).continuousOn.integrableOn_Icc).mul_const _
        have haesm : AEStronglyMeasurable (fun t => system (U n) (Λ n) t (v t)) μ := by
          unfold system
          have hUn_m : AEStronglyMeasurable (U n) μ := (hU_cont n).aestronglyMeasurable
          have hv_m : AEStronglyMeasurable v μ := hv_cont.aestronglyMeasurable measurableSet_Icc
          exact ((hUn_m.mul (continuous_fst.comp_aestronglyMeasurable hv_m)).add
            (continuous_snd.comp_aestronglyMeasurable hv_m)).prodMk
            ((((aestronglyMeasurable_const.add (hUn_m.pow 2)).neg).mul
              (continuous_fst.comp_aestronglyMeasurable hv_m)).sub
              (hUn_m.mul (continuous_snd.comp_aestronglyMeasurable hv_m)))
        refine hdom.mono' haesm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact le_trans (norm_system_le _ _ _ _)
          (mul_le_mul_of_nonneg_left (hv_bdd t ht) (sysCoeff_nonneg _ _ _))
      have hint_p : IntegrableOn
          (fun t => ‖Λ n - eigenvalue‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖)) (Icc a b) volume := by
        have h1' : Integrable (fun _ : ℝ => ‖Λ n - eigenvalue‖) μ := integrable_const _
        have h2' : Integrable (fun t => ‖U n t - u t‖ * ‖(1 : ℂ)‖) μ :=
          integrable_mul_of_memLp_two ((hU_lp n).sub hu) (memLp_const (1 : ℂ))
        have h3' : Integrable (fun t => ‖U n t - u t‖ * ‖U n t‖) μ :=
          integrable_mul_of_memLp_two ((hU_lp n).sub hu) (hU_lp n)
        have h4' : Integrable (fun t => ‖U n t - u t‖ * ‖u t‖) μ :=
          integrable_mul_of_memLp_two ((hU_lp n).sub hu) hu
        have heq : (fun t => ‖Λ n - eigenvalue‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖)) =
            fun t => ‖Λ n - eigenvalue‖ + (‖U n t - u t‖ * ‖(1 : ℂ)‖ +
              (‖U n t - u t‖ * ‖U n t‖ + ‖U n t - u t‖ * ‖u t‖)) := by
          funext t; simp only [norm_one]; ring
        rw [IntegrableOn, heq]; exact h1'.add (h2'.add (h3'.add h4'))
      have hint_sub : IntegrableOn
          (fun t => ‖system (U n) (Λ n) t (V n t) - system u eigenvalue t (v t)‖) (Icc a b) volume :=
        ((hsys_cont n).integrableOn_Icc.sub hsys_v_int).norm
      calc ‖∫ t in a..x, (system (U n) (Λ n) t (V n t) - system u eigenvalue t (v t))‖
          ≤ ∫ t in a..x, ‖system (U n) (Λ n) t (V n t) - system u eigenvalue t (v t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
        _ = ∫ t in Ioc a x, ‖system (U n) (Λ n) t (V n t) - system u eigenvalue t (v t)‖ :=
            intervalIntegral.integral_of_le hx.1
        _ ≤ ∫ t in Icc a b, ‖system (U n) (Λ n) t (V n t) - system u eigenvalue t (v t)‖ :=
            setIntegral_mono_set hint_sub (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall fun t ht => ⟨ht.1.le, le_trans ht.2 hx.2⟩)
        _ ≤ ∫ t in Icc a b, (sysCoeff (U n) (Λ n) t * (ε / (2 * (M + 1))) +
              Real.exp M * (‖Λ n - eigenvalue‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖))) := by
            refine setIntegral_mono_on hint_sub
              (((hK_cont n).continuousOn.integrableOn_Icc.mul_const _).add
                (hint_p.const_mul (Real.exp M))) measurableSet_Icc ?_
            intro t ht
            have htri : ‖system (U n) (Λ n) t (V n t) - system u eigenvalue t (v t)‖ ≤
                ‖system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (v t)‖ +
                ‖system (U n) (Λ n) t (v t) - system u eigenvalue t (v t)‖ := by
              have heq : system (U n) (Λ n) t (V n t) - system u eigenvalue t (v t) =
                  (system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (v t)) +
                  (system (U n) (Λ n) t (v t) - system u eigenvalue t (v t)) := by abel
              rw [heq]; exact norm_add_le _ _
            have hA : ‖system (U n) (Λ n) t (V n t) - system (U n) (Λ n) t (v t)‖ ≤
                sysCoeff (U n) (Λ n) t * (ε / (2 * (M + 1))) := by
              rw [system_sub_v]
              have hvdiff : ‖V n t - v t‖ ≤ ε / (2 * (M + 1)) := by
                have := hN1 n hn1 t ht
                rw [dist_comm, dist_eq_norm] at this
                exact this.le
              exact le_trans (norm_system_le _ _ _ _)
                (mul_le_mul_of_nonneg_left hvdiff (sysCoeff_nonneg _ _ _))
            have hB : ‖system (U n) (Λ n) t (v t) - system u eigenvalue t (v t)‖ ≤
                Real.exp M * (‖Λ n - eigenvalue‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖)) := by
              have h1' := norm_system_sub_param_le (U n) u (Λ n) eigenvalue t (v t)
              have h2' := hv_bdd t ht
              have h3' : 0 ≤ ‖Λ n - eigenvalue‖ + ‖U n t - u t‖ * (1 + ‖U n t‖ + ‖u t‖) := by positivity
              nlinarith
            linarith
        _ = (∫ t in Icc a b, sysCoeff (U n) (Λ n) t) * (ε / (2 * (M + 1))) +
              Real.exp M * errParam n := by
            rw [integral_add ((hK_cont n).continuousOn.integrableOn_Icc.mul_const _)
              (hint_p.const_mul _), integral_mul_const, integral_const_mul]
        _ < ε := by
            have hKn_le : ∫ t in Icc a b, sysCoeff (U n) (Λ n) t ≤ M := by
              have := hM n
              rwa [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at this
            have h1' : (∫ t in Icc a b, sysCoeff (U n) (Λ n) t) * (ε / (2 * (M + 1))) < ε / 2 := by
              have hlt : (∫ t in Icc a b, sysCoeff (U n) (Λ n) t) < M + 1 := by linarith
              have := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < ε / (2 * (M + 1)) by positivity)
              have heq : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp [(by linarith : M + 1 ≠ 0)]
              linarith
            have h2' : Real.exp M * errParam n < ε / 2 := by
              have herr := hN2 n hn2
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nn n)] at herr
              have := mul_lt_mul_of_pos_left herr (Real.exp_pos M)
              have heq : Real.exp M * (ε / (2 * Real.exp M)) = ε / 2 := by
                field_simp [(Real.exp_pos M).ne']
              linarith
            linarith
    have hrhs : Tendsto (fun n => V n a + ∫ t in a..x, system (U n) (Λ n) t (V n t)) atTop
        (𝓝 (v a + ∫ t in a..x, system u eigenvalue t (v t))) :=
      (hv_pt a (left_mem_Icc.mpr hab.le)).add hint_tend
    have heq : (fun n => V n x) = fun n => V n a + ∫ t in a..x, system (U n) (Λ n) t (V n t) :=
      funext fun n => (hV n).2.2.2 x hx
    rw [← heq] at hrhs
    exact tendsto_nhds_unique (hv_pt x hx) hrhs
  -- Step 6: L² convergence of first coordinate from uniform convergence
  have hL2 : Tendsto (fun n => eLpNorm (fun x => (V n x).1 - (v x).1) 2 μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · subst hεtop; exact ⟨0, fun _ _ => le_top⟩
    have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    have hba : 0 < b - a := by linarith
    have hδ : 0 < ε.toReal / Real.sqrt (b - a) := by positivity
    rcases eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hv_unif) _ hδ) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hle : eLpNorm (fun x => (V n x).1 - (v x).1) 2 μ ≤
        μ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (ε.toReal / Real.sqrt (b - a)) := by
      refine (eLpNorm_le_of_ae_bound (C := ε.toReal / Real.sqrt (b - a)) ?_).trans_eq (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have h1 := hN n hn x hx
      rw [dist_comm, dist_eq_norm] at h1
      calc ‖(V n x).1 - (v x).1‖ = ‖(V n x - v x).1‖ := rfl
        _ ≤ ‖V n x - v x‖ := le_max_left _ _
        _ ≤ ε.toReal / Real.sqrt (b - a) := h1.le
    have hμuniv : μ Set.univ ^ (2 : ℝ)⁻¹ = ENNReal.ofReal (Real.sqrt (b - a)) := by
      have h1 : μ Set.univ = ENNReal.ofReal (b - a) := by
        simp [μ, Real.volume_Icc]
      rw [h1, Real.sqrt_eq_rpow, one_div, ENNReal.ofReal_rpow_of_nonneg hba.le (by norm_num)]
    rw [hμuniv, mul_comm, ← ENNReal.ofReal_mul hδ.le] at hle
    have hprod : ε.toReal / Real.sqrt (b - a) * Real.sqrt (b - a) = ε.toReal := by
      field_simp [(Real.sqrt_pos.mpr hba).ne']
    rw [hprod, ENNReal.ofReal_toReal hεtop] at hle
    exact hle
  exact ⟨v, hva, ⟨hv_cont, hv_norm_a, hv_B, hv_int_eq⟩, ⟨hv_unif, hL2⟩⟩

theorem solution :
    ∀ (a b : ℝ), a < b → ∀ (B : BoundaryMap) (u : ℝ → ℂ) (U : ℕ → ℝ → ℂ),
      let μ := volume.restrict (Set.Icc a b)
      MemLp u 2 μ → (∀ n, ContDiff ℝ ∞ (U n)) → (∀ n, MemLp (U n) 2 μ) →
      Tendsto (fun n => eLpNorm (U n - u) 2 μ) atTop (𝓝 0) →
      ∀ (eigenvalue : ℂ) (Λ : ℕ → ℂ), Tendsto Λ atTop (𝓝 eigenvalue) →
        ∀ V : ℕ → ℝ → Eigenstate, (∀ n, IsNormalizedEigenstate a b B (U n) (Λ n) (V n)) →
          (∃ (v : ℝ → Eigenstate) (φ : ℕ → ℕ),
            StrictMono φ ∧ IsNormalizedEigenstate a b B u eigenvalue v ∧ ConvergesOn a b (V ∘ φ) v) ∧
          ∀ v₀ : Eigenstate, Tendsto (fun n => V n a) atTop (𝓝 v₀) →
            ∃ v : ℝ → Eigenstate,
              v a = v₀ ∧ IsNormalizedEigenstate a b B u eigenvalue v ∧ ConvergesOn a b V v := by
  intro a b hab B u U μ hu hU_smooth hU_lp hUtend eigenvalue Λ hΛ V hV
  constructor
  · have hcomp : IsCompact (Metric.sphere (0 : Eigenstate) 1) := isCompact_sphere 0 1
    have hmem : ∀ n, V n a ∈ Metric.sphere (0 : Eigenstate) 1 := fun n => by
      simp [(hV n).2.1]
    rcases hcomp.tendsto_subseq hmem with ⟨v₀, _, φ, hφ_mono, hv₀⟩
    rcases second_conjunct a b hab B u (U ∘ φ) hu (fun n => hU_smooth (φ n))
      (fun n => hU_lp (φ n)) (hUtend.comp hφ_mono.tendsto_atTop) eigenvalue (Λ ∘ φ)
      (hΛ.comp hφ_mono.tendsto_atTop) (V ∘ φ) (fun n => hV (φ n)) v₀ hv₀ with
      ⟨v, _, hv_eig, hv_conv⟩
    exact ⟨v, φ, hφ_mono, hv_eig, hv_conv⟩
  · exact second_conjunct a b hab B u U hu hU_smooth hU_lp hUtend eigenvalue Λ hΛ V hV

end OMA.P_mo_464411

theorem OMA.solution : type_of% @OMA.S_mo_464411.main := OMA.P_mo_464411.solution
