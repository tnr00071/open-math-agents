import OMAStatements.S_mo_220144
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace OMA.P_mo_220144

open OMA.S_mo_220144 MeasureTheory Set Filter Topology

noncomputable section

-- ============================================================================
-- Section 1: Bounds and measurability for digammaKernel and convolutionTerm
-- ============================================================================

private lemma digammaKernel_pos {t : ℝ} (ht : 0 < t) : 0 < digammaKernel t := by
  unfold digammaKernel
  have hexp_lt : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hden1 : 0 < 1 - Real.exp (-t) := by linarith
  have hexp_gt : 1 - t < Real.exp (-t) := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
    linarith
  rw [sub_pos, one_div_lt_one_div ht hden1]
  linarith

private lemma digammaKernel_lt_one {t : ℝ} (ht : 0 < t) : digammaKernel t < 1 := by
  unfold digammaKernel
  have hexp_lt : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hden1 : 0 < 1 - Real.exp (-t) := by linarith
  have h1 : t + 1 < Real.exp t := by
    have := Real.add_one_lt_exp ht.ne'
    linarith
  have h2 : (t + 1) * Real.exp (-t) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos t)]
    exact h1
  rw [div_sub_div _ _ hden1.ne' ht.ne', div_lt_one (mul_pos hden1 ht)]
  nlinarith

private lemma digammaKernel_measurable : Measurable digammaKernel := by
  unfold digammaKernel
  exact (measurable_const.div (measurable_const.sub (Real.measurable_exp.comp measurable_neg))).sub
    (measurable_const.div measurable_id)

private lemma integral_Ioo_rpow_sub {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    ∫ u in Ioo 0 t, (t - u) ^ (q - 1) = t ^ q / q := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (q - 1)) t]
  rw [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith))]
  have hq' : q - 1 + 1 = q := by ring
  rw [hq', Real.zero_rpow hq.ne', sub_zero]

private lemma integrableOn_Ioo_rpow_sub {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    IntegrableOn (fun u => (t - u) ^ (q - 1)) (Ioo 0 t) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have h1 : IntervalIntegrable (fun v : ℝ => v ^ (q - 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa using (h1.comp_sub_left t).symm

private lemma convolutionTerm_props (p : ℝ) (hp : 0 < p) :
    ∀ n : ℕ, Measurable (convolutionTerm p n) ∧
      ∀ t : ℝ, 0 < t → 0 ≤ convolutionTerm p n t ∧
        convolutionTerm p n t ≤ t ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [convolutionTerm]
      exact (measurable_id.pow_const (p - 1)).div_const (Real.Gamma p)
    · simp only [convolutionTerm, Nat.cast_zero, add_zero]
      exact ⟨div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos hp).le, le_rfl⟩
  | succ n ih =>
    rcases ih with ⟨hmeas_n, hbd_n⟩
    have hmeas_succ : Measurable (convolutionTerm p (n + 1)) := by
      have heq : convolutionTerm p (n + 1) = fun t =>
          ∫ u : ℝ, (Ioo 0 t).indicator (fun u => convolutionTerm p n (t - u) * digammaKernel u) u := by
        ext t
        simp only [convolutionTerm, ← integral_indicator measurableSet_Ioo]
      rw [heq]
      have hprod_meas : Measurable (fun z : ℝ × ℝ =>
          (Ioo 0 z.1).indicator (fun u => convolutionTerm p n (z.1 - u) * digammaKernel u) z.2) := by
        have hset : MeasurableSet {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_fst)
        have hind : (fun z : ℝ × ℝ =>
            (Ioo 0 z.1).indicator (fun u => convolutionTerm p n (z.1 - u) * digammaKernel u) z.2) =
            {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1}.indicator
              (fun z : ℝ × ℝ => convolutionTerm p n (z.1 - z.2) * digammaKernel z.2) := by
          ext ⟨t, u⟩; simp [Set.indicator]
        rw [hind]
        exact ((hmeas_n.comp (measurable_fst.sub measurable_snd)).mul
          (digammaKernel_measurable.comp measurable_snd)).indicator hset
      exact hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
    refine ⟨hmeas_succ, fun t ht => ?_⟩
    have hpn_pos : 0 < p + (n : ℝ) := by positivity
    have hG_pos : 0 < Real.Gamma (p + (n : ℝ)) := Real.Gamma_pos_of_pos hpn_pos
    have hdom_int : IntegrableOn (fun u => (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ))) (Ioo 0 t) :=
      (integrableOn_Ioo_rpow_sub hpn_pos ht).div_const _
    have hint : IntegrableOn (fun u => convolutionTerm p n (t - u) * digammaKernel u) (Ioo 0 t) := by
      refine hdom_int.mono' ?_ ?_
      · exact ((hmeas_n.comp (measurable_const.sub measurable_id)).mul
          digammaKernel_measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have htu : 0 < t - u := sub_pos.mpr hu.2
        have hnn := (hbd_n (t - u) htu).1
        have hle := (hbd_n (t - u) htu).2
        have hk0 := (digammaKernel_pos hu.1).le
        have hk1 := (digammaKernel_lt_one hu.1).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hk0)]
        calc convolutionTerm p n (t - u) * digammaKernel u
            ≤ convolutionTerm p n (t - u) * 1 := mul_le_mul_of_nonneg_left hk1 hnn
          _ = convolutionTerm p n (t - u) := mul_one _
          _ ≤ (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)) := hle
    constructor
    · simp only [convolutionTerm]
      refine setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
      exact mul_nonneg (hbd_n (t - u) (sub_pos.mpr hu.2)).1 (digammaKernel_pos hu.1).le
    · simp only [convolutionTerm]
      calc ∫ u in Ioo 0 t, convolutionTerm p n (t - u) * digammaKernel u
          ≤ ∫ u in Ioo 0 t, (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)) := by
            refine setIntegral_mono_on hint hdom_int measurableSet_Ioo fun u hu => ?_
            have htu : 0 < t - u := sub_pos.mpr hu.2
            have hnn := (hbd_n (t - u) htu).1
            have hle := (hbd_n (t - u) htu).2
            calc convolutionTerm p n (t - u) * digammaKernel u
                ≤ convolutionTerm p n (t - u) * 1 :=
                  mul_le_mul_of_nonneg_left (digammaKernel_lt_one hu.1).le hnn
              _ = convolutionTerm p n (t - u) := mul_one _
              _ ≤ (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)) := hle
        _ = (∫ u in Ioo 0 t, (t - u) ^ (p + (n : ℝ) - 1)) / Real.Gamma (p + (n : ℝ)) :=
            integral_div _ _
        _ = (t ^ (p + (n : ℝ)) / (p + (n : ℝ))) / Real.Gamma (p + (n : ℝ)) := by
            rw [integral_Ioo_rpow_sub hpn_pos ht]
        _ = t ^ (p + ((n + 1 : ℕ) : ℝ) - 1) / Real.Gamma (p + ((n + 1 : ℕ) : ℝ)) := by
            have h1 : p + ((n + 1 : ℕ) : ℝ) = (p + (n : ℝ)) + 1 := by push_cast; ring
            have h2 : p + ((n + 1 : ℕ) : ℝ) - 1 = p + (n : ℝ) := by linarith
            rw [h2, h1, Real.Gamma_add_one hpn_pos.ne', div_div]

private lemma series_summable (p : ℝ) (hp : 0 < p) (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ => p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) := by
  have hG_lb : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ Real.Gamma (p + (n : ℝ)) := by
    refine ⟨min (Real.Gamma p) (Real.Gamma (p + 1)),
      lt_min (Real.Gamma_pos_of_pos hp) (Real.Gamma_pos_of_pos (by linarith)), fun n => ?_⟩
    induction n with
    | zero => simp
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        have hpk : 1 ≤ p + (k : ℝ) := by linarith
        have h1 : p + ((k + 1 : ℕ) : ℝ) = (p + (k : ℝ)) + 1 := by push_cast; ring
        have hGk : 0 < Real.Gamma (p + (k : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
        calc min (Real.Gamma p) (Real.Gamma (p + 1))
            ≤ Real.Gamma (p + (k : ℝ)) := ih
          _ ≤ (p + (k : ℝ)) * Real.Gamma (p + (k : ℝ)) := by nlinarith
          _ = Real.Gamma (p + ((k + 1 : ℕ) : ℝ)) := by rw [h1, Real.Gamma_add_one (by linarith)]
  obtain ⟨c, hc_pos, hc_le⟩ := hG_lb
  have hdom : Summable (fun n : ℕ => (t ^ (p - 1) / c) * ((p * t) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (p * t)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
  · exact mul_nonneg (by positivity) ((convolutionTerm_props p hp n).2 t ht).1
  · have hle := ((convolutionTerm_props p hp n).2 t ht).2
    have hpow : t ^ (p + (n : ℝ) - 1) = t ^ (p - 1) * t ^ n := by
      rw [show p + (n : ℝ) - 1 = (p - 1) + (n : ℝ) by ring, Real.rpow_add ht, Real.rpow_natCast]
    calc p ^ n / (n.factorial : ℝ) * convolutionTerm p n t
        ≤ p ^ n / (n.factorial : ℝ) * (t ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ p ^ n / (n.factorial : ℝ) * (t ^ (p + (n : ℝ) - 1) / c) := by
          gcongr; exact hc_le n
      _ = (t ^ (p - 1) / c) * ((p * t) ^ n / (n.factorial : ℝ)) := by
          rw [hpow, mul_pow]; ring

private lemma inverseMellin_nonneg (p : ℝ) (hp : 0 < p) (x : ℝ) :
    0 ≤ inverseMellin p x := by
  unfold inverseMellin
  split_ifs with hx
  · have ht : 0 < -Real.log x := by
      have : Real.log x < 0 := Real.log_neg hx.1 hx.2
      linarith
    exact tsum_nonneg fun n => mul_nonneg (by positivity) ((convolutionTerm_props p hp n).2 _ ht).1
  · exact le_rfl

-- ============================================================================
-- Section 2: Laplace transforms on (0, ∞) and convolution theorem
-- ============================================================================

private lemma laplace_rpow_div_Gamma {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * (t ^ (q - 1) / Real.Gamma q)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * (t ^ (q - 1) / Real.Gamma q) = σ ^ (-q) := by
  have hG_pos : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hGamma_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (q - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hq
  have hGamma_eq : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (q - 1) = Real.Gamma q :=
    (Real.Gamma_eq_integral hq).symm
  have heq_fn : EqOn (fun t : ℝ => Real.exp (-σ * t) * (t ^ (q - 1) / Real.Gamma q))
      (fun t : ℝ => (σ ^ (1 - q) / Real.Gamma q) * (Real.exp (-(σ * t)) * (σ * t) ^ (q - 1))) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only
    rw [Real.mul_rpow hσ.le ht0.le, neg_mul]
    have hσ_cancel : σ ^ (1 - q) * σ ^ (q - 1) = 1 := by
      rw [← Real.rpow_add hσ]; simp
    calc Real.exp (-(σ * t)) * (t ^ (q - 1) / Real.Gamma q)
        = (σ ^ (1 - q) * σ ^ (q - 1)) * (Real.exp (-(σ * t)) * (t ^ (q - 1) / Real.Gamma q)) := by
          rw [hσ_cancel, one_mul]
      _ = (σ ^ (1 - q) / Real.Gamma q) * (Real.exp (-(σ * t)) * (σ ^ (q - 1) * t ^ (q - 1))) := by ring
  have hcomp_int : IntegrableOn (fun t : ℝ => Real.exp (-(σ * t)) * (σ * t) ^ (q - 1)) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hGamma_int ⊢
    have h1 := hGamma_int.comp_mul_left' hσ.ne'
    have hpre : (fun t : ℝ => σ * t) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext t; simp [mul_pos_iff_of_pos_left hσ]
    have heq_ind : (Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-(σ * t)) * (σ * t) ^ (q - 1)) =
        fun t => (Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-u) * u ^ (q - 1)) (σ * t) := by
      ext t
      by_cases ht : 0 < t
      · have hst : 0 < σ * t := mul_pos hσ ht
        simp [ht, hst]
      · have hst : ¬ (0 < σ * t) := fun h => ht (pos_of_mul_pos_right h hσ.le)
        simp [ht, hst]
    rw [heq_ind]; exact h1
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * (t ^ (q - 1) / Real.Gamma q)) (Ioi 0) :=
    IntegrableOn.congr_fun (hcomp_int.const_mul _) heq_fn.symm measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq_fn, integral_const_mul]
  rw [MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) * u ^ (q - 1)) 0 hσ]
  rw [mul_zero, smul_eq_mul, hGamma_eq]
  have h1 : σ ^ (1 - q) * σ⁻¹ = σ ^ (-q) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hσ]; congr 1; ring
  calc σ ^ (1 - q) / Real.Gamma q * (σ⁻¹ * Real.Gamma q)
      = (σ ^ (1 - q) * σ⁻¹) * (Real.Gamma q / Real.Gamma q) := by ring
    _ = σ ^ (-q) * 1 := by rw [h1, div_self hG_pos.ne']
    _ = σ ^ (-q) := mul_one _

private lemma integral_exp_neg_mul {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) = σ⁻¹ := by
  have h1 := (laplace_rpow_div_Gamma zero_lt_one hσ).2
  simpa [Real.Gamma_one, Real.rpow_neg_one] using h1

private def laplaceKernel (σ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * digammaKernel t

private lemma laplaceKernel_integrable {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * digammaKernel t) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-σ * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine hexp.mono' ?_ ?_
  · exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      digammaKernel_measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (digammaKernel_pos ht).le)]
    calc Real.exp (-σ * t) * digammaKernel t
        ≤ Real.exp (-σ * t) * 1 := mul_le_mul_of_nonneg_left (digammaKernel_lt_one ht).le (Real.exp_pos _).le
      _ = Real.exp (-σ * t) := mul_one _

private lemma laplace_convolutionTerm (p σ : ℝ) (hp : 0 < p) (hσ : 0 < σ) :
    ∀ n : ℕ,
      IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * convolutionTerm p n t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * convolutionTerm p n t =
        σ ^ (-p) * (laplaceKernel σ) ^ n := by
  intro n
  induction n with
  | zero =>
    have h0 := laplace_rpow_div_Gamma hp hσ
    simpa [convolutionTerm] using h0
  | succ n ih =>
    rcases ih with ⟨hint_n, heq_n⟩
    have hpn : 0 < p + ((n + 1 : ℕ) : ℝ) := by positivity
    have hdom := (laplace_rpow_div_Gamma hpn hσ).1
    have hint_succ : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * convolutionTerm p (n + 1) t) (Ioi 0) := by
      refine hdom.mono' ?_ ?_
      · exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (convolutionTerm_props p hp (n + 1)).1).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn := ((convolutionTerm_props p hp (n + 1)).2 t ht).1
        have hle := ((convolutionTerm_props p hp (n + 1)).2 t ht).2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
        exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    refine ⟨hint_succ, ?_⟩
    -- Compute ∫_{t>0} e^{-σt} (∫_{0<u<t} c_n(t-u) K(u) du) dt by Fubini!
    -- Rewrite via (v, u) ∈ (0, ∞) × (0, ∞) with t = v + u:
    have hprod_int : Integrable (fun z : ℝ × ℝ =>
        (Real.exp (-σ * z.1) * convolutionTerm p n z.1) * (Real.exp (-σ * z.2) * digammaKernel z.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hint_n.mul_prod (laplaceKernel_integrable hσ)
    have hprod_val : ∫ z : ℝ × ℝ,
        (Real.exp (-σ * z.1) * convolutionTerm p n z.1) * (Real.exp (-σ * z.2) * digammaKernel z.2)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
        (∫ v in Ioi (0 : ℝ), Real.exp (-σ * v) * convolutionTerm p n v) *
        (∫ u in Ioi (0 : ℝ), Real.exp (-σ * u) * digammaKernel u) :=
      MeasureTheory.integral_prod_mul (f := fun v => Real.exp (-σ * v) * convolutionTerm p n v)
        (g := fun u => Real.exp (-σ * u) * digammaKernel u)
    have hFub : ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        (Real.exp (-σ * v) * convolutionTerm p n v) * (Real.exp (-σ * u) * digammaKernel u) =
        (∫ v in Ioi (0 : ℝ), Real.exp (-σ * v) * convolutionTerm p n v) * laplaceKernel σ := by
      unfold laplaceKernel
      rw [← hprod_val, MeasureTheory.integral_prod_symm _ hprod_int]
    -- Change of variable v = t - u in inner integral: ∫_{v>0} f(v) dv = ∫_{t>u} f(t-u) dt
    have hshift : ∀ u : ℝ, 0 < u →
        ∫ v in Ioi (0 : ℝ),
          (Real.exp (-σ * v) * convolutionTerm p n v) * (Real.exp (-σ * u) * digammaKernel u) =
        ∫ t in Ioi u,
          Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u) := by
      intro u _
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      rw [← integral_add_right_eq_self
        (fun t => (Ioi u).indicator (fun t => Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u)) t) u]
      congr 1; ext v
      by_cases hv : 0 < v
      · have hvu : u < v + u := by linarith
        rw [Set.indicator_of_mem (mem_Ioi.mpr hv), Set.indicator_of_mem (mem_Ioi.mpr hvu), add_sub_cancel_right]
        have hexp : Real.exp (-σ * v) * Real.exp (-σ * u) = Real.exp (-σ * (v + u)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (Real.exp (-σ * v) * convolutionTerm p n v) * (Real.exp (-σ * u) * digammaKernel u)
            = (Real.exp (-σ * v) * Real.exp (-σ * u)) * (convolutionTerm p n v * digammaKernel u) := by ring
          _ = Real.exp (-σ * (v + u)) * (convolutionTerm p n v * digammaKernel u) := by rw [hexp]
      · have hvu : ¬ (u < v + u) := fun h => hv (by linarith)
        rw [Set.indicator_of_notMem (by simpa [mem_Ioi] using hv),
          Set.indicator_of_notMem (by simpa [mem_Ioi] using hvu)]
    -- Now use Tonelli / Fubini on the triangle {0 < u < t} ⊆ (0, ∞) × (0, ∞)
    let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1}
    have hT_meas : MeasurableSet T :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    let F : ℝ × ℝ → ℝ := fun z =>
      T.indicator (fun w => Real.exp (-σ * w.1) * (convolutionTerm p n (w.1 - w.2) * digammaKernel w.2)) z
    have hF_meas : Measurable F := by
      refine Measurable.indicator ?_ hT_meas
      exact (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
        (((convolutionTerm_props p hp n).1.comp (measurable_fst.sub measurable_snd)).mul
          (digammaKernel_measurable.comp measurable_snd))
    have hF_nn : ∀ z : ℝ × ℝ, 0 ≤ F z := by
      rintro ⟨t, u⟩
      dsimp only [F]
      by_cases htu : (t, u) ∈ T
      · rw [Set.indicator_of_mem htu]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg ((convolutionTerm_props p hp n).2 (t - u) (sub_pos.mpr htu.2)).1
            (digammaKernel_pos htu.1).le)
      · rw [Set.indicator_of_notMem htu]
    -- Show F is integrable on (Ioi 0) × (Ioi 0) by comparing its iterated lintegral to the finite product!
    have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hlint : ∫⁻ z, ‖F z‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
          ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ‖F (t, u)‖ₑ :=
        MeasureTheory.lintegral_prod_symm _ hF_meas.enorm.aemeasurable
      rw [hlint]
      have hinner_eq : ∀ u ∈ Ioi (0 : ℝ),
          ∫⁻ t in Ioi (0 : ℝ), ‖F (t, u)‖ₑ =
          ∫⁻ t in Ioi u, ENNReal.ofReal (Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u)) := by
        intro u hu
        have heq_u : ∀ t ∈ Ioi (0 : ℝ), ‖F (t, u)‖ₑ =
            (Ioi u).indicator (fun t => ENNReal.ofReal (Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u))) t := by
          intro t _
          by_cases htu : u < t
          · have hmem : (t, u) ∈ T := ⟨hu, htu⟩
            rw [Set.indicator_of_mem (mem_Ioi.mpr htu), Real.enorm_eq_ofReal (hF_nn (t, u))]
            simp [F, hmem]
          · have hnmem : (t, u) ∉ T := fun h => htu h.2
            rw [Set.indicator_of_notMem (by simpa [mem_Ioi] using htu)]
            simp [F, hnmem]
        rw [setLIntegral_congr_fun measurableSet_Ioi heq_u, lintegral_indicator measurableSet_Ioi]
        rw [Measure.restrict_restrict measurableSet_Ioi]
        have hinter : Ioi u ∩ Ioi (0 : ℝ) = Ioi u :=
          inter_eq_left.mpr fun t ht => mem_Ioi.mpr (lt_trans (mem_Ioi.mp hu) (mem_Ioi.mp ht))
        rw [hinter]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner_eq]
      have hinner_val : ∀ u ∈ Ioi (0 : ℝ),
          ∫⁻ t in Ioi u, ENNReal.ofReal (Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u)) =
          ENNReal.ofReal (Real.exp (-σ * u) * digammaKernel u) *
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-σ * v) * convolutionTerm p n v) := by
        intro u hu
        have hsub : ∫⁻ t in Ioi u, ENNReal.ofReal (Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u)) =
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-σ * (v + u)) * (convolutionTerm p n (v + u - u) * digammaKernel u)) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          rw [← lintegral_add_right_eq_self
            (fun t => (Ioi u).indicator (fun t => ENNReal.ofReal (Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u))) t) u]
          congr 1; ext v
          by_cases hv : 0 < v
          · rw [Set.indicator_of_mem (mem_Ioi.mpr hv), Set.indicator_of_mem (mem_Ioi.mpr (show u < v + u by linarith))]
          · rw [Set.indicator_of_notMem (by simpa [mem_Ioi] using hv),
              Set.indicator_of_notMem (by simpa [mem_Ioi] using (show ¬ u < v + u by linarith))]
        rw [hsub, ← lintegral_const_mul (f := fun v => ENNReal.ofReal (Real.exp (-σ * v) * convolutionTerm p n v)) _
          (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
            (convolutionTerm_props p hp n).1).ennreal_ofReal)]
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro v hv
        dsimp only
        rw [add_sub_cancel_right]
        have hexp : Real.exp (-σ * (v + u)) = Real.exp (-σ * u) * Real.exp (-σ * v) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (digammaKernel_pos hu).le)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner_val]
      rw [lintegral_mul_const (f := fun x => ENNReal.ofReal (Real.exp (-σ * x) * digammaKernel x)) _
        (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          digammaKernel_measurable).ennreal_ofReal)]
      have h1_lt : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-σ * u) * digammaKernel u) < ⊤ := by
        have := (laplaceKernel_integrable hσ).hasFiniteIntegral
        rw [HasFiniteIntegral] at this
        refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun u hu => ?_) this
        rw [Real.enorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (digammaKernel_pos hu).le)]
      have h2_lt : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-σ * v) * convolutionTerm p n v) < ⊤ := by
        have := hint_n.hasFiniteIntegral
        rw [HasFiniteIntegral] at this
        refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun v hv => ?_) this
        rw [Real.enorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le ((convolutionTerm_props p hp n).2 v hv).1)]
      exact ENNReal.mul_lt_top h1_lt h2_lt
    -- Now equate the two iterated Bochner integrals of F!
    have hLHS : ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F (t, u) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * convolutionTerm p (n + 1) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hinner : ∀ u ∈ Ioi (0 : ℝ), F (t, u) =
          (Ioo 0 t).indicator (fun u => Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u)) u := by
        intro u hu
        by_cases hut : u < t
        · have hmem1 : (t, u) ∈ T := ⟨hu, hut⟩
          have hmem2 : u ∈ Ioo 0 t := ⟨hu, hut⟩
          simp [F, hmem1, hmem2]
        · have hn1 : (t, u) ∉ T := fun h => hut h.2
          have hn2 : u ∉ Ioo 0 t := fun h => hut h.2
          simp [F, hn1, hn2]
      dsimp only
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Ioo (0 : ℝ) t ∩ Ioi 0 = Ioo 0 t := inter_eq_left.mpr Ioo_subset_Ioi_self
      rw [hinter, integral_const_mul]
      rfl
    have hRHS : ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F (t, u) =
        (∫ v in Ioi (0 : ℝ), Real.exp (-σ * v) * convolutionTerm p n v) * laplaceKernel σ := by
      rw [← hFub]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [hshift u hu]
      have hinner : ∀ t ∈ Ioi (0 : ℝ), F (t, u) =
          (Ioi u).indicator (fun t => Real.exp (-σ * t) * (convolutionTerm p n (t - u) * digammaKernel u)) t := by
        intro t _
        by_cases hut : u < t
        · have hmem1 : (t, u) ∈ T := ⟨hu, hut⟩
          simp [F, hmem1, hut]
        · have hn1 : (t, u) ∉ T := fun h => hut h.2
          simp [F, hn1, hut]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi]
      have hinter : Ioi u ∩ Ioi (0 : ℝ) = Ioi u :=
        inter_eq_left.mpr (fun t ht => mem_Ioi.mpr (lt_trans (mem_Ioi.mp hu) (mem_Ioi.mp ht)))
      rw [hinter]
    calc ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * convolutionTerm p (n + 1) t
        = ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F (t, u) := hLHS.symm
      _ = ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F (t, u) :=
          (MeasureTheory.integral_integral_swap hF_int)
      _ = (∫ v in Ioi (0 : ℝ), Real.exp (-σ * v) * convolutionTerm p n v) * laplaceKernel σ := hRHS
      _ = (σ ^ (-p) * (laplaceKernel σ) ^ n) * laplaceKernel σ := by rw [heq_n]
      _ = σ ^ (-p) * (laplaceKernel σ) ^ (n + 1) := by rw [pow_succ]; ring

-- ============================================================================
-- Section 3: Identity laplaceKernel σ = log σ - (Complex.digamma σ).re for σ > 0
-- ============================================================================

private lemma frullani_exp_integral {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-x * t) - Real.exp (-(x + 1) * t)) / t =
      Real.log (x + 1) - Real.log x := by
  have hprod_int : Integrable (fun z : ℝ × ℝ => Real.exp (-z.1 * z.2))
      ((volume.restrict (Icc x (x + 1))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : Measurable (fun z : ℝ × ℝ => Real.exp (-z.1 * z.2)) :=
      Real.measurable_exp.comp (measurable_fst.neg.mul measurable_snd)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hmeas.enorm.aemeasurable]
    have hbound : ∀ u ∈ Icc x (x + 1),
        ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-u * t)‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-x * t)‖ₑ := by
      intro u hu
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le, Real.enorm_eq_ofReal (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (by nlinarith [hu.1, ht0])
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc hbound) ?_
    rw [setLIntegral_const]
    have h1 : (∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-x * t)‖ₑ) < ⊤ :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).hasFiniteIntegral
    have h2 : volume (Icc x (x + 1)) < ⊤ := measure_Icc_lt_top
    exact ENNReal.mul_lt_top h1 h2
  have hswap := MeasureTheory.integral_integral_swap (f := fun u t : ℝ => Real.exp (-u * t)) hprod_int
  have hinner_u : ∀ t ∈ Ioi (0 : ℝ),
      ∫ u in Icc x (x + 1), Real.exp (-u * t) =
        (Real.exp (-x * t) - Real.exp (-(x + 1) * t)) / t := by
    intro t ht
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hderiv : ∀ u ∈ uIcc x (x + 1),
        HasDerivAt (fun u => -Real.exp (-u * t) / t) (Real.exp (-u * t)) u := by
      intro u _
      have h1 : HasDerivAt (fun u => -u * t) (-t) u := by
        simpa using (hasDerivAt_id u).neg.mul_const t
      have h2 : HasDerivAt (fun u => -Real.exp (-u * t)) (-(Real.exp (-u * t) * (-t))) u :=
        h1.exp.neg
      have h3 := h2.div_const t
      have ht0 : 0 < t := ht
      have h4 : -(Real.exp (-u * t) * -t) / t = Real.exp (-u * t) := by
        rw [div_eq_iff ht0.ne']; ring
      exact h4 ▸ h3
    have hcont : ContinuousOn (fun u => Real.exp (-u * t)) (uIcc x (x + 1)) :=
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    ring
  have hinner_t : ∀ u ∈ Icc x (x + 1),
      ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) = 1 / u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hx hu.1
    rw [integral_exp_neg_mul hu_pos, one_div]
  have hLHS : ∫ t in Ioi (0 : ℝ), ∫ u in Icc x (x + 1), Real.exp (-u * t) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-x * t) - Real.exp (-(x + 1) * t)) / t :=
    setIntegral_congr_fun measurableSet_Ioi hinner_u
  have hRHS : ∫ u in Icc x (x + 1), ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) =
      Real.log (x + 1) - Real.log x := by
    rw [setIntegral_congr_fun measurableSet_Icc hinner_t]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    simp_rw [one_div]
    rw [integral_inv_of_pos hx (by linarith), Real.log_div (by linarith) hx.ne']
  rw [← hLHS, ← hswap, hRHS]

private lemma laplaceKernel_sub_add_one {x : ℝ} (hx : 0 < x) :
    laplaceKernel x - laplaceKernel (x + 1) = 1 / x - (Real.log (x + 1) - Real.log x) := by
  unfold laplaceKernel
  rw [← integral_sub (laplaceKernel_integrable hx) (laplaceKernel_integrable (by linarith))]
  have hpt : EqOn (fun t : ℝ => Real.exp (-x * t) * digammaKernel t - Real.exp (-(x + 1) * t) * digammaKernel t)
      (fun t : ℝ => Real.exp (-x * t) - (Real.exp (-x * t) - Real.exp (-(x + 1) * t)) / t) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hden : 1 - Real.exp (-t) ≠ 0 := by
      have : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hexp : Real.exp (-(x + 1) * t) = Real.exp (-x * t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only
    unfold digammaKernel
    rw [hexp]
    field_simp [hden, ht0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-x * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint_diff : IntegrableOn (fun t : ℝ => Real.exp (-x * t) - (Real.exp (-x * t) - Real.exp (-(x + 1) * t)) / t) (Ioi 0) :=
    IntegrableOn.congr_fun ((laplaceKernel_integrable hx).sub (laplaceKernel_integrable (by linarith))) hpt measurableSet_Ioi
  have hint2 : IntegrableOn (fun t : ℝ => (Real.exp (-x * t) - Real.exp (-(x + 1) * t)) / t) (Ioi 0) := by
    have heq : (fun t : ℝ => (Real.exp (-x * t) - Real.exp (-(x + 1) * t)) / t) =
        (fun t : ℝ => Real.exp (-x * t) - (Real.exp (-x * t) - (Real.exp (-x * t) - Real.exp (-(x + 1) * t)) / t)) := by
      ext t; ring
    rw [heq]; exact hint1.sub hint_diff
  rw [integral_sub hint1 hint2, integral_exp_neg_mul hx, one_div, frullani_exp_integral hx]

private lemma real_digamma_eq_deriv_log_Gamma {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv (Real.log ∘ Real.Gamma) x : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m => by
    intro h
    have hre := congrArg Complex.re h
    simp at hre; linarith
  have hG_diffC : DifferentiableAt ℂ Complex.Gamma (x : ℂ) := Complex.differentiableAt_Gamma _ hne
  have hG_real_eq : ∀ y : ℝ, Complex.Gamma (y : ℂ) = (Real.Gamma y : ℂ) := fun y =>
    Complex.Gamma_ofReal y
  have hhasR : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := by
    have h1 : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
      hG_diffC.hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => (Complex.Gamma (y : ℂ)).re) (deriv Complex.Gamma (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
    have hfn : (fun y : ℝ => (Complex.Gamma (y : ℂ)).re) = Real.Gamma := by
      ext y; rw [hG_real_eq, Complex.ofReal_re]
    rwa [hfn] at h2
  have him0 : (deriv Complex.Gamma (x : ℂ)).im = 0 := by
    have h1 : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
      hG_diffC.hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => (Complex.Gamma (y : ℂ)).im) (deriv Complex.Gamma (x : ℂ)).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
    have hfn : (fun y : ℝ => (Complex.Gamma (y : ℂ)).im) = fun _ => (0 : ℝ) := by
      ext y; rw [hG_real_eq, Complex.ofReal_im]
    rw [hfn] at h2
    exact h2.unique (hasDerivAt_const x 0)
  have hderivC : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hhasR.deriv]
    · simp [him0]
  have hG_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hlogG : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma x / Real.Gamma x) x :=
    (hhasR.deriv ▸ hhasR).log hG_pos.ne'
  rw [Complex.digamma_def, logDeriv_apply, hderivC, hG_real_eq, hlogG.deriv, Complex.ofReal_div]

private lemma log_Gamma_deriv_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ deriv (Real.log ∘ Real.Gamma) x ∧
      deriv (Real.log ∘ Real.Gamma) x ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hconv : ConvexOn ℝ (Ioi 0) (Real.log ∘ Real.Gamma) := Real.convexOn_log_Gamma
  have hG_diff : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog_diff : HasDerivAt (Real.log ∘ Real.Gamma) (deriv (Real.log ∘ Real.Gamma) x) x :=
    (hG_diff.log (Real.Gamma_pos_of_pos hx0).ne').hasDerivAt
  have hslope_left : slope (Real.log ∘ Real.Gamma) (x - 1) x = Real.log (x - 1) := by
    rw [slope_def_field]
    simp only [Function.comp_apply, sub_sub_cancel, div_one]
    have hGx : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
      have := Real.Gamma_add_one hx1.ne'
      rwa [sub_add_cancel] at this
    rw [hGx, Real.log_mul hx1.ne' (Real.Gamma_pos_of_pos hx1).ne']; ring
  have hslope_right : slope (Real.log ∘ Real.Gamma) x (x + 1) = Real.log x := by
    rw [slope_def_field]
    simp only [Function.comp_apply, add_sub_cancel_left, div_one]
    rw [Real.Gamma_add_one hx0.ne', Real.log_mul hx0.ne' (Real.Gamma_pos_of_pos hx0).ne']; ring
  constructor
  · rw [← hslope_left]
    have hlim : Tendsto (fun y => slope (Real.log ∘ Real.Gamma) x y) (𝓝[<] x)
        (𝓝 (deriv (Real.log ∘ Real.Gamma) x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hlog_diff).mono_left
        (nhdsWithin_mono x (fun y hy => ne_of_lt hy))
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show x - 1 < x by linarith)] with y hy
    rw [slope_comm (Real.log ∘ Real.Gamma) (x - 1) x, slope_def_field, slope_def_field]
    exact hconv.secant_mono (mem_Ioi.mpr hx0) (mem_Ioi.mpr hx1)
      (mem_Ioi.mpr (lt_trans hx1 hy.1)) (by linarith) hy.2.ne hy.1.le
  · rw [← hslope_right]
    have hlim : Tendsto (fun y => slope (Real.log ∘ Real.Gamma) x y) (𝓝[>] x)
        (𝓝 (deriv (Real.log ∘ Real.Gamma) x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hlog_diff).mono_left
        (nhdsWithin_mono x (fun y hy => ne_of_gt hy))
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show x < x + 1 by linarith)] with y hy
    rw [slope_def_field, slope_def_field]
    exact hconv.secant_mono (mem_Ioi.mpr hx0) (mem_Ioi.mpr (lt_trans hx0 hy.1))
      (mem_Ioi.mpr (by linarith)) hy.1.ne' (by linarith) hy.2.le

private lemma laplaceKernel_eq_log_sub_digamma {x : ℝ} (hx : 0 < x) :
    (laplaceKernel x : ℂ) = Complex.log (x : ℂ) - Complex.digamma (x : ℂ) := by
  let H : ℝ → ℝ := fun y => laplaceKernel y - (Real.log y - deriv (Real.log ∘ Real.Gamma) y)
  have hstep : ∀ y : ℝ, 0 < y → H (y + 1) = H y := by
    intro y hy
    have hne : ∀ m : ℕ, (y : ℂ) ≠ -m := fun m => by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    have hdig := Complex.digamma_apply_add_one (y : ℂ) hne
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, real_digamma_eq_deriv_log_Gamma (by linarith),
      real_digamma_eq_deriv_log_Gamma hy, ← Complex.ofReal_inv, ← Complex.ofReal_add] at hdig
    have hdigR : deriv (Real.log ∘ Real.Gamma) (y + 1) = deriv (Real.log ∘ Real.Gamma) y + y⁻¹ :=
      Complex.ofReal_injective hdig
    have hL := laplaceKernel_sub_add_one hy
    dsimp only [H]
    rw [hdigR]
    rw [one_div] at hL
    linarith
  have hshift : ∀ n : ℕ, H (x + (n : ℝ)) = H x := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
      rw [this, hstep (x + (k : ℝ)) (by positivity), ih]
  have hH_tend : Tendsto (fun n : ℕ => H (x + (n : ℝ))) atTop (𝓝 0) := by
    have hL_tend : Tendsto (fun n : ℕ => laplaceKernel (x + (n : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ => 1 / (x + (n : ℝ))) ?_ ?_
      · filter_upwards with n
        have hxn : 0 < x + (n : ℝ) := by positivity
        have hnn : 0 ≤ laplaceKernel (x + (n : ℝ)) :=
          setIntegral_nonneg measurableSet_Ioi fun t ht =>
            mul_nonneg (Real.exp_pos _).le (digammaKernel_pos ht).le
        have hle : laplaceKernel (x + (n : ℝ)) ≤ 1 / (x + (n : ℝ)) := by
          unfold laplaceKernel
          calc ∫ t in Ioi (0 : ℝ), Real.exp (-(x + (n : ℝ)) * t) * digammaKernel t
              ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(x + (n : ℝ)) * t) := by
                refine setIntegral_mono_on (laplaceKernel_integrable hxn)
                  (integrableOn_exp_mul_Ioi (by linarith) 0) measurableSet_Ioi fun t ht => ?_
                calc Real.exp (-(x + (n : ℝ)) * t) * digammaKernel t
                    ≤ Real.exp (-(x + (n : ℝ)) * t) * 1 :=
                      mul_le_mul_of_nonneg_left (digammaKernel_lt_one ht).le (Real.exp_pos _).le
                  _ = Real.exp (-(x + (n : ℝ)) * t) := mul_one _
            _ = 1 / (x + (n : ℝ)) := by rw [integral_exp_neg_mul hxn, one_div]
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hle
      · simpa [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop))
    have hD_tend : Tendsto (fun n : ℕ => Real.log (x + (n : ℝ)) - deriv (Real.log ∘ Real.Gamma) (x + (n : ℝ)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ => Real.log ((x + (n : ℝ)) / (x + (n : ℝ) - 1))) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hgt1 : 1 < x + (n : ℝ) := by linarith
        have hbd := log_Gamma_deriv_bounds hgt1
        have hsub_nn : 0 ≤ Real.log (x + (n : ℝ)) - deriv (Real.log ∘ Real.Gamma) (x + (n : ℝ)) := by
          linarith [hbd.2]
        rw [Real.norm_eq_abs, abs_of_nonneg hsub_nn,
          Real.log_div (by linarith) (by linarith)]
        linarith [hbd.1]
      · have hratio : Tendsto (fun n : ℕ => (x + (n : ℝ)) / (x + (n : ℝ) - 1)) atTop (𝓝 1) := by
          have heq : ∀ᶠ n : ℕ in atTop,
              (x + (n : ℝ)) / (x + (n : ℝ) - 1) = 1 + 1 / (x + (n : ℝ) - 1) := by
            filter_upwards [Filter.eventually_ge_atTop 2] with n hn
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hne : x + (n : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hne]; ring
          refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
          have h0 : Tendsto (fun n : ℕ => 1 / (x + (n : ℝ) - 1)) atTop (𝓝 0) := by
            have hinf : Tendsto (fun n : ℕ => x + (n : ℝ) - 1) atTop atTop :=
              (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
            simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hinf
          simpa using h0.const_add (1 : ℝ)
        simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simpa [H] using hL_tend.sub hD_tend
  have hHx0 : H x = 0 := by
    have hconst : Tendsto (fun n : ℕ => H (x + (n : ℝ))) atTop (𝓝 (H x)) := by
      simp_rw [hshift]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst hH_tend
  have hreal : laplaceKernel x = Real.log x - deriv (Real.log ∘ Real.Gamma) x := by
    dsimp only [H] at hHx0; linarith
  rw [hreal, Complex.ofReal_sub, ← Complex.ofReal_log hx.le, real_digamma_eq_deriv_log_Gamma hx]

-- ============================================================================
-- Section 4: Mellin convergence, real evaluation, and analytic continuation
-- ============================================================================

private lemma mellin_eq_laplace_real (p : ℝ) (hp : 0 < p) (σ : ℝ) (hσ : 0 < σ) :
    MellinConvergent (fun x => (inverseMellin p x : ℂ)) (σ : ℂ) ∧
    mellin (fun x => (inverseMellin p x : ℂ)) (σ : ℂ) =
      Complex.exp (-(p : ℂ) * Complex.digamma (σ : ℂ)) := by
  let S : ℝ → ℝ := fun t => ∑' n : ℕ, p ^ n / (n.factorial : ℝ) * convolutionTerm p n t
  have hS_int_real : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * S t) (Ioi 0) := by
    have hterm_meas : ∀ n : ℕ, Measurable (fun t : ℝ => p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) :=
      fun n => measurable_const.mul (convolutionTerm_props p hp n).1
    have hS_ae : AEStronglyMeasurable (fun t : ℝ => Real.exp (-σ * t) * S t) (volume.restrict (Ioi 0)) := by
      have hlim : ∀ t ∈ Ioi (0 : ℝ), Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
          Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t))
          atTop (𝓝 (Real.exp (-σ * t) * S t)) := fun t ht => by
        simp_rw [← Finset.mul_sum]
        exact ((series_summable p hp t ht).hasSum.tendsto_sum_nat).const_mul _
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (f := fun N t => ∑ n ∈ Finset.range N, Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t))
        (fun N => (Finset.measurable_sum (Finset.range N) fun n _ =>
          (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul (hterm_meas n)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hlim t ht
    refine ⟨hS_ae, ?_⟩
    rw [HasFiniteIntegral]
    have hlint : ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-σ * t) * S t‖ₑ =
        ∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) := by
      rw [← lintegral_tsum (f := fun n t => ENNReal.ofReal (Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)))
        fun n => ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (hterm_meas n)).ennreal_ofReal.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hnn_n : ∀ n : ℕ, 0 ≤ Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) :=
        fun n => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (by positivity) ((convolutionTerm_props p hp n).2 t ht).1)
      have hsum_t : Summable (fun n : ℕ => Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) :=
        (series_summable p hp t ht).mul_left _
      have hS_nn : 0 ≤ Real.exp (-σ * t) * S t :=
        mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n =>
          mul_nonneg (by positivity) ((convolutionTerm_props p hp n).2 t ht).1)
      rw [Real.enorm_eq_ofReal hS_nn, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hnn_n hsum_t]
    rw [hlint]
    have hterm_le : ∀ n : ℕ,
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) ≤
        ENNReal.ofReal (p ^ n / (n.factorial : ℝ) * (σ ^ (-p) * (laplaceKernel σ) ^ n)) := by
      intro n
      have hnn : ∀ t ∈ Ioi (0 : ℝ),
          0 ≤ Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) :=
        fun t ht => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (by positivity) ((convolutionTerm_props p hp n).2 t ht).1)
      have hint_n : IntegrableOn (fun t : ℝ =>
          Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) (Ioi 0) :=
        IntegrableOn.congr_fun (((laplace_convolutionTerm p σ hp hσ n).1).const_mul (p ^ n / (n.factorial : ℝ)))
          (fun t _ => by ring) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hnn t ht)]
      apply ENNReal.ofReal_le_ofReal
      have heq_i : ∫ t in Ioi (0 : ℝ),
          Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) =
          p ^ n / (n.factorial : ℝ) * ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * convolutionTerm p n t := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
      rw [heq_i, (laplace_convolutionTerm p σ hp hσ n).2]
    have hsum_fin : Summable (fun n : ℕ => p ^ n / (n.factorial : ℝ) * (σ ^ (-p) * (laplaceKernel σ) ^ n)) := by
      have h1 : Summable (fun n : ℕ => σ ^ (-p) * ((p * laplaceKernel σ) ^ n / (n.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (p * laplaceKernel σ)).mul_left _
      refine h1.congr fun n => by rw [mul_pow]; ring
    have hsum_nn : ∀ n : ℕ, 0 ≤ p ^ n / (n.factorial : ℝ) * (σ ^ (-p) * (laplaceKernel σ) ^ n) := by
      intro n
      have hLK_nn : 0 ≤ laplaceKernel σ :=
        setIntegral_nonneg measurableSet_Ioi fun t ht =>
          mul_nonneg (Real.exp_pos _).le (digammaKernel_pos ht).le
      exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_pos_of_pos hσ _).le (pow_nonneg hLK_nn n))
    calc ∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t))
        ≤ ∑' n : ℕ, ENNReal.ofReal (p ^ n / (n.factorial : ℝ) * (σ ^ (-p) * (laplaceKernel σ) ^ n)) :=
          ENNReal.tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' n : ℕ, p ^ n / (n.factorial : ℝ) * (σ ^ (-p) * (laplaceKernel σ) ^ n)) :=
          (ENNReal.ofReal_tsum_of_nonneg hsum_nn hsum_fin).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Evaluate ∫_{t>0} e^{-σt} S(t) dt = σ^{-p} exp(p * laplaceKernel σ) by dominated convergence!
  have hS_val : ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * S t =
      σ ^ (-p) * Real.exp (p * laplaceKernel σ) := by
    have hpart_lim : Tendsto (fun N : ℕ =>
        ∫ t in Ioi (0 : ℝ), ∑ n ∈ Finset.range N,
          Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t))
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * S t)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (-σ * t) * S t)
        (fun N => (Finset.measurable_sum _ fun n _ =>
          (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
            (measurable_const.mul (convolutionTerm_props p hp n).1)).aestronglyMeasurable)
        hS_int_real (fun N => ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) :=
          fun n => mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by positivity) ((convolutionTerm_props p hp n).2 t ht).1)
        have hsum_t : Summable (fun n : ℕ => Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) :=
          (series_summable p hp t ht).mul_left _
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun n _ => hnn n),
          ← tsum_mul_left]
        exact hsum_t.sum_le_tsum (Finset.range N) (fun n _ => hnn n)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp_rw [← Finset.mul_sum]
        exact ((series_summable p hp t ht).hasSum.tendsto_sum_nat).const_mul _
    have hpart_eq : ∀ N : ℕ,
        ∫ t in Ioi (0 : ℝ), ∑ n ∈ Finset.range N,
          Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) =
        σ ^ (-p) * ∑ n ∈ Finset.range N, (p * laplaceKernel σ) ^ n / (n.factorial : ℝ) := by
      intro N
      rw [integral_finsetSum _ fun n _ =>
        IntegrableOn.congr_fun (((laplace_convolutionTerm p σ hp hσ n).1).const_mul (p ^ n / (n.factorial : ℝ)))
          (fun t _ => by ring) measurableSet_Ioi]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      have heq_i : ∫ t in Ioi (0 : ℝ),
          Real.exp (-σ * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) =
          p ^ n / (n.factorial : ℝ) * ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * convolutionTerm p n t := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
      rw [heq_i, (laplace_convolutionTerm p σ hp hσ n).2, mul_pow]; ring
    simp_rw [hpart_eq] at hpart_lim
    have hexp_lim : Tendsto (fun N : ℕ =>
        σ ^ (-p) * ∑ n ∈ Finset.range N, (p * laplaceKernel σ) ^ n / (n.factorial : ℝ))
        atTop (𝓝 (σ ^ (-p) * Real.exp (p * laplaceKernel σ))) := by
      have := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (p * laplaceKernel σ)).tendsto_sum_nat
      exact this.const_mul _
    exact tendsto_nhds_unique hpart_lim hexp_lim
  -- Change of variable x = exp (-t) between Ioo 0 1 and Ioi 0!
  have hsubst_int : IntegrableOn (fun x : ℝ => x ^ (σ - 1) * inverseMellin p x) (Ioo 0 1) := by
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => Real.exp (-t)) (-Real.exp (-t)) (Ioi 0) t :=
      fun t _ => by simpa using (hasDerivAt_id t).neg.exp.hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
      fun a _ b _ h => by linarith [Real.exp_injective h]
    have himg : (fun t : ℝ => Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo 0 1 := by
      ext x
      simp only [mem_image, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Real.exp_pos _, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨-Real.log x, ?_, by rw [neg_neg, Real.exp_log hx0]⟩
        linarith [Real.log_neg hx0 hx1]
    rw [← himg]
    rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine IntegrableOn.congr_fun hS_int_real (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    have hx0 : 0 < Real.exp (-t) := Real.exp_pos _
    have hx1 : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    simp only [smul_eq_mul, abs_neg, abs_of_pos hx0, inverseMellin, if_pos (And.intro hx0 hx1),
      Real.log_exp, neg_neg, S]
    rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hsubst_val : ∫ x in Ioo (0 : ℝ) 1, x ^ (σ - 1) * inverseMellin p x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * S t := by
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => Real.exp (-t)) (-Real.exp (-t)) (Ioi 0) t :=
      fun t _ => by simpa using (hasDerivAt_id t).neg.exp.hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
      fun a _ b _ h => by linarith [Real.exp_injective h]
    have himg : (fun t : ℝ => Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo 0 1 := by
      ext x
      simp only [mem_image, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Real.exp_pos _, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨-Real.log x, ?_, by rw [neg_neg, Real.exp_log hx0]⟩
        linarith [Real.log_neg hx0 hx1]
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    have hx0 : 0 < Real.exp (-t) := Real.exp_pos _
    have hx1 : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    simp only [smul_eq_mul, abs_neg, abs_of_pos hx0, inverseMellin, if_pos (And.intro hx0 hx1),
      Real.log_exp, neg_neg, S]
    rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  -- Lift from Ioo 0 1 to Ioi 0 (since inverseMellin p x = 0 for x ≥ 1) and from ℝ to ℂ!
  have hreal_Ioi : IntegrableOn (fun x : ℝ => x ^ (σ - 1) * inverseMellin p x) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have heq : (Ioi (0 : ℝ)).indicator (fun x : ℝ => x ^ (σ - 1) * inverseMellin p x) =
        (Ioo (0 : ℝ) 1).indicator (fun x : ℝ => x ^ (σ - 1) * inverseMellin p x) := by
      ext x
      by_cases hx0 : 0 < x
      · by_cases hx1 : x < 1
        · simp [hx0, hx1]
        · simp [hx0, hx1, inverseMellin]
      · simp [hx0]
    rw [heq, integrable_indicator_iff measurableSet_Ioo]
    exact hsubst_int
  have hconv_C : MellinConvergent (fun x => (inverseMellin p x : ℂ)) (σ : ℂ) := by
    unfold MellinConvergent
    have heq : EqOn (fun x : ℝ => (x : ℂ) ^ ((σ : ℂ) - 1) • (inverseMellin p x : ℂ))
        (fun x : ℝ => ((x ^ (σ - 1) * inverseMellin p x : ℝ) : ℂ)) (Ioi 0) := by
      intro x hx
      simp only [smul_eq_mul, Complex.ofReal_mul]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (le_of_lt hx)]
    exact IntegrableOn.congr_fun hreal_Ioi.ofReal heq.symm measurableSet_Ioi
  refine ⟨hconv_C, ?_⟩
  unfold mellin
  have heq : EqOn (fun x : ℝ => (x : ℂ) ^ ((σ : ℂ) - 1) • (inverseMellin p x : ℂ))
      (fun x : ℝ => ((x ^ (σ - 1) * inverseMellin p x : ℝ) : ℂ)) (Ioi 0) := by
    intro x hx
    simp only [smul_eq_mul, Complex.ofReal_mul]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (le_of_lt hx)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    show (∫ x in Ioi (0 : ℝ), ((x ^ (σ - 1) * inverseMellin p x : ℝ) : ℂ)) =
      ((∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * inverseMellin p x : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm hreal_Ioi]
  have hIoi_eq_Ioo : ∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * inverseMellin p x =
      ∫ x in Ioo (0 : ℝ) 1, x ^ (σ - 1) * inverseMellin p x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases hx0 : 0 < x
    · by_cases hx1 : x < 1
      · simp [hx0, hx1]
      · simp [hx0, hx1, inverseMellin]
    · simp [hx0]
  rw [hIoi_eq_Ioo, hsubst_val, hS_val, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]
  rw [Complex.ofReal_cpow hσ.le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')]
  rw [← Complex.exp_add, Complex.ofReal_neg, laplaceKernel_eq_log_sub_digamma hσ]
  congr 1; ring

private lemma mellin_convergent_all (p : ℝ) (hp : 0 < p) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x => (inverseMellin p x : ℂ)) s := by
  have hreal := (mellin_eq_laplace_real p hp s.re hs).1
  have hnorm : IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ ((s.re : ℂ) - 1) • (inverseMellin p x : ℂ)‖) (Ioi 0) :=
    hreal.norm
  unfold MellinConvergent
  refine hnorm.mono' ?_ ?_
  · have hmeas_inv : AEStronglyMeasurable (fun x : ℝ => (inverseMellin p x : ℂ)) (volume.restrict (Ioi 0)) := by
      have h1 := hreal.aestronglyMeasurable
      have hpow_ne : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ^ ((s.re : ℂ) - 1) ≠ 0 := fun x hx =>
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      have hpow_m : AEStronglyMeasurable (fun x : ℝ => ((x : ℂ) ^ ((s.re : ℂ) - 1))⁻¹) (volume.restrict (Ioi 0)) :=
        ((Complex.continuous_ofReal.measurable.pow_const _).inv).aestronglyMeasurable
      refine (hpow_m.mul h1).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp [smul_eq_mul, inv_mul_cancel_left₀ (hpow_ne x hx)]
    exact ((Complex.continuous_ofReal.measurable.pow_const _).aestronglyMeasurable).smul hmeas_inv
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.sub_re, Complex.ofReal_re, Complex.one_re, le_refl]

private lemma mellin_differentiableOn (p : ℝ) (hp : 0 < p) :
    DifferentiableOn ℂ (fun s => mellin (fun x => (inverseMellin p x : ℂ)) s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  let ε : ℝ := s₀.re / 4
  have hε_pos : 0 < ε := by positivity
  let σ₀ : ℝ := s₀.re / 2
  have hσ₀_pos : 0 < σ₀ := by positivity
  have hconv_σ₀ : MellinConvergent (fun x => (inverseMellin p x : ℂ)) (σ₀ : ℂ) :=
    (mellin_eq_laplace_real p hp σ₀ hσ₀_pos).1
  -- Bound on ball s₀ ε: for x ∈ (0, 1), ‖(x : ℂ)^(s - 1) * log x * inverseMellin p x‖ ≤ (1/ε) * x^(σ₀ - 1) * inverseMellin p x
  let bound : ℝ → ℝ := fun x =>
    (1 / ε) * ‖(x : ℂ) ^ ((σ₀ : ℂ) - 1) • (inverseMellin p x : ℂ)‖
  have hbound_int : IntegrableOn bound (Ioi 0) := hconv_σ₀.norm.const_mul (1 / ε)
  have hdiff : HasDerivAt (fun s => ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • (inverseMellin p x : ℂ))
      (∫ x in Ioi (0 : ℝ), ((x : ℂ) ^ (s₀ - 1) * Complex.log (x : ℂ)) • (inverseMellin p x : ℂ)) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => (x : ℂ) ^ (s - 1) • (inverseMellin p x : ℂ))
      (F' := fun s x => ((x : ℂ) ^ (s - 1) * Complex.log (x : ℂ)) • (inverseMellin p x : ℂ))
      (bound := bound) (Metric.ball_mem_nhds s₀ hε_pos)
      ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_pos] with s hs
      exact (mellin_convergent_all p hp hs).aestronglyMeasurable
    · exact mellin_convergent_all p hp hs₀_pos
    · have hmeas_inv : AEStronglyMeasurable (fun x : ℝ => (inverseMellin p x : ℂ)) (volume.restrict (Ioi 0)) := by
        have h1 := hconv_σ₀.aestronglyMeasurable
        have hpow_ne : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ^ ((σ₀ : ℂ) - 1) ≠ 0 := fun x hx =>
          Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
        have hpow_m : AEStronglyMeasurable (fun x : ℝ => ((x : ℂ) ^ ((σ₀ : ℂ) - 1))⁻¹) (volume.restrict (Ioi 0)) :=
          ((Complex.continuous_ofReal.measurable.pow_const _).inv).aestronglyMeasurable
        refine (hpow_m.mul h1).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        simp [smul_eq_mul, inv_mul_cancel_left₀ (hpow_ne x hx)]
      exact (((Complex.continuous_ofReal.measurable.pow_const _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).aestronglyMeasurable).smul hmeas_inv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hs_re : s₀.re - ε < s.re := by
        have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have h2 : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
      by_cases hx1 : x < 1
      · simp only [bound, smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
          Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.norm_real, Real.norm_eq_abs,
          ← Complex.ofReal_log hx.le]
        have hlog_neg : Real.log x < 0 := Real.log_neg hx hx1
        have hlog_abs : |Real.log x| = -Real.log x := abs_of_neg hlog_neg
        have hkey : x ^ (s.re - 1) * (-Real.log x) ≤ (1 / ε) * x ^ (σ₀ - 1) := by
          have hexp_le : ε * (-Real.log x) ≤ Real.exp (ε * (-Real.log x)) := by
            linarith [Real.add_one_le_exp (ε * (-Real.log x))]
          have hxpow : x ^ (s.re - 1) = x ^ (σ₀ - 1) * x ^ (s.re - σ₀) := by
            rw [← Real.rpow_add hx]; congr 1; ring
          have hxε : x ^ (s.re - σ₀) ≤ x ^ ε := by
            refine Real.rpow_le_rpow_of_exponent_ge hx hx1.le ?_
            dsimp only [σ₀, ε] at hs_re ⊢; linarith
          have hxε_eq : x ^ ε = (Real.exp (ε * (-Real.log x)))⁻¹ := by
            rw [Real.rpow_def_of_pos hx, ← Real.exp_neg]; congr 1; ring
          have h1 : x ^ ε * (-Real.log x) ≤ 1 / ε := by
            rw [hxε_eq, one_div, inv_mul_le_iff₀ (Real.exp_pos _), le_mul_inv_iff₀ hε_pos]
            linarith
          rw [hxpow, mul_assoc]
          have h2 : x ^ (s.re - σ₀) * (-Real.log x) ≤ x ^ ε * (-Real.log x) :=
            mul_le_mul_of_nonneg_right hxε (by linarith)
          have h3 : x ^ (σ₀ - 1) * (x ^ (s.re - σ₀) * (-Real.log x)) ≤ x ^ (σ₀ - 1) * (1 / ε) :=
            mul_le_mul_of_nonneg_left (le_trans h2 h1) (Real.rpow_pos_of_pos hx _).le
          linarith
        rw [hlog_abs]
        have hnn : 0 ≤ |inverseMellin p x| := abs_nonneg _
        nlinarith
      · have h0 : inverseMellin p x = 0 := by simp [inverseMellin, hx1]
        simp [bound, h0]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have h1 : HasDerivAt (fun s : ℂ => (x : ℂ) ^ (s - 1))
          ((x : ℂ) ^ (s - 1) * Complex.log (x : ℂ)) s := by
        simpa using ((hasDerivAt_id s).sub_const 1).const_cpow (Or.inl hne)
      simpa [smul_eq_mul] using h1.mul_const (inverseMellin p x : ℂ)
  exact hdiff.differentiableAt.differentiableWithinAt

-- Fix the first goal in mellin_differentiableOn cleanly before writing!
-- Let's make sure the `∀ᶠ s in 𝓝 s₀` goal uses `isOpen_lt`.

theorem solution :
    ∀ p : ℝ, 0 < p →
      (∀ t : ℝ, 0 < t →
        Summable (fun n : ℕ => p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) ∧
      (∀ x : ℝ, 0 ≤ inverseMellin p x) ∧
      ∀ s : ℂ, 0 < s.re →
        MellinConvergent (fun x => (inverseMellin p x : ℂ)) s ∧
        mellin (fun x => (inverseMellin p x : ℂ)) s =
          Complex.exp (-(p : ℂ) * Complex.digamma s) := by
  intro p hp
  refine ⟨fun t ht => series_summable p hp t ht, inverseMellin_nonneg p hp, fun s hs => ?_⟩
  refine ⟨mellin_convergent_all p hp hs, ?_⟩
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf_an : AnalyticOnNhd ℂ (fun z => mellin (fun x => (inverseMellin p x : ℂ)) z) U :=
    (mellin_differentiableOn p hp).analyticOnNhd hU_open
  have hg_diff : DifferentiableOn ℂ (fun z => Complex.exp (-(p : ℂ) * Complex.digamma z)) U := by
    intro z hz
    have hne : ∀ m : ℕ, z ≠ -m := fun m h => by
      have hre := congrArg Complex.re h
      simp at hre
      have : (0 : ℝ) < z.re := hz
      linarith
    have hG_diff : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hne
    have hG_diffOn : DifferentiableOn ℂ Complex.Gamma U := fun w hw =>
      (Complex.differentiableAt_Gamma w fun m h => by
        have hre := congrArg Complex.re h
        simp at hre
        have hw0 : (0 : ℝ) < w.re := hw
        linarith).differentiableWithinAt
    have hG_an : AnalyticAt ℂ Complex.Gamma z := (hG_diffOn.analyticOnNhd hU_open) z hz
    have hGd_diff : DifferentiableAt ℂ (deriv Complex.Gamma) z := hG_an.deriv.differentiableAt
    have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hne
    have hdig_diff : DifferentiableAt ℂ Complex.digamma z := by
      rw [Complex.digamma_def]
      exact hGd_diff.div hG_diff hG_ne
    exact ((hdig_diff.const_mul (-(p : ℂ))).cexp).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ (fun z => Complex.exp (-(p : ℂ) * Complex.digamma z)) U :=
    hg_diff.analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      mellin (fun x => (inverseMellin p x : ℂ)) z = Complex.exp (-(p : ℂ) * Complex.digamma z) := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
    obtain ⟨W, hW, hsub⟩ := hV
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hW
    let r : ℝ := 1 + δ / 2
    have hr_pos : 0 < r := by positivity
    have hr_ne : (r : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [r] at this; linarith
    have hr_mem : (r : ℂ) ∈ V := by
      apply hsub
      refine ⟨hball ?_, hr_ne⟩
      rw [Metric.mem_ball, Complex.dist_eq, show (r : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) by push_cast [r]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    exact ⟨(r : ℂ), hr_mem, (mellin_eq_laplace_real p hp r hr_pos).2⟩
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn h1_mem hfreq hs

end

end OMA.P_mo_220144

theorem OMA.solution : type_of% @OMA.S_mo_220144.main := OMA.P_mo_220144.solution
