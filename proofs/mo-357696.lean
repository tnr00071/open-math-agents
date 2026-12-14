import OMAStatements.S_mo_357696
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Proof of MathOverflow 357696

We prove divergence of the Gelfand–Leray area as `t → 0⁺` near an isolated singularity of
`F 0 : B(0, R) ⊂ ℂ² → ℂ` via an elementary 6-step analytic argument:
1. A 1D zero-existence homotopy lemma (Rouché-type, proved purely from connectedness of `[0, 1]`,
   isolated zeros, and the Maximum Modulus Principle).
2. Lower bound `μH[2](R_r) ≥ r^2 / 20` on dyadic annuli `R_r = {r/2 ≤ ‖z‖ < r} ⊂ ℂ`.
3. Unitary change of basis `(u, v)` aligning `v` with a non-vanishing direction of the lowest
   nonzero homogeneous Taylor term `p_d` (`d ≥ 2`) of `F 0`, yielding `‖F 0(z₁ u + z₂ v)‖ ≥ c |z₂|^d`
   on the cone `|z₂| = M |z₁|`.
4. Uniform convergence `F t → F 0` and `fderiv ℂ (F t) → fderiv ℂ (F 0)` on compact balls via
   Cauchy's derivative estimate, plus `‖fderiv ℂ (F 0) z‖ ≤ L ‖z‖`.
5. Surjectivity of the 1-Lipschitz projection `z ↦ ⟪u, z⟫_ℂ` from each dyadic zero-locus slice
   `S_{t,j}` onto `R_j`, yielding a uniform positive contribution to the lintegral per annulus.
6. Summing over `N` disjoint dyadic annuli for arbitrarily large `N`.
-/

namespace OMA.P_mo_357696

open OMA.S_mo_357696
open Filter MeasureTheory Set Metric
open scoped ENNReal MeasureTheory Topology InnerProductSpace

noncomputable section

-- ============================================================================
-- Section 1: 1D Zero-Existence Homotopy Lemma (no winding numbers)
-- ============================================================================

private lemma exists_zero_of_homotopy {h0 h1 : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hAn0 : AnalyticOnNhd ℂ h0 (closedBall 0 r))
    (hAn1 : AnalyticOnNhd ℂ h1 (closedBall 0 r))
    (h0_zero : h0 0 = 0)
    (hdom : ∀ w ∈ sphere (0 : ℂ) r, ‖h1 w - h0 w‖ < ‖h0 w‖) :
    ∃ w ∈ ball (0 : ℂ) r, h1 w = 0 := by
  let h : ℝ → ℂ → ℂ := fun s w => (1 - (s : ℂ)) * h0 w + (s : ℂ) * h1 w
  have hh_sub : ∀ s t : ℝ, ∀ w : ℂ, h s w - h t w = ((s - t : ℝ) : ℂ) * (h1 w - h0 w) := by
    intro s t w; dsimp only [h]; push_cast; ring
  have hh_an : ∀ s : ℝ, AnalyticOnNhd ℂ (h s) (closedBall 0 r) := fun s =>
    (analyticOnNhd_const.mul hAn0).add (analyticOnNhd_const.mul hAn1)
  have hh_sph : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ sphere (0 : ℂ) r, h s w ≠ 0 := by
    intro s hs w hw h0w
    have heq : h s w = h0 w + (s : ℂ) * (h1 w - h0 w) := by dsimp only [h]; ring
    have hlt := hdom w hw
    have hnorm : ‖(s : ℂ) * (h1 w - h0 w)‖ ≤ ‖h1 w - h0 w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hge : ‖h0 w‖ - ‖h1 w - h0 w‖ ≤ ‖h s w‖ := by
      rw [heq]
      have := norm_sub_norm_le (h0 w) (-((s : ℂ) * (h1 w - h0 w)))
      simp only [sub_neg_eq_add, norm_neg] at this
      linarith
    rw [h0w, norm_zero] at hge
    linarith
  let I : Type := Icc (0 : ℝ) 1
  let S : Set I := {s | ∃ w ∈ ball (0 : ℂ) r, h s.1 w = 0}
  have h0S : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : I) ∈ S :=
    ⟨0, mem_ball_self hr, by simp [h, h0_zero]⟩
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u s hu hlim
    choose w hw_ball hw_eq using hu
    obtain ⟨w₀, hw₀_cl, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r).tendsto_subseq (fun n => ball_subset_closedBall (hw_ball n))
    have hs_lim : Tendsto (fun n => ((u (φ n)).1 : ℂ)) atTop (𝓝 (s.1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto s.1).comp
        ((continuous_subtype_val.tendsto s).comp (hlim.comp hφ_mono.tendsto_atTop))
    have h0_lim : Tendsto (fun n => h0 (w (φ n))) atTop (𝓝 (h0 w₀)) :=
      (hAn0 w₀ hw₀_cl).continuousAt.tendsto.comp hφ_lim
    have h1_lim : Tendsto (fun n => h1 (w (φ n))) atTop (𝓝 (h1 w₀)) :=
      (hAn1 w₀ hw₀_cl).continuousAt.tendsto.comp hφ_lim
    have hval_lim : Tendsto (fun n => h (u (φ n)).1 (w (φ n))) atTop (𝓝 (h s.1 w₀)) :=
      ((tendsto_const_nhds.sub hs_lim).mul h0_lim).add (hs_lim.mul h1_lim)
    have hzero_lim : Tendsto (fun n => h (u (φ n)).1 (w (φ n))) atTop (𝓝 0) := by
      simp_rw [hw_eq]; exact tendsto_const_nhds
    have hsw0 : h s.1 w₀ = 0 := tendsto_nhds_unique hval_lim hzero_lim
    have hw₀_ball : w₀ ∈ ball (0 : ℂ) r := by
      rw [mem_closedBall] at hw₀_cl
      rw [mem_ball]
      refine lt_of_le_of_ne hw₀_cl fun hdist => ?_
      exact hh_sph s.1 s.2 w₀ (mem_sphere.mpr hdist) hsw0
    exact ⟨w₀, hw₀_ball, hsw0⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro s₀ ⟨w₀, hw₀_ball, hsw₀⟩
    -- `h s₀` cannot vanish identically near `w₀` (else it vanishes on `closedBall 0 r`)
    have hnot_ev0 : ¬ (∀ᶠ z in 𝓝 w₀, h s₀.1 z = 0) := by
      intro hev
      have hball0 : EqOn (h s₀.1) 0 (ball 0 r) :=
        ((hh_an s₀.1).mono ball_subset_closedBall).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 r).isPreconnected hw₀_ball hev
      have hwr : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [hr.le]
      have hlim_z : Tendsto (fun n : ℕ => (((1 - 1 / ((n : ℝ) + 2)) * r : ℝ) : ℂ)) atTop (𝓝 (r : ℂ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have heq : (1 - 1 / ((n : ℝ) + 2)) * r - r = -(r / ((n : ℝ) + 2)) := by ring
        rw [heq, abs_neg, abs_of_pos (div_pos hr hn2), div_lt_iff₀ hn2]
        have h1 : r < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hval_lim : Tendsto (fun n : ℕ => h s₀.1 (((1 - 1 / ((n : ℝ) + 2)) * r : ℝ) : ℂ))
          atTop (𝓝 (h s₀.1 (r : ℂ))) :=
        (hh_an s₀.1 (r : ℂ) (sphere_subset_closedBall hwr)).continuousAt.tendsto.comp hlim_z
      have hzero_lim : Tendsto (fun n : ℕ => h s₀.1 (((1 - 1 / ((n : ℝ) + 2)) * r : ℝ) : ℂ))
          atTop (𝓝 0) := by
        have hmem : ∀ n : ℕ, (((1 - 1 / ((n : ℝ) + 2)) * r : ℝ) : ℂ) ∈ ball (0 : ℂ) r := fun n => by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by rw [sub_pos, div_lt_one hn]; linarith
          have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [div_pos one_pos hn]
          rw [abs_of_pos (mul_pos h1 hr)]
          nlinarith
        have heq : (fun n : ℕ => h s₀.1 (((1 - 1 / ((n : ℝ) + 2)) * r : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
          ext n; exact hball0 (hmem n)
        rw [heq]; exact tendsto_const_nhds
      exact hh_sph s₀.1 s₀.2 (r : ℂ) hwr (tendsto_nhds_unique hval_lim hzero_lim)
    have hev_ne : ∀ᶠ z in 𝓝[≠] w₀, h s₀.1 z ≠ 0 :=
      ((hh_an s₀.1 w₀ (ball_subset_closedBall hw₀_ball)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
        hnot_ev0
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := hev_ne
    have hdist_lt : dist w₀ 0 < r := mem_ball.mp hw₀_ball
    let ρ : ℝ := min (ρ₁ / 2) ((r - dist w₀ 0) / 2)
    have hρ_pos : 0 < ρ := lt_min (by positivity) (by linarith)
    have hcl_sub : closedBall w₀ ρ ⊆ ball 0 r := by
      intro z hz
      rw [mem_ball]
      have h1 : dist z w₀ ≤ ρ := mem_closedBall.mp hz
      have h2 : ρ ≤ (r - dist w₀ 0) / 2 := min_le_right _ _
      linarith [dist_triangle z w₀ 0]
    have hsph_ne : ∀ z ∈ sphere w₀ ρ, h s₀.1 z ≠ 0 := by
      intro z hz
      have hdz : dist z w₀ = ρ := mem_sphere.mp hz
      have hlt : dist z w₀ < ρ₁ := lt_of_eq_of_lt hdz (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have hne : z ≠ w₀ := by intro h; rw [h, dist_self] at hdz; linarith
      exact hρ₁ hlt hne
    have hsph_ne_empty : (sphere w₀ ρ).Nonempty :=
      ⟨w₀ + (ρ : ℂ), by simp [hρ_pos.le]⟩
    have hcont_norm : ContinuousOn (fun z => ‖h s₀.1 z‖) (sphere w₀ ρ) :=
      ((hh_an s₀.1).continuousOn.mono (sphere_subset_closedBall.trans (hcl_sub.trans ball_subset_closedBall))).norm
    obtain ⟨z_min, hz_min_mem, hz_min⟩ := (isCompact_sphere w₀ ρ).exists_isMinOn hsph_ne_empty hcont_norm
    let m : ℝ := ‖h s₀.1 z_min‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hsph_ne z_min hz_min_mem)
    have hdiff_cont : ContinuousOn (fun z => ‖h1 z - h0 z‖) (closedBall w₀ ρ) :=
      ((hAn1.continuousOn.sub hAn0.continuousOn).mono (hcl_sub.trans ball_subset_closedBall)).norm
    obtain ⟨z_max, _, hz_max⟩ := (isCompact_closedBall w₀ ρ).exists_isMaxOn
      (nonempty_closedBall.mpr hρ_pos.le) hdiff_cont
    let B : ℝ := max 1 ‖h1 z_max - h0 z_max‖
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ : ℝ := m / (2 * B)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun s hs_dist => ?_⟩
    have hdiff_bd : ∀ z ∈ closedBall w₀ ρ, ‖h s.1 z - h s₀.1 z‖ < m / 2 := by
      intro z hz
      rw [hh_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsd : |s.1 - s₀.1| < δ := by
        rw [← Real.dist_eq]
        exact Metric.mem_ball.mp hs_dist
      have hzb : ‖h1 z - h0 z‖ ≤ B := le_trans (hz_max hz) (le_max_right _ _)
      calc |s.1 - s₀.1| * ‖h1 z - h0 z‖
          ≤ |s.1 - s₀.1| * B := mul_le_mul_of_nonneg_left hzb (abs_nonneg _)
        _ < δ * B := mul_lt_mul_of_pos_right hsd hB_pos
        _ = m / 2 := by dsimp only [δ]; field_simp [hB_pos.ne']
    by_contra hno_zero
    have hne_cl : ∀ z ∈ closedBall w₀ ρ, h s.1 z ≠ 0 := fun z hz h0z =>
      hno_zero ⟨z, hcl_sub hz, h0z⟩
    have hinv_diff : DiffContOnCl ℂ (fun z => (h s.1 z)⁻¹) (ball w₀ ρ) := by
      have hcl_eq : closure (ball w₀ ρ) = closedBall w₀ ρ := closure_ball w₀ hρ_pos.ne'
      refine ⟨?_, ?_⟩
      · exact ((hh_an s.1).differentiableOn.mono
          (ball_subset_closedBall.trans (hcl_sub.trans ball_subset_closedBall))).inv
          fun z hz => hne_cl z (ball_subset_closedBall hz)
      · rw [hcl_eq]
        exact ((hh_an s.1).continuousOn.mono (hcl_sub.trans ball_subset_closedBall)).inv₀ hne_cl
    have hfr_bd : ∀ z ∈ frontier (ball w₀ ρ), ‖(h s.1 z)⁻¹‖ ≤ 2 / m := by
      intro z hz
      have hz_sph : z ∈ sphere w₀ ρ := frontier_ball_subset_sphere hz
      have h1 : m ≤ ‖h s₀.1 z‖ := hz_min hz_sph
      have h2 : ‖h s.1 z - h s₀.1 z‖ < m / 2 := hdiff_bd z (sphere_subset_closedBall hz_sph)
      have h3 : m / 2 < ‖h s.1 z‖ := by
        have := norm_sub_norm_le (h s₀.1 z) (h s₀.1 z - h s.1 z)
        rw [sub_sub_cancel, norm_sub_rev] at this
        linarith
      rw [norm_inv]
      have h4 : (‖h s.1 z‖)⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ (by positivity) h3.le
      simpa [div_eq_mul_inv] using h4
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv_diff hfr_bd
      (subset_closure (mem_ball_self hρ_pos))
    have hw0_lt : ‖h s.1 w₀‖ < m / 2 := by
      have := hdiff_bd w₀ (mem_closedBall_self hρ_pos.le)
      rwa [hsw₀, sub_zero] at this
    have hw0_pos : 0 < ‖h s.1 w₀‖ := norm_pos_iff.mpr (hne_cl w₀ (mem_closedBall_self hρ_pos.le))
    have hcontra : 2 / m < ‖(h s.1 w₀)⁻¹‖ := by
      rw [norm_inv]
      have : (m / 2)⁻¹ < (‖h s.1 w₀‖)⁻¹ := inv_strictAnti₀ hw0_pos hw0_lt
      simpa [div_eq_mul_inv] using this
    linarith
  have : ConnectedSpace I := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hSuniv : S = univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, h0S⟩)
  have h1S : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : I) ∈ S := by rw [hSuniv]; trivial
  rcases h1S with ⟨w, hw_ball, hw_eq⟩
  exact ⟨w, hw_ball, by simpa [h] using hw_eq⟩

-- ============================================================================
-- Section 2: Hausdorff 2-measure lower bound on complex dyadic annuli
-- ============================================================================

private lemma hausdorff_annulus_ge {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ 2 / 20) ≤ μH[2] {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ < r} := by
  let A₁ : Set ℂ := {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ < 1}
  have hA1 : ENNReal.ofReal (1 / 20) ≤ μH[2] A₁ := by
    let f : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
    have hf_lip : LipschitzWith 1 f := by
      refine LipschitzWith.of_dist_le_mul fun z w => ?_
      rw [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Complex.dist_eq]
      exact max_le (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w))
        (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w))
    let Q : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) (3 / 5) ×ˢ Icc (0 : ℝ) (1 / 2)
    have hQ_sub : Q ⊆ f '' A₁ := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      refine ⟨⟨a, b⟩, ?_, rfl⟩
      refine ⟨?_, ?_⟩
      · have hre : |a| ≤ ‖(⟨a, b⟩ : ℂ)‖ := Complex.abs_re_le_norm ⟨a, b⟩
        rw [abs_of_nonneg (by linarith [ha.1])] at hre
        linarith [ha.1]
      · have hsq : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hlt1 : a ^ 2 + b ^ 2 < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
        nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]
    have hvolQ : volume Q = ENNReal.ofReal (1 / 20) := by
      dsimp only [Q]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc ENNReal.ofReal (1 / 20)
        = volume Q := hvolQ.symm
      _ = μH[2] Q := by rw [hausdorffMeasure_prod_real]
      _ ≤ μH[2] (f '' A₁) := measure_mono hQ_sub
      _ ≤ (1 : ℝ≥0∞) ^ (2 : ℝ) * μH[2] A₁ := by
          simpa using hf_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) A₁
      _ = μH[2] A₁ := by simp
  let Rr : Set ℂ := {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ < r}
  let g : ℂ → ℂ := fun z => (r⁻¹ : ℝ) • z
  let K : NNReal := ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
  have hg_lip : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    simp only [g, K, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rfl
  have hsub : A₁ ⊆ g '' Rr := by
    intro w hw
    refine ⟨r • w, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have := hw.1; nlinarith
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have := hw.2; nlinarith
    · simp only [g, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal r⁻¹ :=
    (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hr.le)).symm
  have hstep : ENNReal.ofReal (1 / 20) ≤ ENNReal.ofReal ((r⁻¹) ^ 2) * μH[2] Rr := by
    calc ENNReal.ofReal (1 / 20)
        ≤ μH[2] A₁ := hA1
      _ ≤ μH[2] (g '' Rr) := measure_mono hsub
      _ ≤ (K : ℝ≥0∞) ^ (2 : ℝ) * μH[2] Rr :=
          hg_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) Rr
      _ = ENNReal.ofReal ((r⁻¹) ^ 2) * μH[2] Rr := by
          rw [hK_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (inv_nonneg.mpr hr.le)]
  have hr2_eq : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r⁻¹) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    have : r ^ 2 * (r⁻¹) ^ 2 = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')]
    rw [this, ENNReal.ofReal_one]
  calc ENNReal.ofReal (r ^ 2 / 20)
      = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (1 / 20) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg r)]; ring_nf
    _ ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ((r⁻¹) ^ 2) * μH[2] Rr) := by gcongr
    _ = (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r⁻¹) ^ 2)) * μH[2] Rr := by rw [mul_assoc]
    _ = μH[2] Rr := by rw [hr2_eq, one_mul]

-- ============================================================================
-- Section 3: Telescoping multilinear bound and Cauchy fderiv bound
-- ============================================================================

private lemma multilinear_sub_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin d => E) ℂ) (a b : E) :
    ‖f (fun _ => a + b) - f (fun _ => b)‖ ≤
      (d : ℝ) * ‖f‖ * ‖a‖ * (‖a‖ + ‖b‖) ^ (d - 1) := by
  let v : ℕ → Fin d → E := fun k i => if i.val < k then b else a + b
  have hv0 : v 0 = fun _ => a + b := by ext i; simp [v]
  have hvd : v d = fun _ => b := by ext i; simp [v, i.isLt]
  have htel : f (fun _ => a + b) - f (fun _ => b) =
      ∑ k ∈ Finset.range d, (f (v k) - f (v (k + 1))) := by
    rw [← hv0, ← hvd, Finset.sum_range_sub']
  rw [htel]
  have hstep : ∀ k ∈ Finset.range d,
      ‖f (v k) - f (v (k + 1))‖ ≤ ‖f‖ * ‖a‖ * (‖a‖ + ‖b‖) ^ (d - 1) := by
    intro k hk
    have hkd : k < d := Finset.mem_range.mp hk
    let idx : Fin d := ⟨k, hkd⟩
    have hv_eq1 : v k = Function.update (v k) idx (a + b) := by
      ext i
      by_cases hi : i = idx
      · subst hi; simp [v, idx]
      · rw [Function.update_of_ne hi]
    have hv_eq2 : v (k + 1) = Function.update (v k) idx b := by
      ext i
      by_cases hi : i = idx
      · subst hi; simp [v, idx]
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ k := by simpa [idx] using Fin.val_ne_of_ne hi
        simp only [v]
        by_cases hlt : i.val < k
        · rw [if_pos (by omega), if_pos hlt]
        · rw [if_neg (by omega), if_neg hlt]
    have hsub : f (v k) - f (v (k + 1)) = f (Function.update (v k) idx a) := by
      conv_lhs => rw [hv_eq1, hv_eq2]
      rw [f.map_update_add, add_sub_cancel_right]
    rw [hsub]
    have hle := f.le_opNorm (Function.update (v k) idx a)
    have hprod : ∏ i : Fin d, ‖Function.update (v k) idx a i‖ ≤ ‖a‖ * (‖a‖ + ‖b‖) ^ (d - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
      have hcard : (Finset.univ.erase idx).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin]
      calc ∏ i ∈ Finset.univ.erase idx, ‖Function.update (v k) idx a i‖
          ≤ ∏ _i ∈ Finset.univ.erase idx, (‖a‖ + ‖b‖) := by
            refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i hi => ?_
            have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
            rw [Function.update_of_ne hne]
            dsimp only [v]
            split_ifs
            · linarith [norm_nonneg a]
            · exact norm_add_le a b
        _ = (‖a‖ + ‖b‖) ^ (d - 1) := by rw [Finset.prod_const, hcard]
    calc ‖f (Function.update (v k) idx a)‖
        ≤ ‖f‖ * ∏ i : Fin d, ‖Function.update (v k) idx a i‖ := hle
      _ ≤ ‖f‖ * (‖a‖ * (‖a‖ + ‖b‖) ^ (d - 1)) := mul_le_mul_of_nonneg_left hprod (norm_nonneg f)
      _ = ‖f‖ * ‖a‖ * (‖a‖ + ‖b‖) ^ (d - 1) := by ring
  calc ‖∑ k ∈ Finset.range d, (f (v k) - f (v (k + 1)))‖
      ≤ ∑ k ∈ Finset.range d, ‖f (v k) - f (v (k + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range d, (‖f‖ * ‖a‖ * (‖a‖ + ‖b‖) ^ (d - 1)) := Finset.sum_le_sum hstep
    _ = (d : ℝ) * ‖f‖ * ‖a‖ * (‖a‖ + ‖b‖) ^ (d - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma norm_fderiv_le_of_ball_bound {f : Plane → ℂ} {z : Plane} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hAn : AnalyticOnNhd ℂ f (closedBall z δ))
    (hbd : ∀ y ∈ closedBall z δ, ‖f y‖ ≤ C) :
    ‖fderiv ℂ f z‖ ≤ C / δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC hδ.le) fun w => ?_
  by_cases hw : w = 0
  · subst hw; simp
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let w₁ : Plane := (‖w‖⁻¹ : ℂ) • w
  have hw1_norm : ‖w₁‖ = 1 := by
    simp [w₁, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  let g : ℂ → ℂ := fun ζ => f (z + ζ • w₁)
  have hg_map : MapsTo (fun ζ : ℂ => z + ζ • w₁) (closedBall 0 δ) (closedBall z δ) := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ ⊢
    simpa [norm_smul, hw1_norm] using hζ
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 δ) := by
    refine hAn.comp ?_ hg_map
    exact analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)
  have hg_dc : DiffContOnCl ℂ g (ball 0 δ) :=
    ⟨hg_an.differentiableOn.mono ball_subset_closedBall,
      by rw [closure_ball 0 hδ.ne']; exact hg_an.continuousOn⟩
  have hg_deriv : deriv g 0 = fderiv ℂ f z w₁ := by
    have hf1 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • w₁) := by
      simpa using (hAn z (mem_closedBall_self hδ.le)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun ζ : ℂ => z + ζ • w₁) w₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w₁).const_add z
    have hcomp : HasDerivAt g (fderiv ℂ f z w₁) 0 := by
      have h := HasFDerivAt.comp (0 : ℂ) hf1 hline.hasFDerivAt
      have hclm : (fderiv ℂ f z).comp (ContinuousLinearMap.toSpanSingleton ℂ w₁) =
          ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℂ f z w₁) := by
        ext; simp
      rw [hclm] at h
      exact hasDerivAt_iff_hasFDerivAt.mpr h
    exact hcomp.deriv
  have h1 : ‖fderiv ℂ f z w₁‖ ≤ C / δ := by
    rw [← hg_deriv]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hg_dc fun ζ hζ => ?_
    exact hbd (z + ζ • w₁) (hg_map (sphere_subset_closedBall hζ))
  have hw_eq : w = (‖w‖ : ℂ) • w₁ := by
    simp [w₁, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne')]
  conv_lhs => rw [hw_eq, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos]
  nlinarith

private lemma orthonormal_decomp_plane {v : Plane} (hv_norm : ‖v‖ = 1) (z : Plane) :
    let u : Plane := WithLp.toLp 2 ![-star (v 1), star (v 0)]
    z = ⟪u, z⟫_ℂ • u + ⟪v, z⟫_ℂ • v := by
  intro u
  have hvsq_r : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
    have h1 := hv_norm
    rw [EuclideanSpace.norm_eq] at h1
    have hsq : Real.sqrt (∑ i : Fin 2, ‖v i‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at hsq
    linarith
  have hvsq : star (v 0) * v 0 + star (v 1) * v 1 = 1 := by
    have h0 : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      change starRingEnd ℂ (v 0) * v 0 = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1c : star (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      change starRingEnd ℂ (v 1) * v 1 = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h0, h1c, ← Complex.ofReal_add, hvsq_r, Complex.ofReal_one]
  have hu_in : ⟪u, z⟫_ℂ = -v 1 * z 0 + v 0 * z 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [u]; ring
  have hv_in : ⟪v, z⟫_ℂ = star (v 0) * z 0 + star (v 1) * z 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp; ring
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u]
    rw [hu_in, hv_in]
    calc z 0 = (star (v 0) * v 0 + star (v 1) * v 1) * z 0 := by rw [hvsq, one_mul]
      _ = (-v 1 * z 0 + v 0 * z 1) * -star (v 1) + (star (v 0) * z 0 + star (v 1) * z 1) * v 0 := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u]
    rw [hu_in, hv_in]
    calc z 1 = (star (v 0) * v 0 + star (v 1) * v 1) * z 1 := by rw [hvsq, one_mul]
      _ = (-v 1 * z 0 + v 0 * z 1) * star (v 0) + (star (v 0) * z 0 + star (v 1) * z 1) * v 1 := by ring

private lemma fderiv_zero_lipschitz {R r₂ δ : ℝ} (hr₂_pos : 0 < r₂) (hδ_pos : 0 < δ)
    (hcl_sub_R : closedBall (0 : Plane) (r₂ + δ) ⊆ ball (0 : Plane) R)
    {f : Plane → ℂ} (hf_an : AnalyticOnNhd ℂ f (ball 0 R)) (hDf0 : fderiv ℂ f 0 = 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ z ∈ closedBall (0 : Plane) r₂, ‖fderiv ℂ f z‖ ≤ L * ‖z‖ := by
  have hDF0_an : AnalyticOnNhd ℂ (fderiv ℂ f) (ball 0 R) := hf_an.fderiv
  have hD2_cont : ContinuousOn (fun z => ‖fderiv ℂ (fderiv ℂ f) z‖) (closedBall 0 r₂) :=
    (hDF0_an.fderiv.continuousOn.mono
      (fun z hz => hcl_sub_R (closedBall_subset_closedBall (show r₂ ≤ r₂ + δ by linarith) hz))).norm
  obtain ⟨zL, _, hzL⟩ := (isCompact_closedBall (0 : Plane) r₂).exists_isMaxOn
    (nonempty_closedBall.mpr hr₂_pos.le) hD2_cont
  refine ⟨max 1 ‖fderiv ℂ (fderiv ℂ f) zL‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz
  have hbd : ∀ y ∈ closedBall (0 : Plane) r₂,
      ‖fderiv ℝ (fderiv ℂ f) y‖ ≤ max 1 ‖fderiv ℂ (fderiv ℂ f) zL‖ := by
    intro y hy
    have h1 := (hDF0_an y (hcl_sub_R
      (closedBall_subset_closedBall (show r₂ ≤ r₂ + δ by linarith) hy))).differentiableAt.hasFDerivAt
    have h2 : fderiv ℝ (fderiv ℂ f) y = (fderiv ℂ (fderiv ℂ f) y).restrictScalars ℝ :=
      (h1.restrictScalars ℝ).fderiv
    rw [h2, ContinuousLinearMap.norm_restrictScalars]
    exact le_trans (hzL hy) (le_max_right _ _)
  have hmvt := (convex_closedBall (0 : Plane) r₂).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hDF0_an y (hcl_sub_R
      (closedBall_subset_closedBall (show r₂ ≤ r₂ + δ by linarith) hy))).differentiableAt.restrictScalars ℝ)
    hbd (mem_closedBall_self hr₂_pos.le) hz
  simpa [hDf0] using hmvt

private lemma unif_conv_fderiv {R r₂ δ : ℝ} (hδ_pos : 0 < δ)
    (hcl_sub_R : closedBall (0 : Plane) (r₂ + δ) ⊆ ball (0 : Plane) R)
    {F : ℝ → Plane → ℂ}
    (hF_cont : ContinuousOn (fun q : ℝ × Plane => F q.1 q.2)
      (Ico (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R))
    (hF_an : ∀ t ∈ Ico (0 : ℝ) 1, AnalyticOnNhd ℂ (F t) (Metric.ball (0 : Plane) R))
    {η : ℝ} (hη : 0 < η) :
    ∃ τ ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ t ∈ Ioo (0 : ℝ) τ, ∀ z ∈ closedBall (0 : Plane) r₂,
        ‖F t z - F 0 z‖ < η ∧ ‖fderiv ℂ (F t) z - fderiv ℂ (F 0) z‖ < η := by
  have hF0_an : AnalyticOnNhd ℂ (F 0) (ball 0 R) := hF_an 0 ⟨le_rfl, zero_lt_one⟩
  let η' : ℝ := min (η / 2) (η * δ / 2)
  have hη'_pos : 0 < η' := lt_min (by positivity) (by positivity)
  let K : Set (ℝ × Plane) := Icc (0 : ℝ) (1 / 2) ×ˢ closedBall (0 : Plane) (r₂ + δ)
  have hK_sub : K ⊆ Ico (0 : ℝ) 1 ×ˢ ball (0 : Plane) R := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    exact ⟨⟨ht.1, by linarith [ht.2]⟩, hcl_sub_R hz⟩
  have huc : UniformContinuousOn (fun q : ℝ × Plane => F q.1 q.2) K :=
    (isCompact_Icc.prod (isCompact_closedBall 0 (r₂ + δ))).uniformContinuousOn_of_continuous
      (hF_cont.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨γ, hγ_pos, hγ⟩ := huc η' hη'_pos
  let τ : ℝ := min (1 / 4) (γ / 2)
  have hτ_mem : τ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨lt_min (by norm_num) (by positivity), by
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  refine ⟨τ, hτ_mem, fun t ht z hz => ?_⟩
  have ht_le_half : t ≤ 1 / 2 := le_trans ht.2.le (le_trans (min_le_left _ _) (by norm_num))
  have ht_lt_γ : t < γ := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (by linarith))
  have hF_bd : ∀ y ∈ closedBall (0 : Plane) (r₂ + δ), ‖F t y - F 0 y‖ < η' := by
    intro y hy
    have h1 := hγ (t, y) ⟨⟨ht.1.le, ht_le_half⟩, hy⟩ (0, y) ⟨⟨le_rfl, by norm_num⟩, hy⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact max_lt ht_lt_γ hγ_pos)
    simpa [dist_eq_norm] using h1
  refine ⟨lt_of_lt_of_le (hF_bd z (closedBall_subset_closedBall (show r₂ ≤ r₂ + δ by linarith) hz))
    (le_trans (min_le_left _ _) (by linarith)), ?_⟩
  have hsub_an : AnalyticOnNhd ℂ (fun y => F t y - F 0 y) (closedBall z δ) := by
    have hz_sub : closedBall z δ ⊆ ball 0 R := fun y hy => by
      apply hcl_sub_R
      rw [mem_closedBall] at hz hy ⊢
      linarith [dist_triangle y z 0]
    exact (hF_an t ⟨ht.1.le, by linarith⟩ |>.sub hF0_an).mono hz_sub
  have hsub_bd : ∀ y ∈ closedBall z δ, ‖F t y - F 0 y‖ ≤ η' := fun y hy =>
    (hF_bd y (by rw [mem_closedBall] at hz hy ⊢; linarith [dist_triangle y z 0])).le
  have hfd_sub : fderiv ℂ (fun y => F t y - F 0 y) z = fderiv ℂ (F t) z - fderiv ℂ (F 0) z :=
    fderiv_sub (hF_an t ⟨ht.1.le, by linarith⟩ z (hcl_sub_R (closedBall_subset_closedBall (by linarith) hz))).differentiableAt
      (hF0_an z (hcl_sub_R (closedBall_subset_closedBall (by linarith) hz))).differentiableAt
  have hle := norm_fderiv_le_of_ball_bound hδ_pos hη'_pos.le hsub_an hsub_bd
  rw [hfd_sub] at hle
  calc ‖fderiv ℂ (F t) z - fderiv ℂ (F 0) z‖
      ≤ η' / δ := hle
    _ ≤ (η * δ / 2) / δ := div_le_div_of_nonneg_right (min_le_right _ _) hδ_pos.le
    _ = η / 2 := by field_simp [hδ_pos.ne']
    _ < η := by linarith

private lemma power_series_tail_bound {f : Plane → ℂ} {p : FormalMultilinearSeries ℂ Plane ℂ}
    {r₀_enn : ℝ≥0∞} {r₀ : ℝ} {d : ℕ}
    (hp_ball : HasFPowerSeriesOnBall f p 0 r₀_enn)
    (hr₀_pos : 0 < r₀) (hr₀_lt_enn : ENNReal.ofReal r₀ < r₀_enn)
    (hd_min : ∀ n < d, ∀ z : Plane, p n (fun _ => z) = 0) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      ∀ z : Plane, ‖z‖ ≤ r₀ / 2 → ‖f z - p d (fun _ => z)‖ ≤ C_tail * ‖z‖ ^ (d + 1) := by
  have hsum_r0 : Summable fun n : ℕ => ‖p n‖ * r₀ ^ n := by
    have hle : ((NNReal.mk r₀ hr₀_pos.le : NNReal) : ℝ≥0∞) < p.radius := by
      rw [← ENNReal.ofReal_eq_coe_nnreal hr₀_pos.le]
      exact lt_of_lt_of_le hr₀_lt_enn hp_ball.r_le
    exact (p.summable_norm_mul_pow hle).congr fun _ => by simp only [NNReal.coe_mk]
  let C_tail : ℝ := (∑' n : ℕ, ‖p n‖ * r₀ ^ n) / r₀ ^ (d + 1)
  refine ⟨C_tail,
    div_nonneg (tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr₀_pos.le n))
      (pow_nonneg hr₀_pos.le _), ?_⟩
  intro z hz
  have hz_ball : z ∈ Metric.eball (0 : Plane) r₀_enn := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hr₀_lt_enn
  have hhas : HasSum (fun n : ℕ => p n (fun _ => z)) (f z) := by
    simpa using hp_ball.hasSum (by simpa [Metric.mem_eball, edist_zero_right] using hz_ball)
  have hsub_has : HasSum (fun n : ℕ => p (n + (d + 1)) (fun _ => z)) (f z - p d (fun _ => z)) := by
    have hfin : ∑ i ∈ Finset.range (d + 1), p i (fun _ => z) = p d (fun _ => z) := by
      rw [Finset.sum_range_succ]
      have h0s : ∑ i ∈ Finset.range d, p i (fun _ => z) = 0 :=
        Finset.sum_eq_zero fun i hi => hd_min i (Finset.mem_range.mp hi) z
      rw [h0s, zero_add]
    rw [show f z = (f z - p d (fun _ => z)) + ∑ i ∈ Finset.range (d + 1), p i (fun _ => z) by
      rw [hfin]; ring] at hhas
    exact (hasSum_nat_add_iff (d + 1)).mpr hhas
  have hterm_le : ∀ n : ℕ, ‖p (n + (d + 1)) (fun _ => z)‖ ≤
      (‖p (n + (d + 1))‖ * r₀ ^ (n + (d + 1))) * (‖z‖ / r₀) ^ (d + 1) := by
    intro n
    have hz_div : ‖z‖ / r₀ ≤ 1 := (div_le_one hr₀_pos).mpr (by linarith)
    have hpow_le : (‖z‖ / r₀) ^ (n + (d + 1)) ≤ (‖z‖ / r₀) ^ (d + 1) :=
      pow_le_pow_of_le_one (div_nonneg (norm_nonneg z) hr₀_pos.le) hz_div (by omega)
    calc ‖p (n + (d + 1)) (fun _ => z)‖
        ≤ ‖p (n + (d + 1))‖ * ‖z‖ ^ (n + (d + 1)) := by
          simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            (p (n + (d + 1))).le_opNorm (fun _ => z)
      _ = (‖p (n + (d + 1))‖ * r₀ ^ (n + (d + 1))) * (‖z‖ / r₀) ^ (n + (d + 1)) := by
          rw [div_pow]; field_simp [pow_ne_zero _ hr₀_pos.ne']
      _ ≤ (‖p (n + (d + 1))‖ * r₀ ^ (n + (d + 1))) * (‖z‖ / r₀) ^ (d + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (norm_nonneg _) (pow_nonneg hr₀_pos.le _))
  have hsum_norm : Summable fun n : ℕ => ‖p (n + (d + 1)) (fun _ => z)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      ((hsum_r0.comp_injective (add_left_injective (d + 1))).mul_right _)
  calc ‖f z - p d (fun _ => z)‖
      = ‖∑' n : ℕ, p (n + (d + 1)) (fun _ => z)‖ := by rw [hsub_has.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖p (n + (d + 1)) (fun _ => z)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (‖p (n + (d + 1))‖ * r₀ ^ (n + (d + 1))) * (‖z‖ / r₀) ^ (d + 1) :=
        hsum_norm.tsum_le_tsum hterm_le
          ((hsum_r0.comp_injective (add_left_injective (d + 1))).mul_right _)
    _ = (∑' n : ℕ, ‖p (n + (d + 1))‖ * r₀ ^ (n + (d + 1))) * (‖z‖ / r₀) ^ (d + 1) :=
        tsum_mul_right
    _ ≤ (∑' n : ℕ, ‖p n‖ * r₀ ^ n) * (‖z‖ / r₀) ^ (d + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_nonneg (norm_nonneg _) hr₀_pos.le) _)
        have hsh := (hsum_r0.sum_add_tsum_nat_add (d + 1)).symm
        have hfin_nn : 0 ≤ ∑ i ∈ Finset.range (d + 1), ‖p i‖ * r₀ ^ i :=
          Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr₀_pos.le _)
        linarith
    _ = C_tail * ‖z‖ ^ (d + 1) := by dsimp only [C_tail]; rw [div_pow]; ring

private lemma annulus_lintegral_ge [MeasurableSpace Plane] [BorelSpace Plane]
    {R r₁ r₂ δ M L C₀ r_min rj : ℝ} {d : ℕ} {c : ℂ} {u v : Plane}
    {f0 ft : Plane → ℂ}
    (hM_pos : 0 < M) (hL_pos : 0 < L) (hC₀_pos : 0 < C₀) (hδ_pos : 0 < δ)
    (hr_min_pos : 0 < r_min)
    (hrj_pos : 0 < rj) (hrj_le_r1 : rj ≤ r₁) (hr_min_le_rj : r_min ≤ rj)
    (hr₂_eq : r₂ = (1 + M) * r₁) (hC₀_eq : C₀ = L * (1 + M) + 1)
    (hcl_sub_R : closedBall (0 : Plane) (r₂ + δ) ⊆ ball (0 : Plane) R)
    (hf0_an : AnalyticOnNhd ℂ f0 (ball 0 R)) (hft_an : AnalyticOnNhd ℂ ft (ball 0 R))
    (hf0_0 : f0 0 = 0) (hc_pos : 0 < ‖c‖)
    (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (hu_def : u = WithLp.toLp 2 ![-star (v 1), star (v 0)])
    (hproj_u : ∀ z₁ z₂ : ℂ, ⟪u, z₁ • u + z₂ • v⟫_ℂ = z₁)
    (hproj_v : ∀ z₁ z₂ : ℂ, ⟪v, z₁ • u + z₂ • v⟫_ℂ = z₂)
    (hnorm_uv : ∀ z₁ z₂ : ℂ, ‖z₁ • u + z₂ • v‖ ≤ ‖z₁‖ + ‖z₂‖)
    (hcone_approx : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ r₁ → ‖z₂‖ = M * ‖z₁‖ →
      ‖f0 (z₁ • u + z₂ • v) - z₂ ^ d * c‖ ≤ (‖c‖ / 4) * M ^ d * ‖z₁‖ ^ d ∧
      ‖f0 (z₂ • v) - z₂ ^ d * c‖ ≤ (‖c‖ / 8) * M ^ d * ‖z₁‖ ^ d)
    (hDF0_lip : ∀ z ∈ closedBall (0 : Plane) r₂, ‖fderiv ℂ f0 z‖ ≤ L * ‖z‖)
    (hclose : ∀ z ∈ closedBall (0 : Plane) r₂,
      ‖ft z - f0 z‖ < min ((‖c‖ / 8) * M ^ d * (r_min / 2) ^ d) r_min ∧
      ‖fderiv ℂ ft z - fderiv ℂ f0 z‖ < min ((‖c‖ / 8) * M ^ d * (r_min / 2) ^ d) r_min)
    (Sj : Set Plane)
    (hSj_eq : Sj = {z ∈ ball (0 : Plane) R | ft z = 0} ∩
      {z : Plane | rj / 2 ≤ ‖⟪u, z⟫_ℂ‖ ∧ ‖⟪u, z⟫_ℂ‖ < rj ∧ ‖⟪v, z⟫_ℂ‖ < M * ‖⟪u, z⟫_ℂ‖})
    (hSj_meas : MeasurableSet Sj) :
    ENNReal.ofReal (1 / (20 * C₀ ^ 2)) ≤
      ∫⁻ z in Sj, (ENNReal.ofReal (‖fderiv ℂ ft z‖ ^ 2))⁻¹ ∂μH[2] := by
  let Rj : Set ℂ := {z₁ : ℂ | rj / 2 ≤ ‖z₁‖ ∧ ‖z₁‖ < rj}
  let π₁ : Plane → ℂ := fun z => ⟪u, z⟫_ℂ
  have hπ₁_lip : LipschitzWith 1 π₁ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    dsimp only [π₁]
    rw [← inner_sub_right]
    calc ‖⟪u, a - b⟫_ℂ‖ ≤ ‖u‖ * ‖a - b‖ := norm_inner_le_norm u (a - b)
      _ = ‖a - b‖ := by rw [hu_norm, one_mul]
  have hRj_sub : Rj ⊆ π₁ '' Sj := by
    intro z₁ hz₁
    have hz₁_pos : 0 < ‖z₁‖ := lt_of_lt_of_le (by positivity) hz₁.1
    have hz₁_le_r1 : ‖z₁‖ ≤ r₁ := le_trans hz₁.2.le hrj_le_r1
    let rad : ℝ := M * ‖z₁‖
    have hrad_pos : 0 < rad := mul_pos hM_pos hz₁_pos
    have hmap_r2 : ∀ w ∈ closedBall (0 : ℂ) rad, z₁ • u + w • v ∈ closedBall (0 : Plane) r₂ := by
      intro w hw
      rw [mem_closedBall, dist_zero_right] at hw ⊢
      calc ‖z₁ • u + w • v‖ ≤ ‖z₁‖ + ‖w‖ := hnorm_uv z₁ w
        _ ≤ ‖z₁‖ + M * ‖z₁‖ := by linarith
        _ = (1 + M) * ‖z₁‖ := by ring
        _ ≤ (1 + M) * r₁ := by gcongr
        _ = r₂ := hr₂_eq.symm
    have hmap_R : MapsTo (fun w : ℂ => z₁ • u + w • v) (closedBall 0 rad) (ball 0 R) :=
      fun w hw => hcl_sub_R (closedBall_subset_closedBall (by linarith) (hmap_r2 w hw))
    have hmap0_R : MapsTo (fun w : ℂ => w • v) (closedBall 0 rad) (ball 0 R) := by
      intro w hw
      apply hcl_sub_R
      apply closedBall_subset_closedBall (show r₂ ≤ r₂ + δ by linarith)
      rw [mem_closedBall, dist_zero_right] at hw ⊢
      rw [norm_smul, hv_norm, mul_one]
      have : M * ‖z₁‖ ≤ (1 + M) * r₁ := by nlinarith [norm_nonneg z₁]
      linarith
    let h0 : ℂ → ℂ := fun w => f0 (w • v)
    let h1 : ℂ → ℂ := fun w => ft (z₁ • u + w • v)
    have hh0_an : AnalyticOnNhd ℂ h0 (closedBall 0 rad) :=
      hf0_an.comp (analyticOnNhd_id.smul analyticOnNhd_const) hmap0_R
    have hh1_an : AnalyticOnNhd ℂ h1 (closedBall 0 rad) :=
      hft_an.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hmap_R
    have hh0_zero : h0 0 = 0 := by simp [h0, hf0_0]
    have hdom : ∀ w ∈ sphere (0 : ℂ) rad, ‖h1 w - h0 w‖ < ‖h0 w‖ := by
      intro w hw
      have hw_norm : ‖w‖ = M * ‖z₁‖ := by simpa [rad] using hw
      have ⟨ha1, ha2⟩ := hcone_approx z₁ w hz₁_le_r1 hw_norm
      have hlead_norm : ‖w ^ d * c‖ = ‖c‖ * M ^ d * ‖z₁‖ ^ d := by
        rw [norm_mul, norm_pow, hw_norm, mul_pow]; ring
      have hh0_lb : (7 / 8) * ‖c‖ * M ^ d * ‖z₁‖ ^ d ≤ ‖h0 w‖ := by
        have := norm_sub_norm_le (w ^ d * c) (w ^ d * c - h0 w)
        rw [sub_sub_cancel, norm_sub_rev] at this
        dsimp only [h0] at this ⊢
        linarith
      have hft_diff : ‖ft (z₁ • u + w • v) - f0 (z₁ • u + w • v)‖ < (‖c‖ / 8) * M ^ d * ‖z₁‖ ^ d := by
        have h1 := (hclose (z₁ • u + w • v) (hmap_r2 w (sphere_subset_closedBall hw))).1
        have hη_le : min ((‖c‖ / 8) * M ^ d * (r_min / 2) ^ d) r_min ≤
            (‖c‖ / 8) * M ^ d * (r_min / 2) ^ d := min_le_left _ _
        have hr_le : r_min / 2 ≤ ‖z₁‖ := le_trans (by linarith) hz₁.1
        have hpow_le : (r_min / 2) ^ d ≤ ‖z₁‖ ^ d := pow_le_pow_left₀ (by positivity) hr_le d
        have hmul_le : (‖c‖ / 8) * M ^ d * (r_min / 2) ^ d ≤ (‖c‖ / 8) * M ^ d * ‖z₁‖ ^ d :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        linarith
      have hdiff_eq : h1 w - h0 w =
          (ft (z₁ • u + w • v) - f0 (z₁ • u + w • v)) +
          (f0 (z₁ • u + w • v) - w ^ d * c) - (f0 (w • v) - w ^ d * c) := by
        dsimp only [h0, h1]; ring
      have hdiff_ub : ‖h1 w - h0 w‖ < (‖c‖ / 2) * M ^ d * ‖z₁‖ ^ d := by
        rw [hdiff_eq]
        have h1 := norm_sub_le ((ft (z₁ • u + w • v) - f0 (z₁ • u + w • v)) +
          (f0 (z₁ • u + w • v) - w ^ d * c)) (f0 (w • v) - w ^ d * c)
        have h2 := norm_add_le (ft (z₁ • u + w • v) - f0 (z₁ • u + w • v))
          (f0 (z₁ • u + w • v) - w ^ d * c)
        linarith
      have hpos_term : 0 < ‖c‖ * M ^ d * ‖z₁‖ ^ d := by positivity
      linarith
    obtain ⟨w, hw_ball, hw_zero⟩ := exists_zero_of_homotopy hrad_pos hh0_an hh1_an hh0_zero hdom
    refine ⟨z₁ • u + w • v, ?_, hproj_u z₁ w⟩
    rw [hSj_eq]
    refine ⟨⟨hmap_R (ball_subset_closedBall hw_ball), hw_zero⟩, ?_, ?_, ?_⟩
    · rw [hproj_u]; exact hz₁.1
    · rw [hproj_u]; exact hz₁.2
    · rw [hproj_u, hproj_v]; simpa [rad] using hw_ball
  have hμS : ENNReal.ofReal (rj ^ 2 / 20) ≤ μH[2] Sj := by
    calc ENNReal.ofReal (rj ^ 2 / 20)
        ≤ μH[2] Rj := hausdorff_annulus_ge hrj_pos
      _ ≤ μH[2] (π₁ '' Sj) := measure_mono hRj_sub
      _ ≤ (1 : ℝ≥0∞) ^ (2 : ℝ) * μH[2] Sj := by
          simpa using hπ₁_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) Sj
      _ = μH[2] Sj := by simp
  have hgrad_bd : ∀ z ∈ Sj, (ENNReal.ofReal (C₀ ^ 2 * rj ^ 2))⁻¹ ≤
      (ENNReal.ofReal (‖fderiv ℂ ft z‖ ^ 2))⁻¹ := by
    intro z hz
    rw [hSj_eq] at hz
    have hzu : ‖⟪u, z⟫_ℂ‖ < rj := hz.2.2.1
    have hzv : ‖⟪v, z⟫_ℂ‖ < M * ‖⟪u, z⟫_ℂ‖ := hz.2.2.2
    have hz_decomp : z = ⟪u, z⟫_ℂ • u + ⟪v, z⟫_ℂ • v := by
      rw [hu_def]; exact orthonormal_decomp_plane hv_norm z
    have hz_norm : ‖z‖ ≤ (1 + M) * rj := by
      rw [hz_decomp]
      calc ‖⟪u, z⟫_ℂ • u + ⟪v, z⟫_ℂ • v‖
          ≤ ‖⟪u, z⟫_ℂ‖ + ‖⟪v, z⟫_ℂ‖ := hnorm_uv _ _
        _ ≤ rj + M * rj := by nlinarith
        _ = (1 + M) * rj := by ring
    have hz_r2 : z ∈ closedBall (0 : Plane) r₂ := by
      rw [mem_closedBall, dist_zero_right, hr₂_eq]
      exact le_trans hz_norm (mul_le_mul_of_nonneg_left hrj_le_r1 (by positivity))
    have hfd_le : ‖fderiv ℂ ft z‖ ≤ C₀ * rj := by
      have h0 := hDF0_lip z hz_r2
      have hdiff := (hclose z hz_r2).2
      have hη_le : min ((‖c‖ / 8) * M ^ d * (r_min / 2) ^ d) r_min ≤ r_min := min_le_right _ _
      have htri := norm_add_le (fderiv ℂ ft z - fderiv ℂ f0 z) (fderiv ℂ f0 z)
      rw [sub_add_cancel] at htri
      calc ‖fderiv ℂ ft z‖
          ≤ ‖fderiv ℂ ft z - fderiv ℂ f0 z‖ + ‖fderiv ℂ f0 z‖ := htri
        _ ≤ rj + L * ((1 + M) * rj) := by nlinarith
        _ = C₀ * rj := by rw [hC₀_eq]; ring
    have hsq : ‖fderiv ℂ ft z‖ ^ 2 ≤ C₀ ^ 2 * rj ^ 2 := by
      nlinarith [norm_nonneg (fderiv ℂ ft z), mul_nonneg hC₀_pos.le hrj_pos.le]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hsq)
  calc ENNReal.ofReal (1 / (20 * C₀ ^ 2))
      = (ENNReal.ofReal (C₀ ^ 2 * rj ^ 2))⁻¹ * ENNReal.ofReal (rj ^ 2 / 20) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hC₀_pos.ne', hrj_pos.ne']
    _ ≤ (ENNReal.ofReal (C₀ ^ 2 * rj ^ 2))⁻¹ * μH[2] Sj := by gcongr
    _ = ∫⁻ _z in Sj, (ENNReal.ofReal (C₀ ^ 2 * rj ^ 2))⁻¹ ∂μH[2] := by rw [setLIntegral_const]
    _ ≤ ∫⁻ z in Sj, (ENNReal.ofReal (‖fderiv ℂ ft z‖ ^ 2))⁻¹ ∂μH[2] :=
        setLIntegral_mono' hSj_meas hgrad_bd

-- ============================================================================
-- Section 4: Main theorem
-- ============================================================================

theorem solution :
    ∀ (R : ℝ), 0 < R → ∀ F : ℝ → Plane → ℂ,
      ContinuousOn (fun q : ℝ × Plane => F q.1 q.2)
        (Ico (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R) →
      (∀ t ∈ Ico (0 : ℝ) 1, AnalyticOnNhd ℂ (F t) (Metric.ball (0 : Plane) R)) →
      F 0 0 = 0 → fderiv ℂ (F 0) 0 = 0 →
      (∀ z ∈ Metric.ball (0 : Plane) R, F 0 z = 0 → fderiv ℂ (F 0) z = 0 → z = 0) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : Plane) R,
        F t z = 0 → fderiv ℂ (F t) z ≠ 0) →
      Tendsto (fun t => gelFandLerayArea R (F t)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ⊤) := by
  intro R hR F hF_cont hF_an hF0_0 hDF0_0 hF0_iso _hFt_reg
  have hF0_an : AnalyticOnNhd ℂ (F 0) (ball 0 R) := hF_an 0 ⟨le_rfl, zero_lt_one⟩
  -- Step 1: F 0 is not identically zero on ball 0 R
  have hF0_not_zero : ∃ z ∈ ball (0 : Plane) R, F 0 z ≠ 0 := by
    by_contra hall
    push Not at hall
    let e0 : Plane := WithLp.toLp 2 ![((R / 2 : ℝ) : ℂ), 0]
    have he0_norm : ‖e0‖ = R / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, Fin.sum_univ_two, abs_of_pos hR, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ R / 2)]
    have he0_mem : e0 ∈ ball (0 : Plane) R := by
      rw [mem_ball, dist_zero_right, he0_norm]; linarith
    have he0_ne : e0 ≠ 0 := by intro h; rw [h, norm_zero] at he0_norm; linarith
    have hev : F 0 =ᶠ[𝓝 e0] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds he0_mem] with z hz
      exact hall z hz
    have hdf : fderiv ℂ (F 0) e0 = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
    exact he0_ne (hF0_iso e0 he0_mem (hall e0 he0_mem) hdf)
  -- Step 2: Power series of F 0 at 0 and lowest nonzero degree d ≥ 2
  obtain ⟨p, r₀_enn, hp_ball⟩ := hF0_an 0 (mem_ball_self hR)
  have hr0_pos_enn : 0 < r₀_enn := hp_ball.r_pos
  obtain ⟨r₀, hr₀_pos, hr₀_le_R, hr₀_lt_enn⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R / 2 ∧
      (ENNReal.ofReal r₀) < r₀_enn := by
    by_cases htop : r₀_enn = ⊤
    · refine ⟨R / 2, by positivity, le_rfl, ?_⟩
      rw [htop]; exact ENNReal.ofReal_lt_top
    · have hr_real : 0 < r₀_enn.toReal := ENNReal.toReal_pos hr0_pos_enn.ne' htop
      refine ⟨min (R / 2) (r₀_enn.toReal / 2), lt_min (by positivity) (by positivity),
        min_le_left _ _, ?_⟩
      calc ENNReal.ofReal (min (R / 2) (r₀_enn.toReal / 2))
          ≤ ENNReal.ofReal (r₀_enn.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ < ENNReal.ofReal r₀_enn.toReal := ENNReal.ofReal_lt_ofReal_iff hr_real |>.mpr (by linarith)
        _ = r₀_enn := ENNReal.ofReal_toReal htop
  have hex_deg : ∃ n : ℕ, ∃ z : Plane, p n (fun _ => z) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hev0 : F 0 =ᶠ[𝓝 0] 0 := by
      filter_upwards [Metric.eball_mem_nhds (0 : Plane) hr0_pos_enn] with z hz
      have hs := hp_ball.hasSum (by simpa using hz)
      have h0s : HasSum (fun n : ℕ => p n (fun _ => z)) 0 := by
        simp_rw [hall]; exact hasSum_zero
      simpa using hs.unique h0s
    have hball0 : EqOn (F 0) 0 (ball 0 R) :=
      hF0_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected
        (mem_ball_self hR) hev0
    rcases hF0_not_zero with ⟨z, hz, hzne⟩
    exact hzne (hball0 hz)
  classical
  let d : ℕ := Nat.find hex_deg
  have hd_spec : ∃ z : Plane, p d (fun _ => z) ≠ 0 := Nat.find_spec hex_deg
  have hd_min : ∀ n < d, ∀ z : Plane, p n (fun _ => z) = 0 := fun n hn z => by
    by_contra hne
    exact Nat.find_min hex_deg hn ⟨z, hne⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    push Not at hlt
    rcases hd_spec with ⟨z, hz⟩
    interval_cases d
    · apply hz
      have h0 := hp_ball.coeff_zero (fun _ => z)
      rw [h0, hF0_0]
    · apply hz
      have h1 := hp_ball.hasFPowerSeriesAt.hasFDerivAt.fderiv
      have h2 : fderiv ℂ (F 0) 0 z = p 1 (fun _ => z) := by
        rw [h1]; rfl
      rw [hDF0_0] at h2
      simpa using h2.symm
  -- Step 3: Orthonormal basis (u, v) with c = p d (fun _ => v) ≠ 0
  obtain ⟨v₀, hv₀⟩ := hd_spec
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; subst h0; apply hv₀
    have : p d (fun _ => (0 : ℂ) • (0 : Plane)) = (0 : ℂ) ^ d * p d (fun _ => 0) := by
      simpa using p d |>.map_smul_univ (fun _ => (0 : ℂ)) (fun _ => (0 : Plane))
    simp [zero_pow (by omega : d ≠ 0)] at this
    exact this
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let v : Plane := (‖v₀‖⁻¹ : ℂ) • v₀
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hv₀_pos.ne']
  let c : ℂ := p d (fun _ => v)
  have hc_ne : c ≠ 0 := by
    dsimp only [c, v]
    have hsm : p d (fun _ => (‖v₀‖⁻¹ : ℂ) • v₀) = ((‖v₀‖⁻¹ : ℂ) ^ d) • p d (fun _ => v₀) := by
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (p d).map_smul_univ (fun _ : Fin d => (‖v₀‖⁻¹ : ℂ)) (fun _ => v₀)
    rw [hsm, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero d (inv_ne_zero (Complex.ofReal_ne_zero.mpr hv₀_pos.ne'))) hv₀
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let u : Plane := WithLp.toLp 2 ![-star (v 1), star (v 0)]
  have hu_norm : ‖u‖ = 1 := by
    have hvsq : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
      have h1 := hv_norm
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ i : Fin 2, ‖v i‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at hsq
      linarith
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_star]
    rw [add_comm, hvsq, Real.sqrt_one]
  have huv_inner : ⟪u, v⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [u]
    ring
  have hproj_u : ∀ z₁ z₂ : ℂ, ⟪u, z₁ • u + z₂ • v⟫_ℂ = z₁ := by
    intro z₁ z₂
    rw [inner_add_right, inner_smul_right, inner_smul_right, huv_inner, mul_zero, add_zero,
      inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have hproj_v : ∀ z₁ z₂ : ℂ, ⟪v, z₁ • u + z₂ • v⟫_ℂ = z₂ := by
    intro z₁ z₂
    have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv_inner, map_zero]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hvu, mul_zero, zero_add,
      inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hnorm_uv : ∀ z₁ z₂ : ℂ, ‖z₁ • u + z₂ • v‖ ≤ ‖z₁‖ + ‖z₂‖ := by
    intro z₁ z₂
    calc ‖z₁ • u + z₂ • v‖ ≤ ‖z₁ • u‖ + ‖z₂ • v‖ := norm_add_le _ _
      _ = ‖z₁‖ + ‖z₂‖ := by simp [norm_smul, hu_norm, hv_norm]
  -- Step 4: Cone lower bound on F 0(z₁ • u + z₂ • v) when ‖z₂‖ = M * ‖z₁‖
  obtain ⟨C_tail, hC_tail_nn, htail_bd⟩ :=
    power_series_tail_bound hp_ball hr₀_pos hr₀_lt_enn hd_min
  let M : ℝ := max 1 (8 * (d : ℝ) * ‖p d‖ * 2 ^ (d - 1) / ‖c‖)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let r₁ : ℝ := min (r₀ / (2 * (1 + M))) (‖c‖ * M ^ d / (8 * (C_tail + 1) * (1 + M) ^ (d + 1)))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_M : (1 + M) * r₁ ≤ r₀ / 2 := by
    have h1 : r₁ ≤ r₀ / (2 * (1 + M)) := min_le_left _ _
    have hpos : (0 : ℝ) < 2 * (1 + M) := by positivity
    have := (le_div_iff₀ hpos).mp h1
    linarith
  have hcone_approx : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ r₁ → ‖z₂‖ = M * ‖z₁‖ →
      ‖F 0 (z₁ • u + z₂ • v) - z₂ ^ d * c‖ ≤ (‖c‖ / 4) * M ^ d * ‖z₁‖ ^ d ∧
      ‖F 0 (z₂ • v) - z₂ ^ d * c‖ ≤ (‖c‖ / 8) * M ^ d * ‖z₁‖ ^ d := by
    intro z₁ z₂ hz₁ hz₂
    let z : Plane := z₁ • u + z₂ • v
    have hz_norm : ‖z‖ ≤ (1 + M) * ‖z₁‖ := by
      calc ‖z‖ ≤ ‖z₁‖ + ‖z₂‖ := hnorm_uv z₁ z₂
        _ = (1 + M) * ‖z₁‖ := by rw [hz₂]; ring
    have hz_r0 : ‖z‖ ≤ r₀ / 2 := le_trans hz_norm (le_trans (mul_le_mul_of_nonneg_left hz₁ (by positivity)) hr₁_M)
    have hz2_norm : ‖z₂ • v‖ ≤ (1 + M) * ‖z₁‖ := by
      rw [norm_smul, hv_norm, mul_one, hz₂]; nlinarith [norm_nonneg z₁]
    have hz2_r0 : ‖z₂ • v‖ ≤ r₀ / 2 :=
      le_trans hz2_norm (le_trans (mul_le_mul_of_nonneg_left hz₁ (by positivity)) hr₁_M)
    have hlead : p d (fun _ => z₂ • v) = z₂ ^ d * c := by
      simpa [c, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (p d).map_smul_univ (fun _ : Fin d => z₂) (fun _ => v)
    have hrem : ‖p d (fun _ => z) - z₂ ^ d * c‖ ≤ (‖c‖ / 8) * M ^ d * ‖z₁‖ ^ d := by
      rw [← hlead]
      have hb := multilinear_sub_bound (p d) (z₁ • u) (z₂ • v)
      simp only [norm_smul, hu_norm, hv_norm, mul_one] at hb
      have h1M : 1 + M ≤ 2 * M := by linarith
      have hM_bound : 8 * (d : ℝ) * ‖p d‖ * 2 ^ (d - 1) ≤ ‖c‖ * M := by
        have h1 : 8 * (d : ℝ) * ‖p d‖ * 2 ^ (d - 1) / ‖c‖ ≤ M := le_max_right _ _
        linarith [(div_le_iff₀ hc_pos).mp h1]
      have hpow_eq : M * M ^ (d - 1) = M ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      have hpow_z1 : ‖z₁‖ * ‖z₁‖ ^ (d - 1) = ‖z₁‖ ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      calc ‖p d (fun _ => z) - p d (fun _ => z₂ • v)‖
          ≤ (d : ℝ) * ‖p d‖ * ‖z₁‖ * (‖z₁‖ + ‖z₂‖) ^ (d - 1) := hb
        _ = (d : ℝ) * ‖p d‖ * (1 + M) ^ (d - 1) * ‖z₁‖ ^ d := by
            rw [hz₂, show ‖z₁‖ + M * ‖z₁‖ = (1 + M) * ‖z₁‖ by ring, mul_pow]
            calc (d : ℝ) * ‖p d‖ * ‖z₁‖ * ((1 + M) ^ (d - 1) * ‖z₁‖ ^ (d - 1))
                = (d : ℝ) * ‖p d‖ * (1 + M) ^ (d - 1) * (‖z₁‖ * ‖z₁‖ ^ (d - 1)) := by ring
              _ = (d : ℝ) * ‖p d‖ * (1 + M) ^ (d - 1) * ‖z₁‖ ^ d := by rw [hpow_z1]
        _ ≤ (d : ℝ) * ‖p d‖ * (2 * M) ^ (d - 1) * ‖z₁‖ ^ d := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1M _) (by positivity)
        _ = ((d : ℝ) * ‖p d‖ * 2 ^ (d - 1)) * M ^ (d - 1) * ‖z₁‖ ^ d := by rw [mul_pow]; ring
        _ ≤ (‖c‖ * M / 8) * M ^ (d - 1) * ‖z₁‖ ^ d := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
            exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hM_pos.le _)
        _ = (‖c‖ / 8) * M ^ d * ‖z₁‖ ^ d := by
            calc (‖c‖ * M / 8) * M ^ (d - 1) * ‖z₁‖ ^ d
                = (‖c‖ / 8) * (M * M ^ (d - 1)) * ‖z₁‖ ^ d := by ring
              _ = (‖c‖ / 8) * M ^ d * ‖z₁‖ ^ d := by rw [hpow_eq]
    have htail_gen : ∀ w : Plane, ‖w‖ ≤ (1 + M) * ‖z₁‖ →
        ‖F 0 w - p d (fun _ => w)‖ ≤ (‖c‖ / 8) * M ^ d * ‖z₁‖ ^ d := by
      intro w hw
      have hw_r0 : ‖w‖ ≤ r₀ / 2 :=
        le_trans hw (le_trans (mul_le_mul_of_nonneg_left hz₁ (by positivity)) hr₁_M)
      have hr1_le : r₁ ≤ ‖c‖ * M ^ d / (8 * (C_tail + 1) * (1 + M) ^ (d + 1)) := min_le_right _ _
      have hden_pos : 0 < 8 * (C_tail + 1) * (1 + M) ^ (d + 1) := by positivity
      have hr1_mul : (C_tail + 1) * (1 + M) ^ (d + 1) * r₁ ≤ (‖c‖ / 8) * M ^ d := by
        have := (le_div_iff₀ hden_pos).mp hr1_le; linarith
      calc ‖F 0 w - p d (fun _ => w)‖
          ≤ C_tail * ‖w‖ ^ (d + 1) := htail_bd w hw_r0
        _ ≤ (C_tail + 1) * ((1 + M) * ‖z₁‖) ^ (d + 1) := by
            refine mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) hw _)
              (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = ((C_tail + 1) * (1 + M) ^ (d + 1) * ‖z₁‖) * ‖z₁‖ ^ d := by rw [mul_pow, pow_succ]; ring
        _ ≤ ((C_tail + 1) * (1 + M) ^ (d + 1) * r₁) * ‖z₁‖ ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz₁ (by positivity)) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ((‖c‖ / 8) * M ^ d) * ‖z₁‖ ^ d :=
            mul_le_mul_of_nonneg_right hr1_mul (pow_nonneg (norm_nonneg _) _)
    have htail1 := htail_gen z hz_norm
    have htail2 := htail_gen (z₂ • v) hz2_norm
    rw [hlead] at htail2
    refine ⟨?_, htail2⟩
    have : F 0 z - z₂ ^ d * c = (F 0 z - p d (fun _ => z)) + (p d (fun _ => z) - z₂ ^ d * c) := by ring
    rw [this]
    linarith [norm_add_le (F 0 z - p d (fun _ => z)) (p d (fun _ => z) - z₂ ^ d * c)]
  -- Step 5: Lipschitz bound on `fderiv ℂ (F 0)` and uniform convergence of `F t`, `fderiv ℂ (F t)`
  let r₂ : ℝ := (1 + M) * r₁
  have hr₂_pos : 0 < r₂ := by positivity
  have hr₂_le : r₂ ≤ R / 4 := by linarith
  let δ : ℝ := R / 4
  have hδ_pos : 0 < δ := by positivity
  have hcl_sub_R : closedBall (0 : Plane) (r₂ + δ) ⊆ ball (0 : Plane) R := by
    intro z hz; rw [mem_closedBall] at hz; rw [mem_ball]; dsimp only [δ] at hz; linarith
  obtain ⟨L, hL_pos, hDF0_lip⟩ := fderiv_zero_lipschitz hr₂_pos hδ_pos hcl_sub_R hF0_an hDF0_0
  have hunif : ∀ η : ℝ, 0 < η →
      ∃ τ ∈ Ioo (0 : ℝ) (1 / 2),
        ∀ t ∈ Ioo (0 : ℝ) τ, ∀ z ∈ closedBall (0 : Plane) r₂,
          ‖F t z - F 0 z‖ < η ∧ ‖fderiv ℂ (F t) z - fderiv ℂ (F 0) z‖ < η :=
    fun _ hη => unif_conv_fderiv hδ_pos hcl_sub_R hF_cont hF_an hη
  -- Step 6: Sum over N disjoint dyadic annuli inside 0 < ‖z₁‖ ≤ r₁
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro B
  let C₀ : ℝ := L * (1 + M) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let c_step : ℝ := (Real.pi / 4) * (1 / (20 * C₀ ^ 2))
  have hc_step_pos : 0 < c_step := by positivity
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ r₁ := by
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt r₁⁻¹
    refine ⟨j₀, ?_⟩
    have h1 : (j₀ : ℝ) < (2 : ℝ) ^ j₀ := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : r₁⁻¹ < (2 : ℝ) ^ j₀ := lt_trans hj₀ h1
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) hr₁_pos]
    exact h2.le
  obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) / c_step)
  let r_min : ℝ := (2 : ℝ) ^ (-((j₀ + N : ℕ) : ℤ))
  have hr_min_pos : 0 < r_min := by positivity
  let η : ℝ := min ((‖c‖ / 8) * M ^ d * (r_min / 2) ^ d) r_min
  have hη_pos : 0 < η := lt_min (by positivity) hr_min_pos
  obtain ⟨τ, hτ_mem, hτ⟩ := hunif η hη_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨τ, hτ_mem.1, fun t ht_dist ht_pos => ?_⟩
  have ht_Ioo : t ∈ Ioo (0 : ℝ) τ := ⟨ht_pos, by
    have := Metric.mem_ball.mp ht_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at this
    exact this⟩
  have ht_lt1 : t < 1 := lt_trans ht_Ioo.2 (lt_trans hτ_mem.2 (by norm_num))
  -- Compute lower bound on gelFandLerayArea R (F t)
  unfold gelFandLerayArea
  let : MeasurableSpace Plane := borel Plane
  have : BorelSpace Plane := ⟨rfl⟩
  let Z : Set Plane := {z ∈ ball (0 : Plane) R | F t z = 0}
  let S : ℕ → Set Plane := fun j =>
    Z ∩ {z : Plane | (2 : ℝ) ^ (-(j : ℤ) - 1) ≤ ‖⟪u, z⟫_ℂ‖ ∧ ‖⟪u, z⟫_ℂ‖ < (2 : ℝ) ^ (-(j : ℤ)) ∧
      ‖⟪v, z⟫_ℂ‖ < M * ‖⟪u, z⟫_ℂ‖}
  have hS_meas : ∀ j : ℕ, MeasurableSet (S j) := fun j => by
    have hZ_meas : MeasurableSet Z := by
      have hZ_eq : Z = ⋃ n : ℕ, {z ∈ closedBall (0 : Plane) (R * ((n : ℝ) + 1) / ((n : ℝ) + 2)) | F t z = 0} := by
        ext z
        simp only [Z, mem_ofPred_eq, mem_iUnion, mem_ball, mem_closedBall]
        constructor
        · rintro ⟨hdist, hfz⟩
          have hpos : 0 < R - dist z 0 := sub_pos.mpr hdist
          obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - dist z 0))
          refine ⟨n, ?_, hfz⟩
          have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          rw [le_div_iff₀ hn2]
          have h1 : R < (n : ℝ) * (R - dist z 0) := (div_lt_iff₀ hpos).mp hn
          nlinarith
        · rintro ⟨n, hle, hfz⟩
          refine ⟨lt_of_le_of_lt hle ?_, hfz⟩
          have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          rw [div_lt_iff₀ hn2]; linarith
      rw [hZ_eq]
      refine MeasurableSet.iUnion fun n => ?_
      have hsub : closedBall (0 : Plane) (R * ((n : ℝ) + 1) / ((n : ℝ) + 2)) ⊆ ball (0 : Plane) R := by
        intro z hz; rw [mem_closedBall] at hz; rw [mem_ball]
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt : R * ((n : ℝ) + 1) / ((n : ℝ) + 2) < R := by rw [div_lt_iff₀ hn2]; linarith
        linarith
      have hcont : ContinuousOn (F t) (closedBall 0 (R * ((n : ℝ) + 1) / ((n : ℝ) + 2))) :=
        (hF_an t ⟨ht_pos.le, ht_lt1⟩).continuousOn.mono hsub
      exact (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton).measurableSet
    have h1 : MeasurableSet {z : Plane | (2 : ℝ) ^ (-(j : ℤ) - 1) ≤ ‖⟪u, z⟫_ℂ‖} :=
      isClosed_le continuous_const ((continuous_const.inner continuous_id).norm) |>.measurableSet
    have h2 : MeasurableSet {z : Plane | ‖⟪u, z⟫_ℂ‖ < (2 : ℝ) ^ (-(j : ℤ))} :=
      isOpen_lt ((continuous_const.inner continuous_id).norm) continuous_const |>.measurableSet
    have h3 : MeasurableSet {z : Plane | ‖⟪v, z⟫_ℂ‖ < M * ‖⟪u, z⟫_ℂ‖} :=
      isOpen_lt ((continuous_const.inner continuous_id).norm)
        (continuous_const.mul ((continuous_const.inner continuous_id).norm)) |>.measurableSet
    exact hZ_meas.inter (h1.inter (h2.inter h3))
  have hS_sub : (⋃ j ∈ Finset.Ico j₀ (j₀ + N), S j) ⊆ Z :=
    iUnion₂_subset fun _ _ => inter_subset_left
  have hS_disj : PairwiseDisjoint (↑(Finset.Ico j₀ (j₀ + N)) : Set ℕ) S := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have h1 := hz₁.2
    have h2 := hz₂.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (-(j₂ : ℤ)) ≤ -(j₁ : ℤ) - 1 := by omega
      have hpow : (2 : ℝ) ^ (-(j₂ : ℤ)) ≤ (2 : ℝ) ^ (-(j₁ : ℤ) - 1) :=
        zpow_le_zpow_right₀ (by norm_num) hle
      linarith [h1.1, h2.2.1]
    · have hle : (-(j₁ : ℤ)) ≤ -(j₂ : ℤ) - 1 := by omega
      have hpow : (2 : ℝ) ^ (-(j₁ : ℤ)) ≤ (2 : ℝ) ^ (-(j₂ : ℤ) - 1) :=
        zpow_le_zpow_right₀ (by norm_num) hle
      linarith [h2.1, h1.2.1]
  have hS_term : ∀ j ∈ Finset.Ico j₀ (j₀ + N),
      ENNReal.ofReal (1 / (20 * C₀ ^ 2)) ≤
        ∫⁻ z in S j, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    let rj : ℝ := (2 : ℝ) ^ (-(j : ℤ))
    have hrj_pos : 0 < rj := by positivity
    have hrj_le_r1 : rj ≤ r₁ := le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hj₀
    have hr_min_le_rj : r_min ≤ rj := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hrj_half : (2 : ℝ) ^ (-(j : ℤ) - 1) = rj / 2 := by
      dsimp only [rj]; rw [zpow_sub₀ (by norm_num), zpow_one]
    have hSj_eq : S j = {z ∈ ball (0 : Plane) R | F t z = 0} ∩
        {z : Plane | rj / 2 ≤ ‖⟪u, z⟫_ℂ‖ ∧ ‖⟪u, z⟫_ℂ‖ < rj ∧ ‖⟪v, z⟫_ℂ‖ < M * ‖⟪u, z⟫_ℂ‖} := by
      dsimp only [S, Z]; rw [hrj_half]
    exact annulus_lintegral_ge hM_pos hL_pos hC₀_pos hδ_pos hr_min_pos hrj_pos hrj_le_r1 hr_min_le_rj
      rfl rfl hcl_sub_R hF0_an (hF_an t ⟨ht_pos.le, ht_lt1⟩) hF0_0 hc_pos
      hu_norm hv_norm rfl hproj_u hproj_v hnorm_uv hcone_approx hDF0_lip
      (fun z hz => hτ t ht_Ioo z hz) (S j) hSj_eq (hS_meas j)
  have hsum_le : (N : ℝ≥0∞) * ENNReal.ofReal (1 / (20 * C₀ ^ 2)) ≤
      ∫⁻ z in Z, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / (20 * C₀ ^ 2))
        = ∑ _j ∈ Finset.Ico j₀ (j₀ + N), ENNReal.ofReal (1 / (20 * C₀ ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico j₀ (j₀ + N),
            ∫⁻ z in S j, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] :=
          Finset.sum_le_sum hS_term
      _ = ∫⁻ z in ⋃ j ∈ Finset.Ico j₀ (j₀ + N), S j,
            (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] :=
          (lintegral_biUnion_finset hS_disj (fun j _ => hS_meas j) _).symm
      _ ≤ ∫⁻ z in Z, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] :=
          lintegral_mono_set hS_sub
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  calc (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ < ENNReal.ofReal ((N : ℝ) * c_step) := by
        refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hN_pos hc_step_pos)).mpr ?_
        have := (div_lt_iff₀ hc_step_pos).mp hN
        linarith
    _ = ENNReal.ofReal (Real.pi / 4) * ((N : ℝ≥0∞) * ENNReal.ofReal (1 / (20 * C₀ ^ 2))) := by
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [c_step]; ring
    _ ≤ ENNReal.ofReal (Real.pi / 4) *
          ∫⁻ z in Z, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
        gcongr

end

end OMA.P_mo_357696

theorem OMA.solution : type_of% @OMA.S_mo_357696.main := OMA.P_mo_357696.solution
