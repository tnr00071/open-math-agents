import OMAStatements.S_mo_248211

namespace OMA.P_mo_248211

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Pointwise

abbrev Space := OMA.S_mo_248211.Space
abbrev ZeroSphericalMean := @OMA.S_mo_248211.ZeroSphericalMean
abbrev absNabla := @OMA.S_mo_248211.absNabla

/-! ### Section 1: Linear Isometries, Sphere Invariance, Polar Coordinates, and Zero Spherical Mean -/

private lemma finrank_space (d : ℕ) : Module.finrank ℝ (Space d) = d := by
  simp [Space]

private def unitVec {d : ℕ} (hd : 0 < d) : Space d :=
  EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma norm_unitVec {d : ℕ} (hd : 0 < d) : ‖unitVec hd‖ = 1 := by
  simp [unitVec]

private lemma nontrivial_space {d : ℕ} (hd : 0 < d) : Nontrivial (Space d) :=
  ⟨⟨unitVec hd, 0, fun h => by have := congrArg norm h; simp [norm_unitVec] at this⟩⟩

/-- Householder reflection sending a unit vector `u` to a unit vector `v`. -/
private def unitTransitiveIso {d : ℕ} {u v : Space d}
    (_hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) : Space d ≃ₗᵢ[ℝ] Space d :=
  if huv : u = v then
    LinearIsometryEquiv.refl ℝ (Space d)
  else
    let w : Space d := u - v
    have hw : w ≠ 0 := sub_ne_zero.mpr huv
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let f : Space d →ₗ[ℝ] Space d :=
      LinearMap.id - (2 / ‖w‖ ^ 2) • ((innerₗ (Space d)).flip w).smulRight w
    have hfx : ∀ y : Space d, f y = y - (2 / ‖w‖ ^ 2 * ⟪y, w⟫) • w := fun y => by
      simp [f, mul_smul, real_inner_comm]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hfx x, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right]
        field_simp [hw2]
        ring
      have h1 : 0 ≤ ‖f x‖ := norm_nonneg _
      have h2 : 0 ≤ ‖x‖ := norm_nonneg _
      nlinarith
    have hinv : ∀ x, f (f x) = x := by
      intro x
      rw [hfx (f x), hfx x, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial, sub_sub]
      have hcoeff : 2 / ‖w‖ ^ 2 * ⟪x, w⟫ +
          2 / ‖w‖ ^ 2 * (⟪x, w⟫ - 2 / ‖w‖ ^ 2 * ⟪x, w⟫ * ‖w‖ ^ 2) = 0 := by
        field_simp [hw2]
        ring
      rw [← add_smul, hcoeff, zero_smul, sub_zero]
    { toFun := f
      map_add' := f.map_add
      map_smul' := f.map_smul
      invFun := f
      left_inv := hinv
      right_inv := hinv
      norm_map' := hnorm }

private lemma unitTransitiveIso_apply {d : ℕ} {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    unitTransitiveIso hu hv u = v := by
  by_cases huv : u = v
  · simp [unitTransitiveIso, huv]
  · set w : Space d := u - v
    have hw : w ≠ 0 := sub_ne_zero.mpr huv
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hwnorm : ‖w‖ ^ 2 = 2 * (1 - ⟪u, v⟫) := by
      rw [norm_sub_sq_real, hu, hv]
      ring
    have huw : ⟪u, w⟫ = 1 - ⟪u, v⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]
      ring
    have happ : unitTransitiveIso hu hv u = u - (2 / ‖w‖ ^ 2 * ⟪u, w⟫) • w := by
      simp [unitTransitiveIso, huv, w, mul_smul, real_inner_comm, inner_sub_right]
    rw [happ, hwnorm, huw]
    have hne : 1 - ⟪u, v⟫ ≠ 0 := by
      intro h0
      apply hw2
      rw [hwnorm, h0, mul_zero]
    have hcoeff : 2 / (2 * (1 - ⟪u, v⟫)) * (1 - ⟪u, v⟫) = 1 := by
      field_simp [hne]
    rw [hcoeff, one_smul]
    simp [w]

private def sphereRestrict {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) :
    sphere (0 : Space d) 1 ≃ₜ sphere (0 : Space d) 1 where
  toFun θ := ⟨U θ.1, by simp⟩
  invFun θ := ⟨U.symm θ.1, by simp⟩
  left_inv θ := Subtype.ext (U.symm_apply_apply θ.1)
  right_inv θ := Subtype.ext (U.apply_symm_apply θ.1)
  continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma measurePreserving_sphereRestrict {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (sphereRestrict U)
      (volume : Measure (Space d)).toSphere (volume : Measure (Space d)).toSphere := by
  refine ⟨(sphereRestrict U).continuous.measurable, ?_⟩
  ext s hs
  rw [(sphereRestrict U).measurableEmbedding.map_apply,
    Measure.toSphere_apply' _ (hs.preimage (sphereRestrict U).continuous.measurable),
    Measure.toSphere_apply' _ hs]
  congr 1
  have himg : Ioo (0 : ℝ) 1 • ((↑) '' (sphereRestrict U ⁻¹' s)) =
      U ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, mem_preimage, sphereRestrict]
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨r, hr, U θ.1, ⟨⟨U θ.1, by simp⟩, hθ, rfl⟩, ?_⟩
      simp [map_smul]
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, hxy⟩
      refine ⟨r, hr, U.symm θ.1, ⟨⟨U.symm θ.1, by simp⟩, ?_, rfl⟩, ?_⟩
      · change (⟨U (U.symm θ.1), _⟩ : sphere (0 : Space d) 1) ∈ s
        simpa using hθ
      · apply U.injective
        rw [map_smul, U.apply_symm_apply]
        exact hxy
  rw [himg, U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

private lemma integral_sphere_comp_iso {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Space d ≃ₗᵢ[ℝ] Space d) (f : Space d → E) :
    ∫ θ : sphere (0 : Space d) 1, f (U θ.1) ∂(volume : Measure (Space d)).toSphere =
      ∫ θ : sphere (0 : Space d) 1, f θ.1 ∂(volume : Measure (Space d)).toSphere := by
  have h := (measurePreserving_sphereRestrict U).integral_comp
    (sphereRestrict U).measurableEmbedding (fun θ : sphere (0 : Space d) 1 => f θ.1)
  simpa [sphereRestrict] using h

private lemma lintegral_sphere_comp_iso {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d)
    (f : Space d → ℝ≥0∞) :
    ∫⁻ θ : sphere (0 : Space d) 1, f (U θ.1) ∂(volume : Measure (Space d)).toSphere =
      ∫⁻ θ : sphere (0 : Space d) 1, f θ.1 ∂(volume : Measure (Space d)).toSphere := by
  have h := (measurePreserving_sphereRestrict U).lintegral_comp_emb
    (sphereRestrict U).measurableEmbedding (fun θ : sphere (0 : Space d) 1 => f θ.1)
  simpa [sphereRestrict] using h

/-- Polar-coordinate decomposition for Bochner integrals on `Space d`. -/
private lemma integral_polar {d : ℕ} (hd : 0 < d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space d → E} (hf : Integrable f volume) :
    ∫ x : Space d, f x ∂volume =
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) •
        ∫ θ : sphere (0 : Space d) 1, f (r • (θ : Space d))
          ∂(volume : Measure (Space d)).toSphere := by
  have : Nontrivial (Space d) := nontrivial_space hd
  have hdim : Module.finrank ℝ (Space d) = d := finrank_space d
  have hmp := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  have h1 : ∫ x : Space d, f x ∂volume =
      ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)), f x.1 ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton (0 : Space d)).compl f,
      restrict_compl_singleton]
  have hf' : Integrable (fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1))
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have hcomp : ((fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1)) ∘
        homeomorphUnitSphereProd (Space d)) =
        fun x : ({(0 : Space d)}ᶜ : Set (Space d)) => f x.1 := by
      ext x
      simp [homeomorphUnitSphereProd, smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
    rw [hcomp]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Space d)).compl).mp
      hf.integrableOn
  have h2 : ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)), f x.1 ∂(volume.comap Subtype.val) =
      ∫ p : sphere (0 : Space d) 1 × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
        ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    have := hmp.integral_comp (Homeomorph.measurableEmbedding _)
      (fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1))
    rw [← this]
    congr 1
    ext x
    simp [homeomorphUnitSphereProd, smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
  rw [h1, h2, integral_prod_symm _ hf']
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const (d - 1)).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) •
        ∫ θ : sphere (0 : Space d) 1, f (r • (θ : Space d))
          ∂(volume : Measure (Space d)).toSphere)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]

/-- Polar-coordinate decomposition for Lebesgue integrals (`lintegral`) on `Space d`. -/
private lemma lintegral_polar {d : ℕ} (hd : 0 < d) {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Space d, f x ∂volume =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : Space d) 1, f (r • (θ : Space d))
          ∂(volume : Measure (Space d)).toSphere := by
  have : Nontrivial (Space d) := nontrivial_space hd
  have hdim : Module.finrank ℝ (Space d) = d := finrank_space d
  have hmp := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  have h1 : ∫⁻ x : Space d, f x ∂volume =
      ∫⁻ x : ({(0 : Space d)}ᶜ : Set (Space d)), f x.1 ∂(volume.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : Space d)).compl f,
      restrict_compl_singleton]
  have h2 : ∫⁻ x : ({(0 : Space d)}ᶜ : Set (Space d)), f x.1 ∂(volume.comap Subtype.val) =
      ∫⁻ p : sphere (0 : Space d) 1 × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
        ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    have := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1))
    rw [← this]
    congr 1
    ext x
    simp [homeomorphUnitSphereProd, smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
  rw [h1, h2]
  have hmeas : Measurable (fun p : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1)) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).measurable
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  simp only [Measure.volumeIoiPow]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by measurability) (hmeas.lintegral_prod_left')]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) *
      ∫⁻ θ : sphere (0 : Space d) 1, f (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere)

private lemma integral_radial_mul_eq_zero {d : ℕ} (hd : 0 < d)
    {g : Space d → ℂ} {w : ℝ → ℂ}
    (hg : ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : Space d) 1, g (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) = 0)
    (hint : Integrable (fun x : Space d => w ‖x‖ * g x) volume) :
    ∫ x : Space d, w ‖x‖ * g x ∂volume = 0 := by
  rw [integral_polar hd hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hrpos : 0 < r := hr
  have hinner : ∫ θ : sphere (0 : Space d) 1, w ‖r • (θ : Space d)‖ * g (r • (θ : Space d))
      ∂(volume : Measure (Space d)).toSphere = 0 := by
    have heq : (fun θ : sphere (0 : Space d) 1 => w ‖r • (θ : Space d)‖ * g (r • (θ : Space d))) =
        (fun θ : sphere (0 : Space d) 1 => w r * g (r • (θ : Space d))) := by
      ext θ
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    rw [heq, integral_const_mul, hg r hrpos, mul_zero]
  rw [hinner, smul_zero]

private lemma norm_fourierChar_smul (t : ℝ) (z : ℂ) : ‖Real.fourierChar t • z‖ = ‖z‖ := by
  rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]

private lemma sphere_mean_fourier_zero {d : ℕ} (hd : 0 < d)
    {g : Space d → ℂ} (hg_int : Integrable g volume)
    (hg : ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : Space d) 1, g (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) = 0) :
    ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : Space d) 1, (𝓕 g) (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) = 0 := by
  intro r hr
  simp only [Real.fourier_eq]
  let F : sphere (0 : Space d) 1 → Space d → ℂ := fun θ x =>
    Real.fourierChar (-(⟪x, r • (θ : Space d)⟫)) • g x
  have hint_prod : Integrable (Function.uncurry F)
      ((volume : Measure (Space d)).toSphere.prod volume) := by
    refine Integrable.mono'
      (hg_int.norm.comp_snd (μ := (volume : Measure (Space d)).toSphere)) ?_ ?_
    · have hmeas : Continuous (fun p : sphere (0 : Space d) 1 × Space d =>
          (Real.fourierChar (-(⟪p.2, r • (p.1 : Space d)⟫)) : ℂ)) := by fun_prop
      have heq : Function.uncurry F = fun p : sphere (0 : Space d) 1 × Space d =>
          (Real.fourierChar (-(⟪p.2, r • (p.1 : Space d)⟫)) : ℂ) * g p.2 := by
        ext ⟨θ, x⟩; simp [F, Circle.smul_def]
      rw [heq]
      exact hmeas.aestronglyMeasurable.mul hg_int.1.comp_snd
    · filter_upwards with ⟨θ, x⟩
      simp only [Function.uncurry_apply_pair, F, norm_fourierChar_smul, le_refl]
  have hswap := integral_integral_swap hint_prod
  change ∫ θ : sphere (0 : Space d) 1, ∫ x : Space d, F θ x ∂volume
      ∂(volume : Measure (Space d)).toSphere = 0
  rw [hswap]
  have hpull : ∀ x : Space d,
      (∫ θ : sphere (0 : Space d) 1, F θ x ∂(volume : Measure (Space d)).toSphere) =
      (∫ θ : sphere (0 : Space d) 1,
        (Real.fourierChar (-(⟪‖x‖ • unitVec hd, r • (θ : Space d)⟫)) : ℂ)
        ∂(volume : Measure (Space d)).toSphere) * g x := by
    intro x
    have hmul : (fun θ : sphere (0 : Space d) 1 => F θ x) =
        fun (θ : sphere (0 : Space d) 1) =>
          (Real.fourierChar (-(⟪x, r • (θ : Space d)⟫)) : ℂ) * g x := by
      ext θ; simp [F, Circle.smul_def]
    rw [hmul, integral_mul_const]
    congr 1
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hxu : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ hnx.ne']
      let U := unitTransitiveIso (norm_unitVec hd) hxu
      have hUx : U (‖x‖ • unitVec hd) = x := by
        rw [map_smul, unitTransitiveIso_apply (norm_unitVec hd) hxu, smul_inv_smul₀ hnx.ne']
      rw [← integral_sphere_comp_iso U
        (fun y : Space d => (Real.fourierChar (-(⟪x, r • y⟫)) : ℂ))]
      congr 1
      ext θ
      have hinner : ⟪x, r • U θ.1⟫ = ⟪‖x‖ • unitVec hd, r • θ.1⟫ := by
        calc ⟪x, r • U θ.1⟫ = ⟪U (‖x‖ • unitVec hd), U (r • θ.1)⟫ := by rw [hUx, map_smul]
          _ = ⟪‖x‖ • unitVec hd, r • θ.1⟫ := U.inner_map_map _ _
      rw [hinner]
  simp_rw [hpull]
  let w : ℝ → ℂ := fun s =>
    ∫ θ : sphere (0 : Space d) 1,
      (Real.fourierChar (-(⟪s • unitVec hd, r • (θ : Space d)⟫)) : ℂ)
      ∂(volume : Measure (Space d)).toSphere
  have hw_bound : ∀ s : ℝ, ‖w s‖ ≤ (volume : Measure (Space d)).toSphere.real univ := by
    intro s
    calc ‖w s‖
        ≤ ∫ θ : sphere (0 : Space d) 1,
            ‖(Real.fourierChar (-(⟪s • unitVec hd, r • (θ : Space d)⟫)) : ℂ)‖
            ∂(volume : Measure (Space d)).toSphere := norm_integral_le_integral_norm _
      _ = ∫ _ : sphere (0 : Space d) 1, (1 : ℝ) ∂(volume : Measure (Space d)).toSphere := by
            simp only [Circle.norm_coe]
      _ = (volume : Measure (Space d)).toSphere.real univ := by simp
  have hw_cont : Continuous w := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro s
      have hc : Continuous (fun θ : sphere (0 : Space d) 1 =>
          (Real.fourierChar (-(⟪s • unitVec hd, r • (θ : Space d)⟫)) : ℂ)) := by fun_prop
      exact hc.aestronglyMeasurable
    · intro s
      filter_upwards with θ
      simp only [Circle.norm_coe, le_refl]
    · filter_upwards with θ
      fun_prop
  have hint_wg : Integrable (fun x : Space d => w ‖x‖ * g x) volume := by
    refine Integrable.mono'
      (hg_int.norm.const_mul ((volume : Measure (Space d)).toSphere.real univ)) ?_ ?_
    · exact (hw_cont.comp continuous_norm).aestronglyMeasurable.mul hg_int.1
    · filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw_bound ‖x‖) (norm_nonneg _)
  exact integral_radial_mul_eq_zero hd hg hint_wg

private lemma sphere_mean_fourierInv_zero {d : ℕ} (hd : 0 < d)
    {g : Space d → ℂ} (hg_int : Integrable g volume)
    (hg : ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : Space d) 1, g (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) = 0) :
    ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : Space d) 1, (𝓕⁻ g) (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) = 0 := by
  intro r hr
  simp_rw [Real.fourierInv_eq_fourier_neg]
  have hneg := integral_sphere_comp_iso (LinearIsometryEquiv.neg ℝ (E := Space d))
    (fun y : Space d => (𝓕 g) (r • y))
  have hconv : (fun θ : sphere (0 : Space d) 1 => (𝓕 g) (-(r • (θ : Space d)))) =
      (fun θ : sphere (0 : Space d) 1 => (𝓕 g) (r • (LinearIsometryEquiv.neg ℝ θ.1))) := by
    ext θ
    simp [smul_neg]
  rw [hconv, hneg]
  exact sphere_mean_fourier_zero hd hg_int hg r hr

private lemma integrable_symbol_mul_fourier {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    Integrable (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) volume := by
  have hFu : (𝓕 (u : Space d → ℂ)) = ((𝓕 u : SchwartzMap (Space d) ℂ) : Space d → ℂ) := rfl
  rw [hFu]
  have h1 : Integrable (fun ξ : Space d => ‖ξ‖ ^ 1 * ‖(𝓕 u) ξ‖) volume :=
    (𝓕 u).integrable_pow_mul volume 1
  refine Integrable.mono' (h1.const_mul (2 * Real.pi)) ?_ ?_
  · exact ((continuous_const.mul continuous_norm).smul (𝓕 u).continuous).aestronglyMeasurable
  · filter_upwards with ξ
    rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_one, mul_assoc]

private lemma sphere_mean_absNabla_zero {d : ℕ} (hd : 0 < d)
    (u : SchwartzMap (Space d) ℂ) (hu : ZeroSphericalMean u) :
    ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : Space d) 1, absNabla u (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) = 0 := by
  have hFu_zero : ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : Space d) 1, 𝓕 (u : Space d → ℂ) (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) = 0 :=
    sphere_mean_fourier_zero hd u.integrable hu
  have hsym_zero : ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : Space d) 1,
        ((2 * Real.pi * ‖r • (θ : Space d)‖) • 𝓕 (u : Space d → ℂ) (r • (θ : Space d)))
        ∂(volume : Measure (Space d)).toSphere) = 0 := by
    intro r hr
    have heq : (fun θ : sphere (0 : Space d) 1 =>
        (2 * Real.pi * ‖r • (θ : Space d)‖) • 𝓕 (u : Space d → ℂ) (r • (θ : Space d))) =
        (fun θ : sphere (0 : Space d) 1 =>
        (2 * Real.pi * r) • 𝓕 (u : Space d → ℂ) (r • (θ : Space d))) := by
      ext θ
      rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    rw [heq, integral_smul, hFu_zero r hr, smul_zero]
  exact sphere_mean_fourierInv_zero hd (integrable_symbol_mul_fourier u) hsym_zero

/-! ### Section 2: Elementary Kernel Bounds and Schur Weight Finiteness -/

/-- Elementary Lipschitz bound for negative integer powers:
`|(a ^ n)⁻¹ - (b ^ n)⁻¹| ≤ n * |a - b| * (m ^ (n + 1))⁻¹` for `0 < m ≤ a, b`. -/
private lemma abs_inv_pow_sub_le {n : ℕ} {a b m : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |(a ^ n)⁻¹ - (b ^ n)⁻¹| ≤ (n : ℝ) * |a - b| * (m ^ (n + 1))⁻¹ := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  have han : a ^ n ≠ 0 := pow_ne_zero n ha0.ne'
  have hbn : b ^ n ≠ 0 := pow_ne_zero n hb0.ne'
  have hdiff : (a ^ n)⁻¹ - (b ^ n)⁻¹ = (b ^ n - a ^ n) / (a ^ n * b ^ n) := by
    field_simp [han, hbn]
  rw [hdiff, abs_div, abs_of_pos (mul_pos (pow_pos ha0 n) (pow_pos hb0 n)),
    ← geom_sum₂_mul b a n, abs_mul, abs_sub_comm b a, mul_comm |∑ i ∈ Finset.range n, _|,
    mul_div_assoc]
  have hsum : |∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)| / (a ^ n * b ^ n) ≤
      (n : ℝ) * (m ^ (n + 1))⁻¹ := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (pow_nonneg hb0.le _) (pow_nonneg ha0.le _)), Finset.sum_div]
    calc ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) / (a ^ n * b ^ n)
        ≤ ∑ _i ∈ Finset.range n, (m ^ (n + 1))⁻¹ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hin : i < n := Finset.mem_range.mp hi
          have hterm : b ^ i * a ^ (n - 1 - i) / (a ^ n * b ^ n) =
              (a ^ (i + 1) * b ^ (n - i))⁻¹ := by
            have h1 : a ^ n = a ^ (n - 1 - i) * a ^ (i + 1) := by
              rw [← pow_add]; congr 1; omega
            have h2 : b ^ n = b ^ i * b ^ (n - i) := by
              rw [← pow_add]; congr 1; omega
            rw [h1, h2]
            have ha1 : a ^ (n - 1 - i) ≠ 0 := pow_ne_zero _ ha0.ne'
            have hb1 : b ^ i ≠ 0 := pow_ne_zero _ hb0.ne'
            field_simp [ha1, hb1, pow_ne_zero (i + 1) ha0.ne', pow_ne_zero (n - i) hb0.ne']
          rw [hterm]
          have hpow : m ^ (n + 1) ≤ a ^ (i + 1) * b ^ (n - i) := by
            have hadd : (i + 1) + (n - i) = n + 1 := by omega
            rw [← hadd, pow_add]
            exact mul_le_mul (pow_le_pow_left₀ hm.le ha _) (pow_le_pow_left₀ hm.le hb _)
              (pow_nonneg hm.le _) (pow_nonneg ha0.le _)
          exact inv_anti₀ (pow_pos hm _) hpow
      _ = (n : ℝ) * (m ^ (n + 1))⁻¹ := by simp
  calc |a - b| * (|∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)| / (a ^ n * b ^ n))
      ≤ |a - b| * ((n : ℝ) * (m ^ (n + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = (n : ℝ) * |a - b| * (m ^ (n + 1))⁻¹ := by ring

/-- Nonnegative `ℝ≥0∞`-valued kernel dominating the Riesz-dipole kernel. -/
private def KernEnn (d : ℕ) (x y : Space d) : ℝ≥0∞ :=
  ENNReal.ofReal ‖x‖⁻¹ * ((volume : Measure (Space d)).toSphere univ)⁻¹ *
    ∫⁻ θ : sphere (0 : Space d) 1,
      ENNReal.ofReal |(‖x - y‖ ^ (d - 1))⁻¹ - (‖x - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹|
      ∂(volume : Measure (Space d)).toSphere

private lemma measurable_kernEnn (d : ℕ) :
    Measurable (fun p : Space d × Space d => KernEnn d p.1 p.2) := by
  unfold KernEnn
  have h1 : Measurable (fun p : Space d × Space d => ENNReal.ofReal ‖p.1‖⁻¹) := by fun_prop
  have h2 : Measurable (fun q : (Space d × Space d) × sphere (0 : Space d) 1 =>
      ENNReal.ofReal |(‖q.1.1 - q.1.2‖ ^ (d - 1))⁻¹ -
        (‖q.1.1 - ‖q.1.2‖ • (q.2 : Space d)‖ ^ (d - 1))⁻¹|) := by fun_prop
  exact (h1.mul_const _).mul (h2.lintegral_prod_right')

private lemma kernEnn_iso {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) (x y : Space d) :
    KernEnn d (U x) (U y) = KernEnn d x y := by
  unfold KernEnn
  rw [U.norm_map, U.norm_map]
  congr 1
  rw [← lintegral_sphere_comp_iso U
    (fun z : Space d => ENNReal.ofReal |(‖U x - U y‖ ^ (d - 1))⁻¹ - (‖U x - ‖y‖ • z‖ ^ (d - 1))⁻¹|)]
  congr 1
  ext θ
  rw [← map_sub, U.norm_map, ← map_smul, ← map_sub, U.norm_map]

private lemma kernEnn_smul {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (x y : Space d) :
    KernEnn d (r • x) (r • y) = ENNReal.ofReal (r ^ d)⁻¹ * KernEnn d x y := by
  unfold KernEnn
  have hnx : ‖r • x‖⁻¹ = r⁻¹ * ‖x‖⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv]
  have hny : ‖r • y‖ = r * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hterm : ∀ θ : sphere (0 : Space d) 1,
      ENNReal.ofReal |(‖r • x - r • y‖ ^ (d - 1))⁻¹ -
        (‖r • x - ‖r • y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| =
      ENNReal.ofReal (r ^ (d - 1))⁻¹ *
        ENNReal.ofReal |(‖x - y‖ ^ (d - 1))⁻¹ - (‖x - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| := by
    intro θ
    rw [← ENNReal.ofReal_mul (by positivity), hny, ← smul_sub, mul_smul, ← smul_sub,
      norm_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_pow, mul_inv, mul_inv,
      ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  simp_rw [hterm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hnx, ENNReal.ofReal_mul (by positivity)]
  have hdeq : d = (d - 1) + 1 := by omega
  have hrd : ENNReal.ofReal (r ^ d)⁻¹ = ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r ^ (d - 1))⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← pow_succ']
    congr 2
    rw [← hdeq]
  rw [hrd]
  ring

private lemma measurable_kernEnn_left (d : ℕ) (y : Space d) :
    Measurable (fun x : Space d => KernEnn d x y) := by
  unfold KernEnn
  have h1 : Measurable (fun x : Space d => ENNReal.ofReal ‖x‖⁻¹) := by fun_prop
  have h2 : Measurable (fun q : Space d × sphere (0 : Space d) 1 =>
      ENNReal.ofReal |(‖q.1 - y‖ ^ (d - 1))⁻¹ -
        (‖q.1 - ‖y‖ • (q.2 : Space d)‖ ^ (d - 1))⁻¹|) := by fun_prop
  exact (h1.mul_const _).mul h2.lintegral_prod_right'

private lemma measurable_kernEnn_right (d : ℕ) (x : Space d) :
    Measurable (fun y : Space d => KernEnn d x y) := by
  unfold KernEnn
  have h2 : Measurable (fun q : Space d × sphere (0 : Space d) 1 =>
      ENNReal.ofReal |(‖x - q.1‖ ^ (d - 1))⁻¹ -
        (‖x - ‖q.1‖ • (q.2 : Space d)‖ ^ (d - 1))⁻¹|) := by fun_prop
  exact measurable_const.mul h2.lintegral_prod_right'

private lemma lintegral_comp_smul_space {d : ℕ} {r : ℝ} (hr : 0 < r)
    {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Space d, f (r • x) ∂volume = ENNReal.ofReal (r ^ d)⁻¹ * ∫⁻ x : Space d, f x ∂volume := by
  have hmap : Measure.map (fun x : Space d => r • x) (volume : Measure (Space d)) =
      ENNReal.ofReal (r ^ d)⁻¹ • (volume : Measure (Space d)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul r) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : Space d => r • x) ⁻¹' s = r⁻¹ • s := by
      ext x
      constructor
      · intro hx
        refine ⟨r • x, hx, ?_⟩
        change r⁻¹ • (r • x) = x
        rw [inv_smul_smul₀ hr.ne']
      · rintro ⟨y, hy, rfl⟩
        change r • (r⁻¹ • y) ∈ s
        rw [smul_inv_smul₀ hr.ne']
        exact hy
    rw [hpre, Measure.addHaar_smul_of_nonneg (volume : Measure (Space d)) (inv_nonneg.mpr hr.le),
      finrank_space, inv_pow]
  have h1 := lintegral_map (μ := (volume : Measure (Space d))) hf (measurable_const_smul r)
  rw [hmap, lintegral_smul_measure] at h1
  simpa [smul_eq_mul] using h1.symm

private def A_enn (d : ℕ) (hd : 0 < d) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Space d, KernEnn d x (unitVec hd) * ENNReal.ofReal (‖x‖ ^ (-β)) ∂volume

private def B_enn (d : ℕ) (hd : 0 < d) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Space d, KernEnn d (unitVec hd) y * ENNReal.ofReal (‖y‖ ^ (-δ)) ∂volume

private lemma lintegral_kernEnn_left {d : ℕ} (hd : 1 ≤ d) (β : ℝ) {y : Space d} (hy : y ≠ 0) :
    ∫⁻ x : Space d, KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ β) ∂volume =
      A_enn d (by omega) β := by
  have hd0 : 0 < d := by omega
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hyu : ‖‖y‖⁻¹ • y‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ hr.ne']
  let U := unitTransitiveIso (norm_unitVec hd0) hyu
  have hUy : ‖y‖ • U (unitVec hd0) = y := by
    rw [unitTransitiveIso_apply (norm_unitVec hd0) hyu, smul_inv_smul₀ hr.ne']
  let F : Space d → ℝ≥0∞ := fun x => KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ β)
  have hFmeas : Measurable F := by
    have h1 : Measurable (fun x : Space d => KernEnn d x y) := measurable_kernEnn_left d y
    have h2 : Measurable (fun x : Space d => ENNReal.ofReal ((‖y‖ / ‖x‖) ^ β)) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_norm).pow_const β)
    exact h1.mul h2
  have hscale := lintegral_comp_smul_space hr hFmeas
  have hmul : ENNReal.ofReal (‖y‖ ^ d) * ∫⁻ x : Space d, F (‖y‖ • x) ∂volume =
      ∫⁻ x : Space d, F x ∂volume := by
    rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (pow_ne_zero d hr.ne'), ENNReal.ofReal_one, one_mul]
  rw [← hmul]
  have hiso := U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding
    (fun x : Space d => F (‖y‖ • x))
  rw [← hiso, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  have : Nontrivial (Space d) := nontrivial_space hd0
  have hne : ∀ᵐ x : Space d ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [F]
  have hK : KernEnn d (‖y‖ • U x) y = ENNReal.ofReal (‖y‖ ^ d)⁻¹ * KernEnn d x (unitVec hd0) := by
    calc KernEnn d (‖y‖ • U x) y
        = KernEnn d (‖y‖ • U x) (‖y‖ • U (unitVec hd0)) := by rw [hUy]
      _ = ENNReal.ofReal (‖y‖ ^ d)⁻¹ * KernEnn d (U x) (U (unitVec hd0)) := kernEnn_smul hd hr _ _
      _ = ENNReal.ofReal (‖y‖ ^ d)⁻¹ * KernEnn d x (unitVec hd0) := by rw [kernEnn_iso U]
  rw [hK, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_ne_zero d hr.ne'), ENNReal.ofReal_one, one_mul]
  congr 2
  have hdiv : ‖y‖ / (‖y‖ * ‖x‖) = ‖x‖⁻¹ := by field_simp [hr.ne', hnx.ne']
  rw [norm_smul, Real.norm_of_nonneg hr.le, U.norm_map, hdiv, Real.inv_rpow hnx.le,
    Real.rpow_neg hnx.le]

private lemma lintegral_kernEnn_right {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) {x : Space d} (hx : x ≠ 0) :
    ∫⁻ y : Space d, KernEnn d x y * ENNReal.ofReal ((‖x‖ / ‖y‖) ^ δ) ∂volume =
      B_enn d (by omega) δ := by
  have hd0 : 0 < d := by omega
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxu : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ hr.ne']
  let U := unitTransitiveIso (norm_unitVec hd0) hxu
  have hUx : ‖x‖ • U (unitVec hd0) = x := by
    rw [unitTransitiveIso_apply (norm_unitVec hd0) hxu, smul_inv_smul₀ hr.ne']
  let F : Space d → ℝ≥0∞ := fun y => KernEnn d x y * ENNReal.ofReal ((‖x‖ / ‖y‖) ^ δ)
  have hFmeas : Measurable F := by
    have h1 : Measurable (fun y : Space d => KernEnn d x y) := measurable_kernEnn_right d x
    have h2 : Measurable (fun y : Space d => ENNReal.ofReal ((‖x‖ / ‖y‖) ^ δ)) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_norm).pow_const δ)
    exact h1.mul h2
  have hscale := lintegral_comp_smul_space hr hFmeas
  have hmul : ENNReal.ofReal (‖x‖ ^ d) * ∫⁻ y : Space d, F (‖x‖ • y) ∂volume =
      ∫⁻ y : Space d, F y ∂volume := by
    rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (pow_ne_zero d hr.ne'), ENNReal.ofReal_one, one_mul]
  rw [← hmul]
  have hiso := U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding
    (fun y : Space d => F (‖x‖ • y))
  rw [← hiso, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  have : Nontrivial (Space d) := nontrivial_space hd0
  have hne : ∀ᵐ y : Space d ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with y hy
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  simp only [F]
  have hK : KernEnn d x (‖x‖ • U y) = ENNReal.ofReal (‖x‖ ^ d)⁻¹ * KernEnn d (unitVec hd0) y := by
    calc KernEnn d x (‖x‖ • U y)
        = KernEnn d (‖x‖ • U (unitVec hd0)) (‖x‖ • U y) := by rw [hUx]
      _ = ENNReal.ofReal (‖x‖ ^ d)⁻¹ * KernEnn d (U (unitVec hd0)) (U y) := kernEnn_smul hd hr _ _
      _ = ENNReal.ofReal (‖x‖ ^ d)⁻¹ * KernEnn d (unitVec hd0) y := by rw [kernEnn_iso U]
  rw [hK, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_ne_zero d hr.ne'), ENNReal.ofReal_one, one_mul]
  congr 2
  have hdiv : ‖x‖ / (‖x‖ * ‖y‖) = ‖y‖⁻¹ := by field_simp [hr.ne', hny.ne']
  rw [norm_smul, Real.norm_of_nonneg hr.le, U.norm_map, hdiv, Real.inv_rpow hny.le,
    Real.rpow_neg hny.le]

private lemma lintegral_rpow_norm_lt_top_ball {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : -(d : ℝ) < s) {R : ℝ} (_hR : 0 < R) :
    ∫⁻ x in ball (0 : Space d) R, ENNReal.ofReal (‖x‖ ^ s) ∂volume < ⊤ := by
  have : Nontrivial (Space d) := nontrivial_space hd
  have hIoo : IntegrableOn (fun y : ℝ => y ^ (d - 1) * y ^ s) (Ioo 0 R) volume := by
    have hpow : IntegrableOn (fun y : ℝ => y ^ (((d - 1 : ℕ) : ℝ) + s)) (Ioo 0 R) volume := by
      have hexp : -1 < ((d - 1 : ℕ) : ℝ) + s := by
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd, Nat.cast_one]
        linarith
      exact (intervalIntegral.intervalIntegrable_rpow' hexp).1.mono_set Ioo_subset_Ioc_self
    refine hpow.congr_fun (fun y hy => ?_) measurableSet_Ioo
    dsimp only
    rw [Real.rpow_add hy.1, Real.rpow_natCast]
  have hint : IntegrableOn (fun x : Space d => ‖x‖ ^ s) (ball (0 : Space d) R) volume := by
    rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure (Space d))) (f := fun r : ℝ => r ^ s),
      finrank_space]
    simpa [smul_eq_mul] using hIoo
  have hfin := hint.hasFiniteIntegral
  refine lt_of_le_of_lt ?_ hfin
  refine setLIntegral_mono' measurableSet_ball fun x _ => ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]

private lemma lintegral_rpow_norm_lt_top_compl_ball {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : s < -(d : ℝ)) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in (ball (0 : Space d) R)ᶜ, ENNReal.ofReal (‖x‖ ^ s) ∂volume < ⊤ := by
  have : Nontrivial (Space d) := nontrivial_space hd
  have hIoi : IntegrableOn (fun y : ℝ => y ^ (d - 1) * y ^ s) (Ioi R) volume := by
    have hexp : ((d - 1 : ℕ) : ℝ) + s < -1 := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      linarith
    have hpow : IntegrableOn (fun y : ℝ => y ^ (((d - 1 : ℕ) : ℝ) + s)) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt hexp hR
    refine hpow.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_add (lt_trans hR hy), Real.rpow_natCast]
  have hIci : IntegrableOn (fun y : ℝ => y ^ (d - 1) * y ^ s) (Ici R) volume :=
    hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hint_ind : Integrable (fun x : Space d => (Ici R).indicator (fun r : ℝ => r ^ s) ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure (Space d))), finrank_space]
    have hstep : IntegrableOn (fun y : ℝ => (Ici R).indicator (fun r : ℝ => r ^ (d - 1) * r ^ s) y)
        (Ioi 0) volume := by
      rw [integrableOn_indicator_iff measurableSet_Ici]
      exact hIci.mono_set inter_subset_left
    refine hstep.congr_fun (fun y _ => ?_) measurableSet_Ioi
    by_cases hy : y ∈ Ici R <;> simp [hy]
  have hint : IntegrableOn (fun x : Space d => ‖x‖ ^ s) (ball (0 : Space d) R)ᶜ volume := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    refine hint_ind.congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : R ≤ ‖x‖
    · have hmem : x ∈ (ball (0 : Space d) R)ᶜ := by simp [mem_ball, hx]
      simp [hmem, hx]
    · have hmem : x ∉ (ball (0 : Space d) R)ᶜ := by
        simp [mem_ball, not_le.mp hx]
      simp [hmem, hx]
  refine lt_of_le_of_lt ?_ hint.hasFiniteIntegral
  refine setLIntegral_mono' measurableSet_ball.compl fun x _ => ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]

private lemma lintegral_inv_pow_sub_ball_le {d : ℕ} (hd : 3 ≤ d) {z : Space d} (hz : ‖z‖ = 1) :
    ∫⁻ x in ball (0 : Space d) 2, ENNReal.ofReal ((‖x - z‖ ^ (d - 1))⁻¹) ∂volume ≤
      ∫⁻ w in ball (0 : Space d) 3, ENNReal.ofReal (‖w‖ ^ (-((d - 1 : ℕ) : ℝ))) ∂volume := by
  have hmap : ∫⁻ x in ball (0 : Space d) 2, ENNReal.ofReal ((‖x - z‖ ^ (d - 1))⁻¹) ∂volume =
      ∫⁻ x : Space d,
        (ball (0 : Space d) 2).indicator
          (fun x => ENNReal.ofReal ((‖x - z‖ ^ (d - 1))⁻¹)) x ∂volume :=
    (lintegral_indicator measurableSet_ball _).symm
  rw [hmap, ← lintegral_add_right_eq_self _ z]
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun w => ?_
  by_cases hw : w + z ∈ ball (0 : Space d) 2
  · have hw3 : w ∈ ball (0 : Space d) 3 := by
      rw [mem_ball_zero_iff] at hw ⊢
      calc ‖w‖ = ‖(w + z) - z‖ := by simp
        _ ≤ ‖w + z‖ + ‖z‖ := norm_sub_le _ _
        _ < 2 + 1 := by linarith
        _ = 3 := by norm_num
    simp only [indicator_of_mem hw, indicator_of_mem hw3, add_sub_cancel_right]
    by_cases hw0 : w = 0
    · have hd1 : d - 1 ≠ 0 := by omega
      simp [hw0, zero_pow hd1]
    · rw [Real.rpow_neg (norm_nonneg w), Real.rpow_natCast]
  · simp [indicator_of_notMem hw]

private lemma A_enn_lt_top {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) :
    A_enn d (by omega) β < ⊤ := by
  have hd0 : 0 < d := by omega
  have : Nontrivial (Space d) := nontrivial_space hd0
  set e0 : Space d := unitVec hd0
  have he0 : ‖e0‖ = 1 := norm_unitVec hd0
  set σ : Measure (sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  have hσ_ne0 : σ univ ≠ 0 :=
    mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (volume : Measure (Space d)))
  have hσ_lt : σ univ < ⊤ := measure_lt_top σ univ
  have hσ_inv_mul : (σ univ)⁻¹ * σ univ = 1 := ENNReal.inv_mul_cancel hσ_ne0 hσ_lt.ne
  set C0 : ℝ := ((d - 1 : ℕ) : ℝ) * 2 ^ (d + 1)
  have hC0 : 0 ≤ C0 := by positivity
  -- Split Space d into three regions: B(0, 1/2), B(0, 2) \ B(0, 1/2), B(0, 2)ᶜ
  have hcover : (univ : Set (Space d)) ⊆
      ball 0 (1 / 2) ∪ ((ball 0 2 \ ball 0 (1 / 2)) ∪ (ball 0 2)ᶜ) := by
    intro x _
    by_cases h1 : x ∈ ball (0 : Space d) (1 / 2)
    · exact Or.inl h1
    · by_cases h2 : x ∈ ball (0 : Space d) 2
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr h2)
  let F : Space d → ℝ≥0∞ := fun x => KernEnn d x e0 * ENNReal.ofReal (‖x‖ ^ (-β))
  have hsplit : A_enn d hd0 β ≤
      (∫⁻ x in ball (0 : Space d) (1 / 2), F x ∂volume) +
      ((∫⁻ x in ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2), F x ∂volume) +
      (∫⁻ x in (ball (0 : Space d) 2)ᶜ, F x ∂volume)) := by
    calc A_enn d hd0 β = ∫⁻ x in (univ : Set (Space d)), F x ∂volume := by
          simp [A_enn, F, e0]
      _ ≤ ∫⁻ x in ball 0 (1 / 2) ∪ ((ball 0 2 \ ball 0 (1 / 2)) ∪ (ball 0 2)ᶜ), F x ∂volume :=
          lintegral_mono_set hcover
      _ ≤ _ := (lintegral_union_le _ _ _).trans (by gcongr; exact lintegral_union_le _ _ _)
  refine lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨?_, ENNReal.add_lt_top.mpr ⟨?_, ?_⟩⟩)
  · -- Region 1: x ∈ ball 0 (1/2)
    have hR1 : ∫⁻ x in ball (0 : Space d) (1 / 2), F x ∂volume ≤
        ENNReal.ofReal C0 * ∫⁻ x in ball (0 : Space d) (1 / 2), ENNReal.ofReal (‖x‖ ^ (-β)) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
      rw [mem_ball_zero_iff] at hx
      by_cases hx0 : x = 0
      · simp [F, KernEnn, hx0]
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hK : KernEnn d x e0 ≤ ENNReal.ofReal C0 := by
          unfold KernEnn
          have hpt : ∀ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal |(‖x - e0‖ ^ (d - 1))⁻¹ - (‖x - ‖e0‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ≤
                ENNReal.ofReal (C0 * ‖x‖) := by
            intro θ
            refine ENNReal.ofReal_le_ofReal ?_
            have hθ : ‖(θ : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
            have ha : (1 / 2 : ℝ) ≤ ‖x - e0‖ := by
              have := norm_sub_norm_le e0 x
              rw [norm_sub_rev, he0] at this
              linarith
            have hb : (1 / 2 : ℝ) ≤ ‖x - ‖e0‖ • (θ : Space d)‖ := by
              rw [he0, one_smul]
              have := norm_sub_norm_le (θ : Space d) x
              rw [norm_sub_rev, hθ] at this
              linarith
            have hdiff : |‖x - e0‖ - ‖x - ‖e0‖ • (θ : Space d)‖| ≤ 2 * ‖x‖ := by
              rw [he0, one_smul]
              have h1 : |‖x - e0‖ - 1| ≤ ‖x‖ := by
                have := abs_norm_sub_norm_le (x - e0) (-e0)
                simpa [he0] using this
              have h2 : |‖x - (θ : Space d)‖ - 1| ≤ ‖x‖ := by
                have := abs_norm_sub_norm_le (x - (θ : Space d)) (-(θ : Space d))
                simpa [hθ] using this
              calc |‖x - e0‖ - ‖x - (θ : Space d)‖|
                  = |(‖x - e0‖ - 1) - (‖x - (θ : Space d)‖ - 1)| := by ring_nf
                _ ≤ |‖x - e0‖ - 1| + |‖x - (θ : Space d)‖ - 1| := abs_sub _ _
                _ ≤ ‖x‖ + ‖x‖ := add_le_add h1 h2
                _ = 2 * ‖x‖ := by ring
            have hlip := abs_inv_pow_sub_le (n := d - 1) (m := 1 / 2) (by norm_num) ha hb
            have hpow : (((1 / 2 : ℝ) ^ (d - 1 + 1))⁻¹) = (2 : ℝ) ^ d := by
              have hdeq : d - 1 + 1 = d := by omega
              rw [hdeq, one_div, inv_pow, inv_inv]
            rw [hpow] at hlip
            calc |(‖x - e0‖ ^ (d - 1))⁻¹ - (‖x - ‖e0‖ • (θ : Space d)‖ ^ (d - 1))⁻¹|
                ≤ ((d - 1 : ℕ) : ℝ) * |‖x - e0‖ - ‖x - ‖e0‖ • (θ : Space d)‖| * 2 ^ d := hlip
              _ ≤ ((d - 1 : ℕ) : ℝ) * (2 * ‖x‖) * 2 ^ d := by gcongr
              _ = C0 * ‖x‖ := by simp [C0, pow_succ]; ring
          calc ENNReal.ofReal ‖x‖⁻¹ * (σ univ)⁻¹ *
                ∫⁻ θ : sphere (0 : Space d) 1,
                  ENNReal.ofReal |(‖x - e0‖ ^ (d - 1))⁻¹ - (‖x - ‖e0‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ
              ≤ ENNReal.ofReal ‖x‖⁻¹ * (σ univ)⁻¹ *
                ∫⁻ _θ : sphere (0 : Space d) 1, ENNReal.ofReal (C0 * ‖x‖) ∂σ :=
                mul_le_mul_right (lintegral_mono hpt) _
            _ = ENNReal.ofReal ‖x‖⁻¹ * ((σ univ)⁻¹ * σ univ) * ENNReal.ofReal (C0 * ‖x‖) := by
                rw [lintegral_const]; ring
            _ = ENNReal.ofReal ‖x‖⁻¹ * ENNReal.ofReal (C0 * ‖x‖) := by rw [hσ_inv_mul, mul_one]
            _ = ENNReal.ofReal C0 := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                field_simp [hnx.ne']
        exact mul_le_mul_left hK _
    refine lt_of_le_of_lt hR1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    refine lintegral_rpow_norm_lt_top_ball hd0 ?_ (by norm_num)
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  · -- Region 2: x ∈ ball 0 2 \ ball 0 (1/2)
    set I3 : ℝ≥0∞ := ∫⁻ w in ball (0 : Space d) 3, ENNReal.ofReal (‖w‖ ^ (-((d - 1 : ℕ) : ℝ))) ∂volume
    have hI3_lt : I3 < ⊤ := by
      refine lintegral_rpow_norm_lt_top_ball hd0 ?_ (by norm_num)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd0, Nat.cast_one]
      linarith
    have hR2 : ∫⁻ x in ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2), F x ∂volume ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ β) * (I3 + I3) := by
      have hbound : ∀ x ∈ ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2),
          F x ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ β) *
            (ENNReal.ofReal ((‖x - e0‖ ^ (d - 1))⁻¹) +
              (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal ((‖x - (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) := by
        intro x hx
        have hxlo : (1 / 2 : ℝ) ≤ ‖x‖ := by
          have := hx.2
          rw [mem_ball_zero_iff, not_lt] at this
          exact this
        have hnx_inv : ‖x‖⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        have hnx_beta : ‖x‖ ^ (-β) ≤ (2 : ℝ) ^ β := by
          rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
          exact Real.rpow_le_rpow (by positivity) hnx_inv hβ0
        have htri : ∀ θ : sphere (0 : Space d) 1,
            ENNReal.ofReal |(‖x - e0‖ ^ (d - 1))⁻¹ - (‖x - ‖e0‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ≤
              ENNReal.ofReal ((‖x - e0‖ ^ (d - 1))⁻¹) +
              ENNReal.ofReal ((‖x - (θ : Space d)‖ ^ (d - 1))⁻¹) := by
          intro θ
          rw [he0, one_smul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc |(‖x - e0‖ ^ (d - 1))⁻¹ - (‖x - (θ : Space d)‖ ^ (d - 1))⁻¹|
              ≤ |(‖x - e0‖ ^ (d - 1))⁻¹| + |(‖x - (θ : Space d)‖ ^ (d - 1))⁻¹| := abs_sub _ _
            _ = (‖x - e0‖ ^ (d - 1))⁻¹ + (‖x - (θ : Space d)‖ ^ (d - 1))⁻¹ := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hpre : ENNReal.ofReal ‖x‖⁻¹ * ENNReal.ofReal (‖x‖ ^ (-β)) ≤
            ENNReal.ofReal (2 * (2 : ℝ) ^ β) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul hnx_inv hnx_beta (by positivity) (by norm_num))
        calc F x = (ENNReal.ofReal ‖x‖⁻¹ * ENNReal.ofReal (‖x‖ ^ (-β))) *
              ((σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal |(‖x - e0‖ ^ (d - 1))⁻¹ -
                  (‖x - ‖e0‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ) := by
              simp only [F, KernEnn, σ]; ring
          _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ β) *
              ((σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                (ENNReal.ofReal ((‖x - e0‖ ^ (d - 1))⁻¹) +
                 ENNReal.ofReal ((‖x - (θ : Space d)‖ ^ (d - 1))⁻¹)) ∂σ) :=
              mul_le_mul' hpre (mul_le_mul_right (lintegral_mono htri) _)
          _ = ENNReal.ofReal (2 * (2 : ℝ) ^ β) *
              (ENNReal.ofReal ((‖x - e0‖ ^ (d - 1))⁻¹) +
                (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                  ENNReal.ofReal ((‖x - (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) := by
              rw [lintegral_add_left measurable_const, lintegral_const, mul_add]
              congr 2
              rw [← mul_assoc, mul_comm (σ univ)⁻¹, mul_assoc, hσ_inv_mul, mul_one]
      have hmeas_diff : MeasurableSet (ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2)) :=
        measurableSet_ball.diff measurableSet_ball
      calc ∫⁻ x in ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2), F x ∂volume
          ≤ ∫⁻ x in ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2),
              ENNReal.ofReal (2 * (2 : ℝ) ^ β) *
                (ENNReal.ofReal ((‖x - e0‖ ^ (d - 1))⁻¹) +
                  (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                    ENNReal.ofReal ((‖x - (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) ∂volume :=
            setLIntegral_mono' hmeas_diff hbound
        _ ≤ ∫⁻ x in ball (0 : Space d) 2,
              ENNReal.ofReal (2 * (2 : ℝ) ^ β) *
                (ENNReal.ofReal ((‖x - e0‖ ^ (d - 1))⁻¹) +
                  (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                    ENNReal.ofReal ((‖x - (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) ∂volume :=
            lintegral_mono_set sdiff_subset
        _ = ENNReal.ofReal (2 * (2 : ℝ) ^ β) *
              ((∫⁻ x in ball (0 : Space d) 2, ENNReal.ofReal ((‖x - e0‖ ^ (d - 1))⁻¹) ∂volume) +
               (σ univ)⁻¹ * ∫⁻ x in ball (0 : Space d) 2,
                 ∫⁻ θ : sphere (0 : Space d) 1,
                   ENNReal.ofReal ((‖x - (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ ∂volume) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hσ_ne0)]
        _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ β) * (I3 + I3) := by
            gcongr
            · exact lintegral_inv_pow_sub_ball_le hd he0
            · have hmeas2 : Measurable (fun p : Space d × sphere (0 : Space d) 1 =>
                  ENNReal.ofReal ((‖p.1 - (p.2 : Space d)‖ ^ (d - 1))⁻¹)) := by fun_prop
              rw [lintegral_lintegral_swap hmeas2.aemeasurable]
              calc (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                    ∫⁻ x in ball (0 : Space d) 2,
                      ENNReal.ofReal ((‖x - (θ : Space d)‖ ^ (d - 1))⁻¹) ∂volume ∂σ
                  ≤ (σ univ)⁻¹ * ∫⁻ _θ : sphere (0 : Space d) 1, I3 ∂σ :=
                    mul_le_mul_right (lintegral_mono fun (θ : sphere (0 : Space d) 1) =>
                      lintegral_inv_pow_sub_ball_le hd (mem_sphere_zero_iff_norm.mp θ.2)) _
                _ = I3 := by
                    rw [lintegral_const, ← mul_assoc, mul_comm (σ univ)⁻¹, mul_assoc,
                      hσ_inv_mul, mul_one]
    exact lt_of_le_of_lt hR2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hI3_lt, hI3_lt⟩))
  · -- Region 3: x ∈ (ball 0 2)ᶜ
    have hR3 : ∫⁻ x in (ball (0 : Space d) 2)ᶜ, F x ∂volume ≤
        ENNReal.ofReal C0 *
          ∫⁻ x in (ball (0 : Space d) 2)ᶜ, ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 + β))) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball.compl fun x hx => ?_
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
      have hnx : 0 < ‖x‖ := by linarith
      have hK : KernEnn d x e0 ≤ ENNReal.ofReal (C0 * ‖x‖ ^ (-((d : ℝ) + 1))) := by
        unfold KernEnn
        have hpt : ∀ θ : sphere (0 : Space d) 1,
            ENNReal.ofReal |(‖x - e0‖ ^ (d - 1))⁻¹ - (‖x - ‖e0‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ≤
              ENNReal.ofReal (C0 * ‖x‖ ^ (-(d : ℝ))) := by
          intro θ
          refine ENNReal.ofReal_le_ofReal ?_
          have hθ : ‖(θ : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
          have ha : ‖x‖ / 2 ≤ ‖x - e0‖ := by
            have := norm_sub_norm_le x e0
            rw [he0] at this
            linarith
          have hb : ‖x‖ / 2 ≤ ‖x - ‖e0‖ • (θ : Space d)‖ := by
            rw [he0, one_smul]
            have := norm_sub_norm_le x (θ : Space d)
            rw [hθ] at this
            linarith
          have hdiff : |‖x - e0‖ - ‖x - ‖e0‖ • (θ : Space d)‖| ≤ 2 := by
            rw [he0, one_smul]
            calc |‖x - e0‖ - ‖x - (θ : Space d)‖|
                ≤ ‖(x - e0) - (x - (θ : Space d))‖ := abs_norm_sub_norm_le _ _
              _ = ‖(θ : Space d) - e0‖ := by congr 1; abel
              _ ≤ ‖(θ : Space d)‖ + ‖e0‖ := norm_sub_le _ _
              _ = 2 := by rw [hθ, he0]; norm_num
          have hlip := abs_inv_pow_sub_le (n := d - 1) (m := ‖x‖ / 2) (by linarith) ha hb
          have hdeq : d - 1 + 1 = d := by omega
          rw [hdeq, div_pow, inv_div] at hlip
          calc |(‖x - e0‖ ^ (d - 1))⁻¹ - (‖x - ‖e0‖ • (θ : Space d)‖ ^ (d - 1))⁻¹|
              ≤ ((d - 1 : ℕ) : ℝ) * |‖x - e0‖ - ‖x - ‖e0‖ • (θ : Space d)‖| * (2 ^ d / ‖x‖ ^ d) := hlip
            _ ≤ ((d - 1 : ℕ) : ℝ) * 2 * (2 ^ d / ‖x‖ ^ d) := by gcongr
            _ = C0 * ‖x‖ ^ (-(d : ℝ)) := by
                rw [Real.rpow_neg hnx.le, Real.rpow_natCast]
                simp only [C0, pow_succ]
                ring
        calc ENNReal.ofReal ‖x‖⁻¹ * (σ univ)⁻¹ *
              ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal |(‖x - e0‖ ^ (d - 1))⁻¹ - (‖x - ‖e0‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ
            ≤ ENNReal.ofReal ‖x‖⁻¹ * (σ univ)⁻¹ *
              ∫⁻ _θ : sphere (0 : Space d) 1, ENNReal.ofReal (C0 * ‖x‖ ^ (-(d : ℝ))) ∂σ :=
              mul_le_mul_right (lintegral_mono hpt) _
          _ = ENNReal.ofReal ‖x‖⁻¹ * ((σ univ)⁻¹ * σ univ) * ENNReal.ofReal (C0 * ‖x‖ ^ (-(d : ℝ))) := by
              rw [lintegral_const]; ring
          _ = ENNReal.ofReal ‖x‖⁻¹ * ENNReal.ofReal (C0 * ‖x‖ ^ (-(d : ℝ))) := by
              rw [hσ_inv_mul, mul_one]
          _ = ENNReal.ofReal (C0 * ‖x‖ ^ (-((d : ℝ) + 1))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [show -((d : ℝ) + 1) = -(d : ℝ) + (-1 : ℝ) by ring,
                Real.rpow_add hnx, Real.rpow_neg_one]
              ring
      calc F x ≤ ENNReal.ofReal (C0 * ‖x‖ ^ (-((d : ℝ) + 1))) * ENNReal.ofReal (‖x‖ ^ (-β)) :=
            mul_le_mul_left hK _
        _ = ENNReal.ofReal C0 * ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 + β))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0]
            congr 1
            rw [show -((d : ℝ) + 1 + β) = -((d : ℝ) + 1) + (-β) by ring,
              Real.rpow_add hnx]
            ring
    refine lt_of_le_of_lt hR3 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lintegral_rpow_norm_lt_top_compl_ball hd0 (by linarith) (by norm_num)

private lemma B_enn_lt_top {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    B_enn d (by omega) δ < ⊤ := by
  have hd0 : 0 < d := by omega
  have : Nontrivial (Space d) := nontrivial_space hd0
  set e0 : Space d := unitVec hd0
  have he0 : ‖e0‖ = 1 := norm_unitVec hd0
  set σ : Measure (sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  have hσ_ne0 : σ univ ≠ 0 :=
    mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (volume : Measure (Space d)))
  have hσ_lt : σ univ < ⊤ := measure_lt_top σ univ
  have hσ_inv_mul : (σ univ)⁻¹ * σ univ = 1 := ENNReal.inv_mul_cancel hσ_ne0 hσ_lt.ne
  set C0 : ℝ := ((d - 1 : ℕ) : ℝ) * 2 ^ (d + 1)
  have hC0 : 0 ≤ C0 := by positivity
  have hcover : (univ : Set (Space d)) ⊆
      ball 0 (1 / 2) ∪ ((ball 0 2 \ ball 0 (1 / 2)) ∪ (ball 0 2)ᶜ) := by
    intro y _
    by_cases h1 : y ∈ ball (0 : Space d) (1 / 2)
    · exact Or.inl h1
    · by_cases h2 : y ∈ ball (0 : Space d) 2
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr h2)
  let F : Space d → ℝ≥0∞ := fun y => KernEnn d e0 y * ENNReal.ofReal (‖y‖ ^ (-δ))
  have hsplit : B_enn d hd0 δ ≤
      (∫⁻ y in ball (0 : Space d) (1 / 2), F y ∂volume) +
      ((∫⁻ y in ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2), F y ∂volume) +
      (∫⁻ y in (ball (0 : Space d) 2)ᶜ, F y ∂volume)) := by
    calc B_enn d hd0 δ = ∫⁻ y in (univ : Set (Space d)), F y ∂volume := by
          simp [B_enn, F, e0]
      _ ≤ ∫⁻ y in ball 0 (1 / 2) ∪ ((ball 0 2 \ ball 0 (1 / 2)) ∪ (ball 0 2)ᶜ), F y ∂volume :=
          lintegral_mono_set hcover
      _ ≤ _ := (lintegral_union_le _ _ _).trans (by gcongr; exact lintegral_union_le _ _ _)
  refine lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨?_, ENNReal.add_lt_top.mpr ⟨?_, ?_⟩⟩)
  · -- Region 1: y ∈ ball 0 (1/2)
    have hR1 : ∫⁻ y in ball (0 : Space d) (1 / 2), F y ∂volume ≤
        ENNReal.ofReal C0 *
          ∫⁻ y in ball (0 : Space d) (1 / 2), ENNReal.ofReal (‖y‖ ^ (1 - δ)) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
      rw [mem_ball_zero_iff] at hy
      by_cases hy0 : y = 0
      · simp [F, KernEnn, hy0]
      · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hK : KernEnn d e0 y ≤ ENNReal.ofReal (C0 * ‖y‖) := by
          unfold KernEnn
          rw [he0, inv_one, ENNReal.ofReal_one, one_mul]
          have hpt : ∀ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal |(‖e0 - y‖ ^ (d - 1))⁻¹ - (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ≤
                ENNReal.ofReal (C0 * ‖y‖) := by
            intro θ
            refine ENNReal.ofReal_le_ofReal ?_
            have hθ : ‖(θ : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
            have hnyθ : ‖‖y‖ • (θ : Space d)‖ = ‖y‖ := by
              rw [norm_smul, Real.norm_of_nonneg hny.le, hθ, mul_one]
            have ha : (1 / 2 : ℝ) ≤ ‖e0 - y‖ := by
              have := norm_sub_norm_le e0 y
              rw [he0] at this
              linarith
            have hb : (1 / 2 : ℝ) ≤ ‖e0 - ‖y‖ • (θ : Space d)‖ := by
              have := norm_sub_norm_le e0 (‖y‖ • (θ : Space d))
              rw [he0, hnyθ] at this
              linarith
            have hdiff : |‖e0 - y‖ - ‖e0 - ‖y‖ • (θ : Space d)‖| ≤ 2 * ‖y‖ := by
              calc |‖e0 - y‖ - ‖e0 - ‖y‖ • (θ : Space d)‖|
                  ≤ ‖(e0 - y) - (e0 - ‖y‖ • (θ : Space d))‖ := abs_norm_sub_norm_le _ _
                _ = ‖‖y‖ • (θ : Space d) - y‖ := by congr 1; abel
                _ ≤ ‖‖y‖ • (θ : Space d)‖ + ‖y‖ := norm_sub_le _ _
                _ = 2 * ‖y‖ := by rw [hnyθ]; ring
            have hlip := abs_inv_pow_sub_le (n := d - 1) (m := 1 / 2) (by norm_num) ha hb
            have hpow : (((1 / 2 : ℝ) ^ (d - 1 + 1))⁻¹) = (2 : ℝ) ^ d := by
              have hdeq : d - 1 + 1 = d := by omega
              rw [hdeq, one_div, inv_pow, inv_inv]
            rw [hpow] at hlip
            calc |(‖e0 - y‖ ^ (d - 1))⁻¹ - (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹|
                ≤ ((d - 1 : ℕ) : ℝ) * |‖e0 - y‖ - ‖e0 - ‖y‖ • (θ : Space d)‖| * 2 ^ d := hlip
              _ ≤ ((d - 1 : ℕ) : ℝ) * (2 * ‖y‖) * 2 ^ d := by gcongr
              _ = C0 * ‖y‖ := by simp [C0, pow_succ]; ring
          calc (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal |(‖e0 - y‖ ^ (d - 1))⁻¹ - (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ
              ≤ (σ univ)⁻¹ * ∫⁻ _θ : sphere (0 : Space d) 1, ENNReal.ofReal (C0 * ‖y‖) ∂σ :=
                mul_le_mul_right (lintegral_mono hpt) _
            _ = ENNReal.ofReal (C0 * ‖y‖) := by
                rw [lintegral_const, ← mul_assoc, mul_comm (σ univ)⁻¹, mul_assoc,
                  hσ_inv_mul, mul_one]
        calc F y ≤ ENNReal.ofReal (C0 * ‖y‖) * ENNReal.ofReal (‖y‖ ^ (-δ)) :=
              mul_le_mul_left hK _
          _ = ENNReal.ofReal C0 * ENNReal.ofReal (‖y‖ ^ (1 - δ)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0]
              congr 1
              rw [sub_eq_add_neg, Real.rpow_add hny, Real.rpow_one]
              ring
    refine lt_of_le_of_lt hR1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    refine lintegral_rpow_norm_lt_top_ball hd0 ?_ (by norm_num)
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  · -- Region 2: y ∈ ball 0 2 \ ball 0 (1/2)
    set I3 : ℝ≥0∞ := ∫⁻ w in ball (0 : Space d) 3, ENNReal.ofReal (‖w‖ ^ (-((d - 1 : ℕ) : ℝ))) ∂volume
    have hI3_lt : I3 < ⊤ := by
      refine lintegral_rpow_norm_lt_top_ball hd0 ?_ (by norm_num)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd0, Nat.cast_one]
      linarith
    have havg_eq : ∫⁻ y in ball (0 : Space d) 2,
        ((σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
          ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) ∂volume =
        ∫⁻ y in ball (0 : Space d) 2, ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹) ∂volume := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      have hmeasL : Measurable (fun y : Space d =>
          (ball (0 : Space d) 2).indicator (fun y => (σ univ)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) y) := by
        refine Measurable.indicator ?_ measurableSet_ball
        refine measurable_const.mul ?_
        exact (show Measurable (fun p : Space d × sphere (0 : Space d) 1 =>
          ENNReal.ofReal ((‖e0 - ‖p.1‖ • (p.2 : Space d)‖ ^ (d - 1))⁻¹)) by fun_prop).lintegral_prod_right'
      have hmeasR : Measurable (fun y : Space d =>
          (ball (0 : Space d) 2).indicator
            (fun y => ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹)) y) := by
        exact (show Measurable (fun y : Space d => ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹))
          by fun_prop).indicator measurableSet_ball
      rw [lintegral_polar hd0 hmeasL, lintegral_polar hd0 hmeasR]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      congr 1
      have hconst : ∀ ω : sphere (0 : Space d) 1,
          (ball (0 : Space d) 2).indicator (fun y => (σ univ)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) (r • (ω : Space d)) =
          if r < 2 then (σ univ)⁻¹ *
            ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal ((‖e0 - r • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ
          else 0 := by
        intro ω
        have hnr : ‖r • (ω : Space d)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.out.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
        by_cases hr2 : r < 2
        · simp [hr2, hnr]
        · have hmem : r • (ω : Space d) ∉ ball (0 : Space d) 2 := by simp [hnr, hr2]
          simp [indicator_of_notMem hmem, hr2]
      simp_rw [hconst]
      by_cases hr2 : r < 2
      · simp only [if_pos hr2, lintegral_const]
        rw [mul_comm, ← mul_assoc, mul_comm (σ univ), hσ_inv_mul, one_mul]
        refine lintegral_congr fun θ => ?_
        have hnr : ‖r • (θ : Space d)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.out.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        have hmem : r • (θ : Space d) ∈ ball (0 : Space d) 2 := by simp [hnr, hr2]
        rw [indicator_of_mem hmem, norm_sub_rev]
      · simp only [if_neg hr2, lintegral_zero]
        symm
        have hzero : ∀ θ : sphere (0 : Space d) 1,
            (ball (0 : Space d) 2).indicator (fun y => ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹))
              (r • (θ : Space d)) = 0 := by
          intro θ
          have hnr : ‖r • (θ : Space d)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr.out.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
          have hmem : r • (θ : Space d) ∉ ball (0 : Space d) 2 := by simp [hnr, hr2]
          exact indicator_of_notMem hmem _
        simp_rw [hzero]
        exact lintegral_zero
    have hR2 : ∫⁻ y in ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2), F y ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ δ) * (I3 + I3) := by
      have hbound : ∀ y ∈ ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2),
          F y ≤ ENNReal.ofReal ((2 : ℝ) ^ δ) *
            (ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹) +
              (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) := by
        intro y hy
        have hylo : (1 / 2 : ℝ) ≤ ‖y‖ := by
          have := hy.2
          rw [mem_ball_zero_iff, not_lt] at this
          exact this
        have hny_inv : ‖y‖⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        have hny_delta : ‖y‖ ^ (-δ) ≤ (2 : ℝ) ^ δ := by
          rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
          exact Real.rpow_le_rpow (by positivity) hny_inv hδ0.le
        have htri : ∀ θ : sphere (0 : Space d) 1,
            ENNReal.ofReal |(‖e0 - y‖ ^ (d - 1))⁻¹ - (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ≤
              ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹) +
              ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) := by
          intro θ
          rw [norm_sub_rev e0 y, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc |(‖y - e0‖ ^ (d - 1))⁻¹ - (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹|
              ≤ |(‖y - e0‖ ^ (d - 1))⁻¹| + |(‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| := abs_sub _ _
            _ = (‖y - e0‖ ^ (d - 1))⁻¹ + (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹ := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc F y = ENNReal.ofReal (‖y‖ ^ (-δ)) *
              ((σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal |(‖e0 - y‖ ^ (d - 1))⁻¹ -
                  (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ) := by
              simp only [F, KernEnn, σ, he0, inv_one, ENNReal.ofReal_one, one_mul]; ring
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ δ) *
              ((σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                (ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹) +
                 ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹)) ∂σ) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hny_delta) (mul_le_mul_right (lintegral_mono htri) _)
          _ = ENNReal.ofReal ((2 : ℝ) ^ δ) *
              (ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹) +
                (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                  ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) := by
              rw [lintegral_add_left measurable_const, lintegral_const, mul_add]
              congr 2
              rw [← mul_assoc, mul_comm (σ univ)⁻¹, mul_assoc, hσ_inv_mul, mul_one]
      have hmeas_diff : MeasurableSet (ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2)) :=
        measurableSet_ball.diff measurableSet_ball
      calc ∫⁻ y in ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2), F y ∂volume
          ≤ ∫⁻ y in ball (0 : Space d) 2 \ ball (0 : Space d) (1 / 2),
              ENNReal.ofReal ((2 : ℝ) ^ δ) *
                (ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹) +
                  (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                    ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) ∂volume :=
            setLIntegral_mono' hmeas_diff hbound
        _ ≤ ∫⁻ y in ball (0 : Space d) 2,
              ENNReal.ofReal ((2 : ℝ) ^ δ) *
                (ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹) +
                  (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                    ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) ∂volume :=
            lintegral_mono_set sdiff_subset
        _ = ENNReal.ofReal ((2 : ℝ) ^ δ) *
              ((∫⁻ y in ball (0 : Space d) 2, ENNReal.ofReal ((‖y - e0‖ ^ (d - 1))⁻¹) ∂volume) +
               (∫⁻ y in ball (0 : Space d) 2,
                 ((σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                   ENNReal.ofReal ((‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹) ∂σ) ∂volume)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ δ) * (I3 + I3) := by
            rw [havg_eq]
            gcongr
            · exact lintegral_inv_pow_sub_ball_le hd he0
            · exact lintegral_inv_pow_sub_ball_le hd he0
    exact lt_of_le_of_lt hR2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hI3_lt, hI3_lt⟩))
  · -- Region 3: y ∈ (ball 0 2)ᶜ
    have hR3 : ∫⁻ y in (ball (0 : Space d) 2)ᶜ, F y ∂volume ≤
        ENNReal.ofReal C0 *
          ∫⁻ y in (ball (0 : Space d) 2)ᶜ, ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + δ))) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball.compl fun y hy => ?_
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
      have hny : 0 < ‖y‖ := by linarith
      have hK : KernEnn d e0 y ≤ ENNReal.ofReal (C0 * ‖y‖ ^ (-(d : ℝ))) := by
        unfold KernEnn
        rw [he0, inv_one, ENNReal.ofReal_one, one_mul]
        have hpt : ∀ θ : sphere (0 : Space d) 1,
            ENNReal.ofReal |(‖e0 - y‖ ^ (d - 1))⁻¹ - (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ≤
              ENNReal.ofReal (C0 * ‖y‖ ^ (-(d : ℝ))) := by
          intro θ
          refine ENNReal.ofReal_le_ofReal ?_
          have hθ : ‖(θ : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
          have hnyθ : ‖‖y‖ • (θ : Space d)‖ = ‖y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hny.le, hθ, mul_one]
          have ha : ‖y‖ / 2 ≤ ‖e0 - y‖ := by
            have := norm_sub_norm_le y e0
            rw [norm_sub_rev, he0] at this
            linarith
          have hb : ‖y‖ / 2 ≤ ‖e0 - ‖y‖ • (θ : Space d)‖ := by
            have := norm_sub_norm_le (‖y‖ • (θ : Space d)) e0
            rw [norm_sub_rev, he0, hnyθ] at this
            linarith
          have hdiff : |‖e0 - y‖ - ‖e0 - ‖y‖ • (θ : Space d)‖| ≤ 2 := by
            have h1 : |‖e0 - y‖ - ‖y‖| ≤ 1 := by
              have := abs_norm_sub_norm_le (y - e0) y
              rw [norm_sub_rev]
              simpa [he0] using this
            have h2 : |‖e0 - ‖y‖ • (θ : Space d)‖ - ‖y‖| ≤ 1 := by
              have h := abs_norm_sub_norm_le (‖y‖ • (θ : Space d) - e0) (‖y‖ • (θ : Space d))
              rw [sub_sub_cancel_left, norm_neg, he0, norm_sub_rev, hnyθ] at h
              exact h
            calc |‖e0 - y‖ - ‖e0 - ‖y‖ • (θ : Space d)‖|
                = |(‖e0 - y‖ - ‖y‖) - (‖e0 - ‖y‖ • (θ : Space d)‖ - ‖y‖)| := by ring_nf
              _ ≤ |‖e0 - y‖ - ‖y‖| + |‖e0 - ‖y‖ • (θ : Space d)‖ - ‖y‖| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add h1 h2
              _ = 2 := by norm_num
          have hlip := abs_inv_pow_sub_le (n := d - 1) (m := ‖y‖ / 2) (by linarith) ha hb
          have hdeq : d - 1 + 1 = d := by omega
          rw [hdeq, div_pow, inv_div] at hlip
          calc |(‖e0 - y‖ ^ (d - 1))⁻¹ - (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹|
              ≤ ((d - 1 : ℕ) : ℝ) * |‖e0 - y‖ - ‖e0 - ‖y‖ • (θ : Space d)‖| * (2 ^ d / ‖y‖ ^ d) := hlip
            _ ≤ ((d - 1 : ℕ) : ℝ) * 2 * (2 ^ d / ‖y‖ ^ d) := by gcongr
            _ = C0 * ‖y‖ ^ (-(d : ℝ)) := by
                rw [Real.rpow_neg hny.le, Real.rpow_natCast]
                simp only [C0, pow_succ]
                ring
        calc (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal |(‖e0 - y‖ ^ (d - 1))⁻¹ - (‖e0 - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ
            ≤ (σ univ)⁻¹ * ∫⁻ _θ : sphere (0 : Space d) 1, ENNReal.ofReal (C0 * ‖y‖ ^ (-(d : ℝ))) ∂σ :=
              mul_le_mul_right (lintegral_mono hpt) _
          _ = ENNReal.ofReal (C0 * ‖y‖ ^ (-(d : ℝ))) := by
              rw [lintegral_const, ← mul_assoc, mul_comm (σ univ)⁻¹, mul_assoc,
                hσ_inv_mul, mul_one]
      calc F y ≤ ENNReal.ofReal (C0 * ‖y‖ ^ (-(d : ℝ))) * ENNReal.ofReal (‖y‖ ^ (-δ)) :=
            mul_le_mul_left hK _
        _ = ENNReal.ofReal C0 * ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + δ))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0]
            congr 1
            rw [show -((d : ℝ) + δ) = -(d : ℝ) + (-δ) by ring, Real.rpow_add hny]
            ring
    refine lt_of_le_of_lt hR3 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lintegral_rpow_norm_lt_top_compl_ball hd0 (by linarith) (by norm_num)

/-! ### Section 3: Heat-Kernel Riesz Representation -/

private def heatKernel (d : ℕ) (t : ℝ) (z : Space d) : ℝ :=
  t ^ (-(d : ℝ) / 2) * Real.exp (-Real.pi * ‖z‖ ^ 2 / t)

private def heatSphAvg (d : ℕ) (t : ℝ) (x : Space d) (r : ℝ) : ℝ :=
  ((volume : Measure (Space d)).toSphere.real univ)⁻¹ *
    ∫ θ : sphere (0 : Space d) 1, heatKernel d t (x - r • (θ : Space d))
      ∂(volume : Measure (Space d)).toSphere

private lemma integrable_rexp_neg_mul_sq_norm {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : Space d => Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hc := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space d)
    (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  refine hc.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma continuous_absNabla {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    Continuous (absNabla u) := by
  have hh := integrable_symbol_mul_fourier u
  change Continuous (𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ))
  have heq : 𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) =
      fun y => 𝓕 (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) (-y) := by
    ext y; exact Real.fourierInv_eq_fourier_neg _ y
  rw [heq]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hh).comp
    continuous_neg

private lemma norm_absNabla_le {d : ℕ} (u : SchwartzMap (Space d) ℂ) (y : Space d) :
    ‖absNabla u y‖ ≤ ∫ ξ : Space d, ‖(2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ‖ ∂volume := by
  change ‖𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) y‖ ≤ _
  rw [Real.fourierInv_eq]
  calc ‖∫ ξ : Space d, Real.fourierChar ⟪ξ, y⟫ •
        ((2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) ∂volume‖
      ≤ ∫ ξ : Space d, ‖Real.fourierChar ⟪ξ, y⟫ •
          ((2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ : Space d, ‖(2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ‖ ∂volume := by
        simp_rw [norm_fourierChar_smul]

private def cRiesz (d : ℕ) : ℝ :=
  Real.pi ^ (-(((d : ℝ) - 1) / 2)) *
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((((d : ℝ) - 1) / 2) - 1)

private lemma cRiesz_nonneg (d : ℕ) : 0 ≤ cRiesz d := by
  unfold cRiesz
  refine mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.out.le _)

private lemma freq_t_integral {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t) = Real.sqrt (Real.pi / a) := by
  have himg : (fun s : ℝ => s ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; positivity
    · intro ht
      exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
  have hinj : InjOn (fun s : ℝ => s ^ 2) (Ioi (0 : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ h
    have h1 : 0 ≤ s₁ := hs₁.out.le
    have h2 : 0 ≤ s₂ := hs₂.out.le
    nlinarith
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * s) (Ioi 0) s := by
    intro s _
    simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t))
  rw [himg] at hsub
  rw [hsub]
  have hsimp : ∫ s in Ioi (0 : ℝ), |2 * s| • ((s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-a * s ^ 2)) =
      2 * ∫ s in Ioi (0 : ℝ), Real.exp (-a * s ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hspos : 0 < s := hs
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    have hpow : (s ^ 2) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hspos.le]
      norm_num
      exact Real.rpow_neg_one s
    rw [hpow]
    field_simp [hspos.ne']
  rw [hsimp]
  have hgauss := integral_gaussian a
  have heven : ∫ s : ℝ, Real.exp (-a * s ^ 2) = 2 * ∫ s in Ioi (0 : ℝ), Real.exp (-a * s ^ 2) := by
    have hint : Integrable (fun s : ℝ => Real.exp (-a * s ^ 2)) volume := integrable_exp_neg_mul_sq ha
    have hsplit : ∫ s : ℝ, Real.exp (-a * s ^ 2) =
        (∫ s in Iic (0 : ℝ), Real.exp (-a * s ^ 2)) + ∫ s in Ioi (0 : ℝ), Real.exp (-a * s ^ 2) :=
      (integral_add_compl measurableSet_Iic hint).symm.trans (by rw [compl_Iic])
    have hneg : ∫ s in Iic (0 : ℝ), Real.exp (-a * s ^ 2) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-a * s ^ 2) := by
      have h1 := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun s : ℝ => Real.exp (-a * s ^ 2))
      simpa using h1.symm
    linarith
  linarith

private lemma heat_t_integral {d : ℕ} (hd : 3 ≤ d) {z : Space d} (hz : z ≠ 0) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * heatKernel d t z) (Ioi 0) volume ∧
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * heatKernel d t z =
      cRiesz d * (‖z‖ ^ (d - 1))⁻¹ := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set a : ℝ := Real.pi * ‖z‖ ^ 2
  have ha : 0 < a := by positivity
  have hs : 0 < ((d : ℝ) - 1) / 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hGamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((((d : ℝ) - 1) / 2) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hs
  have himg : (fun u : ℝ => a / u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro ht
      exact ⟨a / t, by positivity, by field_simp [ht.ne']⟩
  have hinj : InjOn (fun u : ℝ => a / u) (Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h
    have h1 : u₁ ≠ 0 := hu₁.out.ne'
    have h2 : u₂ ≠ 0 := hu₂.out.ne'
    have : a * u₂ = a * u₁ := by
      have := (div_eq_div_iff h1 h2).mp h
      exact this
    exact (mul_left_cancel₀ ha.ne' this).symm
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => a / u) (-a / u ^ 2) (Ioi 0) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => a * u⁻¹) (a * (-(u ^ 2)⁻¹)) u :=
      (hasDerivAt_inv hu.out.ne').const_mul a
    have heq : (fun u : ℝ => a / u) = (fun u : ℝ => a * u⁻¹) := by ext; rw [div_eq_mul_inv]
    rw [heq]
    have hval : a * -(u ^ 2)⁻¹ = -a / u ^ 2 := by ring
    rw [← hval]
    exact h1.hasDerivWithinAt
  have hpoint : ∀ u ∈ Ioi (0 : ℝ),
      |-a / u ^ 2| • ((a / u) ^ (-(1 / 2 : ℝ)) * heatKernel d (a / u) z) =
      (a ^ (-(((d : ℝ) - 1) / 2))) * (Real.exp (-u) * u ^ ((((d : ℝ) - 1) / 2) - 1)) := by
    intro u hu
    have hu0 : 0 < u := hu
    simp only [heatKernel, smul_eq_mul, abs_div, abs_neg, abs_of_pos ha, abs_of_pos (sq_pos_of_pos hu0)]
    have hexp_eq : -Real.pi * ‖z‖ ^ 2 / (a / u) = -u := by
      simp only [a]
      field_simp [ha.ne', hu0.ne', Real.pi_ne_zero, hnz.ne']
    rw [hexp_eq]
    have hpow_a : (a / u) ^ (-(1 / 2 : ℝ)) * (a / u) ^ (-(d : ℝ) / 2) =
        (a / u) ^ (-(((d : ℝ) + 1) / 2)) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    have hmul_assoc : a / u ^ 2 * ((a / u) ^ (-(1 / 2 : ℝ)) * ((a / u) ^ (-(d : ℝ) / 2) * Real.exp (-u))) =
        a / u ^ 2 * (a / u) ^ (-(((d : ℝ) + 1) / 2)) * Real.exp (-u) := by
      rw [← mul_assoc ((a / u) ^ (-(1 / 2 : ℝ))), hpow_a]; ring
    rw [hmul_assoc, Real.div_rpow ha.le hu0.le]
    have ha_comb : a * a ^ (-(((d : ℝ) + 1) / 2)) = a ^ (-(((d : ℝ) - 1) / 2)) := by
      calc a * a ^ (-(((d : ℝ) + 1) / 2))
          = a ^ (1 : ℝ) * a ^ (-(((d : ℝ) + 1) / 2)) := by rw [Real.rpow_one]
        _ = a ^ (1 + -(((d : ℝ) + 1) / 2)) := (Real.rpow_add ha _ _).symm
        _ = a ^ (-(((d : ℝ) - 1) / 2)) := by congr 1; ring
    have hu_comb : (u ^ 2 * u ^ (-(((d : ℝ) + 1) / 2)))⁻¹ = u ^ ((((d : ℝ) - 1) / 2) - 1) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu0, ← Real.rpow_neg hu0.le]
      congr 1
      norm_num
      ring
    calc a / u ^ 2 * (a ^ (-(((d : ℝ) + 1) / 2)) / u ^ (-(((d : ℝ) + 1) / 2))) * Real.exp (-u)
        = (a * a ^ (-(((d : ℝ) + 1) / 2))) * (u ^ 2 * u ^ (-(((d : ℝ) + 1) / 2)))⁻¹ * Real.exp (-u) := by
          field_simp [hu0.ne', (Real.rpow_pos_of_pos hu0 _).ne']
      _ = a ^ (-(((d : ℝ) - 1) / 2)) * (Real.exp (-u) * u ^ ((((d : ℝ) - 1) / 2) - 1)) := by
          rw [ha_comb, hu_comb]; ring
  have ha_pow : a ^ (-(((d : ℝ) - 1) / 2)) =
      Real.pi ^ (-(((d : ℝ) - 1) / 2)) * (‖z‖ ^ (d - 1))⁻¹ := by
    simp only [a]
    rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖z‖)]
    congr 1
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnz.le]
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hexp : ((2 : ℕ) : ℝ) * -(((d : ℝ) - 1) / 2) = -((d - 1 : ℕ) : ℝ) := by
      rw [hcast]; push_cast; ring
    rw [hexp, Real.rpow_neg hnz.le, Real.rpow_natCast]
  constructor
  · have hint_u : IntegrableOn (fun u : ℝ => |-a / u ^ 2| •
        ((a / u) ^ (-(1 / 2 : ℝ)) * heatKernel d (a / u) z)) (Ioi 0) volume := by
      have hmul : IntegrableOn (fun u : ℝ => a ^ (-(((d : ℝ) - 1) / 2)) *
          (Real.exp (-u) * u ^ ((((d : ℝ) - 1) / 2) - 1))) (Ioi 0) volume :=
        hGamma.const_mul (a ^ (-(((d : ℝ) - 1) / 2)))
      exact hmul.congr_fun (fun u hu => (hpoint u hu).symm) measurableSet_Ioi
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (g := fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * heatKernel d t z)
    rw [himg] at hiff
    exact hiff.mpr hint_u
  · have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * heatKernel d t z)
    rw [himg] at hsub
    rw [hsub, setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul, ha_pow]
    simp only [cRiesz]
    ring

private lemma lintegral_heatKernel_abs_sub {d : ℕ} (hd : 3 ≤ d) {z₁ z₂ : Space d}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * |heatKernel d t z₁ - heatKernel d t z₂|) =
      ENNReal.ofReal (cRiesz d) *
        ENNReal.ofReal |(‖z₁‖ ^ (d - 1))⁻¹ - (‖z₂‖ ^ (d - 1))⁻¹| := by
  have h1 := heat_t_integral hd hz₁
  have h2 := heat_t_integral hd hz₂
  have hle_or : ‖z₁‖ ≤ ‖z₂‖ ∨ ‖z₂‖ ≤ ‖z₁‖ := le_total _ _
  rcases hle_or with hle | hle
  · have hsign : ∀ t ∈ Ioi (0 : ℝ), heatKernel d t z₂ ≤ heatKernel d t z₁ := by
      intro t ht
      have ht0 : 0 < t := ht
      unfold heatKernel
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht0.le _)
      have hsq : ‖z₁‖ ^ 2 ≤ ‖z₂‖ ^ 2 := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      have hpi : Real.pi * ‖z₁‖ ^ 2 ≤ Real.pi * ‖z₂‖ ^ 2 := by nlinarith [Real.pi_pos]
      exact div_le_div_of_nonneg_right (by linarith) ht0.le
    have hpow_le : (‖z₂‖ ^ (d - 1))⁻¹ ≤ (‖z₁‖ ^ (d - 1))⁻¹ :=
      inv_anti₀ (pow_pos (norm_pos_iff.mpr hz₁) _) (pow_le_pow_left₀ (norm_nonneg _) hle _)
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        t ^ (-(1 / 2 : ℝ)) * |heatKernel d t z₁ - heatKernel d t z₂| =
        t ^ (-(1 / 2 : ℝ)) * heatKernel d t z₁ - t ^ (-(1 / 2 : ℝ)) * heatKernel d t z₂ := by
      intro t ht
      rw [abs_of_nonneg (sub_nonneg.mpr (hsign t ht)), mul_sub]
    have hint : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * |heatKernel d t z₁ - heatKernel d t z₂|)
        (Ioi 0) volume :=
      (h1.1.sub h2.1).congr_fun (fun t ht => (hcongr t ht).symm) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.rpow_nonneg ht.out.le _) (abs_nonneg _)),
      setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub h1.1 h2.1, h1.2, h2.2,
      ← mul_sub, ← ENNReal.ofReal_mul (cRiesz_nonneg d), abs_of_nonneg (sub_nonneg.mpr hpow_le)]
  · have hsign : ∀ t ∈ Ioi (0 : ℝ), heatKernel d t z₁ ≤ heatKernel d t z₂ := by
      intro t ht
      have ht0 : 0 < t := ht
      unfold heatKernel
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht0.le _)
      have hsq : ‖z₂‖ ^ 2 ≤ ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      have hpi : Real.pi * ‖z₂‖ ^ 2 ≤ Real.pi * ‖z₁‖ ^ 2 := by nlinarith [Real.pi_pos]
      exact div_le_div_of_nonneg_right (by linarith) ht0.le
    have hpow_le : (‖z₁‖ ^ (d - 1))⁻¹ ≤ (‖z₂‖ ^ (d - 1))⁻¹ :=
      inv_anti₀ (pow_pos (norm_pos_iff.mpr hz₂) _) (pow_le_pow_left₀ (norm_nonneg _) hle _)
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        t ^ (-(1 / 2 : ℝ)) * |heatKernel d t z₁ - heatKernel d t z₂| =
        t ^ (-(1 / 2 : ℝ)) * heatKernel d t z₂ - t ^ (-(1 / 2 : ℝ)) * heatKernel d t z₁ := by
      intro t ht
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsign t ht)), mul_sub]
    have hint : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * |heatKernel d t z₁ - heatKernel d t z₂|)
        (Ioi 0) volume :=
      (h2.1.sub h1.1).congr_fun (fun t ht => (hcongr t ht).symm) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.rpow_nonneg ht.out.le _) (abs_nonneg _)),
      setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub h2.1 h1.1, h1.2, h2.2,
      ← mul_sub, ← ENNReal.ofReal_mul (cRiesz_nonneg d), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hpow_le)]

private lemma integrable_heatKernel {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Space d) :
    Integrable (fun y : Space d => heatKernel d t (x - y)) volume := by
  have hb : 0 < Real.pi / t := by positivity
  have h0 : Integrable (fun z : Space d => Real.exp (-(Real.pi / t) * ‖z‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm hb
  have h1 : Integrable (fun z : Space d => heatKernel d t z) volume := by
    have heq : (fun z : Space d => heatKernel d t z) =
        fun z => t ^ (-(d : ℝ) / 2) * Real.exp (-(Real.pi / t) * ‖z‖ ^ 2) := by
      ext z
      simp only [heatKernel]
      congr 2
      ring
    rw [heq]
    exact h0.const_mul _
  exact h1.comp_sub_left x

private lemma heat_conv_fourier {d : ℕ} {t : ℝ} (ht : 0 < t)
    {h : Space d → ℂ} (hh : Integrable h volume) (x : Space d) :
    ∫ y : Space d, heatKernel d t (x - y) • (𝓕⁻ h y) ∂volume =
      ∫ ξ : Space d, Real.fourierChar ⟪ξ, x⟫ •
        (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) • h ξ) ∂volume := by
  have hGint : Integrable (fun y : Space d => heatKernel d t (x - y)) volume :=
    integrable_heatKernel ht x
  simp only [Real.fourierInv_eq]
  have hpull : ∀ y : Space d,
      heatKernel d t (x - y) • ∫ ξ : Space d, Real.fourierChar ⟪ξ, y⟫ • h ξ ∂volume =
      ∫ ξ : Space d, heatKernel d t (x - y) • (Real.fourierChar ⟪ξ, y⟫ • h ξ) ∂volume :=
    fun y => (integral_smul _ _).symm
  simp_rw [hpull]
  let F : Space d → Space d → ℂ := fun y ξ =>
    heatKernel d t (x - y) • (Real.fourierChar ⟪ξ, y⟫ • h ξ)
  have hint_prod : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hdom : Integrable (fun p : Space d × Space d =>
        |heatKernel d t (x - p.1)| * ‖h p.2‖) (volume.prod volume) :=
      hGint.norm.mul_prod hh.norm
    refine Integrable.mono' hdom ?_ ?_
    · have h1 : Continuous (fun p : Space d × Space d => heatKernel d t (x - p.1)) := by
        unfold heatKernel; fun_prop
      have h2 : Continuous (fun p : Space d × Space d => (Real.fourierChar ⟪p.2, p.1⟫ : ℂ)) := by
        fun_prop
      have heq : Function.uncurry F = fun p : Space d × Space d =>
          heatKernel d t (x - p.1) • ((Real.fourierChar ⟪p.2, p.1⟫ : ℂ) * h p.2) := by
        ext ⟨y, ξ⟩; simp [F, Circle.smul_def]
      rw [heq]
      exact h1.aestronglyMeasurable.smul (h2.aestronglyMeasurable.mul hh.1.comp_snd)
    · filter_upwards with ⟨y, ξ⟩
      simp only [Function.uncurry_apply_pair, F, norm_smul, Real.norm_eq_abs, norm_fourierChar_smul,
        le_refl]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hinner : ∫ y : Space d, F y ξ ∂volume =
      (∫ y : Space d, (heatKernel d t (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫ : ℂ) ∂volume) * h ξ := by
    rw [← integral_mul_const]
    congr 1
    ext y
    simp only [F, Circle.smul_def, Complex.real_smul, smul_eq_mul, mul_assoc]
  dsimp only
  rw [hinner]
  have hgauss_int : ∫ y : Space d, (heatKernel d t (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫ : ℂ) ∂volume =
      (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ) := by
    rw [← integral_add_left_eq_self _ x]
    have heq : (fun v : Space d =>
        (heatKernel d t (x - (x + v)) : ℂ) * (Real.fourierChar ⟪ξ, x + v⟫ : ℂ)) =
        fun v => ((Real.fourierChar ⟪ξ, x⟫ : ℂ) * ((t ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
          (Real.fourierChar (-⟪v, -ξ⟫) • Complex.exp (-((Real.pi / t : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
      ext v
      have hchar_add : (Real.fourierChar ⟪ξ, x + v⟫ : ℂ) =
          (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (Real.fourierChar ⟪ξ, v⟫ : ℂ) := by
        rw [inner_add_right, AddChar.map_add_eq_mul, Circle.coe_mul]
      rw [hchar_add]
      simp only [heatKernel, sub_add_cancel_left, norm_neg, Circle.smul_def, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_exp, inner_neg_right, neg_neg, real_inner_comm v ξ]
      have harg : ((-Real.pi * ‖v‖ ^ 2 / t : ℝ) : ℂ) = -((Real.pi / t : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 := by
        push_cast; ring
      rw [harg]
      ring
    rw [heq, integral_const_mul]
    have hfg := fourier_gaussian_innerProductSpace (V := Space d)
      (b := ((Real.pi / t : ℝ) : ℂ)) (by simp; positivity) (-ξ)
    rw [Real.fourier_eq] at hfg
    rw [hfg, finrank_space, norm_neg]
    have hpow : (((Real.pi : ℂ) / ((Real.pi / t : ℝ) : ℂ)) ^ ((d : ℂ) / 2)) =
        ((t ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / ((Real.pi / t : ℝ) : ℂ) = (t : ℂ) := by
        push_cast
        field_simp [Real.pi_ne_zero, ht.ne']
      rw [hdiv, Complex.ofReal_cpow ht.le]
      push_cast
      rfl
    rw [hpow]
    have hcancel : ((t ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((t ^ ((d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht,
        show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    have hexp_eq : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((Real.pi / t : ℝ) : ℂ) =
        ((-Real.pi * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [Real.pi_ne_zero, ht.ne']
    rw [hexp_eq, ← Complex.ofReal_exp]
    calc ((Real.fourierChar ⟪ξ, x⟫ : ℂ) * ((t ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
          (((t ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ))
        = (Real.fourierChar ⟪ξ, x⟫ : ℂ) *
          (((t ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((t ^ ((d : ℝ) / 2) : ℝ) : ℂ)) *
          (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ) := by ring
      _ = (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ) := by
          rw [hcancel, mul_one]
  rw [hgauss_int]
  simp [Circle.smul_def, Complex.real_smul, mul_assoc]

private lemma integrable_heatSphAvg_smul_absNabla {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (u : SchwartzMap (Space d) ℂ) (x : Space d) :
    Integrable (fun y : Space d => heatSphAvg d t x ‖y‖ • absNabla u y) volume := by
  have : Nontrivial (Space d) := nontrivial_space hd
  set σ : Measure (sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  have hσ_ne0 : σ univ ≠ 0 :=
    mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (volume : Measure (Space d)))
  have hσ_pos : 0 < σ.real univ := ENNReal.toReal_pos hσ_ne0 (measure_lt_top σ univ).ne
  set M : ℝ := ∫ ξ : Space d, ‖(2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ‖ ∂volume
  have hf_bdd : ∀ y : Space d, ‖absNabla u y‖ ≤ M := norm_absNabla_le u
  have hf_cont : Continuous (absNabla u) := continuous_absNabla u
  have havg_bound : ∀ y : Space d,
      |heatSphAvg d t x ‖y‖| ≤
        (t ^ (-(d : ℝ) / 2) * Real.exp (Real.pi * ‖x‖ ^ 2 / t)) *
          Real.exp (-(Real.pi / (2 * t)) * ‖y‖ ^ 2) := by
    intro y
    set B : ℝ := (t ^ (-(d : ℝ) / 2) * Real.exp (Real.pi * ‖x‖ ^ 2 / t)) *
      Real.exp (-(Real.pi / (2 * t)) * ‖y‖ ^ 2)
    have hpt : ∀ θ : sphere (0 : Space d) 1,
        0 ≤ heatKernel d t (x - ‖y‖ • (θ : Space d)) ∧
        heatKernel d t (x - ‖y‖ • (θ : Space d)) ≤ B := by
      intro θ
      have hθ : ‖(θ : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hnyθ : ‖‖y‖ • (θ : Space d)‖ = ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg y), hθ, mul_one]
      constructor
      · unfold heatKernel; positivity
      · unfold heatKernel
        simp only [B]
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht.le _)
        have htri : ‖y‖ ≤ ‖x - ‖y‖ • (θ : Space d)‖ + ‖x‖ := by
          calc ‖y‖ = ‖‖y‖ • (θ : Space d)‖ := hnyθ.symm
            _ = ‖(‖y‖ • (θ : Space d) - x) + x‖ := by abel_nf
            _ ≤ ‖‖y‖ • (θ : Space d) - x‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x - ‖y‖ • (θ : Space d)‖ + ‖x‖ := by rw [norm_sub_rev]
        have hsq : ‖y‖ ^ 2 / 2 - ‖x‖ ^ 2 ≤ ‖x - ‖y‖ • (θ : Space d)‖ ^ 2 := by
          have h1 : ‖y‖ ^ 2 ≤ (‖x - ‖y‖ • (θ : Space d)‖ + ‖x‖) ^ 2 := by
            nlinarith [norm_nonneg y, norm_nonneg (x - ‖y‖ • (θ : Space d)), norm_nonneg x]
          nlinarith [sq_nonneg (‖x - ‖y‖ • (θ : Space d)‖ - ‖x‖)]
        have hmul : Real.pi / t * (‖y‖ ^ 2 / 2 - ‖x‖ ^ 2) ≤
            Real.pi / t * ‖x - ‖y‖ • (θ : Space d)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have hl1 : -Real.pi * ‖x - ‖y‖ • (θ : Space d)‖ ^ 2 / t =
            -(Real.pi / t * ‖x - ‖y‖ • (θ : Space d)‖ ^ 2) := by ring
        have hr1 : Real.pi * ‖x‖ ^ 2 / t + -(Real.pi / (2 * t)) * ‖y‖ ^ 2 =
            -(Real.pi / t * (‖y‖ ^ 2 / 2 - ‖x‖ ^ 2)) := by ring
        linarith
    have hnonneg : 0 ≤ heatSphAvg d t x ‖y‖ := by
      unfold heatSphAvg
      exact mul_nonneg (inv_nonneg.mpr hσ_pos.le) (integral_nonneg fun θ => (hpt θ).1)
    rw [abs_of_nonneg hnonneg]
    have hcont_θ : Continuous (fun θ : sphere (0 : Space d) 1 =>
        heatKernel d t (x - ‖y‖ • (θ : Space d))) := by
      unfold heatKernel; fun_prop
    have hint_θ : Integrable (fun θ : sphere (0 : Space d) 1 =>
        heatKernel d t (x - ‖y‖ • (θ : Space d))) σ :=
      hcont_θ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle_int : ∫ θ : sphere (0 : Space d) 1, heatKernel d t (x - ‖y‖ • (θ : Space d)) ∂σ ≤
        σ.real univ * B := by
      calc ∫ θ : sphere (0 : Space d) 1, heatKernel d t (x - ‖y‖ • (θ : Space d)) ∂σ
          ≤ ∫ _θ : sphere (0 : Space d) 1, B ∂σ :=
            integral_mono hint_θ (integrable_const B) fun θ => (hpt θ).2
        _ = σ.real univ * B := by simp [smul_eq_mul]
    unfold heatSphAvg
    calc (σ.real univ)⁻¹ *
          ∫ θ : sphere (0 : Space d) 1, heatKernel d t (x - ‖y‖ • (θ : Space d)) ∂σ
        ≤ (σ.real univ)⁻¹ * (σ.real univ * B) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hσ_pos.le)
      _ = B := by field_simp [hσ_pos.ne']
  have havg_cont : Continuous (fun r : ℝ => heatSphAvg d t x r) := by
    unfold heatSphAvg
    refine continuous_const.mul ?_
    refine continuous_of_dominated (bound := fun _ => t ^ (-(d : ℝ) / 2)) ?_ ?_ (integrable_const _) ?_
    · intro r
      exact (show Continuous (fun θ : sphere (0 : Space d) 1 =>
        heatKernel d t (x - r • (θ : Space d))) by unfold heatKernel; fun_prop).aestronglyMeasurable
    · intro r
      filter_upwards with θ
      unfold heatKernel
      rw [Real.norm_of_nonneg (by positivity)]
      calc t ^ (-(d : ℝ) / 2) * Real.exp (-Real.pi * ‖x - r • (θ : Space d)‖ ^ 2 / t)
          ≤ t ^ (-(d : ℝ) / 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
            rw [Real.exp_le_one_iff]
            have hpos : 0 ≤ Real.pi * ‖x - r • (θ : Space d)‖ ^ 2 / t := by positivity
            have hneg_eq : -Real.pi * ‖x - r • (θ : Space d)‖ ^ 2 / t =
                -(Real.pi * ‖x - r • (θ : Space d)‖ ^ 2 / t) := by ring
            linarith
        _ = t ^ (-(d : ℝ) / 2) := mul_one _
    · filter_upwards with θ
      unfold heatKernel; fun_prop
  have hgauss : Integrable (fun y : Space d => Real.exp (-(Real.pi / (2 * t)) * ‖y‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm (by positivity)
  refine Integrable.mono' (hgauss.const_mul
      ((t ^ (-(d : ℝ) / 2) * Real.exp (Real.pi * ‖x‖ ^ 2 / t)) * M)) ?_ ?_
  · exact ((havg_cont.comp continuous_norm).smul hf_cont).aestronglyMeasurable
  · filter_upwards with y
    rw [norm_smul, Real.norm_eq_abs]
    calc |heatSphAvg d t x ‖y‖| * ‖absNabla u y‖
        ≤ ((t ^ (-(d : ℝ) / 2) * Real.exp (Real.pi * ‖x‖ ^ 2 / t)) *
            Real.exp (-(Real.pi / (2 * t)) * ‖y‖ ^ 2)) * M :=
          mul_le_mul (havg_bound y) (hf_bdd y) (norm_nonneg _) (by positivity)
      _ = (t ^ (-(d : ℝ) / 2) * Real.exp (Real.pi * ‖x‖ ^ 2 / t)) * M *
            Real.exp (-(Real.pi / (2 * t)) * ‖y‖ ^ 2) := by ring

private lemma heat_sphAvg_mul_absNabla_integral_zero {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (u : SchwartzMap (Space d) ℂ) (hu : ZeroSphericalMean u) (x : Space d) :
    ∫ y : Space d, heatSphAvg d t x ‖y‖ • absNabla u y ∂volume = 0 := by
  have hint := integrable_heatSphAvg_smul_absNabla hd ht u x
  simpa only [Complex.real_smul] using
    integral_radial_mul_eq_zero hd (w := fun r : ℝ => (heatSphAvg d t x r : ℂ))
      (sphere_mean_absNabla_zero hd u hu) (by simpa only [Complex.real_smul] using hint)

private lemma u_eq_heat_riesz {d : ℕ} (hd : 3 ≤ d)
    (u : SchwartzMap (Space d) ℂ) (hu : ZeroSphericalMean u) (x : Space d) :
    u x = (2 * Real.pi)⁻¹ •
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) •
        ∫ y : Space d, (heatKernel d t (x - y) - heatSphAvg d t x ‖y‖) • absNabla u y ∂volume := by
  have hd0 : 0 < d := by omega
  set h : Space d → ℂ := fun ξ => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ
  have hh : Integrable h volume := integrable_symbol_mul_fourier u
  have hinner_eq : ∀ t ∈ Ioi (0 : ℝ),
      ∫ y : Space d, (heatKernel d t (x - y) - heatSphAvg d t x ‖y‖) • absNabla u y ∂volume =
      ∫ ξ : Space d, Real.fourierChar ⟪ξ, x⟫ •
        (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) • h ξ) ∂volume := by
    intro t ht
    have h1 : Integrable (fun y : Space d => heatKernel d t (x - y) • absNabla u y) volume := by
      have hGint := integrable_heatKernel ht x
      set M : ℝ := ∫ ξ : Space d, ‖h ξ‖ ∂volume
      refine Integrable.mono' (hGint.norm.const_mul M) ?_ ?_
      · exact ((show Continuous (fun y : Space d => heatKernel d t (x - y)) by
          unfold heatKernel; fun_prop).smul (continuous_absNabla u)).aestronglyMeasurable
      · filter_upwards with y
        rw [norm_smul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (norm_absNabla_le u y) (norm_nonneg _)
    have h2 : Integrable (fun y : Space d => heatSphAvg d t x ‖y‖ • absNabla u y) volume :=
      integrable_heatSphAvg_smul_absNabla hd0 ht u x
    simp_rw [sub_smul]
    rw [integral_sub h1 h2, heat_sphAvg_mul_absNabla_integral_zero hd0 ht u hu x, sub_zero]
    exact heat_conv_fourier ht hh x
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hinner_eq t ht]]
  have hpull : ∀ t : ℝ,
      t ^ (-(1 / 2 : ℝ)) •
        ∫ ξ : Space d, Real.fourierChar ⟪ξ, x⟫ •
          (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) • h ξ) ∂volume =
      ∫ ξ : Space d,
        t ^ (-(1 / 2 : ℝ)) • (Real.fourierChar ⟪ξ, x⟫ •
          (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) • h ξ)) ∂volume :=
    fun t => (integral_smul _ _).symm
  simp_rw [hpull]
  let Gf : ℝ → Space d → ℂ := fun t ξ =>
    t ^ (-(1 / 2 : ℝ)) • (Real.fourierChar ⟪ξ, x⟫ •
      (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) • h ξ))
  have hGf_int : Integrable (Function.uncurry Gf)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hFu : Integrable (𝓕 (u : Space d → ℂ)) volume := (𝓕 u).integrable
    have hmeas : AEStronglyMeasurable (Function.uncurry Gf)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have h1 : Measurable (fun p : ℝ × Space d => p.1 ^ (-(1 / 2 : ℝ))) :=
        measurable_fst.pow_const _
      have h2 : Continuous (fun p : ℝ × Space d => (Real.fourierChar ⟪p.2, x⟫ : ℂ)) := by fun_prop
      have h3 : Continuous (fun p : ℝ × Space d => Real.exp (-Real.pi * p.1 * ‖p.2‖ ^ 2)) := by fun_prop
      have h4 : Continuous (fun p : ℝ × Space d => h p.2) := by
        have hFu_c : Continuous (𝓕 (u : Space d → ℂ)) := (𝓕 u).continuous
        exact ((continuous_const.mul continuous_norm).smul hFu_c).comp continuous_snd
      have heq : Function.uncurry Gf = fun p : ℝ × Space d =>
          p.1 ^ (-(1 / 2 : ℝ)) • ((Real.fourierChar ⟪p.2, x⟫ : ℂ) *
            (Real.exp (-Real.pi * p.1 * ‖p.2‖ ^ 2) • h p.2)) := by
        ext ⟨t, ξ⟩; simp [Gf, Circle.smul_def]
      rw [heq]
      exact h1.aestronglyMeasurable.smul
        (h2.aestronglyMeasurable.mul (h3.aestronglyMeasurable.smul h4.aestronglyMeasurable))
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards with ξ
      by_cases hξ : ξ = 0
      · simp [Gf, h, hξ]
      · have ha : 0 < Real.pi * ‖ξ‖ ^ 2 := by positivity
        have hint_t : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t))
            (Ioi 0) volume := by
          have himg : (fun s : ℝ => s ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
            ext t; simp only [mem_image, mem_Ioi]
            exact ⟨fun ⟨s, hs, h⟩ => h ▸ sq_pos_of_pos hs,
              fun ht => ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩⟩
          have hinj : InjOn (fun s : ℝ => s ^ 2) (Ioi (0 : ℝ)) := fun s₁ hs₁ s₂ hs₂ h => by
            nlinarith [hs₁.out, hs₂.out]
          have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * s) (Ioi 0) s :=
            fun s _ => by simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt
          have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
            (g := fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t))
          rw [himg] at hiff
          refine hiff.mpr ?_
          have hmul2 : IntegrableOn (fun s : ℝ => 2 * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * s ^ 2))
              (Ioi 0) volume := (integrable_exp_neg_mul_sq ha).integrableOn.const_mul 2
          refine hmul2.congr_fun (fun s hs => ?_) measurableSet_Ioi
          have hs0 : 0 < s := hs
          dsimp only
          rw [smul_eq_mul, abs_of_pos (by positivity)]
          have hpow : (s ^ 2) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
            rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le]
            norm_num
            exact Real.rpow_neg_one s
          rw [hpow]
          field_simp [hs0.ne']
        refine Integrable.mono' (hint_t.norm.mul_const ‖h ξ‖) ?_ ?_
        · have heq : (fun t : ℝ => Function.uncurry Gf (t, ξ)) = fun t =>
              t ^ (-(1 / 2 : ℝ)) • ((Real.fourierChar ⟪ξ, x⟫ : ℂ) *
                (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) • h ξ)) := by
            ext t; simp [Gf, Circle.smul_def]
          rw [heq]
          exact (measurable_id.pow_const _).aestronglyMeasurable.smul
            (continuous_const.aestronglyMeasurable.mul
              ((show Continuous (fun t : ℝ => Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) by fun_prop
                ).aestronglyMeasurable.smul aestronglyMeasurable_const))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          dsimp only [Function.uncurry_apply_pair]
          have hle : ‖Gf t ξ‖ =
              (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t)) * ‖h ξ‖ := by
            simp only [Gf, norm_smul, norm_fourierChar_smul,
              Real.norm_of_nonneg (Real.rpow_nonneg ht.out.le _),
              Real.norm_of_nonneg (Real.exp_pos _).le]
            rw [show -Real.pi * t * ‖ξ‖ ^ 2 = -(Real.pi * ‖ξ‖ ^ 2) * t by ring, mul_assoc]
          rw [hle, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.out.le _) (Real.exp_pos _).le)]
    · refine (hFu.norm.const_mul (2 * Real.pi)).congr ?_
      have : Nontrivial (Space d) := nontrivial_space hd0
      have hne : ∀ᵐ ξ : Space d ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with ξ hξ
      have hnx : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hnorm_eq : ∀ t ∈ Ioi (0 : ℝ),
          ‖Function.uncurry Gf (t, ξ)‖ =
            (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t)) * ‖h ξ‖ := by
        intro t ht
        simp only [Function.uncurry_apply_pair, Gf, norm_smul, norm_fourierChar_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg ht.out.le _),
          Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [show -Real.pi * t * ‖ξ‖ ^ 2 = -(Real.pi * ‖ξ‖ ^ 2) * t by ring, mul_assoc]
      rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_mul_const,
        freq_t_integral (by positivity)]
      have hsqrt : Real.sqrt (Real.pi / (Real.pi * ‖ξ‖ ^ 2)) = ‖ξ‖⁻¹ := by
        rw [div_mul_cancel_left₀ Real.pi_ne_zero, Real.sqrt_inv, Real.sqrt_sq hnx.le]
      rw [hsqrt]
      simp only [h, norm_smul]
      rw [Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi * ‖ξ‖ by positivity)]
      field_simp [hnx.ne']
  rw [integral_integral_swap hGf_int]
  have hswap_eq : (2 * Real.pi)⁻¹ • ∫ ξ : Space d, ∫ t in Ioi (0 : ℝ), Gf t ξ ∂volume =
      ∫ ξ : Space d, Real.fourierChar ⟪ξ, x⟫ • 𝓕 (u : Space d → ℂ) ξ ∂volume := by
    rw [← integral_smul]
    refine integral_congr_ae ?_
    have : Nontrivial (Space d) := nontrivial_space hd0
    have hne : ∀ᵐ ξ : Space d ∂volume, ξ ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with ξ hξ
    have hnx : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hinner : ∫ t in Ioi (0 : ℝ), Gf t ξ =
        (∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t)) •
          (Real.fourierChar ⟪ξ, x⟫ • h ξ) := by
      rw [← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [Gf, Circle.smul_def, Complex.real_smul, smul_eq_mul,
        show -Real.pi * t * ‖ξ‖ ^ 2 = -(Real.pi * ‖ξ‖ ^ 2) * t by ring]
      push_cast
      ring
    rw [hinner, freq_t_integral (by positivity)]
    have hsqrt : Real.sqrt (Real.pi / (Real.pi * ‖ξ‖ ^ 2)) = ‖ξ‖⁻¹ := by
      rw [div_mul_cancel_left₀ Real.pi_ne_zero, Real.sqrt_inv, Real.sqrt_sq hnx.le]
    rw [hsqrt]
    simp only [h, Circle.smul_def, Complex.real_smul, smul_eq_mul]
    have hcoeff : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((‖ξ‖⁻¹ : ℝ) : ℂ) * ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ)) = 1 := by
      push_cast
      field_simp [Real.pi_ne_zero, hnx.ne']
    calc (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((((‖ξ‖⁻¹ : ℝ) : ℂ) *
          ((Real.fourierChar ⟪ξ, x⟫ : ℂ) * (((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * 𝓕 (u : Space d → ℂ) ξ))))
        = ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((‖ξ‖⁻¹ : ℝ) : ℂ) * ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ))) *
          ((Real.fourierChar ⟪ξ, x⟫ : ℂ) * 𝓕 (u : Space d → ℂ) ξ) := by ring
      _ = (Real.fourierChar ⟪ξ, x⟫ : ℂ) * 𝓕 (u : Space d → ℂ) ξ := by rw [hcoeff, one_mul]
  rw [hswap_eq, ← Real.fourierInv_eq]
  exact (congrFun (u.continuous.fourierInv_fourier_eq u.integrable (𝓕 u).integrable) x).symm

private lemma measurable_heatKernel_diff (d : ℕ) (x : Space d) :
    Measurable (fun q : (ℝ × Space d) × sphere (0 : Space d) 1 =>
      ENNReal.ofReal (q.1.1 ^ (-(1 / 2 : ℝ)) *
        |heatKernel d q.1.1 (x - q.1.2) -
          heatKernel d q.1.1 (x - ‖q.1.2‖ • (q.2 : Space d))|)) := by
  have ht : Measurable (fun q : (ℝ × Space d) × sphere (0 : Space d) 1 => q.1.1) :=
    measurable_fst.comp measurable_fst
  have hy : Measurable (fun q : (ℝ × Space d) × sphere (0 : Space d) 1 => q.1.2) :=
    measurable_snd.comp measurable_fst
  have hθ : Measurable (fun q : (ℝ × Space d) × sphere (0 : Space d) 1 => (q.2 : Space d)) :=
    continuous_subtype_val.measurable.comp measurable_snd
  have hG1 : Measurable (fun q : (ℝ × Space d) × sphere (0 : Space d) 1 =>
      heatKernel d q.1.1 (x - q.1.2)) := by
    unfold heatKernel
    exact (ht.pow_const _).mul (Real.measurable_exp.comp
      ((measurable_const.mul ((measurable_const.sub hy).norm.pow_const 2)).div ht))
  have hG2 : Measurable (fun q : (ℝ × Space d) × sphere (0 : Space d) 1 =>
      heatKernel d q.1.1 (x - ‖q.1.2‖ • (q.2 : Space d))) := by
    unfold heatKernel
    exact (ht.pow_const _).mul (Real.measurable_exp.comp
      ((measurable_const.mul ((measurable_const.sub (hy.norm.smul hθ)).norm.pow_const 2)).div ht))
  exact ENNReal.measurable_ofReal.comp ((ht.pow_const _).mul (hG1.sub hG2).abs)

private lemma enorm_u_div_norm_le {d : ℕ} (hd : 3 ≤ d)
    (u : SchwartzMap (Space d) ℂ) (hu : ZeroSphericalMean u) {x : Space d} (hx : x ≠ 0) :
    ‖u x / (‖x‖ : ℂ)‖ₑ ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * cRiesz d) *
        ∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume := by
  have hd0 : 0 < d := by omega
  have : Nontrivial (Space d) := nontrivial_space hd0
  set σ : Measure (sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  have hσ_ne0 : σ univ ≠ 0 :=
    mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (volume : Measure (Space d)))
  have hσ_lt : σ univ < ⊤ := measure_lt_top σ univ
  have hσ_pos : 0 < σ.real univ := ENNReal.toReal_pos hσ_ne0 hσ_lt.ne
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hdiv : ‖u x / (‖x‖ : ℂ)‖ₑ = ENNReal.ofReal ‖x‖⁻¹ * ‖u x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hnx.le, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  rw [hdiv, u_eq_heat_riesz hd u hu x]
  have h1 : ‖(2 * Real.pi)⁻¹ •
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) •
        ∫ y : Space d, (heatKernel d t (x - y) - heatSphAvg d t x ‖y‖) • absNabla u y ∂volume‖ₑ ≤
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
          ∫⁻ y : Space d, ENNReal.ofReal |heatKernel d t (x - y) - heatSphAvg d t x ‖y‖| *
            ‖absNabla u y‖ₑ ∂volume := by
    rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_right ?_ _
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg ht.out.le _)]
    refine mul_le_mul_right ?_ _
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono fun y => ?_
    rw [enorm_smul, ← ofReal_norm, Real.norm_eq_abs]
  have h2 : ∀ t ∈ Ioi (0 : ℝ), ∀ y : Space d,
      ENNReal.ofReal |heatKernel d t (x - y) - heatSphAvg d t x ‖y‖| ≤
        (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
          ENNReal.ofReal |heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))| ∂σ := by
    intro t _ y
    have hcont_θ : Continuous (fun θ : sphere (0 : Space d) 1 =>
        heatKernel d t (x - ‖y‖ • (θ : Space d))) := by
      unfold heatKernel; fun_prop
    have hint_θ : Integrable (fun θ : sphere (0 : Space d) 1 =>
        heatKernel d t (x - ‖y‖ • (θ : Space d))) σ :=
      hcont_θ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiff_avg : heatKernel d t (x - y) - heatSphAvg d t x ‖y‖ =
        (σ.real univ)⁻¹ * ∫ θ : sphere (0 : Space d) 1,
          (heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))) ∂σ := by
      unfold heatSphAvg
      rw [integral_sub (integrable_const _) hint_θ, integral_const, smul_eq_mul, mul_sub]
      congr 1
      field_simp [hσ_pos.ne']
    rw [hdiff_avg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hσ_pos.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr hσ_pos.le),
      ENNReal.ofReal_inv_of_pos hσ_pos, Measure.real, ENNReal.ofReal_toReal hσ_lt.ne]
    refine mul_le_mul_right ?_ _
    rw [← Real.norm_eq_abs, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono fun θ => ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
  have hmeas_f : Measurable (fun y : Space d => ‖absNabla u y‖ₑ) :=
    (continuous_absNabla u).measurable.enorm
  have h3 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
        ∫⁻ y : Space d, ENNReal.ofReal |heatKernel d t (x - y) - heatSphAvg d t x ‖y‖| *
          ‖absNabla u y‖ₑ ∂volume ≤
      ENNReal.ofReal (cRiesz d) * (σ univ)⁻¹ *
        ∫⁻ y : Space d,
          (∫⁻ θ : sphere (0 : Space d) 1,
            ENNReal.ofReal |(‖x - y‖ ^ (d - 1))⁻¹ - (‖x - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ) *
          ‖absNabla u y‖ₑ ∂volume := by
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
          ∫⁻ y : Space d, ENNReal.ofReal |heatKernel d t (x - y) - heatSphAvg d t x ‖y‖| *
            ‖absNabla u y‖ₑ ∂volume
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
          ∫⁻ y : Space d,
            ((σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
              ENNReal.ofReal |heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))| ∂σ) *
            ‖absNabla u y‖ₑ ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          exact mul_le_mul_right (lintegral_mono fun y => mul_le_mul_left (h2 t ht y) _) _
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Space d,
            (σ univ)⁻¹ *
              (∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
                  |heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))|) ∂σ) *
              ‖absNabla u y‖ₑ ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          have hpull_t : ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
              ((σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal |heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))| ∂σ) =
              (σ univ)⁻¹ * ∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
                  |heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))|) ∂σ := by
            rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            refine lintegral_congr fun θ => ?_
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.out.le _)]
          rw [← mul_assoc, hpull_t]
      _ = ∫⁻ y : Space d, ∫⁻ t in Ioi (0 : ℝ),
            (σ univ)⁻¹ *
              (∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
                  |heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))|) ∂σ) *
              ‖absNabla u y‖ₑ ∂volume := by
          have hmeas_ty : Measurable (fun p : ℝ × Space d =>
              (σ univ)⁻¹ *
                (∫⁻ θ : sphere (0 : Space d) 1,
                  ENNReal.ofReal (p.1 ^ (-(1 / 2 : ℝ)) *
                    |heatKernel d p.1 (x - p.2) - heatKernel d p.1 (x - ‖p.2‖ • (θ : Space d))|) ∂σ) *
                ‖absNabla u p.2‖ₑ) :=
            (measurable_const.mul (measurable_heatKernel_diff d x).lintegral_prod_right').mul
              (hmeas_f.comp measurable_snd)
          exact lintegral_lintegral_swap hmeas_ty.aemeasurable
      _ = ENNReal.ofReal (cRiesz d) * (σ univ)⁻¹ *
            ∫⁻ y : Space d,
              (∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal |(‖x - y‖ ^ (d - 1))⁻¹ - (‖x - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ) *
              ‖absNabla u y‖ₑ ∂volume := by
          rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hσ_ne0))]
          refine lintegral_congr_ae ?_
          have hsph : ∀ᵐ y : Space d ∂volume, ‖y‖ ≠ ‖x‖ := by
            rw [ae_iff]
            have hset : {y : Space d | ¬‖y‖ ≠ ‖x‖} = sphere (0 : Space d) ‖x‖ := by
              ext y; simp
            rw [hset]
            exact Measure.addHaar_sphere (volume : Measure (Space d)) 0 ‖x‖
          filter_upwards [hsph] with y hy
          have hxy : x - y ≠ 0 := by
            intro h0
            have : x = y := sub_eq_zero.mp h0
            exact hy (by rw [this])
          have hxyθ : ∀ θ : sphere (0 : Space d) 1, x - ‖y‖ • (θ : Space d) ≠ 0 := by
            intro θ h0
            have h1 : x = ‖y‖ • (θ : Space d) := sub_eq_zero.mp h0
            apply hy
            calc ‖y‖ = ‖‖y‖ • (θ : Space d)‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg y),
                    mem_sphere_zero_iff_norm.mp θ.2, mul_one]
              _ = ‖x‖ := by rw [← h1]
          have hmeas_tθ : Measurable (fun q : ℝ × sphere (0 : Space d) 1 =>
              ENNReal.ofReal (q.1 ^ (-(1 / 2 : ℝ)) *
                |heatKernel d q.1 (x - y) - heatKernel d q.1 (x - ‖y‖ • (q.2 : Space d))|)) :=
            (measurable_heatKernel_diff d x).comp
              ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
          have hpull_y : ∫⁻ t in Ioi (0 : ℝ),
                (σ univ)⁻¹ *
                  (∫⁻ θ : sphere (0 : Space d) 1,
                    ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
                      |heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))|) ∂σ) *
                  ‖absNabla u y‖ₑ =
              (σ univ)⁻¹ *
                (∫⁻ t in Ioi (0 : ℝ), ∫⁻ θ : sphere (0 : Space d) 1,
                  ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
                    |heatKernel d t (x - y) - heatKernel d t (x - ‖y‖ • (θ : Space d))|) ∂σ) *
                ‖absNabla u y‖ₑ := by
            rw [lintegral_mul_const' _ _ enorm_ne_top,
              lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hσ_ne0)]
          rw [hpull_y, lintegral_lintegral_swap hmeas_tθ.aemeasurable]
          simp_rw [fun θ => lintegral_heatKernel_abs_sub hd hxy (hxyθ θ)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
  calc ENNReal.ofReal ‖x‖⁻¹ *
        ‖(2 * Real.pi)⁻¹ • ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) •
          ∫ y : Space d, (heatKernel d t (x - y) - heatSphAvg d t x ‖y‖) • absNabla u y ∂volume‖ₑ
      ≤ ENNReal.ofReal ‖x‖⁻¹ * (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (ENNReal.ofReal (cRiesz d) * (σ univ)⁻¹ *
            ∫⁻ y : Space d,
              (∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal |(‖x - y‖ ^ (d - 1))⁻¹ - (‖x - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ) *
              ‖absNabla u y‖ₑ ∂volume)) :=
        mul_le_mul_right (h1.trans (mul_le_mul_right h3 _)) _
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * cRiesz d) *
          ∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume := by
        rw [ENNReal.ofReal_mul (by positivity)]
        have hpull_x : ENNReal.ofReal ‖x‖⁻¹ * (σ univ)⁻¹ *
            ∫⁻ y : Space d,
              (∫⁻ θ : sphere (0 : Space d) 1,
                ENNReal.ofReal |(‖x - y‖ ^ (d - 1))⁻¹ - (‖x - ‖y‖ • (θ : Space d)‖ ^ (d - 1))⁻¹| ∂σ) *
              ‖absNabla u y‖ₑ ∂volume =
            ∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume := by
          rw [← lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hσ_ne0))]
          refine lintegral_congr fun y => ?_
          simp only [KernEnn, σ]; ring
        rw [← hpull_x]
        ring

/-! ### Section 4: Schur's Test (`1 ≤ p < ⊤`) -/

private lemma hardy_bound_of_lt_top {d : ℕ} (hd : 3 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p < ⊤) :
    ∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
      eLpNorm (fun x : Space d => u x / (‖x‖ : ℂ)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (absNabla u) p volume := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  set Criesz : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi)⁻¹ * cRiesz d)
  have hCriesz_lt : Criesz < ⊤ := ENNReal.ofReal_lt_top
  by_cases hp1 : p = 1
  · -- Case p = 1
    subst hp1
    have hA0 : A_enn d hd0 0 < ⊤ := A_enn_lt_top hd le_rfl (by norm_num)
    have hC_lt : Criesz * A_enn d hd0 0 < ⊤ := ENNReal.mul_lt_top hCriesz_lt hA0
    refine ⟨(Criesz * A_enn d hd0 0).toNNReal, fun u hu => ?_⟩
    rw [ENNReal.coe_toNNReal hC_lt.ne, eLpNorm_one_eq_lintegral_enorm,
      eLpNorm_one_eq_lintegral_enorm]
    have : Nontrivial (Space d) := nontrivial_space hd0
    have hne : ∀ᵐ x : Space d ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    have hstep1 : ∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ∂volume ≤
        Criesz * ∫⁻ x : Space d, ∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume ∂volume := by
      rw [← lintegral_const_mul' _ _ hCriesz_lt.ne]
      refine lintegral_mono_ae ?_
      filter_upwards [hne] with x hx
      exact enorm_u_div_norm_le hd u hu hx
    have hmeas_f : Measurable (fun y : Space d => ‖absNabla u y‖ₑ) :=
      (continuous_absNabla u).measurable.enorm
    have hswap : ∫⁻ x : Space d, ∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume ∂volume =
        A_enn d hd0 0 * ∫⁻ y : Space d, ‖absNabla u y‖ₑ ∂volume := by
      rw [lintegral_lintegral_swap ((measurable_kernEnn d).mul (hmeas_f.comp measurable_snd)).aemeasurable]
      rw [← lintegral_const_mul' _ _ hA0.ne]
      refine lintegral_congr_ae ?_
      filter_upwards [hne] with y hy
      rw [lintegral_mul_const' _ _ enorm_ne_top]
      have hAy := lintegral_kernEnn_left hd1 0 hy
      simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hAy
      rw [hAy]
    rw [hswap, ← mul_assoc] at hstep1
    exact hstep1
  · -- Case 1 < p < ⊤
    have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hp_ne0 : p ≠ 0 := (lt_trans zero_lt_one hp_gt1).ne'
    have hp_ne_top : p ≠ ⊤ := hp_top.ne
    set pr : ℝ := p.toReal
    have hpr_gt1 : 1 < pr := by
      have := ENNReal.toReal_strict_mono hp_top.ne hp_gt1
      simpa [pr] using this
    have hpr_pos : 0 < pr := by linarith
    set qr : ℝ := pr / (pr - 1)
    have hqr_gt1 : 1 < qr := by
      have hsub : 0 < pr - 1 := by linarith
      rw [one_lt_div hsub]
      linarith
    have hqr_pos : 0 < qr := by linarith
    have hpq : qr.HolderConjugate pr := by
      rw [Real.holderConjugate_iff]
      refine ⟨hqr_gt1, ?_⟩
      have hsub : pr - 1 ≠ 0 := by linarith
      simp only [qr]
      field_simp [hpr_pos.ne', hsub]
      ring
    set α : ℝ := 1 / (2 * pr * qr)
    have hα_pos : 0 < α := by positivity
    have hqα_eq : qr * α = 1 / (2 * pr) := by
      simp only [α]; field_simp [hpr_pos.ne', hqr_pos.ne']
    have hpα_eq : pr * α = 1 / (2 * qr) := by
      simp only [α]; field_simp [hpr_pos.ne', hqr_pos.ne']
    have hqα_pos : 0 < qr * α := by rw [hqα_eq]; positivity
    have hqα_le : qr * α ≤ 1 / 2 := by
      rw [hqα_eq, one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hpα_nonneg : 0 ≤ pr * α := by rw [hpα_eq]; positivity
    have hpα_le : pr * α ≤ 1 / 2 := by
      rw [hpα_eq, one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hB_lt : B_enn d hd0 (qr * α) < ⊤ := B_enn_lt_top hd hqα_pos hqα_le
    have hA_lt : A_enn d hd0 (pr * α) < ⊤ := A_enn_lt_top hd hpα_nonneg hpα_le
    set Cschur : ℝ≥0∞ := Criesz * (B_enn d hd0 (qr * α)) ^ (1 / qr) * (A_enn d hd0 (pr * α)) ^ (1 / pr)
    have hCschur_lt : Cschur < ⊤ :=
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top hCriesz_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_lt.ne))
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_lt.ne)
    refine ⟨Cschur.toNNReal, fun u hu => ?_⟩
    rw [ENNReal.coe_toNNReal hCschur_lt.ne, eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_ne_top]
    have : Nontrivial (Space d) := nontrivial_space hd0
    have hne : ∀ᵐ x : Space d ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    have hmeas_f : Measurable (fun y : Space d => ‖absNabla u y‖ₑ) :=
      (continuous_absNabla u).measurable.enorm
    -- Pointwise Hölder bound on the kernel operator for x ≠ 0
    have hpt_holder : ∀ x : Space d, x ≠ 0 →
        (∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume) ^ pr ≤
          (B_enn d hd0 (qr * α)) ^ (pr / qr) *
            ∫⁻ y : Space d,
              KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ (pr * α)) *
                ‖absNabla u y‖ₑ ^ pr ∂volume := by
      intro x hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let g1 : Space d → ℝ≥0∞ := fun y =>
        (KernEnn d x y) ^ (1 / qr) * ENNReal.ofReal ((‖x‖ / ‖y‖) ^ α)
      let g2 : Space d → ℝ≥0∞ := fun y =>
        (KernEnn d x y) ^ (1 / pr) * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ α) * ‖absNabla u y‖ₑ
      have hg1_meas : AEMeasurable g1 volume := by
        have h1 : Measurable (fun y : Space d => (KernEnn d x y) ^ (1 / qr)) :=
          (measurable_kernEnn_right d x).pow_const _
        have h2 : Measurable (fun y : Space d => ENNReal.ofReal ((‖x‖ / ‖y‖) ^ α)) :=
          ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_norm).pow_const α)
        exact (h1.mul h2).aemeasurable
      have hg2_meas : AEMeasurable g2 volume := by
        have h1 : Measurable (fun y : Space d => (KernEnn d x y) ^ (1 / pr)) :=
          (measurable_kernEnn_right d x).pow_const _
        have h2 : Measurable (fun y : Space d => ENNReal.ofReal ((‖y‖ / ‖x‖) ^ α)) :=
          ENNReal.measurable_ofReal.comp ((measurable_norm.div measurable_const).pow_const α)
        exact ((h1.mul h2).mul hmeas_f).aemeasurable
      have hsplit_y : ∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume =
          ∫⁻ y : Space d, g1 y * g2 y ∂volume := by
        refine lintegral_congr_ae ?_
        filter_upwards [hne] with y hy
        have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
        simp only [g1, g2]
        have hKsplit : (KernEnn d x y) ^ (1 / qr) * (KernEnn d x y) ^ (1 / pr) = KernEnn d x y := by
          have hinv : 1 / qr + 1 / pr = 1 := by
            have hsub : pr - 1 ≠ 0 := by linarith
            simp only [qr]
            field_simp [hpr_pos.ne', hsub]
            ring
          rw [← ENNReal.rpow_add_of_nonneg (1 / qr) (1 / pr) (by positivity) (by positivity),
            hinv, ENNReal.rpow_one]
        have hwcancel : ENNReal.ofReal ((‖x‖ / ‖y‖) ^ α) * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ α) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
          have : ‖x‖ / ‖y‖ * (‖y‖ / ‖x‖) = 1 := by field_simp [hnx.ne', hny.ne']
          rw [this, Real.one_rpow, ENNReal.ofReal_one]
        calc KernEnn d x y * ‖absNabla u y‖ₑ
            = ((KernEnn d x y) ^ (1 / qr) * (KernEnn d x y) ^ (1 / pr)) *
              (ENNReal.ofReal ((‖x‖ / ‖y‖) ^ α) * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ α)) *
              ‖absNabla u y‖ₑ := by rw [hKsplit, hwcancel, mul_one]
          _ = ((KernEnn d x y) ^ (1 / qr) * ENNReal.ofReal ((‖x‖ / ‖y‖) ^ α)) *
              ((KernEnn d x y) ^ (1 / pr) * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ α) * ‖absNabla u y‖ₑ) := by
              ring
      have hhold : ∫⁻ y : Space d, g1 y * g2 y ∂volume ≤
          (∫⁻ y : Space d, g1 y ^ qr ∂volume) ^ (1 / qr) *
            (∫⁻ y : Space d, g2 y ^ pr ∂volume) ^ (1 / pr) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hg1_meas hg2_meas
      rw [← hsplit_y] at hhold
      have hB_eq : ∫⁻ y : Space d, g1 y ^ qr ∂volume = B_enn d hd0 (qr * α) := by
        rw [← lintegral_kernEnn_right hd1 (qr * α) hx]
        refine lintegral_congr fun y => ?_
        simp only [g1]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqr_pos.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hqr_pos.le,
          ← Real.rpow_mul (by positivity), mul_comm α qr]
      have hA_eq : ∫⁻ y : Space d, g2 y ^ pr ∂volume =
          ∫⁻ y : Space d, KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ (pr * α)) *
            ‖absNabla u y‖ₑ ^ pr ∂volume := by
        refine lintegral_congr fun y => ?_
        simp only [g2]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hpr_pos.le,
          ← Real.rpow_mul (by positivity), mul_comm α pr]
      rw [hB_eq, hA_eq] at hhold
      calc (∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume) ^ pr
          ≤ ((B_enn d hd0 (qr * α)) ^ (1 / qr) *
              (∫⁻ y : Space d, KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ (pr * α)) *
                ‖absNabla u y‖ₑ ^ pr ∂volume) ^ (1 / pr)) ^ pr :=
            ENNReal.rpow_le_rpow hhold hpr_pos.le
        _ = (B_enn d hd0 (qr * α)) ^ (pr / qr) *
              ∫⁻ y : Space d, KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ (pr * α)) *
                ‖absNabla u y‖ₑ ^ pr ∂volume := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one, one_div_mul_eq_div]
    -- Integrate over x and apply Tonelli
    have hint_bound : ∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ^ pr ∂volume ≤
        Criesz ^ pr * (B_enn d hd0 (qr * α)) ^ (pr / qr) * A_enn d hd0 (pr * α) *
          ∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ pr ∂volume := by
      have h1 : ∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ^ pr ∂volume ≤
          Criesz ^ pr * (B_enn d hd0 (qr * α)) ^ (pr / qr) *
            ∫⁻ x : Space d, ∫⁻ y : Space d,
              KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ (pr * α)) *
                ‖absNabla u y‖ₑ ^ pr ∂volume ∂volume := by
        have hconst_ne : Criesz ^ pr * (B_enn d hd0 (qr * α)) ^ (pr / qr) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le hCriesz_lt.ne)
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB_lt.ne)
        rw [← lintegral_const_mul' _ _ hconst_ne]
        refine lintegral_mono_ae ?_
        filter_upwards [hne] with x hx
        calc ‖u x / (‖x‖ : ℂ)‖ₑ ^ pr
            ≤ (Criesz * ∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume) ^ pr :=
              ENNReal.rpow_le_rpow (enorm_u_div_norm_le hd u hu hx) hpr_pos.le
          _ = Criesz ^ pr * (∫⁻ y : Space d, KernEnn d x y * ‖absNabla u y‖ₑ ∂volume) ^ pr :=
              ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le
          _ ≤ Criesz ^ pr * ((B_enn d hd0 (qr * α)) ^ (pr / qr) *
                ∫⁻ y : Space d, KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ (pr * α)) *
                  ‖absNabla u y‖ₑ ^ pr ∂volume) :=
              mul_le_mul_right (hpt_holder x hx) _
          _ = Criesz ^ pr * (B_enn d hd0 (qr * α)) ^ (pr / qr) *
                ∫⁻ y : Space d, KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ (pr * α)) *
                  ‖absNabla u y‖ₑ ^ pr ∂volume := by ring
      have hmeas_xy : Measurable (fun p : Space d × Space d =>
          KernEnn d p.1 p.2 * ENNReal.ofReal ((‖p.2‖ / ‖p.1‖) ^ (pr * α)) *
            ‖absNabla u p.2‖ₑ ^ pr) := by
        have h2 : Measurable (fun p : Space d × Space d =>
            ENNReal.ofReal ((‖p.2‖ / ‖p.1‖) ^ (pr * α))) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_norm.comp measurable_snd).div (measurable_norm.comp measurable_fst)).pow_const _)
        exact ((measurable_kernEnn d).mul h2).mul ((hmeas_f.comp measurable_snd).pow_const pr)
      have hswap : ∫⁻ x : Space d, ∫⁻ y : Space d,
            KernEnn d x y * ENNReal.ofReal ((‖y‖ / ‖x‖) ^ (pr * α)) *
              ‖absNabla u y‖ₑ ^ pr ∂volume ∂volume =
          A_enn d hd0 (pr * α) * ∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ pr ∂volume := by
        rw [lintegral_lintegral_swap hmeas_xy.aemeasurable, ← lintegral_const_mul' _ _ hA_lt.ne]
        refine lintegral_congr_ae ?_
        filter_upwards [hne] with y hy
        rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le enorm_ne_top),
          lintegral_kernEnn_left hd1 (pr * α) hy]
      rw [hswap, ← mul_assoc] at h1
      exact h1
    calc (∫⁻ x : Space d, ‖u x / (‖x‖ : ℂ)‖ₑ ^ pr ∂volume) ^ (1 / pr)
        ≤ (Criesz ^ pr * (B_enn d hd0 (qr * α)) ^ (pr / qr) * A_enn d hd0 (pr * α) *
            ∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ pr ∂volume) ^ (1 / pr) :=
          ENNReal.rpow_le_rpow hint_bound (by positivity)
      _ = Cschur * (∫⁻ y : Space d, ‖absNabla u y‖ₑ ^ pr ∂volume) ^ (1 / pr) := by
          simp only [Cschur]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
          congr 3
          field_simp [hpr_pos.ne', hqr_pos.ne']

/-! ### Section 5: Counterexample at `p = ⊤` -/

private def scaleCLE {d : ℕ} (a : ℝ) (ha : 0 < a) : Space d ≃L[ℝ] Space d :=
  ContinuousLinearEquiv.equivOfInverse
    (a • ContinuousLinearMap.id ℝ (Space d))
    (a⁻¹ • ContinuousLinearMap.id ℝ (Space d))
    (fun x => by simp [smul_smul, mul_inv_cancel₀ ha.ne'])
    (fun x => by simp [smul_smul, inv_mul_cancel₀ ha.ne'])

private lemma scaleCLE_apply {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Space d) :
    scaleCLE a ha x = a • x := rfl

private lemma absNabla_add {d : ℕ} (u v : SchwartzMap (Space d) ℂ) (x : Space d) :
    absNabla (u + v) x = absNabla u x + absNabla v x := by
  have hFu : 𝓕 ((u + v : SchwartzMap (Space d) ℂ) : Space d → ℂ) =
      fun ξ => 𝓕 (u : Space d → ℂ) ξ + 𝓕 (v : Space d → ℂ) ξ := by
    ext ξ
    exact congrFun (congrArg DFunLike.coe (map_add (SchwartzMap.fourierTransformCLM ℂ) u v)) ξ
  change 𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 ((u + v : SchwartzMap (Space d) ℂ) : Space d → ℂ) ξ) x =
    𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) x +
    𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (v : Space d → ℂ) ξ) x
  rw [hFu]
  simp only [Real.fourierInv_eq, smul_add]
  rw [← integral_add]
  · refine Integrable.mono' (integrable_symbol_mul_fourier u).norm ?_ ?_
    · have heq : (fun ξ : Space d => Real.fourierChar ⟪ξ, x⟫ •
          ((2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ)) =
          fun ξ => (Real.fourierChar ⟪ξ, x⟫ : ℂ) * ((2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) := by
        ext ξ; simp [Circle.smul_def]
      rw [heq]
      exact (show Continuous (fun ξ : Space d => (Real.fourierChar ⟪ξ, x⟫ : ℂ)) by fun_prop
        ).aestronglyMeasurable.mul (integrable_symbol_mul_fourier u).1
    · filter_upwards with ξ
      rw [norm_fourierChar_smul]
  · refine Integrable.mono' (integrable_symbol_mul_fourier v).norm ?_ ?_
    · have heq : (fun ξ : Space d => Real.fourierChar ⟪ξ, x⟫ •
          ((2 * Real.pi * ‖ξ‖) • 𝓕 (v : Space d → ℂ) ξ)) =
          fun ξ => (Real.fourierChar ⟪ξ, x⟫ : ℂ) * ((2 * Real.pi * ‖ξ‖) • 𝓕 (v : Space d → ℂ) ξ) := by
        ext ξ; simp [Circle.smul_def]
      rw [heq]
      exact (show Continuous (fun ξ : Space d => (Real.fourierChar ⟪ξ, x⟫ : ℂ)) by fun_prop
        ).aestronglyMeasurable.mul (integrable_symbol_mul_fourier v).1
    · filter_upwards with ξ
      rw [norm_fourierChar_smul]

private lemma absNabla_smul_real {d : ℕ} (c : ℝ) (u : SchwartzMap (Space d) ℂ) (x : Space d) :
    absNabla (c • u) x = c • absNabla u x := by
  have hFu : 𝓕 ((c • u : SchwartzMap (Space d) ℂ) : Space d → ℂ) =
      fun ξ => c • 𝓕 (u : Space d → ℂ) ξ := by
    ext ξ
    exact congrFun (congrArg DFunLike.coe (map_smul (SchwartzMap.fourierTransformCLM ℝ) c u)) ξ
  change 𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 ((c • u : SchwartzMap (Space d) ℂ) : Space d → ℂ) ξ) x =
    c • 𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) x
  rw [hFu]
  simp only [Real.fourierInv_eq]
  rw [← integral_smul]
  congr 1
  ext ξ
  simp only [Circle.smul_def, Complex.real_smul, smul_eq_mul]
  ring

private lemma absNabla_zero {d : ℕ} (x : Space d) :
    absNabla (0 : SchwartzMap (Space d) ℂ) x = 0 := by
  have hFu : 𝓕 ((0 : SchwartzMap (Space d) ℂ) : Space d → ℂ) = 0 := by
    ext ξ
    exact congrFun (congrArg DFunLike.coe (map_zero (SchwartzMap.fourierTransformCLM ℂ))) ξ
  change 𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 ((0 : SchwartzMap (Space d) ℂ) : Space d → ℂ) ξ) x = 0
  rw [hFu]
  simp [Real.fourierInv_eq]

private lemma absNabla_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SchwartzMap (Space d) ℂ) (x : Space d) :
    absNabla (∑ i ∈ s, f i) x = ∑ i ∈ s, absNabla (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absNabla_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, absNabla_add, ih, Finset.sum_insert ha]

private lemma absNabla_scale {d : ℕ} (u : SchwartzMap (Space d) ℂ) {a : ℝ} (ha : 0 < a)
    (x : Space d) :
    absNabla (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a ha) u) x =
      a • absNabla u (a • x) := by
  set ua := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a ha) u
  have hua : ∀ y, ua y = u (a • y) := fun y => rfl
  have hFua : ∀ ξ : Space d,
      𝓕 (ua : Space d → ℂ) ξ = (a ^ d)⁻¹ • 𝓕 (u : Space d → ℂ) (a⁻¹ • ξ) := by
    intro ξ
    simp only [Real.fourier_eq, hua]
    have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Space d)))
      (f := fun z : Space d => Real.fourierChar (-(⟪a⁻¹ • z, ξ⟫)) • u z) a (hR := ha.le)
    rw [finrank_space] at h1
    have hlhs : (fun y : Space d => Real.fourierChar (-(⟪y, ξ⟫)) • u (a • y)) =
        (fun y : Space d => Real.fourierChar (-(⟪a⁻¹ • (a • y), ξ⟫)) • u (a • y)) := by
      ext y; rw [inv_smul_smul₀ ha.ne']
    rw [hlhs, h1]
    congr 2
    ext z
    rw [inner_smul_left, inner_smul_right]
    simp
  change 𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (ua : Space d → ℂ) ξ) x =
    a • 𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ) (a • x)
  simp only [Real.fourierInv_eq, hFua]
  have h2 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Space d)))
    (f := fun η : Space d => Real.fourierChar ⟪η, a • x⟫ •
      ((2 * Real.pi * ‖η‖) • 𝓕 (u : Space d → ℂ) η)) a⁻¹ (hR := inv_nonneg.mpr ha.le)
  rw [finrank_space, inv_pow, inv_inv] at h2
  have heq : (fun ξ : Space d => Real.fourierChar ⟪ξ, x⟫ •
      ((2 * Real.pi * ‖ξ‖) • ((a ^ d)⁻¹ • 𝓕 (u : Space d → ℂ) (a⁻¹ • ξ)))) =
      fun ξ => (a * (a ^ d)⁻¹) • (Real.fourierChar ⟪a⁻¹ • ξ, a • x⟫ •
        ((2 * Real.pi * ‖a⁻¹ • ξ‖) • 𝓕 (u : Space d → ℂ) (a⁻¹ • ξ))) := by
    ext ξ
    have hinner : ⟪a⁻¹ • ξ, a • x⟫ = ⟪ξ, x⟫ := by
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have hnorm : ‖ξ‖ = a * ‖a⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      field_simp [ha.ne']
    rw [hinner, hnorm]
    simp only [Circle.smul_def, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rw [heq, integral_smul, h2, smul_smul]
  have hcoeff : a * (a ^ d)⁻¹ * a ^ d = a := by
    field_simp [pow_ne_zero d ha.ne']
  rw [hcoeff]

private lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma zeroSphericalMean_of_odd {d : ℕ} (u : SchwartzMap (Space d) ℂ)
    (hodd : ∀ x : Space d, u (-x) = -u x) : ZeroSphericalMean u := by
  intro r _
  have hneg := integral_sphere_comp_iso (LinearIsometryEquiv.neg ℝ (E := Space d))
    (fun y : Space d => u (r • y))
  have h1 : ∫ θ : sphere (0 : Space d) 1, u (r • (-(θ : Space d)))
      ∂(volume : Measure (Space d)).toSphere =
      -(∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) := by
    have heq : (fun θ : sphere (0 : Space d) 1 => u (r • (-(θ : Space d)))) =
        fun (θ : sphere (0 : Space d) 1) => -(u (r • (θ : Space d))) := by
      ext θ
      rw [smul_neg, hodd]
    rw [heq, integral_neg]
  have h2 : ∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d))
      ∂(volume : Measure (Space d)).toSphere =
      -(∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere) := by
    simpa using hneg.symm.trans h1
  exact complex_eq_zero_of_eq_neg h2

/-- Odd smooth compactly supported test function `φ x = x₀ * bump(x)` with `φ x = x₀` on `closedBall 0 1`. -/
private def bumpTest {d : ℕ} (hd : 0 < d) : SchwartzMap (Space d) ℂ :=
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hcs : HasCompactSupport (fun x : Space d => ((x ⟨0, hd⟩ : ℝ) : ℂ) * (b x : ℂ)) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space d => ((x ⟨0, hd⟩ : ℝ) : ℂ) * (b x : ℂ)) := by
    have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space d => (x ⟨0, hd⟩ : ℝ)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hd⟩ : Fin d)).contDiff
    have hb : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
    exact (Complex.ofRealCLM.contDiff.comp hcoord).mul (Complex.ofRealCLM.contDiff.comp hb)
  hcs.toSchwartzMap hcd

private lemma bumpTest_apply {d : ℕ} (hd : 0 < d) (x : Space d) :
    bumpTest hd x =
      ((x ⟨0, hd⟩ : ℝ) : ℂ) *
        ((⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space d)) x : ℂ) := rfl

private lemma bumpTest_odd {d : ℕ} (hd : 0 < d) (x : Space d) :
    bumpTest hd (-x) = -bumpTest hd x := by
  rw [bumpTest_apply, bumpTest_apply]
  have hneg : (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space d)) (-x) =
      (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space d)) x :=
    ContDiffBump.neg _ x
  simp [hneg]

private lemma bumpTest_eq_coord {d : ℕ} (hd : 0 < d) {x : Space d} (hx : ‖x‖ ≤ 1) :
    bumpTest hd x = (x ⟨0, hd⟩ : ℂ) := by
  rw [bumpTest_apply]
  have h1 : (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space d)) x = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (by simpa [mem_closedBall_zero_iff] using hx)
  simp [h1]

private lemma norm_exp_real_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnsq : ‖((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I - 1)‖ ^ 2 =
        (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
        Complex.add_im, Complex.mul_im, Complex.one_im]
      ring
    rw [hnsq]
    have htrig : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
      have h1 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      have h2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        have hs := Real.sin_sq_add_cos_sq (t / 2)
        have h2t : 2 * (t / 2) = t := by ring
        rw [h2t] at this
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hsin
      simpa [sq_abs, sq] using this
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

private lemma hasFDerivAt_norm_space {d : ℕ} {ξ : Space d} (hξ : ξ ≠ 0) :
    HasFDerivAt (fun y : Space d => ‖y‖) (‖ξ‖⁻¹ • innerSL ℝ ξ) ξ := by
  have hnx : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hsq : HasFDerivAt (fun y : Space d => ‖y‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos hnx 2).ne').hasFDerivAt.comp ξ hsq
  have heq_f : (Real.sqrt ∘ fun y : Space d => ‖y‖ ^ 2) = fun y => ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  have heq_d : (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (‖ξ‖ ^ 2)))).comp
      (2 • innerSL ℝ ξ) = ‖ξ‖⁻¹ • innerSL ℝ ξ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq hnx.le, nsmul_eq_mul,
      Nat.cast_ofNat]
    field_simp [hnx.ne']
  rw [heq_f, heq_d] at hsqrt
  exact hsqrt

private lemma absNabla_odd_bounds {d : ℕ} (φ : SchwartzMap (Space d) ℂ)
    (hodd : ∀ x, φ (-x) = -φ x) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x : Space d, ‖absNabla φ x‖ ≤ C₁ * ‖x‖) ∧
      (∀ x : Space d, ‖x‖ * ‖absNabla φ x‖ ≤ C₂) := by
  set ψ : SchwartzMap (Space d) ℂ := 𝓕 φ
  have hψ_odd : ∀ ξ : Space d, ψ (-ξ) = -ψ ξ := by
    intro ξ
    change 𝓕 (φ : Space d → ℂ) (-ξ) = -𝓕 (φ : Space d → ℂ) ξ
    simp only [Real.fourier_eq]
    rw [← integral_neg_eq_self]
    have heq : (fun y : Space d => Real.fourierChar (-(⟪-y, -ξ⟫)) • φ (-y)) =
        fun y => -(Real.fourierChar (-(⟪y, ξ⟫)) • φ y) := by
      ext y
      simp [hodd y, smul_neg]
    rw [heq, integral_neg]
  have hψ0 : ψ 0 = 0 := by
    have := hψ_odd 0
    rw [neg_zero] at this
    exact complex_eq_zero_of_eq_neg this
  set h : Space d → ℂ := fun ξ => (2 * Real.pi * ‖ξ‖) • ψ ξ
  have hh_int : Integrable h volume := integrable_symbol_mul_fourier φ
  have h_odd : ∀ ξ : Space d, h (-ξ) = -h ξ := by
    intro ξ
    simp [h, hψ_odd ξ]
  have hg0 : absNabla φ 0 = 0 := by
    change 𝓕⁻ h 0 = 0
    rw [Real.fourierInv_eq]
    have hneg := integral_neg_eq_self (fun ξ : Space d => Real.fourierChar ⟪ξ, (0 : Space d)⟫ • h ξ)
      (volume : Measure (Space d))
    have h1 : ∫ ξ : Space d, Real.fourierChar ⟪-ξ, (0 : Space d)⟫ • h (-ξ) ∂volume =
        -(∫ ξ : Space d, Real.fourierChar ⟪ξ, (0 : Space d)⟫ • h ξ ∂volume) := by
      simp [h_odd, smul_neg, integral_neg]
    exact complex_eq_zero_of_eq_neg (hneg.symm.trans h1)
  -- Bound 1: ‖absNabla φ x‖ ≤ C₁ * ‖x‖
  have hint_ξh : Integrable (fun ξ : Space d => ‖ξ‖ * ‖h ξ‖) volume := by
    have h2 := ψ.integrable_pow_mul volume 2
    refine Integrable.mono' (h2.const_mul (2 * Real.pi)) ?_ ?_
    · exact continuous_norm.aestronglyMeasurable.mul hh_int.1.norm
    · filter_upwards with ξ
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      simp only [h, norm_smul, Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi * ‖ξ‖ by positivity)]
      have : ‖ξ‖ * (2 * Real.pi * ‖ξ‖ * ‖ψ ξ‖) = 2 * Real.pi * (‖ξ‖ ^ 2 * ‖ψ ξ‖) := by ring
      linarith
  set C₁ : ℝ := 2 * Real.pi * ∫ ξ : Space d, ‖ξ‖ * ‖h ξ‖ ∂volume
  have hC1_nn : 0 ≤ C₁ := mul_nonneg (by positivity)
    (integral_nonneg fun ξ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbound1 : ∀ x : Space d, ‖absNabla φ x‖ ≤ C₁ * ‖x‖ := by
    intro x
    have hsub : absNabla φ x = ∫ ξ : Space d, ((Real.fourierChar ⟪x, ξ⟫ : ℂ) - 1) • h ξ ∂volume := by
      have h0 := hg0
      change 𝓕⁻ h x = _
      change 𝓕⁻ h 0 = 0 at h0
      rw [← sub_zero (𝓕⁻ h x), ← h0, Real.fourierInv_eq, Real.fourierInv_eq]
      rw [← integral_sub]
      · congr 1; ext ξ
        simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x, inner_zero_right,
          Real.fourierChar_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
          one_mul]
        ring
      · refine Integrable.mono' hh_int.norm ?_ ?_
        · have heq : (fun ξ : Space d => Real.fourierChar ⟪ξ, x⟫ • h ξ) =
              fun ξ => (Real.fourierChar ⟪ξ, x⟫ : ℂ) * h ξ := by ext ξ; simp [Circle.smul_def]
          rw [heq]
          exact (show Continuous (fun ξ : Space d => (Real.fourierChar ⟪ξ, x⟫ : ℂ)) by fun_prop
            ).aestronglyMeasurable.mul hh_int.1
        · filter_upwards with ξ
          rw [norm_fourierChar_smul]
      · simpa using hh_int
    rw [hsub]
    calc ‖∫ ξ : Space d, ((Real.fourierChar ⟪x, ξ⟫ : ℂ) - 1) • h ξ ∂volume‖
        ≤ ∫ ξ : Space d, ‖((Real.fourierChar ⟪x, ξ⟫ : ℂ) - 1) • h ξ‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : Space d, (2 * Real.pi * ‖x‖) * (‖ξ‖ * ‖h ξ‖) ∂volume := by
          refine integral_mono ?_ (hint_ξh.const_mul (2 * Real.pi * ‖x‖)) fun ξ => ?_
          · refine Integrable.mono' (hh_int.norm.const_mul 2) ?_ ?_
            · exact ((show Continuous (fun ξ : Space d => ((Real.fourierChar ⟪x, ξ⟫ : ℂ) - 1)) by fun_prop
                ).aestronglyMeasurable.smul hh_int.1).norm
            · filter_upwards with ξ
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
              have hle2 : ‖(Real.fourierChar ⟪x, ξ⟫ : ℂ) - 1‖ ≤ 2 := by
                calc ‖(Real.fourierChar ⟪x, ξ⟫ : ℂ) - 1‖
                    ≤ ‖(Real.fourierChar ⟪x, ξ⟫ : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = 2 := by rw [Circle.norm_coe, norm_one]; norm_num
              exact mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
          · rw [norm_smul]
            have hchar : ‖(Real.fourierChar ⟪x, ξ⟫ : ℂ) - 1‖ ≤ 2 * Real.pi * |⟪x, ξ⟫| := by
              rw [Real.fourierChar_apply]
              exact (norm_exp_real_mul_I_sub_one_le (2 * Real.pi * ⟪x, ξ⟫)).trans_eq
                (by rw [abs_mul, abs_of_pos (by positivity)])
            have hcs : |⟪x, ξ⟫| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
            calc ‖(Real.fourierChar ⟪x, ξ⟫ : ℂ) - 1‖ * ‖h ξ‖
                ≤ (2 * Real.pi * (‖x‖ * ‖ξ‖)) * ‖h ξ‖ := by
                  gcongr
                  exact hchar.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
              _ = 2 * Real.pi * ‖x‖ * (‖ξ‖ * ‖h ξ‖) := by ring
      _ = C₁ * ‖x‖ := by
          rw [integral_const_mul]
          simp only [C₁]; ring
  -- Bound 2: ‖x‖ * ‖absNabla φ x‖ ≤ C₂ via `Real.fourier_fderiv`
  have hh_fderiv_ne : ∀ ξ : Space d, ξ ≠ 0 →
      HasFDerivAt h
        ((2 * Real.pi * ‖ξ‖) • fderiv ℝ ψ ξ +
          ((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (ψ ξ)) ξ := by
    intro ξ hξ
    have hscal : HasFDerivAt (fun y : Space d => 2 * Real.pi * ‖y‖)
        ((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ) ξ := by
      have h1 := (hasFDerivAt_norm_space hξ).const_mul (2 * Real.pi)
      rwa [smul_smul] at h1
    have hψ_deriv : HasFDerivAt ψ (fderiv ℝ ψ ξ) ξ :=
      ((ψ.smooth 1).differentiable (by norm_num) ξ).hasFDerivAt
    exact hscal.smul hψ_deriv
  have hh_deriv_at : ∀ ξ : Space d, DifferentiableAt ℝ h ξ ∧
      ‖fderiv ℝ h ξ‖ ≤ 2 * Real.pi * ‖ψ ξ‖ + 2 * Real.pi * ‖ξ‖ * ‖fderiv ℝ ψ ξ‖ := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : HasFDerivAt h (0 : Space d →L[ℝ] ℂ) 0 := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro c hc
        have hcont : ContinuousAt ψ 0 := ψ.continuous.continuousAt
        have hball : ∀ᶠ y in 𝓝 (0 : Space d), ‖ψ y‖ ≤ c / (2 * Real.pi) := by
          have := hcont.eventually (Metric.closedBall_mem_nhds (ψ 0) (show 0 < c / (2 * Real.pi) by positivity))
          filter_upwards [this] with y hy
          simpa [hψ0, mem_closedBall_zero_iff] using hy
        filter_upwards [hball] with y hy
        simp only [zero_add, zero_apply, sub_zero, h, norm_zero, mul_zero,
          zero_smul, norm_smul]
        rw [Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi * ‖y‖ by positivity)]
        calc 2 * Real.pi * ‖y‖ * ‖ψ y‖
            ≤ 2 * Real.pi * ‖y‖ * (c / (2 * Real.pi)) := by gcongr
          _ = c * ‖y‖ := by field_simp [Real.pi_ne_zero]
      refine ⟨h0.differentiableAt, ?_⟩
      rw [h0.fderiv, norm_zero]
      positivity
    · have hnx : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hh_fderiv := hh_fderiv_ne ξ hξ
      refine ⟨hh_fderiv.differentiableAt, ?_⟩
      rw [hh_fderiv.fderiv]
      have hsmulR : ‖((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (ψ ξ)‖ ≤
          ‖(2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ‖ * ‖ψ ξ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ) v‖ * ‖ψ ξ‖
            ≤ (‖(2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ‖ * ‖v‖) * ‖ψ ξ‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
          _ = ‖(2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ‖ * ‖ψ ξ‖ * ‖v‖ := by ring
      calc ‖(2 * Real.pi * ‖ξ‖) • fderiv ℝ ψ ξ +
              ((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (ψ ξ)‖
          ≤ ‖(2 * Real.pi * ‖ξ‖) • fderiv ℝ ψ ξ‖ +
              ‖((2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ).smulRight (ψ ξ)‖ := norm_add_le _ _
        _ ≤ 2 * Real.pi * ‖ξ‖ * ‖fderiv ℝ ψ ξ‖ +
              ‖(2 * Real.pi * ‖ξ‖⁻¹) • innerSL ℝ ξ‖ * ‖ψ ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact add_le_add_right hsmulR _
        _ = 2 * Real.pi * ‖ψ ξ‖ + 2 * Real.pi * ‖ξ‖ * ‖fderiv ℝ ψ ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
            have : 2 * Real.pi * ‖ξ‖⁻¹ * ‖ξ‖ = 2 * Real.pi := by field_simp [hnx.ne']
            rw [this]
            ring
  have hh_diff : Differentiable ℝ h := fun ξ => (hh_deriv_at ξ).1
  have hh'_int : Integrable (fderiv ℝ h) volume := by
    have hψ_int : Integrable (fun ξ : Space d => 2 * Real.pi * ‖ψ ξ‖) volume :=
      ψ.integrable.norm.const_mul (2 * Real.pi)
    have hψ'_int : Integrable (fun ξ : Space d => 2 * Real.pi * ‖ξ‖ * ‖fderiv ℝ ψ ξ‖) volume := by
      have h1 := ψ.integrable_pow_mul_iteratedFDeriv volume 1 1
      refine Integrable.mono' (h1.const_mul (2 * Real.pi)) ?_ ?_
      · have hc : Continuous (fderiv ℝ ψ) := (ψ.smooth 2).continuous_fderiv (by norm_num)
        exact ((continuous_const.mul continuous_norm).mul hc.norm).aestronglyMeasurable
      · filter_upwards with ξ
        rw [Real.norm_of_nonneg (by positivity), pow_one, norm_iteratedFDeriv_one, mul_assoc]
    refine Integrable.mono' (hψ_int.add hψ'_int) (measurable_fderiv ℝ h).aestronglyMeasurable ?_
    filter_upwards with ξ
    exact (hh_deriv_at ξ).2
  have hff := Real.fourier_fderiv hh_int hh_diff hh'_int
  set C₂ : ℝ := (2 * Real.pi)⁻¹ * ∫ ξ : Space d, ‖fderiv ℝ h ξ‖ ∂volume
  have hC2_nn : 0 ≤ C₂ := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨C₁, C₂, hC1_nn, hC2_nn, hbound1, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, hC2_nn]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hval := congrFun hff (-x)
    have hnorm_lhs : ‖𝓕 (fderiv ℝ h) (-x)‖ ≤ ∫ ξ : Space d, ‖fderiv ℝ h ξ‖ ∂volume := by
      rw [Real.fourier_eq]
      calc ‖∫ ξ : Space d, Real.fourierChar (-(⟪ξ, -x⟫)) • fderiv ℝ h ξ ∂volume‖
          ≤ ∫ ξ : Space d, ‖Real.fourierChar (-(⟪ξ, -x⟫)) • fderiv ℝ h ξ‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ = ∫ ξ : Space d, ‖fderiv ℝ h ξ‖ ∂volume := by
            congr 1; ext ξ
            rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    have hnorm_rhs : 2 * Real.pi * ‖x‖ * ‖absNabla φ x‖ ≤ ‖VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 h) (-x)‖ := by
      have happly := ContinuousLinearMap.le_opNorm
        (VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 h) (-x)) (‖x‖⁻¹ • x)
      have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ hnx.ne']
      rw [hunit, mul_one] at happly
      refine le_trans ?_ happly
      have heval : (VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 h) (-x)) (‖x‖⁻¹ • x) =
          (-(2 * (Real.pi : ℂ) * Complex.I)) * ((‖x‖ : ℂ) * absNabla φ x) := by
        simp only [VectorFourier.fourierSMulRight, smul_apply, ContinuousLinearMap.smulRight_apply,
          neg_apply, Complex.real_smul, smul_eq_mul]
        have hinner : -((innerSL ℝ) (-x)) (‖x‖⁻¹ • x) = ‖x‖ := by
          change -⟪-x, ‖x‖⁻¹ • x⟫ = ‖x‖
          rw [inner_neg_left, neg_neg, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hnx.ne']
        rw [hinner, (Real.fourierInv_eq_fourier_neg h x).symm]
        rfl
      rw [heval, norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hnx.le, mul_assoc]
    rw [← hval] at hnorm_rhs
    have hcomb : 2 * Real.pi * ‖x‖ * ‖absNabla φ x‖ ≤ ∫ ξ : Space d, ‖fderiv ℝ h ξ‖ ∂volume :=
      hnorm_rhs.trans hnorm_lhs
    have hdiv : ‖x‖ * ‖absNabla φ x‖ ≤ C₂ := by
      simp only [C₂]
      have hpi : 0 < 2 * Real.pi := by positivity
      calc ‖x‖ * ‖absNabla φ x‖ = (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖x‖ * ‖absNabla φ x‖) := by
            field_simp [hpi.ne']
        _ ≤ (2 * Real.pi)⁻¹ * ∫ ξ : Space d, ‖fderiv ℝ h ξ‖ ∂volume :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
    exact hdiv

private lemma dyadic_sum_bound {d : ℕ} {g : Space d → ℂ} {C₁ C₂ : ℝ}
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (h1 : ∀ x : Space d, ‖g x‖ ≤ C₁ * ‖x‖)
    (h2 : ∀ x : Space d, ‖x‖ * ‖g x‖ ≤ C₂)
    (N : ℕ) (x : Space d) :
    ∑ k ∈ Finset.range N, ‖g ((2 : ℝ) ^ k • x)‖ ≤ 2 * C₁ + 2 * C₂ := by
  by_cases hx : x = 0
  · subst hx
    have hg0 : g 0 = 0 := by
      have := h1 0
      simpa using this
    simp [hg0]
    linarith
  · set r : ℝ := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    set S₁ := (Finset.range N).filter fun k => (2 : ℝ) ^ k * r ≤ 1
    set S₂ := (Finset.range N).filter fun k => ¬((2 : ℝ) ^ k * r ≤ 1)
    have hsplit : ∑ k ∈ Finset.range N, ‖g ((2 : ℝ) ^ k • x)‖ =
        (∑ k ∈ S₁, ‖g ((2 : ℝ) ^ k • x)‖) + ∑ k ∈ S₂, ‖g ((2 : ℝ) ^ k • x)‖ :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range N) _ _).symm
    rw [hsplit]
    have hsum1 : ∑ k ∈ S₁, ‖g ((2 : ℝ) ^ k • x)‖ ≤ 2 * C₁ := by
      by_cases hne : S₁.Nonempty
      · set m := S₁.max' hne
        have hm_mem : m ∈ S₁ := Finset.max'_mem S₁ hne
        have hm_le : (2 : ℝ) ^ m * r ≤ 1 := (Finset.mem_filter.mp hm_mem).2
        have hsub : S₁ ⊆ Finset.range (m + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S₁ k hk))
        have hgeom : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (m + 1) - 1 := by
          have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (m + 1)
          norm_num at this
          exact this
        calc ∑ k ∈ S₁, ‖g ((2 : ℝ) ^ k • x)‖
            ≤ ∑ k ∈ S₁, C₁ * ((2 : ℝ) ^ k * r) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have := h1 ((2 : ℝ) ^ k • x)
              rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at this
          _ ≤ ∑ k ∈ Finset.range (m + 1), C₁ * ((2 : ℝ) ^ k * r) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = C₁ * r * ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = C₁ * r * ((2 : ℝ) ^ (m + 1) - 1) := by rw [hgeom]
          _ ≤ C₁ * r * (2 * (2 : ℝ) ^ m) := by
              gcongr
              rw [pow_succ']
              linarith
          _ = 2 * C₁ * ((2 : ℝ) ^ m * r) := by ring
          _ ≤ 2 * C₁ * 1 := by gcongr
          _ = 2 * C₁ := mul_one _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        linarith
    have hsum2 : ∑ k ∈ S₂, ‖g ((2 : ℝ) ^ k • x)‖ ≤ 2 * C₂ := by
      by_cases hne : S₂.Nonempty
      · set m := S₂.min' hne
        have hm_mem : m ∈ S₂ := Finset.min'_mem S₂ hne
        have hm_gt : 1 < (2 : ℝ) ^ m * r := lt_of_not_ge (Finset.mem_filter.mp hm_mem).2
        have hgeom_half : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ j ≤ 2 := by
          intro n
          have hsum := geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1) n
          have hpos : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
          have hrew : (((2 : ℝ)⁻¹) ^ n - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - ((2 : ℝ)⁻¹) ^ n) := by ring
          linarith
        calc ∑ k ∈ S₂, ‖g ((2 : ℝ) ^ k • x)‖
            ≤ ∑ k ∈ S₂, C₂ * ((2 : ℝ) ^ k * r)⁻¹ := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h2k := h2 ((2 : ℝ) ^ k • x)
              rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2k
              have hpos : 0 < (2 : ℝ) ^ k * r := by positivity
              calc ‖g ((2 : ℝ) ^ k • x)‖ = ((2 : ℝ) ^ k * r) * ‖g ((2 : ℝ) ^ k • x)‖ *
                    ((2 : ℝ) ^ k * r)⁻¹ := by field_simp [hpos.ne']
                _ ≤ C₂ * ((2 : ℝ) ^ k * r)⁻¹ := mul_le_mul_of_nonneg_right h2k (by positivity)
          _ = C₂ * ((2 : ℝ) ^ m * r)⁻¹ * ∑ k ∈ S₂, ((2 : ℝ)⁻¹) ^ (k - m) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hmk : m ≤ k := Finset.min'_le S₂ k hk
              have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - m) := by
                rw [← pow_add, Nat.add_sub_of_le hmk]
              rw [hpow, inv_pow]
              field_simp [hr.ne', pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0),
                pow_ne_zero (k - m) (by norm_num : (2 : ℝ) ≠ 0)]
          _ ≤ C₂ * ((2 : ℝ) ^ m * r)⁻¹ * ∑ j ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ j := by
              gcongr
              have himg : S₂.image (fun k => k - m) ⊆ Finset.range N := by
                intro j hj
                rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
                exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le k m)
                  (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
              have hinj : Set.InjOn (fun k => k - m) S₂ := fun k₁ hk₁ k₂ hk₂ heq => by
                have h1 := Finset.min'_le S₂ k₁ hk₁
                have h2 := Finset.min'_le S₂ k₂ hk₂
                dsimp only at heq
                omega
              calc ∑ k ∈ S₂, ((2 : ℝ)⁻¹) ^ (k - m)
                  = ∑ j ∈ S₂.image (fun k => k - m), ((2 : ℝ)⁻¹) ^ j :=
                    (Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h => hinj hk₁ hk₂ h)).symm
                _ ≤ ∑ j ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
          _ ≤ C₂ * 1 * 2 := by
              have hinv_le : ((2 : ℝ) ^ m * r)⁻¹ ≤ 1 := by
                rw [inv_le_one₀ (by positivity)]
                exact hm_gt.le
              exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hC2) (hgeom_half N)
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 2 * C₂ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        linarith
    exact add_le_add hsum1 hsum2

private lemma not_hardy_bound_at_top {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
      eLpNorm (fun x : Space d => u x / (‖x‖ : ℂ)) ⊤ volume ≤
        (C : ℝ≥0∞) * eLpNorm (absNabla u) ⊤ volume := by
  rintro ⟨C, hC⟩
  have hd0 : 0 < d := by omega
  set φ : SchwartzMap (Space d) ℂ := bumpTest hd0
  obtain ⟨C₁, C₂, hC1, hC2, hb1, hb2⟩ := absNabla_odd_bounds φ (bumpTest_odd hd0)
  set M : ℝ := 2 * C₁ + 2 * C₂
  have hM_nn : 0 ≤ M := by linarith
  -- Choose N strictly larger than C * M + 1
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) * M + 1)
  have hN_pos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    simp only [Nat.cast_zero] at hN
    have : (0 : ℝ) ≤ (C : ℝ) * M := mul_nonneg C.2 hM_nn
    linarith
  let term : ℕ → SchwartzMap (Space d) ℂ := fun k =>
    ((2 : ℝ) ^ k)⁻¹ •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE ((2 : ℝ) ^ k) (by positivity)) φ
  set uN : SchwartzMap (Space d) ℂ := ∑ k ∈ Finset.range N, term k
  have huN_odd : ∀ x : Space d, uN (-x) = -uN x := by
    intro x
    simp only [uN, sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((2 : ℝ) ^ k)⁻¹ • φ ((2 : ℝ) ^ k • (-x)) = -(((2 : ℝ) ^ k)⁻¹ • φ ((2 : ℝ) ^ k • x))
    rw [smul_neg, bumpTest_odd hd0, smul_neg]
  have huN_zero : ZeroSphericalMean uN := zeroSphericalMean_of_odd uN huN_odd
  -- Upper bound on eLpNorm (absNabla uN) ⊤ volume
  have hupper : eLpNorm (absNabla uN) ⊤ volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have habs : absNabla uN x = ∑ k ∈ Finset.range N, absNabla φ ((2 : ℝ) ^ k • x) := by
      simp only [uN, absNabla_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [term, absNabla_smul_real, absNabla_scale]
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [habs]
    exact (norm_sum_le _ _).trans (dyadic_sum_bound hC1 hC2 hb1 hb2 N x)
  -- Lower bound on eLpNorm (uN / ‖·‖) ⊤ volume: > N - 1 on a nonempty open set!
  have hlower : ENNReal.ofReal ((N : ℝ) - 1) ≤
      eLpNorm (fun x : Space d => uN x / (‖x‖ : ℂ)) ⊤ volume := by
    rw [eLpNorm_exponent_top]
    set r0 : ℝ := ((2 : ℝ) ^ N)⁻¹
    have hr0 : 0 < r0 := by positivity
    let U : Set (Space d) :=
      {x : Space d | 0 < ‖x‖ ∧ ‖x‖ < r0 ∧ ((N : ℝ) - 1) * ‖x‖ < (N : ℝ) * |x ⟨0, hd0⟩|}
    have hU_open : IsOpen U := by
      have h1 : IsOpen {x : Space d | (0 : ℝ) < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have h2 : IsOpen {x : Space d | ‖x‖ < r0} := isOpen_lt continuous_norm continuous_const
      have h3 : IsOpen {x : Space d | ((N : ℝ) - 1) * ‖x‖ < (N : ℝ) * |x ⟨0, hd0⟩|} :=
        isOpen_lt (continuous_const.mul continuous_norm)
          (continuous_const.mul
            (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hd0⟩ : Fin d)).continuous))
      exact h1.inter (h2.inter h3)
    have hU_nonempty : U.Nonempty := by
      refine ⟨(r0 / 2) • unitVec hd0, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVec, mul_one]; positivity
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVec, mul_one]; linarith
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVec, mul_one]
        have hcoord : ((r0 / 2) • unitVec hd0) ⟨0, hd0⟩ = r0 / 2 := by
          simp [unitVec]
        rw [hcoord, abs_of_pos (by positivity)]
        linarith
    have hU_pos : (volume : Measure (Space d)) U ≠ 0 := hU_open.measure_ne_zero volume hU_nonempty
    have hU_le : ∀ x ∈ U, ENNReal.ofReal ((N : ℝ) - 1) ≤ ‖uN x / (‖x‖ : ℂ)‖ₑ := by
      intro x hx
      have hnx : 0 < ‖x‖ := hx.1
      have hsmall : ‖x‖ < r0 := hx.2.1
      have hval : uN x = (N : ℝ) • (x ⟨0, hd0⟩ : ℂ) := by
        simp only [uN, sum_apply]
        have hterm : ∀ k ∈ Finset.range N, term k x = (x ⟨0, hd0⟩ : ℂ) := by
          intro k hk
          have hkN : k < N := Finset.mem_range.mp hk
          have hnorm_k : ‖(2 : ℝ) ^ k • x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N :=
              pow_le_pow_right₀ (by norm_num) hkN.le
            calc (2 : ℝ) ^ k * ‖x‖ ≤ (2 : ℝ) ^ N * r0 :=
                  mul_le_mul hpow hsmall.le hnx.le (by positivity)
              _ = 1 := by
                  simp only [r0]
                  exact mul_inv_cancel₀ (by positivity)
          change ((2 : ℝ) ^ k)⁻¹ • φ ((2 : ℝ) ^ k • x) = (x ⟨0, hd0⟩ : ℂ)
          rw [bumpTest_eq_coord hd0 hnorm_k]
          simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
            Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_mul]
          have hne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp [Complex.real_smul]
      rw [← ofReal_norm, hval, norm_div, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg N),
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hnx.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hnx]
      exact hx.2.2.le
    by_contra hlt
    push Not at hlt
    have hae : ∀ᵐ x : Space d ∂volume, ‖uN x / (‖x‖ : ℂ)‖ₑ ≤
        eLpNormEssSup (fun x : Space d => uN x / (‖x‖ : ℂ)) volume :=
      ae_le_eLpNormEssSup
    have hsub : U ⊆ {x : Space d | ¬‖uN x / (‖x‖ : ℂ)‖ₑ ≤
        eLpNormEssSup (fun x : Space d => uN x / (‖x‖ : ℂ)) volume} := by
      intro x hx hle
      exact not_lt_of_ge (hU_le x hx |>.trans hle) hlt
    exact hU_pos (measure_mono_null hsub (ae_iff.mp hae))
  -- Contradiction from `N - 1 ≤ C * M`
  have hchain : ENNReal.ofReal ((N : ℝ) - 1) ≤ ENNReal.ofReal ((C : ℝ) * M) := by
    calc ENNReal.ofReal ((N : ℝ) - 1)
        ≤ eLpNorm (fun x : Space d => uN x / (‖x‖ : ℂ)) ⊤ volume := hlower
      _ ≤ (C : ℝ≥0∞) * eLpNorm (absNabla uN) ⊤ volume := hC uN huN_zero
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal M := mul_le_mul_right hupper _
      _ = ENNReal.ofReal ((C : ℝ) * M) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_mul C.2).symm
  have hreal : (N : ℝ) - 1 ≤ (C : ℝ) * M := by
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.2 hM_nn)).mp hchain
  linarith

/-! ### Section 6: Main Theorem -/

theorem solution :
    ∀ (d : ℕ) (_hd : 3 ≤ d) (p : ℝ≥0∞) (_hp : 1 ≤ p),
      (∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
        eLpNorm (fun x : Space d => u x / (‖x‖ : ℂ)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm (absNabla u) p volume) ↔ p < ⊤ := by
  intro d hd p hp
  constructor
  · intro hex
    by_contra hnot
    have htop : p = ⊤ := top_le_iff.mp (le_of_not_gt hnot)
    subst htop
    exact not_hardy_bound_at_top hd hex
  · exact hardy_bound_of_lt_top hd hp

end
end OMA.P_mo_248211

theorem OMA.solution : type_of% @OMA.S_mo_248211.main := OMA.P_mo_248211.solution

