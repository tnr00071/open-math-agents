import OMAStatements.S_mo_310695

namespace OMA.P_mo_310695

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff

/-! ### Part 1: Universe-polymorphic lifting from `Type 0` -/

private structure LiftGrp (Γ : Type) : Type u where
  val : ULift.{u} Γ

private def LiftGrp.up {Γ : Type} (g : Γ) : LiftGrp.{u} Γ :=
  ⟨ULift.up g⟩

private def LiftGrp.down {Γ : Type} (g : LiftGrp.{u} Γ) : Γ :=
  g.val.down

private lemma LiftGrp.ext {Γ : Type} {a b : LiftGrp.{u} Γ} (h : a.down = b.down) : a = b := by
  cases a with
  | mk va =>
    cases b with
    | mk vb =>
      cases va
      cases vb
      cases h
      rfl

private instance {Γ : Type} [Group Γ] : Group (LiftGrp.{u} Γ) where
  mul a b := LiftGrp.up (a.down * b.down)
  one := LiftGrp.up 1
  inv a := LiftGrp.up a.down⁻¹
  mul_assoc a b c := LiftGrp.ext (mul_assoc a.down b.down c.down)
  one_mul a := LiftGrp.ext (one_mul a.down)
  mul_one a := LiftGrp.ext (mul_one a.down)
  inv_mul_cancel a := LiftGrp.ext (inv_mul_cancel a.down)

private instance {Γ : Type} [Countable Γ] : Countable (LiftGrp.{u} Γ) :=
  Function.Injective.countable (f := LiftGrp.down) fun _ _ h => LiftGrp.ext h

private structure LiftSpc (X : Type) : Type u where
  val : ULift.{u} X

private def LiftSpc.up {X : Type} (x : X) : LiftSpc.{u} X :=
  ⟨ULift.up x⟩

private def LiftSpc.down {X : Type} (x : LiftSpc.{u} X) : X :=
  x.val.down

private lemma LiftSpc.ext {X : Type} {a b : LiftSpc.{u} X} (h : a.down = b.down) : a = b := by
  cases a with
  | mk va =>
    cases b with
    | mk vb =>
      cases va
      cases vb
      cases h
      rfl

private instance {X : Type} [MeasurableSpace X] : MeasurableSpace (LiftSpc.{u} X) :=
  MeasurableSpace.comap LiftSpc.down inferInstance

private def liftSpcEquiv (X : Type) [MeasurableSpace X] : X ≃ᵐ LiftSpc.{u} X where
  toFun := LiftSpc.up
  invFun := LiftSpc.down
  left_inv _ := rfl
  right_inv _ := LiftSpc.ext rfl
  measurable_toFun := by
    refine measurable_iff_comap_le.mpr ?_
    change MeasurableSpace.comap LiftSpc.up (MeasurableSpace.comap LiftSpc.down inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp]
    have hcomp : LiftSpc.down ∘ LiftSpc.up = (id : X → X) := rfl
    rw [hcomp, MeasurableSpace.comap_id]
  measurable_invFun := measurable_iff_comap_le.mpr le_rfl

private instance {Γ X : Type} [Group Γ] [MulAction Γ X] :
    MulAction (LiftGrp.{u_1} Γ) (LiftSpc.{u_2} X) where
  smul g x := LiftSpc.up (g.down • x.down)
  one_smul x := LiftSpc.ext (one_smul Γ x.down)
  mul_smul g₁ g₂ x := LiftSpc.ext (mul_smul g₁.down g₂.down x.down)

private structure LiftReal : Type u where
  val : ULift.{u} ℝ

private def LiftReal.up (r : ℝ) : LiftReal.{u} :=
  ⟨ULift.up r⟩

private def LiftReal.down (r : LiftReal.{u}) : ℝ :=
  r.val.down

private lemma LiftReal.ext {a b : LiftReal.{u}} (h : a.down = b.down) : a = b := by
  cases a with
  | mk va =>
    cases b with
    | mk vb =>
      cases va
      cases vb
      cases h
      rfl

private lemma LiftReal.down_injective : Function.Injective (LiftReal.down : LiftReal.{u} → ℝ) :=
  fun _ _ h => LiftReal.ext h

private instance : MetricSpace LiftReal.{u} :=
  MetricSpace.induced LiftReal.down LiftReal.down_injective inferInstance

private def liftRealIso : ℝ ≃ᵢ LiftReal.{u} where
  toFun := LiftReal.up
  invFun := LiftReal.down
  left_inv _ := rfl
  right_inv _ := LiftReal.ext rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

private instance : CompleteSpace LiftReal.{u} :=
  liftRealIso.completeSpace_iff.mp inferInstance

private instance : TopologicalSpace.SeparableSpace LiftReal.{u} :=
  ⟨⟨Set.range (LiftReal.up ∘ ((↑) : ℚ → ℝ)), Set.countable_range _,
    (liftRealIso.surjective.denseRange.comp Rat.denseRange_cast liftRealIso.continuous)⟩⟩

private lemma lift_stronglyErgodic {Γ X : Type} [Group Γ] [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] [MulAction Γ X]
    (hSE : OMA.S_mo_310695.StronglyErgodic Γ μ₀) :
    let μ : Measure (LiftSpc.{u_2} X) := μ₀.map (liftSpcEquiv.{u_2} X)
    let _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (liftSpcEquiv X).measurable.aemeasurable
    OMA.S_mo_310695.StronglyErgodic (LiftGrp.{u_1} Γ) μ := by
  intro μ
  let e : X ≃ᵐ LiftSpc.{u_2} X := liftSpcEquiv.{u_2} X
  have he_mp : MeasurePreserving e μ₀ μ := ⟨e.measurable, rfl⟩
  have he_symm_mp : MeasurePreserving e.symm μ μ₀ := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [show μ = μ₀.map e from rfl, Measure.map_map e.symm.measurable e.measurable]
    simp [e]
  refine ⟨?_, ?_⟩
  · intro γ
    have hcomp : (fun x : LiftSpc.{u_2} X => γ • x) = e ∘ (fun x : X => γ.down • x) ∘ e.symm := by
      ext x
      rfl
    rw [hcomp]
    exact he_mp.comp ((hSE.1 γ.down).comp he_symm_mp)
  · intro A hA hlim
    let A₀ : ℕ → Set X := fun n => e ⁻¹' (A n)
    have hA₀ : ∀ n, MeasurableSet (A₀ n) := fun n => e.measurable (hA n)
    have hreal : ∀ n, μ.real (A n) = μ₀.real (A₀ n) := by
      intro n
      rw [Measure.real, Measure.real, show μ = μ₀.map e from rfl,
        Measure.map_apply e.measurable (hA n)]
    have hpre : ∀ (γ : Γ) (n : ℕ),
        e ⁻¹' (symmDiff (A n) ((fun x : LiftSpc.{u_2} X => LiftGrp.up.{u_1} γ • x) '' A n)) =
          symmDiff (A₀ n) ((fun x : X => γ • x) '' A₀ n) := by
      intro γ n
      ext x
      simp only [Set.mem_preimage, Set.mem_symmDiff, Set.mem_image, A₀]
      have himg : (∃ y ∈ A n, LiftGrp.up.{u_1} γ • y = e x) ↔ ∃ y ∈ e ⁻¹' A n, γ • y = x := by
        constructor
        · rintro ⟨y, hy, hye⟩
          refine ⟨e.symm y, ?_, ?_⟩
          · simpa [e] using hy
          · exact congrArg LiftSpc.down hye
        · rintro ⟨y, hy, hyx⟩
          refine ⟨e y, hy, LiftSpc.ext hyx⟩
      simp [himg]
    have hlim₀ : ∀ γ : Γ,
        Tendsto (fun n => μ₀.real (symmDiff (A₀ n) ((fun x : X => γ • x) '' A₀ n))) atTop (𝓝 0) := by
      intro γ
      have hγ := hlim (LiftGrp.up.{u_1} γ)
      have heq : ∀ n, μ.real (symmDiff (A n) ((fun x : LiftSpc.{u_2} X => LiftGrp.up.{u_1} γ • x) '' A n)) =
          μ₀.real (symmDiff (A₀ n) ((fun x : X => γ • x) '' A₀ n)) := by
        intro n
        have hms : MeasurableSet (symmDiff (A n) ((fun x : LiftSpc.{u_2} X => LiftGrp.up.{u_1} γ • x) '' A n)) := by
          refine (hA n).symmDiff ?_
          have hset : (fun x : LiftSpc.{u_2} X => LiftGrp.up.{u_1} γ • x) '' A n =
              (fun x : LiftSpc.{u_2} X => (LiftGrp.up.{u_1} γ)⁻¹ • x) ⁻¹' (A n) := by
            ext x
            simp only [Set.mem_image, Set.mem_preimage]
            constructor
            · rintro ⟨y, hy, rfl⟩
              simpa [inv_smul_smul] using hy
            · intro hx
              exact ⟨(LiftGrp.up.{u_1} γ)⁻¹ • x, hx, smul_inv_smul _ _⟩
          rw [hset]
          have hmeas_act : Measurable (fun x : LiftSpc.{u_2} X => (LiftGrp.up.{u_1} γ)⁻¹ • x) := by
            have hcomp : (fun x : LiftSpc.{u_2} X => (LiftGrp.up.{u_1} γ)⁻¹ • x) =
                e ∘ (fun x : X => γ⁻¹ • x) ∘ e.symm := by
              ext x; rfl
            rw [hcomp]
            exact e.measurable.comp ((hSE.1 γ⁻¹).measurable.comp e.symm.measurable)
          exact hmeas_act (hA n)
        rw [Measure.real, Measure.real, show μ = μ₀.map e from rfl,
          Measure.map_apply e.measurable hms, hpre γ n]
      simpa only [heq] using hγ
    have hres := hSE.2 A₀ hA₀ hlim₀
    simpa only [hreal] using hres

private theorem disproof_of_type0 {Γ₀ X₀ : Type} [Group Γ₀] [Countable Γ₀]
    [MeasurableSpace X₀] (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀] [MulAction Γ₀ X₀]
    (hSE : OMA.S_mo_310695.StronglyErgodic Γ₀ μ₀)
    (σ₀ : ℕ → X₀ → ℝ)
    (hmeas : ∀ k, Measurable (σ₀ k))
    (hinv : ∀ x : X₀, ∀ γ : Γ₀,
      Tendsto (fun k => dist (σ₀ k x) (σ₀ k (γ • x))) atTop (𝓝 0))
    (hnot : ¬ ∀ᵐ p ∂(μ₀.prod μ₀),
      Tendsto (fun k => dist (σ₀ k p.1) (σ₀ k p.2)) atTop (𝓝 0)) :
    ¬ (∀ (Γ : Type u_1) [Group Γ] [Countable Γ]
      (X : Type u_2) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      [MulAction Γ X],
      (OMA.S_mo_310695.StronglyErgodic Γ μ →
        ∀ (Y : Type u_3) [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y],
          let _ : MeasurableSpace Y := borel Y
          ∀ σ : ℕ → X → Y,
            ((∀ k, Measurable (σ k)) →
              ((∀ᵐ x ∂μ, ∀ γ : Γ,
                Tendsto (fun k => dist (σ k x) (σ k (γ • x))) atTop (𝓝 0)) →
                (∀ᵐ p ∂(μ.prod μ),
                  Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0)))))) := by
  intro hmain
  let e : X₀ ≃ᵐ LiftSpc.{u_2} X₀ := liftSpcEquiv.{u_2} X₀
  let μ : Measure (LiftSpc.{u_2} X₀) := μ₀.map e
  have hprob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  let σ : ℕ → LiftSpc.{u_2} X₀ → LiftReal.{u_3} := fun k x => LiftReal.up (σ₀ k x.down)
  have hSE' : @OMA.S_mo_310695.StronglyErgodic (LiftGrp.{u_1} Γ₀) _ (LiftSpc.{u_2} X₀) _ μ hprob _ :=
    lift_stronglyErgodic hSE
  have hmeas' : ∀ k, @Measurable (LiftSpc.{u_2} X₀) LiftReal.{u_3} _ (borel LiftReal.{u_3}) (σ k) := by
    intro k
    refine measurable_generateFrom fun U hU => ?_
    have hU' : MeasurableSet (LiftReal.up ⁻¹' U) :=
      (hU.preimage liftRealIso.continuous).measurableSet
    exact e.symm.measurable (hmeas k hU')
  have hinv' : ∀ᵐ x ∂μ, ∀ γ : LiftGrp.{u_1} Γ₀,
      Tendsto (fun k => dist (σ k x) (σ k (γ • x))) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun x γ => hinv x.down γ.down
  have hconcl : ∀ᵐ p ∂(μ.prod μ),
      Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0) :=
    @hmain (LiftGrp.{u_1} Γ₀) _ _ (LiftSpc.{u_2} X₀) _ μ hprob _ hSE'
      LiftReal.{u_3} _ _ _ σ hmeas' hinv'
  have hprod_mp : MeasurePreserving (Prod.map e e) (μ₀.prod μ₀) (μ.prod μ) :=
    ⟨e.measurable.prodMap e.measurable,
      (Measure.map_prod_map μ₀ μ₀ e.measurable e.measurable).symm⟩
  have hconcl₀ : ∀ᵐ p ∂(μ₀.prod μ₀),
      Tendsto (fun k => dist (σ₀ k p.1) (σ₀ k p.2)) atTop (𝓝 0) :=
    hprod_mp.quasiMeasurePreserving.ae hconcl
  exact hnot hconcl₀

/-! ### Part 2: The Bernoulli shift of `FreeGroup Bool` and its strong ergodicity -/

private abbrev G := FreeGroup Bool

private def ga : G := FreeGroup.of true
private def gb : G := FreeGroup.of false

private instance : Countable G :=
  Function.Injective.countable FreeGroup.toWord_injective

private abbrev Space := G → Bool

private noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma coin_singleton (b : Bool) : coin {b} = 1 / 2 := by
  cases b <;> simp [coin]

private instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two]

private noncomputable def μ₀ : Measure Space :=
  Measure.infinitePi (fun _ : G => coin)

private instance : IsProbabilityMeasure μ₀ :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : G => coin)))

private instance : MulAction G Space where
  smul g x h := x (g⁻¹ * h)
  one_smul x := by
    funext h
    change x (1⁻¹ * h) = x h
    simp
  mul_smul g₁ g₂ x := by
    funext h
    change x ((g₁ * g₂)⁻¹ * h) = x (g₂⁻¹ * (g₁⁻¹ * h))
    simp [mul_assoc]

private def smulEquiv (g : G) : Space ≃ᵐ Space :=
  MeasurableEquiv.piCongrLeft (fun _ : G => Bool) (Equiv.mulLeft g)

private lemma smulEquiv_apply (g : G) (x : Space) : smulEquiv g x = g • x := by
  funext h
  have h1 : Equiv.mulLeft g (g⁻¹ * h) = h := mul_inv_cancel_left g h
  have h2 := Equiv.piCongrLeft_apply_apply (P := fun _ : G => Bool) (Equiv.mulLeft g) x (g⁻¹ * h)
  rw [h1] at h2
  exact h2

private lemma measurePreserving_smulEquiv (g : G) :
    MeasurePreserving (smulEquiv g) μ₀ μ₀ := by
  refine ⟨(smulEquiv g).measurable, ?_⟩
  exact Measure.infinitePi_map_piCongrLeft (fun _ : G => coin) (Equiv.mulLeft g)

private lemma measurePreserving_smul (g : G) :
    MeasurePreserving (fun x : Space => g • x) μ₀ μ₀ := by
  have hfun : (fun x : Space => g • x) = smulEquiv g := by
    funext x
    exact (smulEquiv_apply g x).symm
  rw [hfun]
  exact measurePreserving_smulEquiv g

private lemma measurable_smul (g : G) : Measurable (fun x : Space => g • x) :=
  (measurePreserving_smul g).measurable

/-! #### Finite Walsh analysis on `K → Bool` -/

private def walsh (S : Finset G) (x : Space) : ℝ :=
  ∏ g ∈ S, if x g then (1 : ℝ) else -1

private def walshFin {K : Finset G} (T : Finset K) (y : K → Bool) : ℝ :=
  ∏ i ∈ T, if y i then (1 : ℝ) else -1

private lemma sum_walshFin_mul {K : Finset G} (y z : K → Bool) :
    ∑ T : Finset K, walshFin T y * walshFin T z = if y = z then (2 : ℝ) ^ K.card else 0 := by
  have hterm : ∀ T : Finset K,
      walshFin T y * walshFin T z = ∏ i ∈ T, if y i = z i then (1 : ℝ) else -1 := by
    intro T
    rw [walshFin, walshFin, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> cases z i <;> norm_num
  simp_rw [hterm]
  have hpow : (Finset.univ : Finset (Finset K)) = (Finset.univ : Finset K).powerset := by
    ext T
    simp only [Finset.mem_univ, Finset.mem_powerset, true_iff]
    exact Finset.subset_univ T
  rw [hpow, ← Finset.prod_one_add]
  by_cases hyz : y = z
  · subst hyz
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    norm_num
  · rw [if_neg hyz]
    have hex : ∃ i : K, y i ≠ z i := by
      by_contra h
      push Not at h
      exact hyz (funext h)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

private lemma pi_coin_singleton (K : Finset G) (y : K → Bool) :
    (Measure.pi (fun _ : K => coin)) {y} = (1 / 2 : ℝ≥0∞) ^ K.card := by
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp [coin_singleton]

private lemma integral_pi_coin (K : Finset G) (f : (K → Bool) → ℝ) :
    ∫ y, f y ∂Measure.pi (fun _ : K => coin) = (2 : ℝ)⁻¹ ^ K.card * ∑ y : K → Bool, f y := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, pi_coin_singleton, smul_eq_mul, ENNReal.toReal_pow, one_div,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [Finset.mul_sum]

private lemma finite_parseval (K : Finset G) (g : (K → Bool) → ℝ) :
    ∑ T : Finset K, (∫ y, g y * walshFin T y ∂Measure.pi (fun _ : K => coin)) ^ 2 =
      ∫ y, (g y) ^ 2 ∂Measure.pi (fun _ : K => coin) := by
  simp_rw [integral_pi_coin]
  have hstep : ∀ T : Finset K,
      ((2 : ℝ)⁻¹ ^ K.card * ∑ y : K → Bool, g y * walshFin T y) ^ 2 =
        ((2 : ℝ)⁻¹ ^ K.card) ^ 2 *
          ∑ y : K → Bool, ∑ z : K → Bool, g y * g z * (walshFin T y * walshFin T z) := by
    intro T
    rw [mul_pow, sq (∑ y : K → Bool, g y * walshFin T y), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp_rw [hstep, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ y : K → Bool,
      ∑ T : Finset K, ∑ z : K → Bool, g y * g z * (walshFin T y * walshFin T z) =
        (g y) ^ 2 * (2 : ℝ) ^ K.card := by
    intro y
    rw [Finset.sum_comm]
    have h1 : ∀ z : K → Bool,
        ∑ T : Finset K, g y * g z * (walshFin T y * walshFin T z) =
          g y * g z * if y = z then (2 : ℝ) ^ K.card else 0 := by
      intro z
      rw [← Finset.mul_sum, sum_walshFin_mul]
    simp_rw [h1, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sq]
  simp_rw [hinner, ← Finset.sum_mul]
  have h2 : ((2 : ℝ)⁻¹ ^ K.card) ^ 2 * (2 : ℝ) ^ K.card = (2 : ℝ)⁻¹ ^ K.card := by
    rw [sq, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
  calc
    ((2 : ℝ)⁻¹ ^ K.card) ^ 2 * ((∑ y : K → Bool, g y ^ 2) * 2 ^ K.card)
        = (((2 : ℝ)⁻¹ ^ K.card) ^ 2 * 2 ^ K.card) * ∑ y : K → Bool, g y ^ 2 := by ring
    _ = (2 : ℝ)⁻¹ ^ K.card * ∑ y : K → Bool, g y ^ 2 := by rw [h2]

private noncomputable def walshCoeff (f : Space → ℝ) (S : Finset G) : ℝ :=
  ∫ x, f x * walsh S x ∂μ₀

private lemma cylinder_parseval {K : Finset G} (g : (K → Bool) → ℝ) :
    ∑ S ∈ K.powerset, (walshCoeff (fun x => g (K.restrict x)) S) ^ 2 =
      ∫ x, (g (K.restrict x)) ^ 2 ∂μ₀ := by
  let emb : Finset K ↪ Finset G :=
    ⟨fun T => T.map ⟨Subtype.val, Subtype.val_injective⟩, fun T₁ T₂ h => by
      ext i
      have hi := Finset.ext_iff.mp h i.1
      simpa using hi⟩
  have hpow : K.powerset = Finset.univ.map emb := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_map, Finset.mem_univ, true_and, emb]
    constructor
    · intro hS
      refine ⟨S.attach.map ⟨fun (x : ↥S) => (⟨x.1, hS x.2⟩ : ↥K),
        fun a b h => Subtype.ext (congrArg (Subtype.val : ↥K → G) h)⟩, ?_⟩
      ext x
      change x ∈ (S.attach.map ⟨fun (y : ↥S) => (⟨y.1, hS y.2⟩ : ↥K),
          fun a b h => Subtype.ext (congrArg (Subtype.val : ↥K → G) h)⟩).map
          ⟨Subtype.val, Subtype.val_injective⟩ ↔ x ∈ S
      simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk,
        Subtype.exists]
      constructor
      · rintro ⟨a, ha, ⟨b, hb, hba⟩, hax⟩
        have hba' : b = a := congrArg (Subtype.val : ↥K → G) hba
        rw [← hax, ← hba']
        exact hb
      · intro hx
        exact ⟨x, hS hx, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨T, rfl⟩ x hx
      change x ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩ at hx
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
      rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact hy
  rw [hpow, Finset.sum_map]
  have hcoeff : ∀ T : Finset K,
      walshCoeff (fun x => g (K.restrict x)) (emb T) =
        ∫ y, g y * walshFin T y ∂Measure.pi (fun _ : K => coin) := by
    intro T
    unfold walshCoeff
    have hfun : (fun x : Space => g (K.restrict x) * walsh (emb T) x) =
        fun x => (fun y : K → Bool => g y * walshFin T y) (K.restrict x) := by
      ext x
      have hemb : emb T = T.map ⟨Subtype.val, Subtype.val_injective⟩ := rfl
      rw [hemb, walsh, Finset.prod_map]
      rfl
    rw [hfun, μ₀]
    exact integral_restrict_infinitePi (μ := fun _ : G => coin) (s := K)
      (f := fun y : K → Bool => g y * walshFin T y)
      Measurable.of_discrete.aestronglyMeasurable
  simp_rw [hcoeff]
  rw [finite_parseval, μ₀]
  exact (integral_restrict_infinitePi (μ := fun _ : G => coin) (s := K)
    (f := fun y : K → Bool => (g y) ^ 2)
    Measurable.of_discrete.aestronglyMeasurable).symm

private lemma walshCoeff_eq_zero_of_not_subset {K : Finset G} (g : (K → Bool) → ℝ)
    {S : Finset G} (hS : ¬ S ⊆ K) :
    walshCoeff (fun x => g (K.restrict x)) S = 0 := by
  let M : Finset G := K ∪ S
  have hKM : K ⊆ M := Finset.subset_union_left
  let gM : (M → Bool) → ℝ := fun y => g (fun i => y ⟨i.1, hKM i.2⟩)
  have hfg : ∀ x : Space, gM (M.restrict x) = g (K.restrict x) := fun _ => rfl
  have h1 := cylinder_parseval g
  have h2 := cylinder_parseval gM
  have h2' : ∑ U ∈ M.powerset, (walshCoeff (fun x => g (K.restrict x)) U) ^ 2 =
      ∫ x, (g (K.restrict x)) ^ 2 ∂μ₀ := by
    simpa only [hfg] using h2
  have hsum : ∑ U ∈ M.powerset, (walshCoeff (fun x => g (K.restrict x)) U) ^ 2 =
      ∑ U ∈ K.powerset, (walshCoeff (fun x => g (K.restrict x)) U) ^ 2 := by
    rw [h2', h1]
  have hsub : K.powerset ⊆ M.powerset := Finset.powerset_mono.mpr hKM
  have hdiff : ∑ U ∈ M.powerset \ K.powerset, (walshCoeff (fun x => g (K.restrict x)) U) ^ 2 = 0 := by
    have := Finset.sum_sdiff hsub (f := fun U => (walshCoeff (fun x => g (K.restrict x)) U) ^ 2)
    linarith
  have hSmem : S ∈ M.powerset \ K.powerset :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_right,
      by simpa [Finset.mem_powerset] using hS⟩
  have hsq : (walshCoeff (fun x => g (K.restrict x)) S) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hdiff S hSmem
  exact sq_eq_zero_iff.mp hsq

private lemma walsh_smul (S : Finset G) (γ : G) (x : Space) :
    walsh S (γ • x) = walsh (S.image (γ⁻¹ * ·)) x := by
  unfold walsh
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun s _ => rfl
  · intro u _ v _ h
    exact mul_left_cancel h

private lemma walshCoeff_comp_smul (f : Space → ℝ) (γ : G) (S : Finset G) :
    walshCoeff (fun x => f (γ • x)) S = walshCoeff f (S.image (γ * ·)) := by
  unfold walshCoeff
  have hcomp : ∫ x, f (γ • x) * walsh S x ∂μ₀ =
      ∫ x, f (γ • (smulEquiv γ⁻¹ x)) * walsh S (smulEquiv γ⁻¹ x) ∂μ₀ :=
    ((measurePreserving_smulEquiv γ⁻¹).integral_comp' (g := fun x => f (γ • x) * walsh S x)).symm
  rw [hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smulEquiv_apply, smul_inv_smul, walsh_smul, inv_inv]

private lemma walsh_norm_le_one (S : Finset G) (x : Space) : ‖walsh S x‖ ≤ 1 := by
  unfold walsh
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun g _ => ?_
  cases x g <;> norm_num

private lemma walsh_aestronglyMeasurable (S : Finset G) : AEStronglyMeasurable (walsh S) μ₀ := by
  have hfun : walsh S = (fun y : S → Bool => walshFin Finset.univ y) ∘ S.restrict := by
    ext x
    unfold walsh walshFin
    rw [← Finset.prod_attach S (fun g => if x g then (1 : ℝ) else -1)]
    rfl
  rw [hfun]
  exact (Measurable.of_discrete.comp (Finset.measurable_restrict S)).aestronglyMeasurable

private lemma walshCoeff_sub {f₁ f₂ : Space → ℝ}
    (hf₁ : Integrable f₁ μ₀) (hf₂ : Integrable f₂ μ₀) (S : Finset G) :
    walshCoeff (fun x => f₁ x - f₂ x) S = walshCoeff f₁ S - walshCoeff f₂ S := by
  have hi1 : Integrable (fun x => f₁ x * walsh S x) μ₀ :=
    hf₁.mul_bdd (walsh_aestronglyMeasurable S) (Filter.Eventually.of_forall (walsh_norm_le_one S))
  have hi2 : Integrable (fun x => f₂ x * walsh S x) μ₀ :=
    hf₂.mul_bdd (walsh_aestronglyMeasurable S) (Filter.Eventually.of_forall (walsh_norm_le_one S))
  unfold walshCoeff
  simp_rw [sub_mul]
  exact integral_sub hi1 hi2

private lemma walshCoeff_add {f₁ f₂ : Space → ℝ}
    (hf₁ : Integrable f₁ μ₀) (hf₂ : Integrable f₂ μ₀) (S : Finset G) :
    walshCoeff (fun x => f₁ x + f₂ x) S = walshCoeff f₁ S + walshCoeff f₂ S := by
  have hi1 : Integrable (fun x => f₁ x * walsh S x) μ₀ :=
    hf₁.mul_bdd (walsh_aestronglyMeasurable S) (Filter.Eventually.of_forall (walsh_norm_le_one S))
  have hi2 : Integrable (fun x => f₂ x * walsh S x) μ₀ :=
    hf₂.mul_bdd (walsh_aestronglyMeasurable S) (Filter.Eventually.of_forall (walsh_norm_le_one S))
  unfold walshCoeff
  simp_rw [add_mul]
  exact integral_add hi1 hi2

/-! #### Free action of `FreeGroup Bool` on nonempty finite subsets and paradoxical decomposition -/

private abbrev NonemptyFinsetG := {S : Finset G // S.Nonempty}

private instance : MulAction G NonemptyFinsetG where
  smul g S := ⟨S.1.image (g * ·), S.2.image _⟩
  one_smul S := by
    apply Subtype.ext
    change S.1.image (1 * ·) = S.1
    ext x
    simp
  mul_smul g₁ g₂ S := by
    apply Subtype.ext
    change S.1.image ((g₁ * g₂) * ·) = (S.1.image (g₂ * ·)).image (g₁ * ·)
    rw [Finset.image_image]
    congr 1
    funext x
    exact mul_assoc g₁ g₂ x

private lemma free_action_nonemptyFinset (g : G) (S : NonemptyFinsetG) (h : g • S = S) : g = 1 := by
  have hpow : ∀ n : ℕ, (g ^ n) • S = S := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, h]
  rcases S.2 with ⟨s₀, hs₀⟩
  have hmem : ∀ n : ℕ, g ^ n * s₀ ∈ S.1 := by
    intro n
    have hn : g ^ n * s₀ ∈ ((g ^ n) • S).1 := Finset.mem_image_of_mem _ hs₀
    rwa [hpow n] at hn
  have hnotinj : ¬ Function.Injective (fun n : Fin (S.1.card + 1) => (⟨g ^ (n : ℕ) * s₀, hmem n⟩ : S.1)) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hij, hne⟩
  have hval : g ^ (i : ℕ) * s₀ = g ^ (j : ℕ) * s₀ := congrArg Subtype.val hij
  have hpow_eq : g ^ (i : ℕ) = g ^ (j : ℕ) := mul_right_cancel hval
  have hij_ne : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · have hpos : (j : ℕ) - (i : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    have h1 : g ^ ((j : ℕ) - (i : ℕ)) = 1 ^ ((j : ℕ) - (i : ℕ)) := by
      rw [one_pow]
      have hadd : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := Nat.add_sub_of_le hlt.le
      apply mul_left_cancel (a := g ^ (i : ℕ))
      rw [← pow_add, hadd, mul_one, hpow_eq]
    exact IsMulTorsionFree.pow_left_injective hpos h1
  · have hpos : (i : ℕ) - (j : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hgt
    have h1 : g ^ ((i : ℕ) - (j : ℕ)) = 1 ^ ((i : ℕ) - (j : ℕ)) := by
      rw [one_pow]
      have hadd : (j : ℕ) + ((i : ℕ) - (j : ℕ)) = (i : ℕ) := Nat.add_sub_of_le hgt.le
      apply mul_left_cancel (a := g ^ (j : ℕ))
      rw [← pow_add, hadd, mul_one, ← hpow_eq]
    exact IsMulTorsionFree.pow_left_injective hpos h1

private noncomputable def orbitRep (S : NonemptyFinsetG) : NonemptyFinsetG :=
  Quotient.out (s := MulAction.orbitRel G NonemptyFinsetG) (Quotient.mk _ S)

private lemma orbitRep_smul (g : G) (S : NonemptyFinsetG) : orbitRep (g • S) = orbitRep S := by
  unfold orbitRep
  congr 1
  exact Quotient.sound ⟨g, rfl⟩

private lemma exists_orbitCoord (S : NonemptyFinsetG) : ∃ g : G, g • orbitRep S = S := by
  have hrel : (MulAction.orbitRel G NonemptyFinsetG).r (orbitRep S) S :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G NonemptyFinsetG) S))
  rcases hrel with ⟨g, hg⟩
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

private noncomputable def orbitCoord (S : NonemptyFinsetG) : G :=
  Classical.choose (exists_orbitCoord S)

private lemma orbitCoord_spec (S : NonemptyFinsetG) : orbitCoord S • orbitRep S = S :=
  Classical.choose_spec (exists_orbitCoord S)

private lemma orbitCoord_smul (g : G) (S : NonemptyFinsetG) :
    orbitCoord (g • S) = g * orbitCoord S := by
  have h1 : orbitCoord (g • S) • orbitRep S = (g * orbitCoord S) • orbitRep S := by
    rw [← orbitRep_smul g S, orbitCoord_spec (g • S), mul_smul, orbitRep_smul g S, orbitCoord_spec S]
  have h2 : ((g * orbitCoord S)⁻¹ * orbitCoord (g • S)) • orbitRep S = orbitRep S := by
    rw [mul_smul, h1, inv_smul_smul]
  have h3 := free_action_nonemptyFinset _ _ h2
  exact (inv_mul_eq_one.mp h3).symm

private def startsWith (c : Bool × Bool) (w : G) : Prop :=
  match w.toWord with
  | p :: _ => p = c
  | [] => False

private lemma startsWith_of_mul (x : Bool) (w : G) :
    startsWith (x, true) (FreeGroup.of x * w) ↔ ¬ startsWith (x, false) w := by
  have hred : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  have hmul : (FreeGroup.of x * w).toWord = FreeGroup.reduce ((x, true) :: w.toWord) := by
    have hmk : FreeGroup.of x * w = FreeGroup.mk ((x, true) :: w.toWord) := by
      nth_rw 1 [← FreeGroup.mk_toWord (x := w)]
      rw [FreeGroup.of, FreeGroup.mul_mk]
      rfl
    rw [hmk, FreeGroup.toWord_mk]
  cases hw : w.toWord with
  | nil =>
    simp [startsWith, hmul, hw]
  | cons p rest =>
    rw [hw] at hred hmul
    rcases p with ⟨y, b⟩
    by_cases hcond : y = x ∧ b = false
    · rcases hcond with ⟨rfl, rfl⟩
      have hred_rest : FreeGroup.IsReduced rest := by
        cases hrest : rest with
        | nil => exact FreeGroup.IsReduced.nil
        | cons q qs =>
          rw [hrest] at hred
          exact (FreeGroup.isReduced_cons_cons.mp hred).2
      have hstep : FreeGroup.reduce ((y, true) :: (y, false) :: rest) = rest := by
        calc
          FreeGroup.reduce ((y, true) :: (y, false) :: rest)
              = FreeGroup.reduce rest := FreeGroup.reduce.sound (Quot.sound FreeGroup.Red.Step.cons_not)
          _ = rest := hred_rest.reduce_eq
      have hne : ¬ startsWith (y, true) (FreeGroup.of y * w) := by
        rw [startsWith, hmul, hstep]
        cases hrest : rest with
        | nil => simp
        | cons q qs =>
          rw [hrest] at hred
          intro hq
          subst hq
          have := (FreeGroup.isReduced_cons_cons.mp hred).1
          simp at this
      have hyes : startsWith (y, false) w := by simp [startsWith, hw]
      simp [hne, hyes]
    · have hred' : FreeGroup.IsReduced ((x, true) :: (y, b) :: rest) := by
        rw [FreeGroup.isReduced_cons_cons]
        refine ⟨?_, hred⟩
        intro hxy
        subst hxy
        cases b
        · exact absurd ⟨rfl, rfl⟩ hcond
        · rfl
      have hword : (FreeGroup.of x * w).toWord = (x, true) :: (y, b) :: rest := by
        rw [hmul, hred'.reduce_eq]
      have hno : ¬ startsWith (x, false) w := by
        intro h
        simp [startsWith, hw] at h
        exact hcond h
      have hyes : startsWith (x, true) (FreeGroup.of x * w) := by
        simp [startsWith, hword]
      simp [hyes, hno]

private lemma not_startsWith_both (w : G) :
    (¬ startsWith (true, false) w ∧ ¬ startsWith (true, true) w) ∨
      (¬ startsWith (false, false) w ∧ ¬ startsWith (false, true) w) := by
  unfold startsWith
  cases hw : w.toWord with
  | nil => left; simp
  | cons p _ =>
    rcases p with ⟨x, b⟩
    cases x <;> simp

private lemma cylinder_spectral_gap {K : Finset G} (Bset : Set (K → Bool)) :
    let B : Set Space := cylinder K Bset
    μ₀.real B * (1 - μ₀.real B) ≤
      4 * (Real.sqrt (μ₀.real (symmDiff B ((fun x : Space => ga • x) '' B))) +
           Real.sqrt (μ₀.real (symmDiff B ((fun x : Space => gb • x) '' B)))) ^ 2 := by
  intro B
  classical
  let gB : (K → Bool) → ℝ := fun y => (if y ∈ Bset then (1 : ℝ) else 0) - μ₀.real B
  let f : Space → ℝ := fun x => gB (K.restrict x)
  have hf_eq : ∀ x, f x = B.indicator (fun _ => (1 : ℝ)) x - μ₀.real B := by
    intro x
    simp [f, gB, B, cylinder, Set.indicator]
  have hf_meas : Measurable f :=
    Measurable.comp (g := gB) Measurable.of_discrete (Finset.measurable_restrict K)
  have hf_bound : ∀ z : Space, |f z| ≤ 2 := by
    intro z
    have h0 : 0 ≤ μ₀.real B := MeasureTheory.measureReal_nonneg
    have h1 : μ₀.real B ≤ 1 :=
      (MeasureTheory.measureReal_mono (μ := μ₀) (Set.subset_univ B)).trans_eq probReal_univ
    rw [hf_eq z]
    by_cases hz : z ∈ B <;> simp [hz] <;> rw [abs_le] <;> constructor <;> linarith
  have hf_int : Integrable f μ₀ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hf_bound z)
  have hB_meas : MeasurableSet B := MeasurableSet.cylinder (s := K) MeasurableSet.of_discrete
  have hint_ind : ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂μ₀ = μ₀.real B := by
    simp [integral_indicator_const _ hB_meas]
  have hint_f : ∫ x, f x ∂μ₀ = 0 := by
    have h1 : Integrable (B.indicator (fun _ => (1 : ℝ))) μ₀ :=
      (integrable_const (1 : ℝ)).indicator hB_meas
    simp_rw [hf_eq]
    rw [integral_sub h1 (integrable_const _), hint_ind, integral_const]
    simp
  have hint_sq : ∫ x, (f x) ^ 2 ∂μ₀ = μ₀.real B * (1 - μ₀.real B) := by
    have h1 : Integrable (B.indicator (fun _ => (1 : ℝ))) μ₀ :=
      (integrable_const (1 : ℝ)).indicator hB_meas
    have hsq : ∀ x, (f x) ^ 2 =
        (1 - 2 * μ₀.real B) * B.indicator (fun _ => (1 : ℝ)) x + (μ₀.real B) ^ 2 := by
      intro x
      rw [hf_eq x]
      by_cases hx : x ∈ B
      · simp [hx]; ring
      · simp [hx]
    simp_rw [hsq]
    rw [integral_add (h1.const_mul _) (integrable_const _), integral_const_mul, hint_ind,
      integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have hc0 : walshCoeff f ∅ = 0 := by
    simpa [walshCoeff, walsh] using hint_f
  let FK : Finset NonemptyFinsetG :=
    (K.powerset.erase ∅).attach.map
      ⟨fun (x : ↥(K.powerset.erase ∅)) =>
          (⟨x.1, Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase x.2)⟩ : NonemptyFinsetG),
        fun a b h => Subtype.ext (congrArg (Subtype.val : NonemptyFinsetG → Finset G) h)⟩
  have hFK_mem : ∀ S : NonemptyFinsetG, S ∈ FK ↔ S.1 ⊆ K := by
    intro S
    simp only [FK, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨U, ⟨_, hUK⟩, hUS⟩
      have : U = S.1 := congrArg Subtype.val hUS
      rwa [← this]
    · intro hSK
      exact ⟨S.1, ⟨S.2.ne_empty, hSK⟩, Subtype.ext rfl⟩
  have hFK_sum : ∑ S ∈ FK, (walshCoeff f S.1) ^ 2 = ∫ x, (f x) ^ 2 ∂μ₀ := by
    rw [← cylinder_parseval gB]
    have hsplit : ∑ U ∈ K.powerset, (walshCoeff f U) ^ 2 =
        ∑ U ∈ K.powerset.erase ∅, (walshCoeff f U) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset K), hc0]
      simp
    rw [hsplit]
    simp only [FK, Finset.sum_map]
    exact Finset.sum_attach (K.powerset.erase ∅) (fun U => (walshCoeff f U) ^ 2)
  have hgen_bound : ∀ x : Bool,
      ∑ S ∈ FK.filter (fun S => ¬ startsWith (x, false) (orbitCoord S) ∧
                                ¬ startsWith (x, true) (orbitCoord S)),
        (walshCoeff f S.1) ^ 2 ≤
        2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
          Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => FreeGroup.of x • z) '' B))) := by
    intro x
    let γ : G := FreeGroup.of x
    let L : Finset NonemptyFinsetG := FK ∪ FK.image (γ⁻¹ • ·)
    have hW_zero : ∀ S : NonemptyFinsetG, S ∉ FK → (walshCoeff f S.1) ^ 2 = 0 := by
      intro S hS
      rw [hFK_mem] at hS
      rw [walshCoeff_eq_zero_of_not_subset gB hS, zero_pow two_ne_zero]
    have hL_not_inv :
        ∑ S ∈ L.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)), (walshCoeff f S.1) ^ 2 =
          ∑ S ∈ FK.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)), (walshCoeff f S.1) ^ 2 := by
      refine (Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left) ?_).symm
      intro S hSL hSFK
      simp only [Finset.mem_filter] at hSL hSFK
      exact hW_zero S (fun h => hSFK ⟨h, hSL.2⟩)
    have hL_shift :
        ∑ S ∈ L.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)), (walshCoeff f (γ • S).1) ^ 2 =
          ∑ S ∈ FK.filter (fun S => startsWith (x, true) (orbitCoord S)), (walshCoeff f S.1) ^ 2 := by
      have himg_eq :
          (L.filter (fun S => ¬ startsWith (x, false) (orbitCoord S))).image (γ • ·) =
            (L.image (γ • ·)).filter (fun T => startsWith (x, true) (orbitCoord T)) := by
        ext T
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨S, ⟨hSL, hSns⟩, rfl⟩
          refine ⟨⟨S, hSL, rfl⟩, ?_⟩
          rw [orbitCoord_smul]
          exact (startsWith_of_mul x (orbitCoord S)).mpr hSns
        · rintro ⟨⟨S, hSL, rfl⟩, hTs⟩
          refine ⟨S, ⟨hSL, ?_⟩, rfl⟩
          rw [orbitCoord_smul] at hTs
          exact (startsWith_of_mul x (orbitCoord S)).mp hTs
      have hsum_img :
          ∑ S ∈ L.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)), (walshCoeff f (γ • S).1) ^ 2 =
            ∑ T ∈ (L.filter (fun S => ¬ startsWith (x, false) (orbitCoord S))).image (γ • ·),
              (walshCoeff f T.1) ^ 2 := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact smul_left_cancel γ hab
      rw [hsum_img, himg_eq]
      have hFK_sub : FK ⊆ L.image (γ • ·) := by
        intro T hTFK
        refine Finset.mem_image.mpr ⟨γ⁻¹ • T, ?_, smul_inv_smul γ T⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hTFK)
      refine (Finset.sum_subset (Finset.filter_subset_filter _ hFK_sub) ?_).symm
      intro T hTL hTFK
      simp only [Finset.mem_filter] at hTL hTFK
      exact hW_zero T (fun h => hTFK ⟨h, hTL.2⟩)
    have hsub_disj :
        FK.filter (fun S => ¬ startsWith (x, false) (orbitCoord S) ∧
                            ¬ startsWith (x, true) (orbitCoord S)) =
          FK.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)) \
            FK.filter (fun S => startsWith (x, true) (orbitCoord S)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    have hsub_incl :
        FK.filter (fun S => startsWith (x, true) (orbitCoord S)) ⊆
          FK.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)) := by
      intro S hS
      simp only [Finset.mem_filter] at hS ⊢
      refine ⟨hS.1, ?_⟩
      intro hfalse
      unfold startsWith at hS hfalse
      cases hw : (orbitCoord S).toWord with
      | nil => simp [hw] at hfalse
      | cons p _ =>
        simp [hw] at hS hfalse
        rw [hS.2] at hfalse
        cases hfalse
    have hdiff_eq :
        ∑ S ∈ FK.filter (fun S => ¬ startsWith (x, false) (orbitCoord S) ∧
                                  ¬ startsWith (x, true) (orbitCoord S)),
          (walshCoeff f S.1) ^ 2 =
          ∑ S ∈ L.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)),
            ((walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2) := by
      rw [hsub_disj, Finset.sum_sdiff_eq_sub hsub_incl, ← hL_not_inv, ← hL_shift,
        Finset.sum_sub_distrib]
    have hle_abs :
        ∑ S ∈ FK.filter (fun S => ¬ startsWith (x, false) (orbitCoord S) ∧
                                  ¬ startsWith (x, true) (orbitCoord S)),
          (walshCoeff f S.1) ^ 2 ≤
          ∑ S ∈ L, |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2| := by
      rw [hdiff_eq]
      calc
        ∑ S ∈ L.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)),
            ((walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2)
            ≤ ∑ S ∈ L.filter (fun S => ¬ startsWith (x, false) (orbitCoord S)),
                |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2| :=
              Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ S ∈ L, |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    let M : Finset G := K ∪ K.image (γ⁻¹ * ·)
    have hL_sub_M : ∀ S ∈ L, S.1 ∈ M.powerset := by
      intro S hS
      rw [Finset.mem_powerset]
      rcases Finset.mem_union.mp hS with h1 | h2
      · exact ((hFK_mem S).mp h1).trans Finset.subset_union_left
      · rcases Finset.mem_image.mp h2 with ⟨T, hT, rfl⟩
        have hTK : T.1 ⊆ K := (hFK_mem T).mp hT
        exact (Finset.image_subset_image hTK).trans Finset.subset_union_right
    have hf_shift_cyl : ∃ gM : (M → Bool) → ℝ, ∀ z : Space, f (γ • z) = gM (M.restrict z) := by
      refine ⟨fun y => gB (fun i => y ⟨γ⁻¹ * i.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2)⟩), ?_⟩
      intro z
      rfl
    rcases hf_shift_cyl with ⟨gShift, hgShift⟩
    let gOrig : (M → Bool) → ℝ := fun y => gB (fun i => y ⟨i.1, Finset.mem_union_left _ i.2⟩)
    have hgOrig : ∀ z : Space, f z = gOrig (M.restrict z) := fun _ => rfl
    have hf_shift_int : Integrable (fun z => f (γ • z)) μ₀ :=
      Integrable.of_bound (hf_meas.comp (measurable_smul γ)).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hf_bound (γ • z))
    have hcs_sq :
        (∑ S ∈ L, |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2|) ^ 2 ≤
          (∑ S ∈ L, (walshCoeff f S.1 - walshCoeff f (γ • S).1) ^ 2) *
            (∑ S ∈ L, (walshCoeff f S.1 + walshCoeff f (γ • S).1) ^ 2) := by
      have hfac : ∀ S : NonemptyFinsetG,
          |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2| =
            |walshCoeff f S.1 - walshCoeff f (γ • S).1| *
              |walshCoeff f S.1 + walshCoeff f (γ • S).1| := by
        intro S
        rw [← abs_mul]
        congr 1
        ring
      simp_rw [hfac]
      simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq L
        (fun S => |walshCoeff f S.1 - walshCoeff f (γ • S).1|)
        (fun S => |walshCoeff f S.1 + walshCoeff f (γ • S).1|)
    have hL_to_M : ∀ h : Finset G → ℝ, (∀ U, 0 ≤ h U) →
        ∑ S ∈ L, h S.1 ≤ ∑ U ∈ M.powerset, h U := by
      intro h hh
      have h1 : ∑ S ∈ L, h S.1 = ∑ U ∈ L.image Subtype.val, h U := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Subtype.ext hab
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun U _ _ => hh U)
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨S, hSL, rfl⟩
      exact hL_sub_M S hSL
    have hsum_sub :
        ∑ S ∈ L, (walshCoeff f S.1 - walshCoeff f (γ • S).1) ^ 2 ≤
          μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B)) := by
      calc
        ∑ S ∈ L, (walshCoeff f S.1 - walshCoeff f (γ • S).1) ^ 2
            = ∑ S ∈ L, (walshCoeff (fun z => f z - f (γ • z)) S.1) ^ 2 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [walshCoeff_sub hf_int hf_shift_int, walshCoeff_comp_smul]
              rfl
        _ ≤ ∑ U ∈ M.powerset, (walshCoeff (fun z => f z - f (γ • z)) U) ^ 2 :=
              hL_to_M _ (fun _ => sq_nonneg _)
        _ = ∫ z, (f z - f (γ • z)) ^ 2 ∂μ₀ := by
              have hpt : ∀ z, (gOrig - gShift) (M.restrict z) = f z - f (γ • z) :=
                fun z => by rw [hgOrig z, hgShift z]; rfl
              simpa only [hpt] using cylinder_parseval (gOrig - gShift)
        _ = ∫ z, (f (γ⁻¹ • z) - f z) ^ 2 ∂μ₀ := by
              have h1 := (measurePreserving_smulEquiv γ⁻¹).integral_comp'
                (g := fun z => (f z - f (γ • z)) ^ 2)
              rw [← h1]
              refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
              dsimp only
              rw [smulEquiv_apply, smul_inv_smul]
        _ = μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B)) := by
              have hsym : ∀ z, (f (γ⁻¹ • z) - f z) ^ 2 =
                  (symmDiff B ((fun z : Space => γ • z) '' B)).indicator (fun _ => (1 : ℝ)) z := by
                intro z
                rw [hf_eq (γ⁻¹ • z), hf_eq z]
                have hmem : γ⁻¹ • z ∈ B ↔ z ∈ (fun z : Space => γ • z) '' B := by
                  constructor
                  · intro h; exact ⟨γ⁻¹ • z, h, smul_inv_smul γ z⟩
                  · rintro ⟨w, hw, rfl⟩; rwa [inv_smul_smul]
                by_cases h1 : z ∈ B <;> by_cases h2 : γ⁻¹ • z ∈ B
                · simp [Set.indicator, Set.mem_symmDiff, h1, h2, ← hmem]
                · simp [Set.indicator, Set.mem_symmDiff, h1, h2, ← hmem]
                  right
                  ring
                · simp [Set.indicator, Set.mem_symmDiff, h1, h2, ← hmem]
                · simp [Set.indicator, Set.mem_symmDiff, h1, h2, ← hmem]
              simp_rw [hsym]
              have hm_img : MeasurableSet ((fun z : Space => γ • z) '' B) := by
                have hpre : (fun z : Space => γ • z) '' B = (fun z : Space => γ⁻¹ • z) ⁻¹' B := by
                  ext z
                  simp only [Set.mem_image, Set.mem_preimage]
                  exact ⟨fun ⟨w, hw, h⟩ => by subst h; rwa [inv_smul_smul],
                    fun h => ⟨γ⁻¹ • z, h, smul_inv_smul γ z⟩⟩
                rw [hpre]
                exact measurable_smul γ⁻¹ hB_meas
              simp [integral_indicator_const _ (hB_meas.symmDiff hm_img)]
    have hi_sq : Integrable (fun z => (f z) ^ 2) μ₀ :=
      Integrable.of_bound ((hf_meas.pow_const 2).aestronglyMeasurable) 4
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb := hf_bound z
          nlinarith [abs_le.mp hb])
    have hi_sh : Integrable (fun z => (f (γ • z)) ^ 2) μ₀ :=
      Integrable.of_bound (((hf_meas.comp (measurable_smul γ)).pow_const 2).aestronglyMeasurable) 4
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb := hf_bound (γ • z)
          nlinarith [abs_le.mp hb])
    have hsum_add :
        ∑ S ∈ L, (walshCoeff f S.1 + walshCoeff f (γ • S).1) ^ 2 ≤
          4 * ∫ z, (f z) ^ 2 ∂μ₀ := by
      calc
        ∑ S ∈ L, (walshCoeff f S.1 + walshCoeff f (γ • S).1) ^ 2
            = ∑ S ∈ L, (walshCoeff (fun z => f z + f (γ • z)) S.1) ^ 2 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [walshCoeff_add hf_int hf_shift_int, walshCoeff_comp_smul]
              rfl
        _ ≤ ∑ U ∈ M.powerset, (walshCoeff (fun z => f z + f (γ • z)) U) ^ 2 :=
              hL_to_M _ (fun _ => sq_nonneg _)
        _ = ∫ z, (f z + f (γ • z)) ^ 2 ∂μ₀ := by
              have hpt : ∀ z, (gOrig + gShift) (M.restrict z) = f z + f (γ • z) :=
                fun z => by rw [hgOrig z, hgShift z]; rfl
              simpa only [hpt] using cylinder_parseval (gOrig + gShift)
        _ ≤ ∫ z, (2 * (f z) ^ 2 + 2 * (f (γ • z)) ^ 2) ∂μ₀ := by
              have hi_add : Integrable (fun z => (f z + f (γ • z)) ^ 2) μ₀ :=
                Integrable.mono' ((hi_sq.const_mul 2).add (hi_sh.const_mul 2))
                  (((hf_meas.add (hf_meas.comp (measurable_smul γ))).pow_const 2).aestronglyMeasurable)
                  (Filter.Eventually.of_forall fun z => by
                    dsimp only [Pi.add_apply]
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                    nlinarith [sq_nonneg (f z - f (γ • z))])
              refine integral_mono hi_add ((hi_sq.const_mul 2).add (hi_sh.const_mul 2)) fun z => ?_
              dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (f z - f (γ • z))]
        _ = 4 * ∫ z, (f z) ^ 2 ∂μ₀ := by
              rw [integral_add (hi_sq.const_mul 2) (hi_sh.const_mul 2),
                integral_const_mul, integral_const_mul]
              have hsh_eq : ∫ z, (f (γ • z)) ^ 2 ∂μ₀ = ∫ z, (f z) ^ 2 ∂μ₀ := by
                have h1 := (measurePreserving_smulEquiv γ).integral_comp' (g := fun z => (f z) ^ 2)
                simpa [smulEquiv_apply] using h1
              rw [hsh_eq]
              ring
    have hprod_le :
        (∑ S ∈ L, |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2|) ^ 2 ≤
          (2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
            Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B)))) ^ 2 := by
      have h1 : (∑ S ∈ L, |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2|) ^ 2 ≤
          μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B)) * (4 * ∫ z, (f z) ^ 2 ∂μ₀) :=
        hcs_sq.trans (mul_le_mul hsum_sub hsum_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          MeasureTheory.measureReal_nonneg)
      have hsq_rhs :
          (2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
            Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B)))) ^ 2 =
            μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B)) * (4 * ∫ z, (f z) ^ 2 ∂μ₀) := by
        have hI_nonneg : 0 ≤ ∫ z, (f z) ^ 2 ∂μ₀ := integral_nonneg fun _ => sq_nonneg _
        rw [mul_pow, mul_pow, Real.sq_sqrt hI_nonneg, Real.sq_sqrt MeasureTheory.measureReal_nonneg]
        ring
      rwa [hsq_rhs]
    have hle_rhs :
        ∑ S ∈ L, |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2| ≤
          2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
            Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B))) := by
      have h0 : 0 ≤ 2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
          Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B))) := by positivity
      nlinarith [sq_nonneg (∑ S ∈ L, |(walshCoeff f S.1) ^ 2 - (walshCoeff f (γ • S).1) ^ 2| -
        2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
          Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => γ • z) '' B))))]
    exact hle_abs.trans hle_rhs
  have hcover :
      ∑ S ∈ FK, (walshCoeff f S.1) ^ 2 ≤
        ∑ S ∈ FK.filter (fun S => ¬ startsWith (true, false) (orbitCoord S) ∧
                                  ¬ startsWith (true, true) (orbitCoord S)),
          (walshCoeff f S.1) ^ 2 +
        ∑ S ∈ FK.filter (fun S => ¬ startsWith (false, false) (orbitCoord S) ∧
                                  ¬ startsWith (false, true) (orbitCoord S)),
          (walshCoeff f S.1) ^ 2 := by
    rw [← Finset.sum_union_inter]
    have hunion :
        FK.filter (fun S => ¬ startsWith (true, false) (orbitCoord S) ∧
                            ¬ startsWith (true, true) (orbitCoord S)) ∪
        FK.filter (fun S => ¬ startsWith (false, false) (orbitCoord S) ∧
                            ¬ startsWith (false, true) (orbitCoord S)) = FK := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases not_startsWith_both (orbitCoord S) with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
    rw [hunion]
    linarith [Finset.sum_nonneg (s := FK.filter (fun S => ¬ startsWith (true, false) (orbitCoord S) ∧
        ¬ startsWith (true, true) (orbitCoord S)) ∩
      FK.filter (fun S => ¬ startsWith (false, false) (orbitCoord S) ∧
        ¬ startsWith (false, true) (orbitCoord S))) (f := fun S => (walshCoeff f S.1) ^ 2)
      fun _ _ => sq_nonneg _]
  have hmain_ineq :
      ∫ z, (f z) ^ 2 ∂μ₀ ≤
        2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
          (Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => ga • z) '' B))) +
           Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => gb • z) '' B)))) := by
    have ha := hgen_bound true
    have hb := hgen_bound false
    calc
      ∫ z, (f z) ^ 2 ∂μ₀ = ∑ S ∈ FK, (walshCoeff f S.1) ^ 2 := hFK_sum.symm
      _ ≤ _ := hcover
      _ ≤ 2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
            Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => ga • z) '' B))) +
          2 * Real.sqrt (∫ z, (f z) ^ 2 ∂μ₀) *
            Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => gb • z) '' B))) := add_le_add ha hb
      _ = _ := by ring
  rw [hint_sq] at hmain_ineq
  set I := μ₀.real B * (1 - μ₀.real B)
  set D := Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => ga • z) '' B))) +
           Real.sqrt (μ₀.real (symmDiff B ((fun z : Space => gb • z) '' B)))
  have hI0 : 0 ≤ I := by
    rw [← hint_sq]
    exact integral_nonneg fun _ => sq_nonneg _
  have hD0 : 0 ≤ D := by positivity
  by_cases hI : I = 0
  · rw [hI]; positivity
  · have hIpos : 0 < Real.sqrt I := Real.sqrt_pos.mpr (lt_of_le_of_ne hI0 (Ne.symm hI))
    have hsqrt_le : Real.sqrt I ≤ 2 * D := by
      have hsq : Real.sqrt I * Real.sqrt I ≤ Real.sqrt I * (2 * D) := by
        rw [Real.mul_self_sqrt hI0]
        linarith
      exact le_of_mul_le_mul_left hsq hIpos
    have : I = (Real.sqrt I) ^ 2 := (Real.sq_sqrt hI0).symm
    rw [this]
    calc
      (Real.sqrt I) ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg I) hsqrt_le 2
      _ = 4 * D ^ 2 := by ring

private lemma measurable_spectral_gap {A : Set Space} (hA : MeasurableSet A) :
    μ₀.real A * (1 - μ₀.real A) ≤
      4 * (Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => ga • x) '' A))) +
           Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => gb • x) '' A)))) ^ 2 := by
  have happrox : ∀ n : ℕ, ∃ B ∈ measurableCylinders (fun _ : G => Bool),
      μ₀ (symmDiff B A) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      isSetRing_measurableCylinders
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
        by simp⟩
      generateFrom_measurableCylinders.symm hA hpos
  choose B hB_cyl hB_lt using happrox
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n => MeasurableSet.of_mem_measurableCylinders (hB_cyl n)
  have hB_gap : ∀ n,
      μ₀.real (B n) * (1 - μ₀.real (B n)) ≤
        4 * (Real.sqrt (μ₀.real (symmDiff (B n) ((fun x : Space => ga • x) '' B n))) +
             Real.sqrt (μ₀.real (symmDiff (B n) ((fun x : Space => gb • x) '' B n)))) ^ 2 := by
    intro n
    obtain ⟨K, S, _, hEq⟩ := (mem_measurableCylinders _).mp (hB_cyl n)
    rw [hEq]
    exact cylinder_spectral_gap S
  have hsym_real : ∀ n, μ₀.real (symmDiff (B n) A) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB_lt n).le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hlim_zero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hB_to_A : Tendsto (fun n => μ₀.real (B n)) atTop (𝓝 (μ₀.real A)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_zero) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc
      |μ₀.real (B n) - μ₀.real A| ≤ μ₀.real (symmDiff (B n) A) :=
        abs_measureReal_sub_le_measureReal_symmDiff (hB_meas n).nullMeasurableSet hA.nullMeasurableSet
      _ ≤ 1 / ((n : ℝ) + 1) := hsym_real n
      _ = |1 / ((n : ℝ) + 1) - 0| := by rw [sub_zero, abs_of_nonneg (by positivity)]
      _ < ε := by simpa [Real.dist_eq] using hN n hn
  have hshift_bound : ∀ (γ : G) (n : ℕ),
      μ₀.real (symmDiff (B n) ((fun x : Space => γ • x) '' B n)) ≤
        μ₀.real (symmDiff A ((fun x : Space => γ • x) '' A)) + 2 * (1 / ((n : ℝ) + 1)) := by
    intro γ n
    have himg_eq : ∀ S : Set Space, (fun x : Space => γ • x) '' S = (fun x : Space => γ⁻¹ • x) ⁻¹' S := by
      intro S
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨w, hw, h⟩ => by subst h; rwa [inv_smul_smul],
        fun h => ⟨γ⁻¹ • z, h, smul_inv_smul γ z⟩⟩
    have himg_sym :
        μ₀.real (symmDiff ((fun x : Space => γ • x) '' A) ((fun x : Space => γ • x) '' B n)) =
          μ₀.real (symmDiff (B n) A) := by
      rw [himg_eq A, himg_eq (B n), ← Set.preimage_symmDiff, Measure.real, Measure.real,
        (measurePreserving_smul γ⁻¹).measure_preimage (hA.symmDiff (hB_meas n)).nullMeasurableSet,
        symmDiff_comm]
    calc
      μ₀.real (symmDiff (B n) ((fun x : Space => γ • x) '' B n))
          ≤ μ₀.real (symmDiff (B n) A) +
              μ₀.real (symmDiff A ((fun x : Space => γ • x) '' B n)) :=
            measureReal_symmDiff_le (s := B n) (t := A) ((fun x : Space => γ • x) '' B n)
      _ ≤ μ₀.real (symmDiff (B n) A) +
            (μ₀.real (symmDiff A ((fun x : Space => γ • x) '' A)) +
             μ₀.real (symmDiff ((fun x : Space => γ • x) '' A) ((fun x : Space => γ • x) '' B n))) := by
            gcongr
            exact measureReal_symmDiff_le (s := A) (t := (fun x : Space => γ • x) '' A)
              ((fun x : Space => γ • x) '' B n)
      _ = μ₀.real (symmDiff A ((fun x : Space => γ • x) '' A)) + 2 * μ₀.real (symmDiff (B n) A) := by
            rw [himg_sym]; ring
      _ ≤ μ₀.real (symmDiff A ((fun x : Space => γ • x) '' A)) + 2 * (1 / ((n : ℝ) + 1)) := by
            gcongr; exact hsym_real n
  have hLHS : Tendsto (fun n => μ₀.real (B n) * (1 - μ₀.real (B n))) atTop
      (𝓝 (μ₀.real A * (1 - μ₀.real A))) :=
    hB_to_A.mul (tendsto_const_nhds.sub hB_to_A)
  have hRHS : Tendsto
      (fun n : ℕ => 4 * (Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => ga • x) '' A)) + 2 * (1 / ((n : ℝ) + 1))) +
                     Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => gb • x) '' A)) + 2 * (1 / ((n : ℝ) + 1)))) ^ 2)
      atTop
      (𝓝 (4 * (Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => ga • x) '' A))) +
               Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => gb • x) '' A)))) ^ 2)) := by
    have h2 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hlim_zero.const_mul 2
    have hga : Tendsto (fun n : ℕ => Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => ga • x) '' A)) + 2 * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 (Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => ga • x) '' A))))) := by
      simpa using (tendsto_const_nhds.add h2).sqrt
    have hgb : Tendsto (fun n : ℕ => Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => gb • x) '' A)) + 2 * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 (Real.sqrt (μ₀.real (symmDiff A ((fun x : Space => gb • x) '' A))))) := by
      simpa using (tendsto_const_nhds.add h2).sqrt
    exact ((hga.add hgb).pow 2).const_mul 4
  refine le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun n => ?_)
  refine (hB_gap n).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (add_le_add (Real.sqrt_le_sqrt (hshift_bound ga n))
        (Real.sqrt_le_sqrt (hshift_bound gb n))) 2)
    (by norm_num)

private lemma stronglyErgodic_G : OMA.S_mo_310695.StronglyErgodic G μ₀ := by
  refine ⟨measurePreserving_smul, fun A hA hlim => ?_⟩
  refine squeeze_zero (fun n => ?_) (fun n => measurable_spectral_gap (hA n)) ?_
  · have h0 : 0 ≤ μ₀.real (A n) := MeasureTheory.measureReal_nonneg
    have h1 : μ₀.real (A n) ≤ 1 :=
      (MeasureTheory.measureReal_mono (μ := μ₀) (Set.subset_univ (A n))).trans_eq probReal_univ
    nlinarith
  · have ha : Tendsto (fun n => Real.sqrt (μ₀.real (symmDiff (A n) ((fun x : Space => ga • x) '' A n))))
        atTop (𝓝 0) := by
      simpa using (hlim ga).sqrt
    have hb : Tendsto (fun n => Real.sqrt (μ₀.real (symmDiff (A n) ((fun x : Space => gb • x) '' A n))))
        atTop (𝓝 0) := by
      simpa using (hlim gb).sqrt
    simpa using ((ha.add hb).pow 2).const_mul 4

/-! ### Part 3: Schreier-smoothed typewriter counterexample on `Space` -/

private def genSet : Finset G := {ga, ga⁻¹, gb, gb⁻¹}

private lemma genSet_card_le : genSet.card ≤ 4 := by
  unfold genSet
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

private lemma genSet_inv_mem {s : G} (hs : s ∈ genSet) : s⁻¹ ∈ genSet := by
  simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl <;> simp

private def ball : ℕ → Finset G
  | 0 => {1}
  | r + 1 => ball r ∪ genSet.biUnion (fun s => (ball r).image (· * s))

private lemma one_mem_ball_zero : (1 : G) ∈ ball 0 := by simp [ball]

private lemma ball_subset_succ (r : ℕ) : ball r ⊆ ball (r + 1) :=
  Finset.subset_union_left

private lemma ball_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : ball r₁ ⊆ ball r₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (ball_subset_succ _)

private lemma mul_mem_ball_succ {r : ℕ} {w s : G} (hw : w ∈ ball r) (hs : s ∈ genSet) :
    w * s ∈ ball (r + 1) := by
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ hw⟩

private lemma ball_card_le (r : ℕ) : (ball r).card ≤ 5 ^ r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    have h1 : (ball (r + 1)).card ≤ (ball r).card + (genSet.biUnion (fun s => (ball r).image (· * s))).card :=
      Finset.card_union_le _ _
    have h2 : (genSet.biUnion (fun s => (ball r).image (· * s))).card ≤ 4 * (ball r).card := by
      calc
        (genSet.biUnion (fun s => (ball r).image (· * s))).card
            ≤ ∑ s ∈ genSet, ((ball r).image (· * s)).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ genSet, (ball r).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = genSet.card * (ball r).card := by simp
        _ ≤ 4 * (ball r).card := Nat.mul_le_mul_right _ genSet_card_le
    calc
      (ball (r + 1)).card ≤ (ball r).card + 4 * (ball r).card := h1.trans (Nat.add_le_add_left h2 _)
      _ = 5 * (ball r).card := by ring
      _ ≤ 5 * 5 ^ r := Nat.mul_le_mul_left 5 ih
      _ = 5 ^ (r + 1) := by ring

private lemma ga_pow_injective : Function.Injective (fun n : ℕ => ga ^ n) := by
  intro i j h
  have hn := congrArg FreeGroup.norm h
  simpa [ga] using hn

private def bitsToNat : (n : ℕ) → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat n (fun i => f (i + 1))

private lemma bitsToNat_lt (n : ℕ) (f : ℕ → Bool) : bitsToNat n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [bitsToNat]
  | succ n ih =>
    have h := ih (fun i => f (i + 1))
    unfold bitsToNat
    cases f 0 <;> (simp; omega)

private lemma testBit_bitsToNat (n : ℕ) (f : ℕ → Bool) {i : ℕ} (hi : i < n) :
    (bitsToNat n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      unfold bitsToNat
      cases f 0 <;> simp [Nat.testBit_zero]
    | succ i =>
      unfold bitsToNat
      rw [Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat n (fun k => f (k + 1))) / 2 =
          bitsToNat n (fun k => f (k + 1)) := by
        cases f 0
        · simp
        · simp; omega
      rw [hdiv]
      exact ih (fun k => f (k + 1)) (Nat.lt_of_succ_lt_succ hi)

private def cell (m j : ℕ) : Set Space :=
  {x : Space | ∀ i : Fin (4 * (m + 1)), x (ga ^ (i : ℕ)) = j.testBit i}

private lemma measurableSet_cell (m j : ℕ) : MeasurableSet (cell m j) := by
  have h : cell m j = ⋂ i : Fin (4 * (m + 1)), (fun x : Space => x (ga ^ (i : ℕ))) ⁻¹' {j.testBit i} := by
    ext x
    simp [cell]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply _) (MeasurableSet.of_discrete)

private lemma measure_cell (m j : ℕ) : μ₀ (cell m j) = (1 / 2 : ℝ≥0∞) ^ (4 * (m + 1)) := by
  classical
  let s : Finset G := (Finset.range (4 * (m + 1))).image (fun n => ga ^ n)
  let t : G → Set Bool := fun g =>
    if h : ∃ n, n < 4 * (m + 1) ∧ ga ^ n = g then {j.testBit (Classical.choose h)} else Set.univ
  have hEq : cell m j = (s : Set G).pi t := by
    ext x
    simp only [cell, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, s, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro hx g ⟨n, hn, rfl⟩
      have hex : ∃ k, k < 4 * (m + 1) ∧ ga ^ k = ga ^ n := ⟨n, hn, rfl⟩
      simp only [t, dif_pos hex, Set.mem_singleton_iff]
      have hch : Classical.choose hex = n := ga_pow_injective (Classical.choose_spec hex).2
      rw [hch]
      exact hx ⟨n, hn⟩
    · intro hx ⟨n, hn⟩
      have h1 := hx (ga ^ n) ⟨n, hn, rfl⟩
      have hex : ∃ k, k < 4 * (m + 1) ∧ ga ^ k = ga ^ n := ⟨n, hn, rfl⟩
      simp only [t, dif_pos hex, Set.mem_singleton_iff] at h1
      have hch : Classical.choose hex = n := ga_pow_injective (Classical.choose_spec hex).2
      rwa [hch] at h1
  rw [hEq, μ₀, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  have hprod : ∀ g ∈ s, coin (t g) = 1 / 2 := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨n, hn, rfl⟩
    have hex : ∃ k, k < 4 * (m + 1) ∧ ga ^ k = ga ^ n := ⟨n, Finset.mem_range.mp hn, rfl⟩
    simp only [t, dif_pos hex]
    exact coin_singleton _
  rw [Finset.prod_congr rfl hprod, Finset.prod_const]
  have hcard : s.card = 4 * (m + 1) := by
    rw [Finset.card_image_of_injective _ ga_pow_injective, Finset.card_range]
  rw [hcard]

open scoped Classical in
private noncomputable def distAux (m j : ℕ) : ℕ → Space → ℕ
  | 0, _ => m + 1
  | r + 1, x => min (distAux m j r x) (if ∃ w ∈ ball r, w • x ∈ cell m j then r else m + 1)

private lemma measurable_distAux (m j : ℕ) : ∀ k, Measurable (distAux m j k)
  | 0 => measurable_const
  | r + 1 => by
    have hset : MeasurableSet {x : Space | ∃ w ∈ ball r, w • x ∈ cell m j} := by
      have hEq : {x : Space | ∃ w ∈ ball r, w • x ∈ cell m j} =
          ⋃ w ∈ ball r, (fun x : Space => w • x) ⁻¹' cell m j := by
        ext x; simp
      rw [hEq]
      exact Finset.measurableSet_biUnion _ fun w _ => measurable_smul w (measurableSet_cell m j)
    exact (measurable_distAux m j r).min (Measurable.ite hset measurable_const measurable_const)

private lemma distAux_le (m j : ℕ) : ∀ k x, distAux m j k x ≤ m + 1
  | 0, _ => le_rfl
  | r + 1, x => (min_le_left _ _).trans (distAux_le m j r x)

private lemma distAux_le_of_mem (m j : ℕ) :
    ∀ k x r, r < k → (∃ w ∈ ball r, w • x ∈ cell m j) → distAux m j k x ≤ r
  | 0, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | k + 1, x, r, hr, hmem => by
    unfold distAux
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact (min_le_left _ _).trans (distAux_le_of_mem m j k x r hlt hmem)
    · refine (min_le_right _ _).trans ?_
      rw [if_pos hmem]

private lemma distAux_spec (m j : ℕ) :
    ∀ k x, distAux m j k x < m + 1 →
      distAux m j k x < k ∧ ∃ w ∈ ball (distAux m j k x), w • x ∈ cell m j
  | 0, _, h => absurd h (lt_irrefl _)
  | r + 1, x, h => by
    unfold distAux at h ⊢
    by_cases hmem : ∃ w ∈ ball r, w • x ∈ cell m j
    · rw [if_pos hmem] at h ⊢
      by_cases hle : distAux m j r x ≤ r
      · rw [min_eq_left hle] at h ⊢
        have ih := distAux_spec m j r x h
        exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
      · rw [min_eq_right (le_of_not_ge hle)] at h ⊢
        exact ⟨Nat.lt_succ_self r, hmem⟩
    · rw [if_neg hmem, min_eq_left (distAux_le m j r x)] at h ⊢
      have ih := distAux_spec m j r x h
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

private noncomputable def distToCell (m j : ℕ) (x : Space) : ℕ :=
  distAux m j (m + 1) x

private lemma distToCell_eq_zero {m j : ℕ} {x : Space} (hx : x ∈ cell m j) :
    distToCell m j x = 0 := by
  have hle : distToCell m j x ≤ 0 :=
    distAux_le_of_mem m j (m + 1) x 0 (Nat.succ_pos m) ⟨1, one_mem_ball_zero, by simpa using hx⟩
  exact Nat.eq_zero_of_le_zero hle

private lemma distToCell_smul_le {m j : ℕ} {s : G} (hs : s ∈ genSet) (x : Space) :
    distToCell m j x ≤ distToCell m j (s • x) + 1 := by
  by_cases hlt : distToCell m j (s • x) < m + 1
  · rcases distAux_spec m j (m + 1) (s • x) hlt with ⟨_, w, hw, hwx⟩
    have hmem : ∃ u ∈ ball (distToCell m j (s • x) + 1), u • x ∈ cell m j :=
      ⟨w * s, mul_mem_ball_succ hw hs, by rwa [mul_smul]⟩
    by_cases h1 : distToCell m j (s • x) + 1 < m + 1
    · exact distAux_le_of_mem m j (m + 1) x _ h1 hmem
    · exact (distAux_le m j (m + 1) x).trans (by omega)
  · have heq : distToCell m j (s • x) = m + 1 :=
      le_antisymm (distAux_le m j (m + 1) _) (not_lt.mp hlt)
    rw [heq]
    exact (distAux_le m j (m + 1) x).trans (Nat.le_succ _)

private noncomputable def σPair (m j : ℕ) (x : Space) : ℝ :=
  1 - (distToCell m j x : ℝ) / ((m : ℝ) + 1)

private lemma σPair_gen_lip (m j : ℕ) {s : G} (hs : s ∈ genSet) (x : Space) :
    |σPair m j (s • x) - σPair m j x| ≤ 1 / ((m : ℝ) + 1) := by
  have h1 : distToCell m j x ≤ distToCell m j (s • x) + 1 := distToCell_smul_le hs x
  have h2 : distToCell m j (s • x) ≤ distToCell m j x + 1 := by
    have := distToCell_smul_le (m := m) (j := j) (genSet_inv_mem hs) (s • x)
    rwa [inv_smul_smul] at this
  have h1r : (distToCell m j x : ℝ) ≤ (distToCell m j (s • x) : ℝ) + 1 := by exact_mod_cast h1
  have h2r : (distToCell m j (s • x) : ℝ) ≤ (distToCell m j x : ℝ) + 1 := by exact_mod_cast h2
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold σPair
  rw [abs_le]
  constructor
  · rw [show -(1 / ((m : ℝ) + 1)) = -1 / ((m : ℝ) + 1) by ring,
      show 1 - (distToCell m j (s • x) : ℝ) / ((m : ℝ) + 1) - (1 - (distToCell m j x : ℝ) / ((m : ℝ) + 1)) =
        ((distToCell m j x : ℝ) - (distToCell m j (s • x) : ℝ)) / ((m : ℝ) + 1) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  · rw [show 1 - (distToCell m j (s • x) : ℝ) / ((m : ℝ) + 1) - (1 - (distToCell m j x : ℝ) / ((m : ℝ) + 1)) =
        ((distToCell m j x : ℝ) - (distToCell m j (s • x) : ℝ)) / ((m : ℝ) + 1) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hm.le

private lemma σPair_lip (γ : G) :
    ∃ C : ℕ, ∀ m j x, |σPair m j (γ • x) - σPair m j x| ≤ (C : ℝ) / ((m : ℝ) + 1) := by
  refine FreeGroup.induction_on γ ?_ ?_ ?_ ?_
  · refine ⟨0, fun m j x => ?_⟩
    simp
  · intro t
    refine ⟨1, fun m j x => ?_⟩
    have ht : FreeGroup.of t ∈ genSet := by
      cases t <;> simp [genSet, ga, gb]
    simpa using σPair_gen_lip m j ht x
  · intro t ⟨C, hC⟩
    refine ⟨C, fun m j x => ?_⟩
    have := hC m j ((FreeGroup.of t)⁻¹ • x)
    rw [smul_inv_smul, abs_sub_comm] at this
    exact this
  · intro g₁ g₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    refine ⟨C₁ + C₂, fun m j x => ?_⟩
    calc
      |σPair m j ((g₁ * g₂) • x) - σPair m j x|
          = |(σPair m j (g₁ • (g₂ • x)) - σPair m j (g₂ • x)) +
              (σPair m j (g₂ • x) - σPair m j x)| := by rw [mul_smul]; ring_nf
      _ ≤ |σPair m j (g₁ • (g₂ • x)) - σPair m j (g₂ • x)| +
            |σPair m j (g₂ • x) - σPair m j x| := abs_add_le _ _
      _ ≤ (C₁ : ℝ) / ((m : ℝ) + 1) + (C₂ : ℝ) / ((m : ℝ) + 1) :=
            add_le_add (hC₁ m j (g₂ • x)) (hC₂ m j x)
      _ = ((C₁ + C₂ : ℕ) : ℝ) / ((m : ℝ) + 1) := by push_cast; ring

private lemma measure_σPair_ne_zero (m j : ℕ) :
    μ₀ {y : Space | σPair m j y ≠ 0} ≤ (5 / 16 : ℝ≥0∞) ^ (m + 1) := by
  have hsub : {y : Space | σPair m j y ≠ 0} ⊆
      ⋃ w ∈ ball (m + 1), (fun y : Space => w • y) ⁻¹' cell m j := by
    intro y hy
    simp only [Set.mem_ofPred_eq, σPair] at hy
    have hlt : distToCell m j y < m + 1 := by
      by_contra hge
      have heq : distToCell m j y = m + 1 :=
        le_antisymm (distAux_le m j (m + 1) y) (not_lt.mp hge)
      apply hy
      rw [heq]
      push_cast
      rw [div_self (by positivity : ((m : ℝ) + 1) ≠ 0), sub_self]
    rcases distAux_spec m j (m + 1) y hlt with ⟨_, w, hw, hwy⟩
    exact Set.mem_biUnion (ball_mono (Nat.le_of_lt hlt) hw) hwy
  calc
    μ₀ {y : Space | σPair m j y ≠ 0}
        ≤ μ₀ (⋃ w ∈ ball (m + 1), (fun y : Space => w • y) ⁻¹' cell m j) := measure_mono hsub
    _ ≤ ∑ w ∈ ball (m + 1), μ₀ ((fun y : Space => w • y) ⁻¹' cell m j) :=
          measure_biUnion_finset_le _ _
    _ = ∑ _w ∈ ball (m + 1), μ₀ (cell m j) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          exact (measurePreserving_smul w).measure_preimage (measurableSet_cell m j).nullMeasurableSet
    _ = ((ball (m + 1)).card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (4 * (m + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, measure_cell]
    _ ≤ ((5 ^ (m + 1) : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (4 * (m + 1)) := by
          gcongr
          exact_mod_cast ball_card_le (m + 1)
    _ = (5 / 16 : ℝ≥0∞) ^ (m + 1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← mul_pow]
          congr 1
          have h16 : (1 / 2 : ℝ≥0∞) ^ 4 = (16 : ℝ≥0∞)⁻¹ := by
            rw [one_div, ← ENNReal.inv_pow]
            norm_num
          rw [h16, div_eq_mul_inv]

/-! #### Block enumeration of `(m, j)` pairs -/

private def blockSize (m : ℕ) : ℕ := 2 ^ (4 * (m + 1))

private def blockStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockStart m + blockSize m

private lemma le_blockStart : ∀ m, m ≤ blockStart m
  | 0 => le_rfl
  | m + 1 => by
    have hpos : 1 ≤ blockSize m := Nat.one_le_pow _ _ (by decide)
    have ih := le_blockStart m
    unfold blockStart
    omega

private lemma blockStart_mono : Monotone blockStart := by
  refine monotone_nat_of_le_succ fun m => ?_
  change blockStart m ≤ blockStart m + blockSize m
  omega

private lemma exists_lt_blockStart (k : ℕ) : ∃ m, k < blockStart (m + 1) := by
  refine ⟨k, ?_⟩
  have h1 := le_blockStart (k + 1)
  omega

private noncomputable def stage (k : ℕ) : ℕ :=
  Nat.find (exists_lt_blockStart k)

private lemma lt_blockStart_stage_succ (k : ℕ) : k < blockStart (stage k + 1) :=
  Nat.find_spec (exists_lt_blockStart k)

private lemma stage_eq_of_bounds {k m : ℕ} (h1 : blockStart m ≤ k) (h2 : k < blockStart (m + 1)) :
    stage k = m := by
  have hle : stage k ≤ m := Nat.find_min' (exists_lt_blockStart k) h2
  refine le_antisymm hle ?_
  by_contra hlt
  have hsucc : stage k + 1 ≤ m := by omega
  have := lt_blockStart_stage_succ k
  have := blockStart_mono hsucc
  omega

private lemma tendsto_stage : Tendsto stage atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M => ⟨blockStart M, fun k hk => ?_⟩
  by_contra hlt
  have hsucc : stage k + 1 ≤ M := by omega
  have := lt_blockStart_stage_succ k
  have := blockStart_mono hsucc
  omega

private noncomputable def σ₀ (k : ℕ) (x : Space) : ℝ :=
  σPair (stage k) (k - blockStart (stage k)) x

private lemma measurable_σ₀ (k : ℕ) : Measurable (σ₀ k) := by
  unfold σ₀ σPair distToCell
  exact measurable_const.sub
    ((Measurable.of_discrete.comp (measurable_distAux _ _ _)).div_const _)

private lemma σ₀_asymptotically_invariant (x : Space) (γ : G) :
    Tendsto (fun k => dist (σ₀ k x) (σ₀ k (γ • x))) atTop (𝓝 0) := by
  rcases σPair_lip γ with ⟨C, hC⟩
  refine squeeze_zero (g := fun k => (C : ℝ) / ((stage k : ℝ) + 1))
    (fun _ => dist_nonneg) (fun k => ?_) ?_
  · rw [Real.dist_eq, abs_sub_comm]
    exact hC (stage k) (k - blockStart (stage k)) x
  · have hdiv : Tendsto (fun m : ℕ => (C : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C : ℝ))
    exact hdiv.comp tendsto_stage

private lemma not_ae_const_σ₀ :
    ¬ ∀ᵐ p ∂(μ₀.prod μ₀), Tendsto (fun k => dist (σ₀ k p.1) (σ₀ k p.2)) atTop (𝓝 0) := by
  intro hprod
  have hae : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₀,
      Tendsto (fun k => dist (σ₀ k x) (σ₀ k y)) atTop (𝓝 0) :=
    Measure.ae_ae_of_ae_prod hprod
  have hnot_each : ∀ x : Space, ∀ᵐ y ∂μ₀,
      ¬ Tendsto (fun k => dist (σ₀ k x) (σ₀ k y)) atTop (𝓝 0) := by
    intro x
    let jOf : ℕ → ℕ := fun m => bitsToNat (4 * (m + 1)) (fun i => x (ga ^ i))
    have hj_lt : ∀ m, jOf m < blockSize m := fun m => bitsToNat_lt _ _
    have hx_mem : ∀ m, x ∈ cell m (jOf m) := by
      intro m i
      exact (testBit_bitsToNat (4 * (m + 1)) (fun r => x (ga ^ r)) i.2).symm
    have hsum_ne_top : (∑' m : ℕ, μ₀ {y : Space | σPair m (jOf m) y ≠ 0}) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun m => measure_σPair_ne_zero m (jOf m))
      have hlt : (5 / 16 : ℝ≥0∞) < 1 := by
        rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      have hgeom : (∑' m : ℕ, (5 / 16 : ℝ≥0∞) ^ m) ≠ ∞ := by
        rw [ENNReal.tsum_geometric]
        exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne'
      refine ne_top_of_le_ne_top hgeom (ENNReal.tsum_le_tsum fun m => ?_)
      rw [pow_succ]
      exact mul_le_of_le_one_right (zero_le : (0 : ℝ≥0∞) ≤ _) hlt.le
    have hbc : ∀ᵐ y ∂μ₀, ∀ᶠ m in atTop, y ∉ {y : Space | σPair m (jOf m) y ≠ 0} :=
      ae_eventually_notMem hsum_ne_top
    filter_upwards [hbc] with y hy htend
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨K, hK⟩ := htend (1 / 2) (by norm_num)
    rw [Filter.eventually_atTop] at hy
    obtain ⟨M, hM⟩ := hy
    let m := max K M
    have hmK : K ≤ m := le_max_left _ _
    have hmM : M ≤ m := le_max_right _ _
    have hy0 : σPair m (jOf m) y = 0 := not_not.mp (hM m hmM)
    have hx1 : σPair m (jOf m) x = 1 := by
      simp [σPair, distToCell_eq_zero (hx_mem m)]
    let k := blockStart m + jOf m
    have hk_ge : K ≤ k := hmK.trans ((le_blockStart m).trans (Nat.le_add_right _ _))
    have hst : stage k = m := stage_eq_of_bounds (Nat.le_add_right _ _) (by
      unfold blockStart
      exact Nat.add_lt_add_left (hj_lt m) _)
    have hσx : σ₀ k x = 1 := by
      simp only [σ₀, hst, k, Nat.add_sub_cancel_left]
      exact hx1
    have hσy : σ₀ k y = 0 := by
      simp only [σ₀, hst, k, Nat.add_sub_cancel_left]
      exact hy0
    have hlt_half := hK k hk_ge
    rw [hσx, hσy, Real.dist_eq, Real.dist_eq] at hlt_half
    norm_num at hlt_half
  have hfalse_ae : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₀, False := by
    filter_upwards [hae] with x hx
    filter_upwards [hx, hnot_each x] with y hy1 hy2
    exact hy2 hy1
  have hfalse : ∀ᵐ x ∂μ₀, False := by
    filter_upwards [hfalse_ae] with x hx
    exact hx.exists.elim fun _ h => h
  exact hfalse.exists.elim fun _ h => h

theorem disproof :
    ¬ (∀ (Γ : Type u_1) [Group Γ] [Countable Γ]
      (X : Type u_2) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      [MulAction Γ X],
      (OMA.S_mo_310695.StronglyErgodic Γ μ →
        ∀ (Y : Type u_3) [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y],
          let _ : MeasurableSpace Y := borel Y
          ∀ σ : ℕ → X → Y,
            ((∀ k, Measurable (σ k)) →
              ((∀ᵐ x ∂μ, ∀ γ : Γ,
                Tendsto (fun k => dist (σ k x) (σ k (γ • x))) atTop (𝓝 0)) →
                (∀ᵐ p ∂(μ.prod μ),
                  Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0)))))) :=
  disproof_of_type0 μ₀ stronglyErgodic_G σ₀ measurable_σ₀ σ₀_asymptotically_invariant not_ae_const_σ₀

end OMA.P_mo_310695

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310695.main) := OMA.P_mo_310695.disproof
