import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R2.H1.R1.H2.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H2R11H1R2H1R1H2R1H1

/-- Reverse-well-ordering gap for products of at most `k` factors `(1 + 1/p)` strictly below `r`. -/
private lemma prod_one_add_inv_gap :
    ∀ (k : ℕ) (r : ℝ), 0 < r →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ Q : Finset ℕ, Q.card ≤ k → (∀ p ∈ Q, 0 < p) →
          (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) < r →
          (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) ≤ r - δ := by
  intro k
  induction k with
  | zero =>
    intro r hr
    by_cases h1 : 1 < r
    · refine ⟨r - 1, by linarith, fun Q hQ _ _ => ?_⟩
      have h0 : Q = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hQ)
      subst h0; simp
    · refine ⟨1, by norm_num, fun Q hQ _ hlt => ?_⟩
      have h0 : Q = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hQ)
      subst h0; simp at hlt; linarith
  | succ k ih =>
    intro r hr
    by_cases h1 : r ≤ 1
    · refine ⟨1, by norm_num, fun Q _ hpos hlt => ?_⟩
      have hge : (1 : ℝ) ≤ ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) :=
        Finset.one_le_prod (fun p _ => by
          have hnn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
          linarith)
      linarith
    push_neg at h1
    -- Either Q = ∅ (product 1 <= r - (r-1)), or Q has a least element m.
    -- If m is huge, (1 + 1/m)^(k+1) is close to 1 < r, say <= (1 + r)/2!
    have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
        Filter.atTop (nhds 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this.pow (k + 1)
    have hmid : (1 : ℝ) < (1 + r) / 2 := by linarith
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hmid))
    -- For each m ∈ {1, ..., M}, apply IH to r / (1 + 1/m)
    have hsub : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧
        ∀ Q' : Finset ℕ, Q'.card ≤ k → (∀ p ∈ Q', 0 < p) →
          (∏ p ∈ Q', (1 + (p : ℝ)⁻¹)) < r / (1 + (m : ℝ)⁻¹) →
          (∏ p ∈ Q', (1 + (p : ℝ)⁻¹)) ≤ r / (1 + (m : ℝ)⁻¹) - δ :=
      fun m => ih (r / (1 + (m : ℝ)⁻¹)) (div_pos hr (by positivity))
    choose δm hδm_pos hδm_spec using hsub
    -- Take δ = min of (r - 1)/2 and (1 + 1/m) * δm m for m ≤ M
    let s : Finset ℝ := insert ((r - 1) / 2) ((Finset.range (M + 1)).image (fun m : ℕ => (1 + (m : ℝ)⁻¹) * δm m))
    have hs_ne : s.Nonempty := Finset.insert_nonempty _ _
    set δ := s.min' hs_ne
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem s hs_ne
      change δ ∈ s at hmem
      simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hmem
      rcases hmem with h | ⟨m, _, h⟩
      · rw [h]; linarith
      · rw [← h]; exact mul_pos (by positivity) (hδm_pos m)
    have hδ_le_mid : δ ≤ (r - 1) / 2 := Finset.min'_le s _ (Finset.mem_insert_self _ _)
    refine ⟨δ, hδ_pos, fun Q hQ hpos hlt => ?_⟩
    by_cases hQne : Q.Nonempty
    · set m := Q.min' hQne
      have hmQ : m ∈ Q := Finset.min'_mem Q hQne
      have hmpos : 0 < m := hpos m hmQ
      by_cases hmM : M ≤ m
      · have hprod_le : (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) ≤ ((1 : ℝ) + (m : ℝ)⁻¹) ^ Q.card := by
          calc (∏ p ∈ Q, (1 + (p : ℝ)⁻¹))
              ≤ ∏ _p ∈ Q, (1 + (m : ℝ)⁻¹) := by
                apply Finset.prod_le_prod (fun p _ => by positivity)
                intro p hp
                have hmp : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast Finset.min'_le Q p hp
                have hm_posr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
                have := inv_anti₀ hm_posr hmp
                linarith
            _ = (1 + (m : ℝ)⁻¹) ^ Q.card := by simp
        have hpow_le : ((1 : ℝ) + (m : ℝ)⁻¹) ^ Q.card ≤ ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1) := by
          have h1m : (1 : ℝ) ≤ 1 + (m : ℝ)⁻¹ := by
            have hnn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
            linarith
          exact pow_le_pow_right₀ h1m hQ
        have hlt_mid : ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1) < (1 + r) / 2 := hM m hmM
        linarith
      · have hm_lt : m < M + 1 := by omega
        have hδ_le_m : δ ≤ (1 + (m : ℝ)⁻¹) * δm m :=
          Finset.min'_le s _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, rfl⟩))
        have hsplit : (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) =
            (1 + (m : ℝ)⁻¹) * ∏ p ∈ Q.erase m, (1 + (p : ℝ)⁻¹) :=
          (Finset.mul_prod_erase Q (fun p => 1 + (p : ℝ)⁻¹) hmQ).symm
        have h1m_pos : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
        have hQ'_card : (Q.erase m).card ≤ k := by
          rw [Finset.card_erase_of_mem hmQ]; omega
        have hQ'_lt : (∏ p ∈ Q.erase m, (1 + (p : ℝ)⁻¹)) < r / (1 + (m : ℝ)⁻¹) := by
          rw [lt_div_iff₀ h1m_pos]
          linarith
        have hQ'_le := hδm_spec m (Q.erase m) hQ'_card
          (fun p hp => hpos p (Finset.mem_of_mem_erase hp)) hQ'_lt
        have hmul := mul_le_mul_of_nonneg_left hQ'_le h1m_pos.le
        rw [mul_sub, mul_div_cancel₀ _ h1m_pos.ne'] at hmul
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hQne
      subst hQne; simp; linarith

end OMA.P_R2H2R11H1R2H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1_H2_R1.H1 := by
  intro A B k hAodd hBeven hBpos
  have hApos : 0 < A := by obtain ⟨m, rfl⟩ := hAodd; omega
  have hr_pos : (0 : ℝ) < (A : ℝ) / (B : ℝ) := div_pos (by exact_mod_cast hApos) (by exact_mod_cast hBpos)
  obtain ⟨δ, hδ_pos, hgap⟩ := OMA.P_R2H2R11H1R2H1R1H2R1H1.prod_one_add_inv_gap k ((A : ℝ) / (B : ℝ)) hr_pos
  -- Choose N large enough that for all a > N:
  -- (1) 2^a / (2^a + 1) * (A / B) > (A / B - δ) * (1 + 1 / a^2)^a  (when A/B > δ)
  -- Easier: (A / B - δ) * (1 + 2 / a) < (2^a / (2^a + 1)) * (A / B) for all large a!
  -- Because for p > a^2 (and a >= 2), 1 + 1/p <= 1 + 1/a^2, and (1 + 1/a^2)^a <= exp(1/a) <= 1 + 2/a!
  have hlim_rhs : Filter.Tendsto (fun a : ℕ => ((2 : ℝ) ^ a / ((2 : ℝ) ^ a + 1)) * ((A : ℝ) / (B : ℝ)))
      Filter.atTop (nhds ((A : ℝ) / (B : ℝ))) := by
    have h1 : Filter.Tendsto (fun a : ℕ => (1 : ℝ) / ((2 : ℝ) ^ a + 1)) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun a : ℕ => (2 : ℝ) ^ a + 1) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h2
    have h2 : Filter.Tendsto (fun a : ℕ => (1 : ℝ) - 1 / ((2 : ℝ) ^ a + 1)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h1
    have h3 : (fun a : ℕ => ((2 : ℝ) ^ a / ((2 : ℝ) ^ a + 1)) * ((A : ℝ) / (B : ℝ))) =
        fun a : ℕ => (1 - 1 / ((2 : ℝ) ^ a + 1)) * ((A : ℝ) / (B : ℝ)) := by
      ext a
      have hp : (2 : ℝ) ^ a + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h3]
    simpa using h2.mul_const ((A : ℝ) / (B : ℝ))
  have hlim_lhs : Filter.Tendsto (fun a : ℕ => ((A : ℝ) / (B : ℝ) - δ) * Real.exp (1 / (a : ℝ)))
      Filter.atTop (nhds ((A : ℝ) / (B : ℝ) - δ)) := by
    have h1 : Filter.Tendsto (fun a : ℕ => Real.exp (1 / (a : ℝ))) Filter.atTop (nhds 1) := by
      have hc := (Real.continuous_exp.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [Function.comp_def, Real.exp_zero, ← one_div] using hc
    simpa using h1.const_mul ((A : ℝ) / (B : ℝ) - δ)
  have hlt_lim : ((A : ℝ) / (B : ℝ) - δ) < (A : ℝ) / (B : ℝ) := by linarith
  have hev := Filter.Eventually.and (hlim_lhs.eventually (gt_mem_nhds (show ((A : ℝ) / (B : ℝ) - δ) < (A : ℝ) / (B : ℝ) - δ / 2 by linarith)))
    (hlim_rhs.eventually (lt_mem_nhds (show (A : ℝ) / (B : ℝ) - δ / 2 < (A : ℝ) / (B : ℝ) by linarith)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, fun a P hPcard hP hsmall heq => ?_⟩
  by_contra hgt
  push_neg at hgt
  have haN : N ≤ a := le_of_lt (lt_of_le_of_lt (le_max_left N 1) hgt)
  have ha1 : 1 ≤ a := le_of_lt (lt_of_le_of_lt (le_max_right N 1) hgt)
  have hprod_eq : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) = ((2 : ℝ) ^ a / ((2 : ℝ) ^ a + 1)) * ((A : ℝ) / (B : ℝ)) := by
    have hcast : (((2 ^ a + 1) * B * ∏ p ∈ P, (p + 1) : ℕ) : ℝ) = ((2 ^ a * A * ∏ p ∈ P, p : ℕ) : ℝ) :=
      congrArg Nat.cast heq
    push_cast at hcast
    have hPpos : (∏ p ∈ P, (p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (hP p hp).1.ne_zero)
    have hrew : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) = (∏ p ∈ P, ((p : ℝ) + 1)) / (∏ p ∈ P, (p : ℝ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      field_simp
    rw [hrew]
    have hBne : (B : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
    have h2ne : (2 : ℝ) ^ a + 1 ≠ 0 := by positivity
    rw [div_eq_iff hPpos]
    field_simp at hcast ⊢
    linarith
  set Q := P.filter (fun p => p ≤ a ^ 2)
  set R := P.filter (fun p => ¬ p ≤ a ^ 2)
  have hsplit : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) =
      (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) * ∏ p ∈ R, (1 + (p : ℝ)⁻¹) :=
    (Finset.prod_filter_mul_prod_filter_not P _ _).symm
  have hR_ge1 : (1 : ℝ) ≤ ∏ p ∈ R, (1 + (p : ℝ)⁻¹) :=
    Finset.one_le_prod (fun p _ => by
      have hnn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith)
  have hQ_le_P : (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) ≤ ∏ p ∈ P, (1 + (p : ℝ)⁻¹) := by
    rw [hsplit]; exact le_mul_of_one_le_right (Finset.prod_nonneg (fun p _ => by positivity)) hR_ge1
  have hP_lt_AB : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) < (A : ℝ) / (B : ℝ) := by
    rw [hprod_eq]
    have hfrac : (2 : ℝ) ^ a / ((2 : ℝ) ^ a + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hQ_le : (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) ≤ (A : ℝ) / (B : ℝ) - δ :=
    hgap Q hsmall (fun p hp => (hP p (Finset.mem_filter.mp hp).1).1.pos) (hQ_le_P.trans_lt hP_lt_AB)
  have hR_le : (∏ p ∈ R, (1 + (p : ℝ)⁻¹)) ≤ Real.exp (1 / (a : ℝ)) := by
    have hRcard : R.card ≤ a := (Finset.card_le_card (Finset.filter_subset _ _)).trans hPcard
    have h1 : (∏ p ∈ R, (1 + (p : ℝ)⁻¹)) ≤ ∏ _p ∈ R, Real.exp (1 / ((a : ℝ) ^ 2)) := by
      apply Finset.prod_le_prod (fun p _ => by positivity)
      intro p hp
      have hp_gt : a ^ 2 < p := by have := (Finset.mem_filter.mp hp).2; omega
      have ha2_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      have hinv : (p : ℝ)⁻¹ ≤ 1 / ((a : ℝ) ^ 2) := by
        rw [one_div]; exact inv_anti₀ ha2_pos (by exact_mod_cast hp_gt.le)
      calc (1 : ℝ) + (p : ℝ)⁻¹ ≤ 1 + 1 / ((a : ℝ) ^ 2) := by linarith
        _ ≤ Real.exp (1 / ((a : ℝ) ^ 2)) := by linarith [Real.add_one_le_exp (1 / ((a : ℝ) ^ 2))]
    have h2 : (∏ _p ∈ R, Real.exp (1 / ((a : ℝ) ^ 2))) = Real.exp ((R.card : ℝ) * (1 / ((a : ℝ) ^ 2))) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
    have h3 : (R.card : ℝ) * (1 / ((a : ℝ) ^ 2)) ≤ 1 / (a : ℝ) := by
      have hrc : (R.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hRcard
      have ha_posr : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      calc (R.card : ℝ) * (1 / ((a : ℝ) ^ 2)) ≤ (a : ℝ) * (1 / ((a : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hrc (by positivity)
        _ = 1 / (a : ℝ) := by field_simp
    exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)
  have hP_le : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) ≤ ((A : ℝ) / (B : ℝ) - δ) * Real.exp (1 / (a : ℝ)) := by
    rw [hsplit]
    have hQnn : (0 : ℝ) ≤ ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) := Finset.prod_nonneg (fun p _ => by positivity)
    exact mul_le_mul hQ_le hR_le (by positivity) (hQnn.trans hQ_le)
  obtain ⟨h1, h2⟩ := hN a haN
  rw [hprod_eq] at hP_le
  linarith
