import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1
import Mathlib

/-! Reverse-well-ordering gap bound for `(n+1)*a*∏(p+1) = n*b*∏p`. -/

-- Step Erdos1052.erdos_1052.R2.H2.R10.H1.R3.H2.R1.H2.R2.H2.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H2R10H1R3H2R1H2R2H2R1H1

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
    · refine ⟨1, by norm_num, fun Q _ _ hlt => ?_⟩
      have hge : (1 : ℝ) ≤ ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) :=
        Finset.one_le_prod (fun p _ => by
          have hnn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
          linarith)
      linarith
    push_neg at h1
    have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
        Filter.atTop (nhds 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this.pow (k + 1)
    have hmid : (1 : ℝ) < (1 + r) / 2 := by linarith
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hmid))
    have hsub : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧
        ∀ Q' : Finset ℕ, Q'.card ≤ k → (∀ p ∈ Q', 0 < p) →
          (∏ p ∈ Q', (1 + (p : ℝ)⁻¹)) < r / (1 + (m : ℝ)⁻¹) →
          (∏ p ∈ Q', (1 + (p : ℝ)⁻¹)) ≤ r / (1 + (m : ℝ)⁻¹) - δ :=
      fun m => ih (r / (1 + (m : ℝ)⁻¹)) (div_pos hr (by positivity))
    choose δm hδm_pos hδm_spec using hsub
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
          rw [lt_div_iff₀ h1m_pos]; linarith
        have hQ'_le := hδm_spec m (Q.erase m) hQ'_card
          (fun p hp => hpos p (Finset.mem_of_mem_erase hp)) hQ'_lt
        have hmul := mul_le_mul_of_nonneg_left hQ'_le h1m_pos.le
        rw [mul_sub, mul_div_cancel₀ _ h1m_pos.ne'] at hmul
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hQne
      subst hQne; simp; linarith

end OMA.P_R2H2R10H1R3H2R1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro a b m ha hb
  have hr_pos : (0 : ℝ) < (b : ℝ) / (a : ℝ) := div_pos (by exact_mod_cast hb) (by exact_mod_cast ha)
  obtain ⟨δ, hδ_pos, hgap⟩ := OMA.P_R2H2R10H1R3H2R1H2R2H2R1H1.prod_one_add_inv_gap m ((b : ℝ) / (a : ℝ)) hr_pos
  obtain ⟨D, hD⟩ := exists_nat_gt (((b : ℝ) / (a : ℝ)) / δ)
  refine ⟨D, fun P hPcard hPpos n heq => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le D
  have hprod_eq : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) = ((n : ℝ) / ((n : ℝ) + 1)) * ((b : ℝ) / (a : ℝ)) := by
    have hcast : (((n + 1) * a * ∏ p ∈ P, (p + 1) : ℕ) : ℝ) = ((n * b * ∏ p ∈ P, p : ℕ) : ℝ) :=
      congrArg Nat.cast heq
    push_cast at hcast
    have hPne : (∏ p ∈ P, (p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (hPpos p hp).ne')
    have hrew : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) = (∏ p ∈ P, ((p : ℝ) + 1)) / (∏ p ∈ P, (p : ℝ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hPpos p hp).ne'
      field_simp
    rw [hrew, div_eq_iff hPne]
    have hane : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp at hcast ⊢
    linarith
  have hlt : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) < (b : ℝ) / (a : ℝ) := by
    rw [hprod_eq]
    have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hle := hgap P hPcard hPpos hlt
  rw [hprod_eq] at hle
  -- ((n/(n+1)) * (b/a)) <= b/a - δ  ==>  δ * (n+1) <= b/a  ==>  n < D
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : δ * ((n : ℝ) + 1) ≤ (b : ℝ) / (a : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hle hn1_pos.le
    have hrew : (n : ℝ) / ((n : ℝ) + 1) * ((b : ℝ) / (a : ℝ)) * ((n : ℝ) + 1) = (n : ℝ) * ((b : ℝ) / (a : ℝ)) := by
      field_simp
    rw [hrew] at hmul
    nlinarith
  have h2 : (n : ℝ) + 1 ≤ ((b : ℝ) / (a : ℝ)) / δ := (le_div_iff₀' hδ_pos).mpr h1
  have h3 : (n : ℝ) < (D : ℝ) := by linarith
  exact le_of_lt (by exact_mod_cast h3)
