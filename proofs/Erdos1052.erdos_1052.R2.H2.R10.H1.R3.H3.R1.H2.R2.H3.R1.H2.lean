import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1
import Mathlib

/-! Compactness / gap finiteness for `(2^a+1)*C*∏(q+1) = 2^a*D*∏q` with at most `K` non-divisors of `b`. -/

namespace OMA.P_R2H2R10H1R3H3R1H2R2H3R1H2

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
    let s : Finset ℝ :=
      insert ((r - 1) / 2) ((Finset.range (M + 1)).image (fun m : ℕ => (1 + (m : ℝ)⁻¹) * δm m))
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

private lemma weierstrass_real {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have ih' := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
    have h1 : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

private lemma prod_primes_dvd {T : Finset ℕ} {b : ℕ}
    (hp : ∀ q ∈ T, q.Prime) (hd : ∀ q ∈ T, q ∣ b) :
    (∏ q ∈ T, q) ∣ b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hpp : p.Prime := hp p (Finset.mem_insert_self p s)
    have hpd : p ∣ b := hd p (Finset.mem_insert_self p s)
    have hsd : (∏ q ∈ s, q) ∣ b :=
      ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
        (fun q hq => hd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp : q.Prime := hp q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hpp hqp).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hsd

end OMA.P_R2H2R10H1R3H3R1H2R2H3R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1.H2 := by
  intro C D K hC hD
  set r : ℝ := (D : ℝ) / (C : ℝ)
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hD) (by exact_mod_cast hC)
  obtain ⟨δ, hδ_pos, hgap⟩ := OMA.P_R2H2R10H1R3H3R1H2R2H3R1H2.prod_one_add_inv_gap K r hr_pos
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * r / δ)
  set M := max 2 (M0 + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_gt : 2 * r / δ < (M : ℝ) := by
    have h1 : (M0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : M0 < M)
    linarith
  have h2r_lt : 2 * r < δ * (M : ℝ) := (div_lt_iff₀' hδ_pos).mp hM_gt
  apply (Finset.range (2 ^ M)).finite_toSet.subset
  intro a ha
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  push_neg at hge
  obtain ⟨b, S, hb_pos, hb_le, hS_prime, hS_gt, hS2_card, heq⟩ := ha
  set S₁ := S.filter (fun q => q ∣ b)
  set S₂ := S.filter (fun q => ¬ q ∣ b)
  have hS_union : S = S₁ ∪ S₂ := by
    ext q; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hS_pos : ∀ q ∈ S, 0 < q := fun q hq => (hS_prime q hq).pos
  have hprod_eq : (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) = ((2 : ℝ) ^ a / ((2 : ℝ) ^ a + 1)) * r := by
    have hcast : (((2 ^ a + 1) * C * ∏ q ∈ S, (q + 1) : ℕ) : ℝ) =
        ((2 ^ a * D * ∏ q ∈ S, q : ℕ) : ℝ) := congrArg Nat.cast heq
    push_cast at hcast
    have hSne : (∏ q ∈ S, (q : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => by exact_mod_cast (hS_pos q hq).ne')
    have hrew : (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) = (∏ q ∈ S, ((q : ℝ) + 1)) / (∏ q ∈ S, (q : ℝ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (hS_pos q hq).ne'
      field_simp
    rw [hrew, div_eq_iff hSne]
    have hCne : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    have h2ne : (2 : ℝ) ^ a + 1 ≠ 0 := by positivity
    dsimp only [r]
    field_simp at hcast ⊢
    linarith
  have hprod_split : (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) =
      (∏ q ∈ S₁, (1 + (q : ℝ)⁻¹)) * (∏ q ∈ S₂, (1 + (q : ℝ)⁻¹)) := by
    conv_lhs => rw [hS_union]
    exact Finset.prod_union hS_disj
  have hS1_ge1 : (1 : ℝ) ≤ ∏ q ∈ S₁, (1 + (q : ℝ)⁻¹) :=
    Finset.one_le_prod (fun q _ => by
      have hnn : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
      linarith)
  have hS2_ge1 : (1 : ℝ) ≤ ∏ q ∈ S₂, (1 + (q : ℝ)⁻¹) :=
    Finset.one_le_prod (fun q _ => by
      have hnn : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
      linarith)
  have hS_lt_r : (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) < r := by
    rw [hprod_eq]
    have hfrac : (2 : ℝ) ^ a / ((2 : ℝ) ^ a + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hS2_lt_r : (∏ q ∈ S₂, (1 + (q : ℝ)⁻¹)) < r := by
    have : (∏ q ∈ S₂, (1 + (q : ℝ)⁻¹)) ≤ (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) := by
      rw [hprod_split]; nlinarith
    linarith
  have hS2_le : (∏ q ∈ S₂, (1 + (q : ℝ)⁻¹)) ≤ r - δ :=
    hgap S₂ hS2_card (fun q hq => hS_pos q (Finset.mem_filter.mp hq).1) hS2_lt_r
  -- Bound on S₁: M * S₁.card ≤ a
  have hS1_dvd : (∏ q ∈ S₁, q) ∣ b :=
    OMA.P_R2H2R10H1R3H3R1H2R2H3R1H2.prod_primes_dvd
      (fun q hq => hS_prime q (Finset.mem_filter.mp hq).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
  have hS1_prod_le : (∏ q ∈ S₁, q) ≤ 2 ^ a := (Nat.le_of_dvd hb_pos hS1_dvd).trans hb_le
  have h2M_pow_le : (2 ^ M) ^ S₁.card ≤ ∏ q ∈ S₁, q := by
    calc (2 ^ M) ^ S₁.card = ∏ _q ∈ S₁, (2 ^ M) := by simp
      _ ≤ ∏ q ∈ S₁, q := by
        apply Finset.prod_le_prod'
        intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hqb := (Finset.mem_filter.mp hq).2
        have hqa := hS_gt q hqS hqb
        omega
  have hM_card_le : M * S₁.card ≤ a := by
    have hpow : 2 ^ (M * S₁.card) ≤ 2 ^ a := by
      rw [pow_mul]; exact h2M_pow_le.trans hS1_prod_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  -- Bound ∏ q ∈ S₁, (1 + q⁻¹) ≤ M / (M - 1) via Weierstrass
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have : 0 < 2 ^ M := by positivity
    exact_mod_cast (by omega : 0 < a)
  have hS1_inv_eq : (∏ q ∈ S₁, (1 + (q : ℝ)⁻¹))⁻¹ = ∏ q ∈ S₁, (1 - ((q : ℝ) + 1)⁻¹) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hS_pos q (Finset.mem_filter.mp hq).1
    field_simp
    ring
  have hweier : 1 - ∑ q ∈ S₁, ((q : ℝ) + 1)⁻¹ ≤ ∏ q ∈ S₁, (1 - ((q : ℝ) + 1)⁻¹) := by
    apply OMA.P_R2H2R10H1R3H3R1H2R2H3R1H2.weierstrass_real
    · intro q _; positivity
    · intro q hq
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hS_pos q (Finset.mem_filter.mp hq).1
      rw [inv_le_one_iff₀]; right; linarith
  have hsum_le : ∑ q ∈ S₁, ((q : ℝ) + 1)⁻¹ ≤ (M : ℝ)⁻¹ := by
    have h1 : ∑ q ∈ S₁, ((q : ℝ) + 1)⁻¹ ≤ ∑ _q ∈ S₁, (a : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro q hq
      have hqa : a < q := hS_gt q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      have hle : (a : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (by omega : a ≤ q + 1)
      exact inv_anti₀ ha_pos hle
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h2 : (S₁.card : ℝ) * (a : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ := by
      rw [mul_inv_le_iff₀ ha_pos, inv_mul_eq_div, le_div_iff₀ hMpos]
      have hmc : (M : ℝ) * (S₁.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hM_card_le
      linarith
    exact h1.trans h2
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hS1_inv_ge : ((M : ℝ) - 1) / (M : ℝ) ≤ (∏ q ∈ S₁, (1 + (q : ℝ)⁻¹))⁻¹ := by
    rw [hS1_inv_eq]
    have heq1 : ((M : ℝ) - 1) / (M : ℝ) = 1 - (M : ℝ)⁻¹ := by field_simp
    linarith
  have hS1_le : (∏ q ∈ S₁, (1 + (q : ℝ)⁻¹)) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
    have hinv := inv_anti₀ (div_pos hM1_pos hMpos) hS1_inv_ge
    rw [inv_inv, inv_div] at hinv
    exact hinv
  -- Final contradiction: (2^a / (2^a + 1)) * r ≤ (M / (M - 1)) * (r - δ)
  have hcomb : ((2 : ℝ) ^ a / ((2 : ℝ) ^ a + 1)) * r ≤ ((M : ℝ) / ((M : ℝ) - 1)) * (r - δ) := by
    rw [← hprod_eq, hprod_split]
    have hnn : 0 ≤ (∏ q ∈ S₂, (1 + (q : ℝ)⁻¹)) := by linarith
    have h1 := mul_le_mul hS1_le hS2_le hnn (by positivity)
    exact h1
  have h2a_gt_M : (M : ℝ) ≤ (2 : ℝ) ^ a := by
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : a < 2 ^ a := Nat.lt_two_pow_self
    exact_mod_cast (by omega : M ≤ 2 ^ a)
  have hden1 : (0 : ℝ) < (2 : ℝ) ^ a + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcomb (mul_pos hden1 hM1_pos).le
  have hlhs : ((2 : ℝ) ^ a / ((2 : ℝ) ^ a + 1)) * r * (((2 : ℝ) ^ a + 1) * ((M : ℝ) - 1)) =
      (2 : ℝ) ^ a * r * ((M : ℝ) - 1) := by field_simp
  have hrhs : ((M : ℝ) / ((M : ℝ) - 1)) * (r - δ) * (((2 : ℝ) ^ a + 1) * ((M : ℝ) - 1)) =
      (M : ℝ) * (r - δ) * ((2 : ℝ) ^ a + 1) := by field_simp
  rw [hlhs, hrhs] at hmul
  have h_rM : r * (M : ℝ) ≤ r * (2 : ℝ) ^ a := mul_le_mul_of_nonneg_left h2a_gt_M hr_pos.le
  have h_2r : 2 * r * (2 : ℝ) ^ a < δ * (M : ℝ) * (2 : ℝ) ^ a :=
    mul_lt_mul_of_pos_right h2r_lt (by positivity)
  nlinarith
