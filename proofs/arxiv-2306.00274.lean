import OMAStatements.S_arxiv_2306_00274

namespace OMA.P_arxiv_2306_00274

open MeasureTheory Finset OMA.S_arxiv_2306_00274

private lemma sum_range_two_mul (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2 * N), g i = ∑ i ∈ range N, (g (2 * i) + g (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma exists_pos_lower_bound (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, δ ≤ f q.1 q.2 := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hcomp.exists_isMinOn hne hf
  exact ⟨f q₀.1 q₀.2, hfpos q₀.1 hq₀.1 q₀.2 hq₀.2, fun q hq => hmin hq⟩

private lemma dcell_nonempty (k h m : ℕ) : (dcell k h m).Nonempty := by
  refine ⟨((h : ℝ) / 2 ^ k, (m : ℝ) / 2 ^ k), ?_, ?_⟩
  · refine ⟨le_rfl, ?_⟩
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · refine ⟨le_rfl, ?_⟩
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

private lemma dcell_subset_unit (k h m : ℕ) (hh : h < 2 ^ k) (hm : m < 2 ^ k) :
    dcell k h m ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hh1 : ((h : ℝ) + 1) / 2 ^ k ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast Nat.succ_le_of_lt hh
  have hm1 : ((m : ℝ) + 1) / 2 ^ k ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast Nat.succ_le_of_lt hm
  refine ⟨⟨le_trans (by positivity) hx1, le_trans (le_of_lt hx2) hh1⟩,
    ⟨le_trans (by positivity) hy1, le_trans (le_of_lt hy2) hm1⟩⟩

private lemma dcell_succ_subset (n h' m' : ℕ) :
    dcell (n + 1) h' m' ⊆ dcell n (h' / 2) (m' / 2) := by
  have hstep : ∀ a : ℕ,
      Set.Ico ((a : ℝ) / 2 ^ (n + 1)) (((a : ℝ) + 1) / 2 ^ (n + 1)) ⊆
        Set.Ico (((a / 2 : ℕ) : ℝ) / 2 ^ n) ((((a / 2 : ℕ) : ℝ) + 1) / 2 ^ n) := by
    intro a x ⟨hx1, hx2⟩
    have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hlo_nat : 2 * (a / 2) ≤ a := Nat.mul_div_le a 2
    have hhi_nat : a + 1 ≤ 2 * (a / 2 + 1) := by omega
    have hlo : (((a / 2 : ℕ) : ℝ) / 2 ^ n) ≤ (a : ℝ) / 2 ^ (n + 1) := by
      have hcast : (2 : ℝ) * (a / 2 : ℕ) ≤ (a : ℝ) := by exact_mod_cast hlo_nat
      rw [pow_succ']
      calc
        ((a / 2 : ℕ) : ℝ) / 2 ^ n = (2 * ((a / 2 : ℕ) : ℝ)) / (2 * 2 ^ n) := by
          rw [mul_div_mul_left _ _ two_ne_zero]
        _ ≤ (a : ℝ) / (2 * 2 ^ n) := div_le_div_of_nonneg_right hcast (by positivity)
    have hhi : ((a : ℝ) + 1) / 2 ^ (n + 1) ≤ (((a / 2 : ℕ) : ℝ) + 1) / 2 ^ n := by
      have hcast : (a : ℝ) + 1 ≤ 2 * (((a / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hhi_nat
      rw [pow_succ']
      calc
        ((a : ℝ) + 1) / (2 * 2 ^ n) ≤ (2 * (((a / 2 : ℕ) : ℝ) + 1)) / (2 * 2 ^ n) :=
          div_le_div_of_nonneg_right hcast (by positivity)
        _ = (((a / 2 : ℕ) : ℝ) + 1) / 2 ^ n := by
          rw [mul_div_mul_left _ _ two_ne_zero]
    exact ⟨le_trans hlo hx1, lt_of_lt_of_le hx2 hhi⟩
  exact Set.prod_mono (hstep h') (hstep m')

private lemma muStar_ge_delta (f : ℝ → ℝ → ℝ) (δ : ℝ)
    (hδ : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, δ ≤ f q.1 q.2)
    (k h m : ℕ) (hh : h < 2 ^ k) (hm : m < 2 ^ k) :
    δ ≤ muStar f k h m := by
  unfold muStar
  refine le_csInf ((dcell_nonempty k h m).image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hδ q (dcell_subset_unit k h m hh hm hq)

private lemma muStar_mono_succ (f : ℝ → ℝ → ℝ) (δ : ℝ)
    (hδ : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, δ ≤ f q.1 q.2)
    (n h' m' : ℕ) (hh' : h' < 2 ^ (n + 1)) (hm' : m' < 2 ^ (n + 1)) :
    muStar f n (h' / 2) (m' / 2) ≤ muStar f (n + 1) h' m' := by
  unfold muStar
  have hh : h' / 2 < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    simpa [pow_succ] using hh'
  have hm : m' / 2 < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    simpa [pow_succ] using hm'
  refine csInf_le_csInf ?_ ((dcell_nonempty (n + 1) h' m').image _)
    (Set.image_mono (dcell_succ_subset n h' m'))
  refine ⟨δ, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hδ q (dcell_subset_unit n (h' / 2) (m' / 2) hh hm hq)

private lemma cellLam_nonneg (ξ : ℝ) (lam : ℝ → ℝ) (hξ : 0 < ξ)
    (hlam_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (k h : ℕ) (hh : h < 2 ^ k) :
    0 ≤ cellLam ξ lam k h := by
  unfold cellLam
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hab : (h : ℝ) / 2 ^ k ≤ ((h : ℝ) + 1) / 2 ^ k :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  have hb1 : ((h : ℝ) + 1) / 2 ^ k ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast Nat.succ_le_of_lt hh
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg hab fun x hx => ?_
  exact hlam_nn x ⟨le_trans (by positivity) hx.1, le_trans hx.2 hb1⟩

private lemma cellLam_add_children (ξ : ℝ) (lam : ℝ → ℝ)
    (hlam_int : IntervalIntegrable lam volume 0 1)
    (n h : ℕ) (hh : h < 2 ^ n) :
    cellLam ξ lam (n + 1) (2 * h) + cellLam ξ lam (n + 1) (2 * h + 1) = cellLam ξ lam n h := by
  unfold cellLam
  set a : ℝ := (h : ℝ) / 2 ^ n
  set b : ℝ := (((2 * h : ℕ) : ℝ) + 1) / 2 ^ (n + 1)
  set c : ℝ := ((h : ℝ) + 1) / 2 ^ n
  have ha_eq : ((2 * h : ℕ) : ℝ) / 2 ^ (n + 1) = a := by
    simp only [a, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
    rw [mul_div_mul_left _ _ two_ne_zero]
  have hb_eq : ((2 * h + 1 : ℕ) : ℝ) / 2 ^ (n + 1) = b := by
    simp only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hc_eq : (((2 * h + 1 : ℕ) : ℝ) + 1) / 2 ^ (n + 1) = c := by
    simp only [c, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ']
    have hnum : (2 * (h : ℝ) + 1 + 1) = 2 * ((h : ℝ) + 1) := by ring
    rw [hnum, mul_div_mul_left _ _ two_ne_zero]
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    rw [← ha_eq]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hbc : b ≤ c := by
    rw [← hc_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast
    linarith
  have hc1 : c ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 2 ^ n)]
    exact_mod_cast Nat.succ_le_of_lt hh
  have hint_ab : IntervalIntegrable lam volume a b := by
    refine hlam_int.mono_set ?_
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc ha0 (le_trans hbc hc1)
  have hint_bc : IntervalIntegrable lam volume b c := by
    refine hlam_int.mono_set ?_
    rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (le_trans ha0 hab) hc1
  rw [ha_eq, hb_eq, hc_eq, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bc]

private lemma rhoM_nonneg (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (δ : ℝ)
    (hξ : 0 < ξ) (hlam_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (hδpos : 0 < δ) (hδ : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, δ ≤ f q.1 q.2)
    (k : ℕ) (p : ℕ → ℕ → ℝ) (hp : p ∈ P2 ξ lam f k) (m : ℕ) (hm : m < 2 ^ k) :
    0 ≤ rhoM ξ lam f k p m := by
  unfold rhoM
  refine Finset.sum_nonneg fun h hh => ?_
  have hh' : h < 2 ^ k := Finset.mem_range.mp hh
  have hp_nn : 0 ≤ p h m := (hp.1 h hh' m hm).1
  have hlam' : 0 ≤ cellLam ξ lam k h := cellLam_nonneg ξ lam hξ hlam_nn k h hh'
  have hmu : 0 < muStar f k h m := lt_of_lt_of_le hδpos (muStar_ge_delta f δ hδ k h m hh' hm)
  exact div_nonneg (mul_nonneg hp_nn hlam') (div_nonneg (le_of_lt hmu) (by positivity))

private lemma rhoN_set_bddBelow (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (δ : ℝ)
    (hξ : 0 < ξ) (hlam_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (hδpos : 0 < δ) (hδ : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, δ ≤ f q.1 q.2)
    (k : ℕ) :
    BddBelow ((fun p => (range (2 ^ k)).sup' (nonempty_range_iff.mpr (by positivity))
      (rhoM ξ lam f k p)) '' P2 ξ lam f k) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h0mem : (0 : ℕ) ∈ range (2 ^ k) := Finset.mem_range.mpr (by positivity)
  exact le_trans (rhoM_nonneg ξ lam f δ hξ hlam_nn hδpos hδ k p hp 0 (by positivity))
    (Finset.le_sup' (rhoM ξ lam f k p) h0mem)

private lemma refine_rhoM_le (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (δ : ℝ)
    (hξ : 0 < ξ) (hlam_int : IntervalIntegrable lam volume 0 1)
    (hlam_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (hδpos : 0 < δ) (hδ : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, δ ≤ f q.1 q.2)
    (n : ℕ) (p : ℕ → ℕ → ℝ) (hp : p ∈ P2 ξ lam f n)
    (m' : ℕ) (hm' : m' < 2 ^ (n + 1)) :
    rhoM ξ lam f (n + 1) (fun h' k' => p (h' / 2) (k' / 2) / 2) m' ≤
      rhoM ξ lam f n p (m' / 2) := by
  have hm : m' / 2 < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    simpa [pow_succ] using hm'
  unfold rhoM
  rw [show (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n by rw [pow_succ'], sum_range_two_mul]
  refine Finset.sum_le_sum fun h hh => ?_
  have hh' : h < 2 ^ n := Finset.mem_range.mp hh
  have h2h : 2 * h < 2 ^ (n + 1) := by rw [pow_succ']; omega
  have h2h1 : 2 * h + 1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
  have hdiv0 : 2 * h / 2 = h := by omega
  have hdiv1 : (2 * h + 1) / 2 = h := by omega
  have hp_nn : 0 ≤ p h (m' / 2) := (hp.1 h hh' (m' / 2) hm).1
  have hmu_pos : 0 < muStar f n h (m' / 2) :=
    lt_of_lt_of_le hδpos (muStar_ge_delta f δ hδ n h (m' / 2) hh' hm)
  have hmu0 : muStar f n h (m' / 2) ≤ muStar f (n + 1) (2 * h) m' := by
    simpa [hdiv0] using muStar_mono_succ f δ hδ n (2 * h) m' h2h hm'
  have hmu1 : muStar f n h (m' / 2) ≤ muStar f (n + 1) (2 * h + 1) m' := by
    simpa [hdiv1] using muStar_mono_succ f δ hδ n (2 * h + 1) m' h2h1 hm'
  have hlam0 : 0 ≤ cellLam ξ lam (n + 1) (2 * h) :=
    cellLam_nonneg ξ lam hξ hlam_nn (n + 1) (2 * h) h2h
  have hlam1 : 0 ≤ cellLam ξ lam (n + 1) (2 * h + 1) :=
    cellLam_nonneg ξ lam hξ hlam_nn (n + 1) (2 * h + 1) h2h1
  have hstep0 :
      p (2 * h / 2) (m' / 2) / 2 * cellLam ξ lam (n + 1) (2 * h) /
          (muStar f (n + 1) (2 * h) m' / 2 ^ (n + 1)) ≤
        p h (m' / 2) * cellLam ξ lam (n + 1) (2 * h) / (muStar f n h (m' / 2) / 2 ^ n) := by
    rw [hdiv0]
    calc
      p h (m' / 2) / 2 * cellLam ξ lam (n + 1) (2 * h) /
          (muStar f (n + 1) (2 * h) m' / 2 ^ (n + 1))
        ≤ p h (m' / 2) / 2 * cellLam ξ lam (n + 1) (2 * h) /
            (muStar f n h (m' / 2) / 2 ^ (n + 1)) := by
          exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) hlam0)
            (div_pos hmu_pos (by positivity))
            (div_le_div_of_nonneg_right hmu0 (by positivity))
      _ = p h (m' / 2) * cellLam ξ lam (n + 1) (2 * h) / (muStar f n h (m' / 2) / 2 ^ n) := by
          rw [pow_succ']
          field_simp
  have hstep1 :
      p ((2 * h + 1) / 2) (m' / 2) / 2 * cellLam ξ lam (n + 1) (2 * h + 1) /
          (muStar f (n + 1) (2 * h + 1) m' / 2 ^ (n + 1)) ≤
        p h (m' / 2) * cellLam ξ lam (n + 1) (2 * h + 1) / (muStar f n h (m' / 2) / 2 ^ n) := by
    rw [hdiv1]
    calc
      p h (m' / 2) / 2 * cellLam ξ lam (n + 1) (2 * h + 1) /
          (muStar f (n + 1) (2 * h + 1) m' / 2 ^ (n + 1))
        ≤ p h (m' / 2) / 2 * cellLam ξ lam (n + 1) (2 * h + 1) /
            (muStar f n h (m' / 2) / 2 ^ (n + 1)) := by
          exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) hlam1)
            (div_pos hmu_pos (by positivity))
            (div_le_div_of_nonneg_right hmu1 (by positivity))
      _ = p h (m' / 2) * cellLam ξ lam (n + 1) (2 * h + 1) / (muStar f n h (m' / 2) / 2 ^ n) := by
          rw [pow_succ']
          field_simp
  calc
    p (2 * h / 2) (m' / 2) / 2 * cellLam ξ lam (n + 1) (2 * h) /
        (muStar f (n + 1) (2 * h) m' / 2 ^ (n + 1)) +
      p ((2 * h + 1) / 2) (m' / 2) / 2 * cellLam ξ lam (n + 1) (2 * h + 1) /
        (muStar f (n + 1) (2 * h + 1) m' / 2 ^ (n + 1))
      ≤ p h (m' / 2) * cellLam ξ lam (n + 1) (2 * h) / (muStar f n h (m' / 2) / 2 ^ n) +
        p h (m' / 2) * cellLam ξ lam (n + 1) (2 * h + 1) / (muStar f n h (m' / 2) / 2 ^ n) :=
        add_le_add hstep0 hstep1
    _ = p h (m' / 2) * (cellLam ξ lam (n + 1) (2 * h) + cellLam ξ lam (n + 1) (2 * h + 1)) /
          (muStar f n h (m' / 2) / 2 ^ n) := by
        rw [← add_div, ← mul_add]
    _ = p h (m' / 2) * cellLam ξ lam n h / (muStar f n h (m' / 2) / 2 ^ n) := by
        rw [cellLam_add_children ξ lam hlam_int n h hh']

private lemma refine_mem_P2 (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (δ : ℝ)
    (hξ : 0 < ξ) (hlam_int : IntervalIntegrable lam volume 0 1)
    (hlam_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
    (hδpos : 0 < δ) (hδ : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, δ ≤ f q.1 q.2)
    (n : ℕ) (p : ℕ → ℕ → ℝ) (hp : p ∈ P2 ξ lam f n) :
    (fun h' m' => p (h' / 2) (m' / 2) / 2) ∈ P2 ξ lam f (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h' hh' m' hm'
    have hh : h' / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      simpa [pow_succ] using hh'
    have hm : m' / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      simpa [pow_succ] using hm'
    have hbounds := hp.1 (h' / 2) hh (m' / 2) hm
    exact ⟨by linarith, by linarith⟩
  · intro h' hh'
    have hh : h' / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      simpa [pow_succ] using hh'
    rw [show (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n by rw [pow_succ'], sum_range_two_mul]
    have hsum :
        ∑ m ∈ range (2 ^ n),
            (p (h' / 2) (2 * m / 2) / 2 + p (h' / 2) ((2 * m + 1) / 2) / 2) =
          ∑ m ∈ range (2 ^ n), p (h' / 2) m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 : 2 * m / 2 = m := by omega
      have h1 : (2 * m + 1) / 2 = m := by omega
      rw [h0, h1]
      ring
    rw [hsum, hp.2.1 (h' / 2) hh]
  · intro m' hm'
    have hm : m' / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      simpa [pow_succ] using hm'
    exact lt_of_le_of_lt
      (refine_rhoM_le ξ lam f δ hξ hlam_int hlam_nn hδpos hδ n p hp m' hm')
      (hp.2.2 (m' / 2) hm)

theorem solution :
    ∀ (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ), 0 < ξ → IntervalIntegrable lam volume 0 1 →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x) →
      ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y) →
      ∀ n : ℕ, rhoN ξ lam f (n + 1) ≤ rhoN ξ lam f n := by
  intro ξ lam f hξ hlam_int hlam_nn hf hfpos n
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_lower_bound f hf hfpos
  by_cases hP : (P2 ξ lam f n).Nonempty
  · have hP1 : (P2 ξ lam f (n + 1)).Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hP
      exact ⟨_, refine_mem_P2 ξ lam f δ hξ hlam_int hlam_nn hδpos hδ n p₀ hp₀⟩
    unfold rhoN
    rw [if_pos hP1, if_pos hP]
    refine le_csInf (hP.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    let p' : ℕ → ℕ → ℝ := fun h' m' => p (h' / 2) (m' / 2) / 2
    have hp' : p' ∈ P2 ξ lam f (n + 1) :=
      refine_mem_P2 ξ lam f δ hξ hlam_int hlam_nn hδpos hδ n p hp
    have hle1 :
        sInf ((fun q => (range (2 ^ (n + 1))).sup' (nonempty_range_iff.mpr (by positivity))
            (rhoM ξ lam f (n + 1) q)) '' P2 ξ lam f (n + 1)) ≤
          (range (2 ^ (n + 1))).sup' (nonempty_range_iff.mpr (by positivity))
            (rhoM ξ lam f (n + 1) p') :=
      csInf_le (rhoN_set_bddBelow ξ lam f δ hξ hlam_nn hδpos hδ (n + 1)) ⟨p', hp', rfl⟩
    have hle2 :
        (range (2 ^ (n + 1))).sup' (nonempty_range_iff.mpr (by positivity))
            (rhoM ξ lam f (n + 1) p') ≤
          (range (2 ^ n)).sup' (nonempty_range_iff.mpr (by positivity))
            (rhoM ξ lam f n p) := by
      refine Finset.sup'_le _ _ fun m' hm' => ?_
      have hm'_lt : m' < 2 ^ (n + 1) := Finset.mem_range.mp hm'
      have hm_lt : m' / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        simpa [pow_succ] using hm'_lt
      exact le_trans (refine_rhoM_le ξ lam f δ hξ hlam_int hlam_nn hδpos hδ n p hp m' hm'_lt)
        (Finset.le_sup' (rhoM ξ lam f n p) (Finset.mem_range.mpr hm_lt))
    exact le_trans hle1 hle2
  · unfold rhoN
    rw [if_neg hP]
    by_cases hP1 : (P2 ξ lam f (n + 1)).Nonempty
    · rw [if_pos hP1]
      obtain ⟨p, hp⟩ := hP1
      have hle1 :
          sInf ((fun q => (range (2 ^ (n + 1))).sup' (nonempty_range_iff.mpr (by positivity))
              (rhoM ξ lam f (n + 1) q)) '' P2 ξ lam f (n + 1)) ≤
            (range (2 ^ (n + 1))).sup' (nonempty_range_iff.mpr (by positivity))
              (rhoM ξ lam f (n + 1) p) :=
        csInf_le (rhoN_set_bddBelow ξ lam f δ hξ hlam_nn hδpos hδ (n + 1)) ⟨p, hp, rfl⟩
      have hle2 :
          (range (2 ^ (n + 1))).sup' (nonempty_range_iff.mpr (by positivity))
              (rhoM ξ lam f (n + 1) p) ≤ 1 := by
        refine Finset.sup'_le _ _ fun m' hm' => ?_
        exact le_of_lt (hp.2.2 m' (Finset.mem_range.mp hm'))
      exact le_trans hle1 hle2
    · rw [if_neg hP1]

end OMA.P_arxiv_2306_00274

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_00274.main := OMA.P_arxiv_2306_00274.solution
