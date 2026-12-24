import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2

/-!
Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R2.H2`:
For every `5040 < n < 7560`, `(σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)`.

We show `σ 1 n * 100 ≤ 363 * n` on `[5041, 7559]` by kernel evaluation of an exact divisor-sum
helper, and prove `363 / 100 < exp eulerMascheroniConstant * log (log 5041)` from
`eulerMascheroniSeq 63 < eulerMascheroniConstant`, `Real.log_two_lt_d9`, and `Real.exp_one_gt_d9` /
`Real.exp_one_lt_d9`.
-/

open Real
open scoped ArithmeticFunction.sigma

private def sigmaUpper (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    sigmaUpper n k (if (k + 1) ∣ n then acc + (k + 1) + n / (k + 1) else acc)

private lemma sigmaUpper_eq (n : ℕ) :
    ∀ k acc, sigmaUpper n k acc = acc + ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ n), (d + n / d) := by
  intro k
  induction k with
  | zero =>
    intro acc
    simp [sigmaUpper]
  | succ k ih =>
    intro acc
    rw [sigmaUpper, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert]
    split_ifs with hd
    · rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
      omega
    · rfl

private lemma sum_union_le_nat (A B : Finset ℕ) :
    ∑ d ∈ A ∪ B, d ≤ (∑ d ∈ A, d) + (∑ d ∈ B, d) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := id)
  simp only [id_eq] at h
  omega

private lemma sum_image_le_nat (S : Finset ℕ) (g : ℕ → ℕ) :
    ∑ d ∈ S.image g, d ≤ ∑ d ∈ S, g d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      omega
    · rw [Finset.sum_insert hmem]
      omega

private lemma sigma_le_sigmaUpper {n B : ℕ} (hn : n ≠ 0) (hB : n < (B + 1) * (B + 1)) :
    σ 1 n ≤ sigmaUpper n B 0 := by
  rw [sigmaUpper_eq, zero_add, ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  set S : Finset ℕ := (Finset.Icc 1 B).filter (· ∣ n)
  have hsub : n.divisors ⊆ S ∪ S.image (fun d => n / d) := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    rw [Finset.mem_union]
    by_cases hle : d ≤ B
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hle⟩, hdn⟩
    · right
      set q := n / d
      have hqd : q * d = n := Nat.div_mul_cancel hdn
      have hqn : q ∣ n := ⟨d, hqd.symm⟩
      have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqn (Nat.pos_of_ne_zero hn)
      have hq_le : q ≤ B := by
        by_contra hq_gt
        have h1 : (B + 1) * (B + 1) ≤ q * d := Nat.mul_le_mul (by omega) (by omega)
        omega
      refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hqn⟩, ?_⟩
      exact Nat.div_eq_of_eq_mul_left (by omega) (by rw [mul_comm, hqd])
  calc ∑ d ∈ n.divisors, d
      ≤ ∑ d ∈ S ∪ S.image (fun d => n / d), d :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ S, d) + (∑ d ∈ S.image (fun d => n / d), d) :=
        sum_union_le_nat _ _
    _ ≤ (∑ d ∈ S, d) + (∑ d ∈ S, n / d) :=
        Nat.add_le_add_left (sum_image_le_nat S (fun d => n / d)) _
    _ = ∑ d ∈ S, (d + n / d) := (Finset.sum_add_distrib).symm

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    let n := lo + len
    decide (sigmaUpper n 87 0 * 100 ≤ 366 * n) && checkRange lo len

private lemma checkRange_sound (lo : ℕ) :
    ∀ len, checkRange lo len = true →
      ∀ n, lo ≤ n → n < lo + len → sigmaUpper n 87 0 * 100 ≤ 366 * n := by
  intro len
  induction len with
  | zero => intro _ n h1 h2; omega
  | succ len ih =>
    intro h n h1 h2
    simp only [checkRange, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : n = lo + len
    · subst heq; exact h.1
    · exact ih h.2 n h1 (by omega)

private lemma check_5041_7560 : checkRange 5041 2519 = true := by
  decide +kernel

private def harmonicScaled (m S : ℕ) : ℕ :=
  (List.range m).foldl (fun acc j => acc + S / (j + 1)) 0

private lemma harmonicScaled_le_harmonic (S : ℕ) (hS : 0 < S) :
    ∀ m : ℕ, ((harmonicScaled m S : ℕ) : ℝ) / (S : ℝ) ≤ (harmonic m : ℝ) := by
  intro m
  induction m with
  | zero => simp [harmonicScaled, harmonic]
  | succ m ih =>
    have hstep : harmonicScaled (m + 1) S = harmonicScaled m S + S / (m + 1) := by
      unfold harmonicScaled
      rw [List.range_succ, List.foldl_append]
      rfl
    have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      rw [one_div]
    rw [hstep, hharm]
    push_cast
    rw [add_div]
    have hterm : ((S / (m + 1) : ℕ) : ℝ) / (S : ℝ) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hS_pos hm_pos]
      have hnat : (S / (m + 1)) * (m + 1) ≤ S := Nat.div_mul_le_self S (m + 1)
      have hq : ((S / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) ≤ (S : ℝ) := by exact_mod_cast hnat
      linarith
    linarith

private lemma harmonicScaled_63 : 472788 * 10 ≤ harmonicScaled 63 1000000 := by
  decide +kernel

private lemma lower_bound_const :
    (366 : ℝ) / 100 < exp eulerMascheroniConstant * log (log (5041 : ℝ)) := by
  -- Step 1: 9 / 16 < eulerMascheroniConstant via eulerMascheroniSeq 63
  have hH63 : (472788 : ℝ) / 100000 ≤ (harmonic 63 : ℝ) := by
    have h1 := harmonicScaled_le_harmonic 1000000 (by decide) 63
    have h2 : (472788 : ℝ) / 100000 ≤ ((harmonicScaled 63 1000000 : ℕ) : ℝ) / 1000000 := by
      have hnat : 472788 * 10 ≤ harmonicScaled 63 1000000 := harmonicScaled_63
      have hq : (472788 : ℝ) * 10 ≤ ((harmonicScaled 63 1000000 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hlog64 : log ((63 : ℕ) + 1 : ℝ) = 6 * log 2 := by
    have : ((63 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [this, log_pow]
    norm_num
  have hlog2 : log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hgamma : (9 : ℝ) / 16 < eulerMascheroniConstant := by
    have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
    unfold Real.eulerMascheroniSeq at hlt
    rw [hlog64] at hlt
    linarith
  -- Step 2: 7 / 4 < exp eulerMascheroniConstant (since (7/4)^16 < (exp 1)^9 = exp(9/16)^16)
  have hexp_gamma : (7 : ℝ) / 4 < exp eulerMascheroniConstant := by
    have hexp1 : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
    have h16 : ((7 : ℝ) / 4) ^ (16 : ℕ) < (exp ((9 : ℝ) / 16)) ^ (16 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h9 : (16 : ℕ) * ((9 : ℝ) / 16) = (9 : ℕ) * (1 : ℝ) := by norm_num
      rw [h9, Real.exp_nat_mul]
      have hpow : (2.7182818283 : ℝ) ^ (9 : ℕ) < (exp 1) ^ (9 : ℕ) :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
      have hnum : ((7 : ℝ) / 4) ^ (16 : ℕ) < (2.7182818283 : ℝ) ^ (9 : ℕ) := by norm_num
      linarith
    have hlt : (7 : ℝ) / 4 < exp ((9 : ℝ) / 16) := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (exp_pos _).le hge 16
      linarith
    exact hlt.trans (Real.exp_lt_exp.mpr hgamma)
  -- Step 3: 17 / 2 < log 5041 (since exp(17/2)^2 = exp(17) < 5041^2)
  have hlog5041 : (17 : ℝ) / 2 < log (5041 : ℝ) := by
    rw [lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5041)]
    have hexp1 : exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hsq : (exp ((17 : ℝ) / 2)) ^ (2 : ℕ) < (5041 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h17 : (2 : ℕ) * ((17 : ℝ) / 2) = (17 : ℕ) * (1 : ℝ) := by norm_num
      rw [h17, Real.exp_nat_mul]
      have hpow : (exp 1) ^ (17 : ℕ) < (2.7182818286 : ℝ) ^ (17 : ℕ) :=
        pow_lt_pow_left₀ hexp1 (exp_pos 1).le (by decide)
      have hnum : (2.7182818286 : ℝ) ^ (17 : ℕ) < (5041 : ℝ) ^ (2 : ℕ) := by norm_num
      linarith
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5041) hge 2
    linarith
  -- Step 4: 17 / 8 < log (log 5041) (since exp(17/8)^8 = exp(17) < (17/2)^8)
  have hll5041 : (17 : ℝ) / 8 < log (log (5041 : ℝ)) := by
    have h1 : (17 : ℝ) / 8 < log ((17 : ℝ) / 2) := by
      rw [lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 17 / 2)]
      have hexp1 : exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      have h8 : (exp ((17 : ℝ) / 8)) ^ (8 : ℕ) < ((17 : ℝ) / 2) ^ (8 : ℕ) := by
        rw [← Real.exp_nat_mul]
        have h17 : (8 : ℕ) * ((17 : ℝ) / 8) = (17 : ℕ) * (1 : ℝ) := by norm_num
        rw [h17, Real.exp_nat_mul]
        have hpow : (exp 1) ^ (17 : ℕ) < (2.7182818286 : ℝ) ^ (17 : ℕ) :=
          pow_lt_pow_left₀ hexp1 (exp_pos 1).le (by decide)
        have hnum : (2.7182818286 : ℝ) ^ (17 : ℕ) < ((17 : ℝ) / 2) ^ (8 : ℕ) := by norm_num
        linarith
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 2) hge 8
      linarith
    exact h1.trans (Real.log_lt_log (by norm_num) hlog5041)
  nlinarith

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2.H2 := by
  intro n hlo hhi
  have hsig_nat : σ 1 n * 100 ≤ 366 * n := by
    have hle := sigma_le_sigmaUpper (B := 87) (by omega) (show n < 88 * 88 by omega)
    have hchk := checkRange_sound 5041 2519 check_5041_7560 n (by omega) (by omega)
    omega
  have hsig_real : (σ 1 n : ℝ) ≤ (366 : ℝ) / 100 * (n : ℝ) := by
    have hq : (σ 1 n : ℝ) * 100 ≤ 366 * (n : ℝ) := by exact_mod_cast hsig_nat
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h5041_le : (5041 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5041 ≤ n by omega)
  have hlog5041_pos : (0 : ℝ) < log (5041 : ℝ) := Real.log_pos (by norm_num)
  have hll_mono : log (log (5041 : ℝ)) ≤ log (log (n : ℝ)) :=
    Real.log_le_log hlog5041_pos (Real.log_le_log (by norm_num) h5041_le)
  have hconst := lower_bound_const
  have hexp_pos : 0 < exp eulerMascheroniConstant := exp_pos _
  have hstep1 : (366 : ℝ) / 100 * (n : ℝ) < exp eulerMascheroniConstant * log (log (5041 : ℝ)) * (n : ℝ) :=
    mul_lt_mul_of_pos_right hconst hn_pos
  have hstep2 : exp eulerMascheroniConstant * log (log (5041 : ℝ)) * (n : ℝ) ≤
      exp eulerMascheroniConstant * (n : ℝ) * log (log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hll_mono (mul_pos hexp_pos hn_pos).le
    linarith
  linarith
