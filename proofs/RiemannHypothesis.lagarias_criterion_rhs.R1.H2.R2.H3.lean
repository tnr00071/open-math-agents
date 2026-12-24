import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2

/-!
Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R2.H3`:
For every `7560 ≤ n < 720720`, `(σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)`.

We combine:
1. A pure multiplicative upper bound `(σ 1 n : ℚ) ^ 29 / (n : ℚ) ^ 30 ≤ C` for `n` missing one of
   `{4, 3, 5, 7}` (using only the five primes `2, 3, 5, 7, 11`, since `(p/(p-1))^29 < p` for `p ≥ 13`);
2. Kernel verification on the remaining `1722` multiples of `60` in `[7560, 110880)` and `1452`
   multiples of `420` in `[110880, 720720)`, using exact prime peeling of `2, 3, 5, 7` and a
   42-step `√m` divisor-sum evaluator on the cofactor `m < 1848`;
3. Elementary rational lower bounds on `exp eulerMascheroniConstant` (`> 177 / 100`, from
   `eulerMascheroniSeq 127`) and `log (log a)` at the 8 interval endpoints.
-/

open Real
open scoped ArithmeticFunction.sigma

/-! ### Part 1: Analytic lower bounds for `exp γ` and `log (log a)` -/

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

private lemma harmonicScaled_127 : 542520 * 10 ≤ harmonicScaled 127 1000000 := by
  decide +kernel

private lemma exp_gamma_gt : (177 : ℝ) / 100 < exp eulerMascheroniConstant := by
  have hH127 : (542520 : ℝ) / 100000 ≤ (harmonic 127 : ℝ) := by
    have h1 := harmonicScaled_le_harmonic 1000000 (by decide) 127
    have h2 : (542520 : ℝ) / 100000 ≤ ((harmonicScaled 127 1000000 : ℕ) : ℝ) / 1000000 := by
      have hq : (542520 : ℝ) * 10 ≤ ((harmonicScaled 127 1000000 : ℕ) : ℝ) := by
        exact_mod_cast harmonicScaled_127
      linarith
    linarith
  have hlog128 : log ((127 : ℕ) + 1 : ℝ) = 7 * log 2 := by
    have : ((127 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [this, log_pow]
    norm_num
  have hlog2 : log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hgamma : (4 : ℝ) / 7 < eulerMascheroniConstant := by
    have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 127
    unfold Real.eulerMascheroniSeq at hlt
    rw [hlog128] at hlt
    linarith
  have hexp1 : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
  have h7 : ((177 : ℝ) / 100) ^ (7 : ℕ) < (exp ((4 : ℝ) / 7)) ^ (7 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have h4 : (7 : ℕ) * ((4 : ℝ) / 7) = (4 : ℕ) * (1 : ℝ) := by norm_num
    rw [h4, Real.exp_nat_mul]
    have hpow : (2.7182818283 : ℝ) ^ (4 : ℕ) < (exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
    have hnum : ((177 : ℝ) / 100) ^ (7 : ℕ) < (2.7182818283 : ℝ) ^ (4 : ℕ) := by norm_num
    linarith
  have hlt : (177 : ℝ) / 100 < exp ((4 : ℝ) / 7) := by
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (exp_pos _).le hge 7
    linarith
  exact hlt.trans (Real.exp_lt_exp.mpr hgamma)

private lemma rat_lt_log_of_pow {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q)
    (hpow : (2.7182818286 : ℝ) ^ p < x ^ q) : (p : ℝ) / (q : ℝ) < log x := by
  rw [lt_log_iff_exp_lt hx]
  have hexp1 : exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hq_ne : q ≠ 0 := hq.ne'
  have hlt : (exp ((p : ℝ) / (q : ℝ))) ^ q < x ^ q := by
    rw [← Real.exp_nat_mul]
    have hmul : (q : ℝ) * ((p : ℝ) / (q : ℝ)) = (p : ℕ) * (1 : ℝ) := by
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq_ne
      field_simp
    rw [hmul, Real.exp_nat_mul]
    have hp_le : (exp 1) ^ p ≤ (2.7182818286 : ℝ) ^ p :=
      pow_le_pow_left₀ (exp_pos 1).le hexp1.le p
    linarith
  by_contra hge
  push Not at hge
  have := pow_le_pow_left₀ hx.le hge q
  linarith

private lemma prod_const_lt_of_endpoint {a : ℕ} {p q r s : ℕ} {B : ℝ}
    (ha : 2 ≤ a) (hq : 0 < q) (hs : 0 < s) (hp : 0 < p)
    (h1 : (2.7182818286 : ℝ) ^ p < (a : ℝ) ^ q)
    (h2 : (2.7182818286 : ℝ) ^ r < ((p : ℝ) / (q : ℝ)) ^ s)
    (h3 : B ≤ (177 : ℝ) / 100 * ((r : ℝ) / (s : ℝ))) :
    B < exp eulerMascheroniConstant * log (log (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hpq_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have hlog_a : (p : ℝ) / (q : ℝ) < log (a : ℝ) := rat_lt_log_of_pow ha_pos hq h1
  have hlog_pq : (r : ℝ) / (s : ℝ) < log ((p : ℝ) / (q : ℝ)) := rat_lt_log_of_pow hpq_pos hs h2
  have hll : (r : ℝ) / (s : ℝ) < log (log (a : ℝ)) := hlog_pq.trans (Real.log_lt_log hpq_pos hlog_a)
  have hll_pos : 0 < log (log (a : ℝ)) := by
    have : (0 : ℝ) ≤ (r : ℝ) / (s : ℝ) := by positivity
    linarith
  have heg := exp_gamma_gt
  have hmul : (177 : ℝ) / 100 * ((r : ℝ) / (s : ℝ)) < exp eulerMascheroniConstant * log (log (a : ℝ)) := by
    have hnonneg : (0 : ℝ) ≤ (r : ℝ) / (s : ℝ) := by positivity
    have hstep1 : (177 : ℝ) / 100 * ((r : ℝ) / (s : ℝ)) ≤ exp eulerMascheroniConstant * ((r : ℝ) / (s : ℝ)) :=
      mul_le_mul_of_nonneg_right heg.le hnonneg
    have hstep2 : exp eulerMascheroniConstant * ((r : ℝ) / (s : ℝ)) <
        exp eulerMascheroniConstant * log (log (a : ℝ)) :=
      mul_lt_mul_of_pos_left hll (exp_pos _)
    linarith
  linarith

/-! ### Part 2: Pure multiplicative bound `(σ 1 n)^29 / n^30 ≤ C` -/

private def G (n : ℕ) : ℚ := ((σ 1 n : ℕ) : ℚ) ^ 29 / ((n : ℕ) : ℚ) ^ 30

private lemma G_pos {n : ℕ} (hn : n ≠ 0) : 0 < G n := by
  unfold G
  have hsig : 0 < σ 1 n := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.sum_pos (fun d hd => by
      have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn)
      positivity) ⟨1, Nat.one_mem_divisors.mpr hn⟩
  have h1 : (0 : ℚ) < ((σ 1 n : ℕ) : ℚ) := by exact_mod_cast hsig
  have h2 : (0 : ℚ) < ((n : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  positivity

private lemma G_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    G n = ∏ p ∈ n.primeFactors, G (p ^ n.factorization p) := by
  have hgen : ∀ k : ℕ, k ≠ 0 → G k = ∏ p ∈ k.primeFactors, G (p ^ k.factorization p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk0
      by_cases hk1 : k = 1
      · subst hk1; simp [G]
      · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
        set e := k.factorization p
        set m := k / p ^ e
        have he_pos : 0 < e := hp.factorization_pos_of_dvd hk0 hpk
        have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
        have hkm : k = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
        have hm0 : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hkm; exact hk0 hkm
        have hcop : Nat.Coprime (p ^ e) m := by
          have hndvd : ¬ p ∣ m := by
            intro hpm
            have hpe1 : p ^ (e + 1) ∣ k := by rw [hkm, pow_succ]; exact mul_dvd_mul_left (p ^ e) hpm
            have := (hp.pow_dvd_iff_le_factorization hk0).mp hpe1
            omega
          exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
        have hm_lt : m < k := by
          have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt1 (Nat.pos_of_ne_zero hm0)
            _ = k := hkm.symm
        have hpf_eq : k.primeFactors = insert p m.primeFactors := by
          rw [hkm, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm0,
            Nat.primeFactors_pow p he_pos.ne', hp.primeFactors]
          ext q; simp
        have hp_not_m : p ∉ m.primeFactors := by
          intro hmem
          have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
          have : p ∣ Nat.gcd (p ^ e) m := Nat.dvd_gcd (dvd_pow_self p he_pos.ne') hpm
          rw [hcop.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have hfac_m : ∀ q ∈ m.primeFactors, k.factorization q = m.factorization q := by
          intro q hq
          have hqp : q ≠ p := fun h => hp_not_m (h ▸ hq)
          rw [hkm, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm0, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
        have hGmul : G k = G (p ^ e) * G m := by
          unfold G
          rw [hkm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
          push_cast
          rw [mul_pow, mul_pow, mul_div_mul_comm]
        rw [hGmul, ih m hm_lt hm0, hpf_eq, Finset.prod_insert hp_not_m]
        congr 1
        exact Finset.prod_congr rfl (fun q hq => by rw [hfac_m q hq])
  exact hgen n hn

private lemma sigma_prime_pow_mul_sub {p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    have h1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    have h2 : p ^ (e + 1) * (p - 1) = p ^ (e + 2) - p ^ (e + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    rw [h2, show e + 1 + 1 = e + 2 by omega]
    have h3 : p ^ (e + 1) ≤ p ^ (e + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    omega

private lemma sigma_prime_pow_le {p e : ℕ} (hp : p.Prime) :
    ((σ 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e : ℕ) : ℚ) ≤ (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  have hp1 : 1 < p := hp.one_lt
  have hpe_pos : (0 : ℚ) < ((p ^ e : ℕ) : ℚ) := by positivity [hp.pos]
  have hpm1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - 1 by omega)
  rw [div_le_div_iff₀ hpe_pos hpm1_pos]
  have hnat : σ 1 (p ^ e) * (p - 1) ≤ p * p ^ e := by
    rw [sigma_prime_pow_mul_sub hp, pow_succ']
    omega
  exact_mod_cast hnat

private lemma G_prime_pow_le_ratio {p e : ℕ} (hp : p.Prime) :
    G (p ^ e) ≤ ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) ^ 29 / ((p ^ e : ℕ) : ℚ) := by
  have h1 : G (p ^ e) = (((σ 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e : ℕ) : ℚ)) ^ 29 / ((p ^ e : ℕ) : ℚ) := by
    unfold G
    have hpe0 : ((p ^ e : ℕ) : ℚ) ≠ 0 := by positivity [hp.pos]
    rw [div_pow, div_div, ← pow_succ]
  rw [h1]
  have hpos : (0 : ℚ) < ((p ^ e : ℕ) : ℚ) := by positivity [hp.pos]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (sigma_prime_pow_le hp) 29) hpos.le

private lemma G_prime_pow_le_one_of_ge13 {p e : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (he : 1 ≤ e) :
    G (p ^ e) ≤ 1 := by
  have h1 := G_prime_pow_le_ratio (e := e) hp
  have hratio : (p : ℚ) / ((p - 1 : ℕ) : ℚ) ≤ 13 / 12 := by
    have hpm1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - 1 by omega)
    rw [div_le_div_iff₀ hpm1 (by norm_num : (0 : ℚ) < 12)]
    have : p * 12 ≤ 13 * (p - 1) := by omega
    exact_mod_cast this
  have hpe : (13 : ℚ) ≤ ((p ^ e : ℕ) : ℚ) := by
    have : 13 ≤ p ^ e := by
      calc 13 ≤ p := hp13
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    exact_mod_cast this
  have hnum : ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) ^ 29 ≤ ((13 : ℚ) / 12) ^ 29 :=
    pow_le_pow_left₀ (by positivity) hratio 29
  have h13 : ((13 : ℚ) / 12) ^ 29 ≤ 13 := by norm_num
  have hpe_pos : (0 : ℚ) < ((p ^ e : ℕ) : ℚ) := by linarith
  calc G (p ^ e) ≤ ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) ^ 29 / ((p ^ e : ℕ) : ℚ) := h1
    _ ≤ 13 / ((p ^ e : ℕ) : ℚ) := div_le_div_of_nonneg_right (hnum.trans h13) hpe_pos.le
    _ ≤ 1 := (div_le_one hpe_pos).mpr hpe

private lemma G_two_pow_le (e : ℕ) : G (2 ^ e) ≤ (31 : ℚ) ^ 29 / 16 ^ 30 := by
  by_cases hle : e ≤ 6
  · interval_cases e
    · norm_num [G]
    · have : σ 1 (2 ^ 1) = 3 := by decide
      rw [G, this]; norm_num
    · have : σ 1 (2 ^ 2) = 7 := by decide
      rw [G, this]; norm_num
    · have : σ 1 (2 ^ 3) = 15 := by decide
      rw [G, this]; norm_num
    · have : σ 1 (2 ^ 4) = 31 := by decide
      rw [G, this]; norm_num
    · have : σ 1 (2 ^ 5) = 63 := by decide
      rw [G, this]; norm_num
    · have : σ 1 (2 ^ 6) = 127 := by decide
      rw [G, this]; norm_num
  · have hge7 : 7 ≤ e := by omega
    have h1 := G_prime_pow_le_ratio (e := e) Nat.prime_two
    have hpow : (2 ^ 7 : ℚ) ≤ ((2 ^ e : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hge7
    calc G (2 ^ e) ≤ ((2 : ℚ) / ((2 - 1 : ℕ) : ℚ)) ^ 29 / ((2 ^ e : ℕ) : ℚ) := h1
      _ ≤ (2 : ℚ) ^ 29 / (2 ^ 7 : ℚ) := by
          have : ((2 : ℚ) / ((2 - 1 : ℕ) : ℚ)) = 2 := by norm_num
          rw [this]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ (31 : ℚ) ^ 29 / 16 ^ 30 := by norm_num

private lemma G_three_pow_le (e : ℕ) : G (3 ^ e) ≤ (13 : ℚ) ^ 29 / 9 ^ 30 := by
  by_cases hle : e ≤ 3
  · interval_cases e
    · norm_num [G]
    · have : σ 1 (3 ^ 1) = 4 := by decide
      rw [G, this]; norm_num
    · have : σ 1 (3 ^ 2) = 13 := by decide
      rw [G, this]; norm_num
    · have : σ 1 (3 ^ 3) = 40 := by decide
      rw [G, this]; norm_num
  · have hge4 : 4 ≤ e := by omega
    have h1 := G_prime_pow_le_ratio (e := e) Nat.prime_three
    have hpow : (3 ^ 4 : ℚ) ≤ ((3 ^ e : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) hge4
    calc G (3 ^ e) ≤ ((3 : ℚ) / ((3 - 1 : ℕ) : ℚ)) ^ 29 / ((3 ^ e : ℕ) : ℚ) := h1
      _ ≤ ((3 : ℚ) / 2) ^ 29 / (3 ^ 4 : ℚ) := by
          have : ((3 : ℚ) / ((3 - 1 : ℕ) : ℚ)) = 3 / 2 := by norm_num
          rw [this]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ (13 : ℚ) ^ 29 / 9 ^ 30 := by norm_num

private lemma G_five_pow_le (e : ℕ) : G (5 ^ e) ≤ (6 : ℚ) ^ 29 / 5 ^ 30 := by
  by_cases hle : e ≤ 1
  · interval_cases e
    · norm_num [G]
    · have : σ 1 (5 ^ 1) = 6 := by decide
      rw [G, this]; norm_num
  · have hge2 : 2 ≤ e := by omega
    have h1 := G_prime_pow_le_ratio (e := e) (by decide : Nat.Prime 5)
    have hpow : (5 ^ 2 : ℚ) ≤ ((5 ^ e : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 5) hge2
    calc G (5 ^ e) ≤ ((5 : ℚ) / ((5 - 1 : ℕ) : ℚ)) ^ 29 / ((5 ^ e : ℕ) : ℚ) := h1
      _ ≤ ((5 : ℚ) / 4) ^ 29 / (5 ^ 2 : ℚ) := by
          have : ((5 : ℚ) / ((5 - 1 : ℕ) : ℚ)) = 5 / 4 := by norm_num
          rw [this]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ (6 : ℚ) ^ 29 / 5 ^ 30 := by norm_num

private lemma G_seven_pow_le (e : ℕ) : G (7 ^ e) ≤ (8 : ℚ) ^ 29 / 7 ^ 30 := by
  by_cases hle : e ≤ 1
  · interval_cases e
    · norm_num [G]
    · have : σ 1 (7 ^ 1) = 8 := by decide
      rw [G, this]; norm_num
  · have hge2 : 2 ≤ e := by omega
    have h1 := G_prime_pow_le_ratio (e := e) (by decide : Nat.Prime 7)
    have hpow : (7 ^ 2 : ℚ) ≤ ((7 ^ e : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 7) hge2
    calc G (7 ^ e) ≤ ((7 : ℚ) / ((7 - 1 : ℕ) : ℚ)) ^ 29 / ((7 ^ e : ℕ) : ℚ) := h1
      _ ≤ ((7 : ℚ) / 6) ^ 29 / (7 ^ 2 : ℚ) := by
          have : ((7 : ℚ) / ((7 - 1 : ℕ) : ℚ)) = 7 / 6 := by norm_num
          rw [this]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ (8 : ℚ) ^ 29 / 7 ^ 30 := by norm_num

private lemma G_eleven_pow_le (e : ℕ) : G (11 ^ e) ≤ (12 : ℚ) ^ 29 / 11 ^ 30 := by
  by_cases hle : e ≤ 1
  · interval_cases e
    · norm_num [G]
    · have : σ 1 (11 ^ 1) = 12 := by decide
      rw [G, this]; norm_num
  · have hge2 : 2 ≤ e := by omega
    have h1 := G_prime_pow_le_ratio (e := e) (by decide : Nat.Prime 11)
    have hpow : (11 ^ 2 : ℚ) ≤ ((11 ^ e : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 11) hge2
    calc G (11 ^ e) ≤ ((11 : ℚ) / ((11 - 1 : ℕ) : ℚ)) ^ 29 / ((11 ^ e : ℕ) : ℚ) := h1
      _ ≤ ((11 : ℚ) / 10) ^ 29 / (11 ^ 2 : ℚ) := by
          have : ((11 : ℚ) / ((11 - 1 : ℕ) : ℚ)) = 11 / 10 := by norm_num
          rw [this]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ (12 : ℚ) ^ 29 / 11 ^ 30 := by norm_num

private lemma G_prod_bound {n : ℕ} (hn : n ≠ 0) {b2 b3 b5 b7 b11 : ℚ}
    (h2ge : 1 ≤ b2) (h3ge : 1 ≤ b3) (h5ge : 1 ≤ b5) (h7ge : 1 ≤ b7) (h11ge : 1 ≤ b11)
    (h2 : 2 ∈ n.primeFactors → G (2 ^ n.factorization 2) ≤ b2)
    (h3 : 3 ∈ n.primeFactors → G (3 ^ n.factorization 3) ≤ b3)
    (h5 : 5 ∈ n.primeFactors → G (5 ^ n.factorization 5) ≤ b5)
    (h7 : 7 ∈ n.primeFactors → G (7 ^ n.factorization 7) ≤ b7)
    (h11 : 11 ∈ n.primeFactors → G (11 ^ n.factorization 11) ≤ b11) :
    G n ≤ b2 * b3 * b5 * b7 * b11 := by
  rw [G_eq_prod_primeFactors hn]
  let g : ℕ → ℚ := fun p =>
    if p = 2 then b2 else if p = 3 then b3 else if p = 5 then b5
    else if p = 7 then b7 else if p = 11 then b11 else 1
  set T : Finset ℕ := {2, 3, 5, 7, 11}
  have h1 : (∏ p ∈ n.primeFactors, G (p ^ n.factorization p)) ≤
      ∏ p ∈ n.primeFactors, (if p ∈ T then g p else 1) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact (G_pos (pow_ne_zero _ hpp.ne_zero)).le
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have he_pos : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      split_ifs with hT
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · simpa [g] using h2 hp
        · simpa [g] using h3 hp
        · simpa [g] using h5 hp
        · simpa [g] using h7 hp
        · simpa [g] using h11 hp
      · have hp13 : 13 ≤ p := by
          by_contra hlt; push Not at hlt
          have hne2 : p ≠ 2 := fun h => hT (by simp [T, h])
          have hne3 : p ≠ 3 := fun h => hT (by simp [T, h])
          have hne5 : p ≠ 5 := fun h => hT (by simp [T, h])
          have hne7 : p ≠ 7 := fun h => hT (by simp [T, h])
          have hne11 : p ≠ 11 := fun h => hT (by simp [T, h])
          interval_cases p <;> first | omega | exact absurd hpp (by decide)
        exact G_prime_pow_le_one_of_ge13 hpp hp13 he_pos
  have h2_prod : (∏ p ∈ n.primeFactors, (if p ∈ T then g p else 1)) ≤ ∏ p ∈ T, g p := by
    rw [← Finset.prod_filter]
    have hsub : n.primeFactors.filter (· ∈ T) ⊆ T := fun p hp => (Finset.mem_filter.mp hp).2
    rw [← Finset.prod_sdiff hsub]
    have hg1 : ∀ p ∈ T, 1 ≤ g p := by
      intro p hp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [g, h2ge, h3ge, h5ge, h7ge, h11ge]
    have hge1 : 1 ≤ ∏ p ∈ T \ n.primeFactors.filter (· ∈ T), g p := by
      have hgen : ∀ U : Finset ℕ, (∀ p ∈ U, 1 ≤ g p) → 1 ≤ ∏ p ∈ U, g p := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert a u ha ih =>
          intro hU
          rw [Finset.prod_insert ha]
          have h1 := hU a (Finset.mem_insert_self a u)
          have h2 := ih (fun p hp => hU p (Finset.mem_insert_of_mem hp))
          nlinarith
      exact hgen _ fun p hp => hg1 p (Finset.mem_sdiff.mp hp).1
    have hnn : 0 ≤ ∏ p ∈ n.primeFactors.filter (· ∈ T), g p :=
      Finset.prod_nonneg fun p hp => by linarith [hg1 p (hsub hp)]
    exact le_mul_of_one_le_left hnn hge1
  have hT_eval : (∏ p ∈ T, g p) = b2 * b3 * b5 * b7 * b11 := by
    simp [T, g, mul_assoc]
  exact h1.trans (h2_prod.trans hT_eval.le)

private lemma sigma_ratio_of_G {n N : ℕ} {C B : ℚ} (hn : n ≠ 0) (hnN : n ≤ N)
    (hG : G n ≤ C) (hB : 0 ≤ B) (hCB : C * (N : ℚ) ≤ B ^ 29) :
    ((σ 1 n : ℕ) : ℝ) ≤ (B : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpow : (((σ 1 n : ℕ) : ℚ) / (n : ℚ)) ^ 29 ≤ B ^ 29 := by
    have h1 : (((σ 1 n : ℕ) : ℚ) / (n : ℚ)) ^ 29 = G n * (n : ℚ) := by
      unfold G
      rw [div_pow]
      field_simp
    rw [h1]
    have h2 : G n * (n : ℚ) ≤ C * (N : ℚ) :=
      mul_le_mul hG (by exact_mod_cast hnN) hn_pos.le (le_trans (G_pos hn).le hG)
    exact h2.trans hCB
  have hdiv : ((σ 1 n : ℕ) : ℚ) / (n : ℚ) ≤ B := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt hB (by decide : 29 ≠ 0)
    linarith
  have hq : ((σ 1 n : ℕ) : ℚ) ≤ B * (n : ℚ) := (div_le_iff₀ hn_pos).mp hdiv
  exact_mod_cast hq

/-! ### Part 3: Fast exact factored divisor-sum evaluator for multiples of 60 and 420 -/

private def peelAux (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | fuel + 1, m =>
    if p ∣ m then
      let res := peelAux p fuel (m / p)
      (res.1 + 1, res.2)
    else (0, m)

private lemma peelAux_spec {p : ℕ} (hp : p.Prime) :
    ∀ fuel m, m ≠ 0 →
      let res := peelAux p fuel m
      m = p ^ res.1 * res.2 ∧ (m < p ^ fuel → ¬ p ∣ res.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m _
    simp only [peelAux, pow_zero, one_mul, true_and]
    intro hlt; omega
  | succ fuel ih =>
    intro m hm
    unfold peelAux
    split_ifs with hd
    · have hm_div0 : m / p ≠ 0 := by
        intro h0
        have : m < p := (Nat.div_eq_zero_iff_lt hp.pos).mp h0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd
        omega
      obtain ⟨heq, hnd⟩ := ih (m / p) hm_div0
      refine ⟨?_, ?_⟩
      · calc m = p * (m / p) := (Nat.mul_div_cancel' hd).symm
          _ = p * (p ^ (peelAux p fuel (m / p)).1 * (peelAux p fuel (m / p)).2) := by rw [← heq]
          _ = p ^ ((peelAux p fuel (m / p)).1 + 1) * (peelAux p fuel (m / p)).2 := by
              rw [pow_succ']; ring
      · intro hlt
        apply hnd
        have hmul : p * (m / p) < p * p ^ fuel := by
          rw [Nat.mul_div_cancel' hd, ← pow_succ']
          exact hlt
        exact Nat.lt_of_mul_lt_mul_left hmul
    · exact ⟨by simp, fun _ => hd⟩

private def sigmaSqrt (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let d := k + 1
    let acc' :=
      if d ∣ m then
        if d * d < m then acc + d + m / d
        else if d * d = m then acc + d
        else acc
      else acc
    sigmaSqrt m k acc'

private lemma sigmaSqrt_eq (m : ℕ) :
    ∀ k acc, sigmaSqrt m k acc =
      acc + ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d ∣ m ∧ d * d < m), (d + m / d) +
            ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d ∣ m ∧ d * d = m), d := by
  intro k
  induction k with
  | zero => intro acc; simp [sigmaSqrt]
  | succ k ih =>
    intro acc
    dsimp only [sigmaSqrt]
    rw [ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert, Finset.filter_insert]
    by_cases hd : k + 1 ∣ m
    · by_cases hlt : (k + 1) * (k + 1) < m
      · have hne : ¬ (k + 1) * (k + 1) = m := by omega
        simp only [hd, hlt, hne, true_and, and_false, ↓reduceIte]
        rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
        omega
      · by_cases heq : (k + 1) * (k + 1) = m
        · simp only [hd, heq, lt_irrefl, true_and, and_false, ↓reduceIte]
          rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
          omega
        · simp only [hd, hlt, heq, and_false, ↓reduceIte]
    · simp only [hd, false_and, ↓reduceIte]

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

private lemma sigma_le_sigmaSqrt {m B : ℕ} (hm : m ≠ 0) (hB : m < (B + 1) * (B + 1)) :
    σ 1 m ≤ sigmaSqrt m B 0 := by
  rw [sigmaSqrt_eq, zero_add, ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  set Slt : Finset ℕ := (Finset.Icc 1 B).filter (fun d => d ∣ m ∧ d * d < m)
  set Seq : Finset ℕ := (Finset.Icc 1 B).filter (fun d => d ∣ m ∧ d * d = m)
  have hsub : m.divisors ⊆ (Slt ∪ Slt.image (fun d => m / d)) ∪ Seq := by
    intro d hd
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm)
    rcases lt_trichotomy (d * d) m with hlt | heq | hgt
    · have hdB : d ≤ B := by
        by_contra h; have : (B + 1) * (B + 1) ≤ d * d := Nat.mul_le_mul (by omega) (by omega); omega
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hdB⟩, hdm, hlt⟩))
    · have hdB : d ≤ B := by
        by_contra h; have : (B + 1) * (B + 1) ≤ d * d := Nat.mul_le_mul (by omega) (by omega); omega
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hdB⟩, hdm, heq⟩)
    · set q := m / d
      have hqd : q * d = m := Nat.div_mul_cancel hdm
      have hqm : q ∣ m := ⟨d, hqd.symm⟩
      have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqm (Nat.pos_of_ne_zero hm)
      have hqlt : q * q < m := by
        have hqd_lt : q < d := by nlinarith
        nlinarith
      have hqB : q ≤ B := by
        by_contra h; have : (B + 1) * (B + 1) ≤ q * q := Nat.mul_le_mul (by omega) (by omega); omega
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hqB⟩, hqm, hqlt⟩, ?_⟩
      exact Nat.div_eq_of_eq_mul_left (by omega) (by rw [mul_comm, hqd])
  calc ∑ d ∈ m.divisors, d
      ≤ ∑ d ∈ (Slt ∪ Slt.image (fun d => m / d)) ∪ Seq, d := Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ Slt ∪ Slt.image (fun d => m / d), d) + (∑ d ∈ Seq, d) := sum_union_le_nat _ _
    _ ≤ ((∑ d ∈ Slt, d) + (∑ d ∈ Slt.image (fun d => m / d), d)) + (∑ d ∈ Seq, d) :=
        Nat.add_le_add_right (sum_union_le_nat _ _) _
    _ ≤ ((∑ d ∈ Slt, d) + (∑ d ∈ Slt, m / d)) + (∑ d ∈ Seq, d) :=
        Nat.add_le_add_right (Nat.add_le_add_left (sum_image_le_nat Slt (fun d => m / d)) _) _
    _ = (∑ d ∈ Slt, (d + m / d)) + (∑ d ∈ Seq, d) := by rw [Finset.sum_add_distrib]

private def sigPow (p e : ℕ) : ℕ := (p ^ (e + 1) - 1) / (p - 1)

private lemma sigma_prime_pow_eq_sigPow {p e : ℕ} (hp : p.Prime) : σ 1 (p ^ e) = sigPow p e := by
  unfold sigPow
  have h := sigma_prime_pow_mul_sub (e := e) hp
  exact (Nat.div_eq_of_eq_mul_left (by have := hp.two_le; omega) h.symm).symm

private def sigmaFast (n : ℕ) : ℕ :=
  let r2 := peelAux 2 20 n
  let r3 := peelAux 3 13 r2.2
  let r5 := peelAux 5 9 r3.2
  let r7 := peelAux 7 8 r5.2
  sigPow 2 r2.1 * sigPow 3 r3.1 * sigPow 5 r5.1 * sigPow 7 r7.1 * sigmaSqrt r7.2 42 0

private lemma sigma_le_sigmaFast {n : ℕ} (hn : n ≠ 0) (hn_lt : n < 720720)
    (hm_lt : (peelAux 7 8 (peelAux 5 9 (peelAux 3 13 (peelAux 2 20 n).2).2).2).2 < 43 * 43) :
    σ 1 n ≤ sigmaFast n := by
  obtain ⟨h2eq, h2nd⟩ := peelAux_spec Nat.prime_two 20 n hn
  set r2 := peelAux 2 20 n
  have hr2_ne : r2.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h2eq; exact hn h2eq
  have hr2_le : r2.2 ≤ n := by
    have : 1 ≤ 2 ^ r2.1 := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hcop2 : Nat.Coprime (2 ^ r2.1) r2.2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (h2nd (by omega))).pow_left _
  obtain ⟨h3eq, h3nd⟩ := peelAux_spec Nat.prime_three 13 r2.2 hr2_ne
  set r3 := peelAux 3 13 r2.2
  have hr3_ne : r3.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h3eq; exact hr2_ne h3eq
  have hr3_le : r3.2 ≤ r2.2 := by
    have : 1 ≤ 3 ^ r3.1 := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hcop3 : Nat.Coprime (3 ^ r3.1) r3.2 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (h3nd (by omega))).pow_left _
  obtain ⟨h5eq, h5nd⟩ := peelAux_spec (by decide : Nat.Prime 5) 9 r3.2 hr3_ne
  set r5 := peelAux 5 9 r3.2
  have hr5_ne : r5.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h5eq; exact hr3_ne h5eq
  have hr5_le : r5.2 ≤ r3.2 := by
    have : 1 ≤ 5 ^ r5.1 := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hcop5 : Nat.Coprime (5 ^ r5.1) r5.2 :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (h5nd (by omega))).pow_left _
  obtain ⟨h7eq, h7nd⟩ := peelAux_spec (by decide : Nat.Prime 7) 8 r5.2 hr5_ne
  set r7 := peelAux 7 8 r5.2
  have hr7_ne : r7.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h7eq; exact hr5_ne h7eq
  have hcop7 : Nat.Coprime (7 ^ r7.1) r7.2 :=
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (h7nd (by omega))).pow_left _
  have hsig_eq : σ 1 n = sigPow 2 r2.1 * sigPow 3 r3.1 * sigPow 5 r5.1 * sigPow 7 r7.1 * σ 1 r7.2 := by
    rw [h2eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
      h3eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
      h5eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop5,
      h7eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop7,
      sigma_prime_pow_eq_sigPow Nat.prime_two,
      sigma_prime_pow_eq_sigPow Nat.prime_three,
      sigma_prime_pow_eq_sigPow (by decide : Nat.Prime 5),
      sigma_prime_pow_eq_sigPow (by decide : Nat.Prime 7)]
    ring
  rw [hsig_eq]
  unfold sigmaFast
  exact Nat.mul_le_mul_left _ (sigma_le_sigmaSqrt hr7_ne hm_lt)

private lemma cofactor_le_div_60 {n : ℕ} (hn : n ≠ 0) (hn_lt : n < 110880) (h60 : 60 ∣ n) :
    (peelAux 7 8 (peelAux 5 9 (peelAux 3 13 (peelAux 2 20 n).2).2).2).2 < 43 * 43 := by
  obtain ⟨h2eq, h2nd⟩ := peelAux_spec Nat.prime_two 20 n hn
  set r2 := peelAux 2 20 n
  have hr2_ne : r2.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h2eq; exact hn h2eq
  have hr2_le : r2.2 ≤ n := by have : 1 ≤ 2 ^ r2.1 := Nat.one_le_pow _ _ (by decide); nlinarith
  obtain ⟨h3eq, h3nd⟩ := peelAux_spec Nat.prime_three 13 r2.2 hr2_ne
  set r3 := peelAux 3 13 r2.2
  have hr3_ne : r3.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h3eq; exact hr2_ne h3eq
  have hr3_le : r3.2 ≤ r2.2 := by have : 1 ≤ 3 ^ r3.1 := Nat.one_le_pow _ _ (by decide); nlinarith
  obtain ⟨h5eq, h5nd⟩ := peelAux_spec (by decide : Nat.Prime 5) 9 r3.2 hr3_ne
  set r5 := peelAux 5 9 r3.2
  have hr5_ne : r5.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h5eq; exact hr3_ne h5eq
  obtain ⟨h7eq, _⟩ := peelAux_spec (by decide : Nat.Prime 7) 8 r5.2 hr5_ne
  set r7 := peelAux 7 8 r5.2
  -- 4 | 2^r2.1, 3 | 3^r3.1, 5 | 5^r5.1
  have h4n : 4 ∣ n := dvd_trans (by decide : 4 ∣ 60) h60
  have h3n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 60) h60
  have h5n : 5 ∣ n := dvd_trans (by decide : 5 ∣ 60) h60
  have h2_ge4 : 4 ≤ 2 ^ r2.1 := by
    have hcop : Nat.Coprime 4 r2.2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (h2nd (by omega))).pow_left 2
    have h4p : 4 ∣ 2 ^ r2.1 := hcop.dvd_of_dvd_mul_right (h2eq ▸ h4n)
    exact Nat.le_of_dvd (by positivity) h4p
  have h3_ge3 : 3 ≤ 3 ^ r3.1 := by
    have hcop23 : Nat.Coprime 3 (2 ^ r2.1) := (by decide : Nat.Coprime 3 2).pow_right _
    have h3r2 : 3 ∣ r2.2 := hcop23.dvd_of_dvd_mul_left (h2eq ▸ h3n)
    have hcop : Nat.Coprime 3 r3.2 := Nat.prime_three.coprime_iff_not_dvd.mpr (h3nd (by omega))
    have h3p : 3 ∣ 3 ^ r3.1 := hcop.dvd_of_dvd_mul_right (h3eq ▸ h3r2)
    exact Nat.le_of_dvd (by positivity) h3p
  have h5_ge5 : 5 ≤ 5 ^ r5.1 := by
    have hcop25 : Nat.Coprime 5 (2 ^ r2.1) := (by decide : Nat.Coprime 5 2).pow_right _
    have hcop35 : Nat.Coprime 5 (3 ^ r3.1) := (by decide : Nat.Coprime 5 3).pow_right _
    have h5r2 : 5 ∣ r2.2 := hcop25.dvd_of_dvd_mul_left (h2eq ▸ h5n)
    have h5r3 : 5 ∣ r3.2 := hcop35.dvd_of_dvd_mul_left (h3eq ▸ h5r2)
    have hcop : Nat.Coprime 5 r5.2 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (h5nd (by omega))
    have h5p : 5 ∣ 5 ^ r5.1 := hcop.dvd_of_dvd_mul_right (h5eq ▸ h5r3)
    exact Nat.le_of_dvd (by positivity) h5p
  have h7_ge1 : 1 ≤ 7 ^ r7.1 := Nat.one_le_pow _ _ (by decide)
  have hprod : n = 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * r7.2 := by
    rw [h2eq, h3eq, h5eq, h7eq]; ring
  have h60_le : 60 ≤ 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 := by
    have h1 : 4 * 3 ≤ 2 ^ r2.1 * 3 ^ r3.1 := Nat.mul_le_mul h2_ge4 h3_ge3
    have h2 : 12 * 5 ≤ 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 := Nat.mul_le_mul h1 h5_ge5
    exact (by omega : 60 ≤ 60 * 1).trans (Nat.mul_le_mul h2 h7_ge1)
  have hmul : 60 * r7.2 ≤ n := by rw [hprod]; exact Nat.mul_le_mul_right _ h60_le
  omega

private lemma cofactor_le_div_420 {n : ℕ} (hn : n ≠ 0) (hn_lt : n < 720720) (h420 : 420 ∣ n) :
    (peelAux 7 8 (peelAux 5 9 (peelAux 3 13 (peelAux 2 20 n).2).2).2).2 < 43 * 43 := by
  obtain ⟨h2eq, h2nd⟩ := peelAux_spec Nat.prime_two 20 n hn
  set r2 := peelAux 2 20 n
  have hr2_ne : r2.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h2eq; exact hn h2eq
  have hr2_le : r2.2 ≤ n := by have : 1 ≤ 2 ^ r2.1 := Nat.one_le_pow _ _ (by decide); nlinarith
  obtain ⟨h3eq, h3nd⟩ := peelAux_spec Nat.prime_three 13 r2.2 hr2_ne
  set r3 := peelAux 3 13 r2.2
  have hr3_ne : r3.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h3eq; exact hr2_ne h3eq
  have hr3_le : r3.2 ≤ r2.2 := by have : 1 ≤ 3 ^ r3.1 := Nat.one_le_pow _ _ (by decide); nlinarith
  obtain ⟨h5eq, h5nd⟩ := peelAux_spec (by decide : Nat.Prime 5) 9 r3.2 hr3_ne
  set r5 := peelAux 5 9 r3.2
  have hr5_ne : r5.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h5eq; exact hr3_ne h5eq
  have hr5_le : r5.2 ≤ r3.2 := by have : 1 ≤ 5 ^ r5.1 := Nat.one_le_pow _ _ (by decide); nlinarith
  obtain ⟨h7eq, h7nd⟩ := peelAux_spec (by decide : Nat.Prime 7) 8 r5.2 hr5_ne
  set r7 := peelAux 7 8 r5.2
  have h4n : 4 ∣ n := dvd_trans (by decide : 4 ∣ 420) h420
  have h3n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 420) h420
  have h5n : 5 ∣ n := dvd_trans (by decide : 5 ∣ 420) h420
  have h7n : 7 ∣ n := dvd_trans (by decide : 7 ∣ 420) h420
  have h2_ge4 : 4 ≤ 2 ^ r2.1 := by
    have hcop : Nat.Coprime 4 r2.2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (h2nd (by omega))).pow_left 2
    exact Nat.le_of_dvd (by positivity) (hcop.dvd_of_dvd_mul_right (h2eq ▸ h4n))
  have h3_ge3 : 3 ≤ 3 ^ r3.1 := by
    have h3r2 : 3 ∣ r2.2 := ((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left (h2eq ▸ h3n)
    have hcop : Nat.Coprime 3 r3.2 := Nat.prime_three.coprime_iff_not_dvd.mpr (h3nd (by omega))
    exact Nat.le_of_dvd (by positivity) (hcop.dvd_of_dvd_mul_right (h3eq ▸ h3r2))
  have h5_ge5 : 5 ≤ 5 ^ r5.1 := by
    have h5r2 : 5 ∣ r2.2 := ((by decide : Nat.Coprime 5 2).pow_right _).dvd_of_dvd_mul_left (h2eq ▸ h5n)
    have h5r3 : 5 ∣ r3.2 := ((by decide : Nat.Coprime 5 3).pow_right _).dvd_of_dvd_mul_left (h3eq ▸ h5r2)
    have hcop : Nat.Coprime 5 r5.2 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (h5nd (by omega))
    exact Nat.le_of_dvd (by positivity) (hcop.dvd_of_dvd_mul_right (h5eq ▸ h5r3))
  have h7_ge7 : 7 ≤ 7 ^ r7.1 := by
    have h7r2 : 7 ∣ r2.2 := ((by decide : Nat.Coprime 7 2).pow_right _).dvd_of_dvd_mul_left (h2eq ▸ h7n)
    have h7r3 : 7 ∣ r3.2 := ((by decide : Nat.Coprime 7 3).pow_right _).dvd_of_dvd_mul_left (h3eq ▸ h7r2)
    have h7r5 : 7 ∣ r5.2 := ((by decide : Nat.Coprime 7 5).pow_right _).dvd_of_dvd_mul_left (h5eq ▸ h7r3)
    have hcop : Nat.Coprime 7 r7.2 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (h7nd (by omega))
    exact Nat.le_of_dvd (by positivity) (hcop.dvd_of_dvd_mul_right (h7eq ▸ h7r5))
  have hprod : n = 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * r7.2 := by
    rw [h2eq, h3eq, h5eq, h7eq]; ring
  have h420_le : 420 ≤ 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 := by
    have h1 : 4 * 3 ≤ 2 ^ r2.1 * 3 ^ r3.1 := Nat.mul_le_mul h2_ge4 h3_ge3
    have h2 : 12 * 5 ≤ 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 := Nat.mul_le_mul h1 h5_ge5
    exact (by decide : 420 ≤ 60 * 7).trans (Nat.mul_le_mul h2 h7_ge7)
  have hmul : 420 * r7.2 ≤ n := by rw [hprod]; exact Nat.mul_le_mul_right _ h420_le
  omega

private def checkMult (step k0 T : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    let n := step * (k0 + len)
    decide (sigmaFast n * 1000 ≤ T * n) && checkMult step k0 T len

private lemma checkMult_sound (step k0 T : ℕ) :
    ∀ len, checkMult step k0 T len = true →
      ∀ k, k0 ≤ k → k < k0 + len → sigmaFast (step * k) * 1000 ≤ T * (step * k) := by
  intro len
  induction len with
  | zero => intro _ k h1 h2; omega
  | succ len ih =>
    intro h k h1 h2
    simp only [checkMult, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : k = k0 + len
    · subst heq; exact h.1
    · exact ih h.2 k h1 (by omega)

-- 8 finite interval checks (3174 evaluations total)
private lemma chk_I1 : checkMult 60 126 3810 42 = true := by decide +kernel
private lemma chk_I2 : checkMult 60 168 3901 84 = true := by decide +kernel
private lemma chk_I3 : checkMult 60 252 3967 210 = true := by decide +kernel
private lemma chk_I4 : checkMult 60 462 4052 462 = true := by decide +kernel
private lemma chk_I5 : checkMult 60 924 4188 924 = true := by decide +kernel
private lemma chk_I6 : checkMult 420 264 4255 132 = true := by decide +kernel
private lemma chk_I7 : checkMult 420 396 4327 396 = true := by decide +kernel
private lemma chk_I8 : checkMult 420 792 4399 924 = true := by decide +kernel

-- 8 endpoint analytic bounds
private lemma bound_7560 : (3810 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (7560 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 7560) (p := 107) (q := 12) (r := 35) (s := 16)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma bound_7560_mult : (3850 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (7560 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 7560) (p := 107) (q := 12) (r := 35) (s := 16)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma bound_10080 : (3901 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (10080 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 10080) (p := 46) (q := 5) (r := 31) (s := 14)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma bound_15120 : (3967 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (15120 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 15120) (p := 48) (q := 5) (r := 9) (s := 4)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma bound_27720 : (4052 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (27720 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 27720) (p := 92) (q := 9) (r := 37) (s := 16)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma bound_55440 : (4188 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (55440 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 55440) (p := 131) (q := 12) (r := 31) (s := 13)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma bound_110880 : (4285 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (110880 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 110880) (p := 58) (q := 5) (r := 22) (s := 9)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma bound_166320 : (4327 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (166320 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 166320) (p := 12) (q := 1) (r := 37) (s := 15)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma bound_332640 : (4399 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log (332640 : ℝ)) :=
  prod_const_lt_of_endpoint (a := 332640) (p := 89) (q := 7) (r := 33) (s := 13)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma finish_from_const {n a : ℕ} {B : ℝ} (ha : 3 ≤ a) (han : a ≤ n)
    (hsig : (σ 1 n : ℝ) ≤ B * (n : ℝ))
    (hconst : B < exp eulerMascheroniConstant * log (log (a : ℝ))) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * (n : ℝ) * log (log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hlog_a_pos : (0 : ℝ) < log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hll_mono : log (log (a : ℝ)) ≤ log (log (n : ℝ)) :=
    Real.log_le_log hlog_a_pos (Real.log_le_log ha_pos (by exact_mod_cast han))
  have hstep1 : B * (n : ℝ) < exp eulerMascheroniConstant * log (log (a : ℝ)) * (n : ℝ) :=
    mul_lt_mul_of_pos_right hconst hn_pos
  have hstep2 : exp eulerMascheroniConstant * log (log (a : ℝ)) * (n : ℝ) ≤
      exp eulerMascheroniConstant * (n : ℝ) * log (log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hll_mono (mul_pos (exp_pos eulerMascheroniConstant) hn_pos).le
    linarith
  linarith

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2.H3 := by
  intro n hlo hhi
  have hn0 : n ≠ 0 := by omega
  -- Case 1: ¬ 4 ∣ n
  by_cases h4 : 4 ∣ n
  · -- Case 2: ¬ 3 ∣ n
    by_cases h3 : 3 ∣ n
    · -- Case 3: ¬ 5 ∣ n
      by_cases h5 : 5 ∣ n
      · -- Now 60 ∣ n
        have h60 : 60 ∣ n := by
          have h12 : 12 ∣ n := (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3
          exact (by decide : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd h12 h5
        by_cases hlt110 : n < 110880
        · obtain ⟨k, rfl⟩ := h60
          have hm_lt := cofactor_le_div_60 hn0 hlt110 (dvd_mul_right 60 k)
          have hsf := sigma_le_sigmaFast hn0 hhi hm_lt
          by_cases hk1 : k < 168
          · have hchk := checkMult_sound 60 126 3810 42 chk_I1 k (by omega) hk1
            have hreal : (σ 1 (60 * k) : ℝ) ≤ (3810 : ℝ) / 1000 * ((60 * k : ℕ) : ℝ) := by
              have : (σ 1 (60 * k) : ℝ) * 1000 ≤ 3810 * ((60 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
              linarith
            exact finish_from_const (a := 7560) (by decide) (by omega) hreal bound_7560
          · by_cases hk2 : k < 252
            · have hchk := checkMult_sound 60 168 3901 84 chk_I2 k (by omega) hk2
              have hreal : (σ 1 (60 * k) : ℝ) ≤ (3901 : ℝ) / 1000 * ((60 * k : ℕ) : ℝ) := by
                have : (σ 1 (60 * k) : ℝ) * 1000 ≤ 3901 * ((60 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
                linarith
              exact finish_from_const (a := 10080) (by decide) (by omega) hreal bound_10080
            · by_cases hk3 : k < 462
              · have hchk := checkMult_sound 60 252 3967 210 chk_I3 k (by omega) hk3
                have hreal : (σ 1 (60 * k) : ℝ) ≤ (3967 : ℝ) / 1000 * ((60 * k : ℕ) : ℝ) := by
                  have : (σ 1 (60 * k) : ℝ) * 1000 ≤ 3967 * ((60 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
                  linarith
                exact finish_from_const (a := 15120) (by decide) (by omega) hreal bound_15120
              · by_cases hk4 : k < 924
                · have hchk := checkMult_sound 60 462 4052 462 chk_I4 k (by omega) hk4
                  have hreal : (σ 1 (60 * k) : ℝ) ≤ (4052 : ℝ) / 1000 * ((60 * k : ℕ) : ℝ) := by
                    have : (σ 1 (60 * k) : ℝ) * 1000 ≤ 4052 * ((60 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
                    linarith
                  exact finish_from_const (a := 27720) (by decide) (by omega) hreal bound_27720
                · have hchk := checkMult_sound 60 924 4188 924 chk_I5 k (by omega) (by omega)
                  have hreal : (σ 1 (60 * k) : ℝ) ≤ (4188 : ℝ) / 1000 * ((60 * k : ℕ) : ℝ) := by
                    have : (σ 1 (60 * k) : ℝ) * 1000 ≤ 4188 * ((60 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
                    linarith
                  exact finish_from_const (a := 55440) (by decide) (by omega) hreal bound_55440
        · -- Now 110880 ≤ n < 720720
          by_cases h7 : 7 ∣ n
          · have h420 : 420 ∣ n := (by decide : Nat.Coprime 60 7).mul_dvd_of_dvd_of_dvd h60 h7
            obtain ⟨k, rfl⟩ := h420
            have hm_lt := cofactor_le_div_420 hn0 hhi (dvd_mul_right 420 k)
            have hsf := sigma_le_sigmaFast hn0 hhi hm_lt
            by_cases hk6 : k < 396
            · have hchk := checkMult_sound 420 264 4255 132 chk_I6 k (by omega) hk6
              have hreal : (σ 1 (420 * k) : ℝ) ≤ (4285 : ℝ) / 1000 * ((420 * k : ℕ) : ℝ) := by
                have : (σ 1 (420 * k) : ℝ) * 1000 ≤ 4285 * ((420 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
                linarith
              exact finish_from_const (a := 110880) (by decide) (by omega) hreal bound_110880
            · by_cases hk7 : k < 792
              · have hchk := checkMult_sound 420 396 4327 396 chk_I7 k (by omega) hk7
                have hreal : (σ 1 (420 * k) : ℝ) ≤ (4327 : ℝ) / 1000 * ((420 * k : ℕ) : ℝ) := by
                  have : (σ 1 (420 * k) : ℝ) * 1000 ≤ 4327 * ((420 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
                  linarith
                exact finish_from_const (a := 166320) (by decide) (by omega) hreal bound_166320
              · have hchk := checkMult_sound 420 792 4399 924 chk_I8 k (by omega) (by omega)
                have hreal : (σ 1 (420 * k) : ℝ) ≤ (4399 : ℝ) / 1000 * ((420 * k : ℕ) : ℝ) := by
                  have : (σ 1 (420 * k) : ℝ) * 1000 ≤ 4399 * ((420 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
                  linarith
                exact finish_from_const (a := 332640) (by decide) (by omega) hreal bound_332640
          · -- ¬ 7 ∣ n and 110880 ≤ n < 720720
            have hG : G n ≤ ((31 : ℚ) ^ 29 / 16 ^ 30) * ((13 : ℚ) ^ 29 / 9 ^ 30) *
                ((6 : ℚ) ^ 29 / 5 ^ 30) * 1 * ((12 : ℚ) ^ 29 / 11 ^ 30) :=
              G_prod_bound hn0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (fun _ => G_two_pow_le _) (fun _ => G_three_pow_le _) (fun _ => G_five_pow_le _)
                (fun h => (h7 (Nat.dvd_of_mem_primeFactors h)).elim) (fun _ => G_eleven_pow_le _)
            have hreal := sigma_ratio_of_G (B := (4285 : ℚ) / 1000) hn0 (by omega : n ≤ 720720)
              hG (by norm_num) (by norm_num)
            exact finish_from_const (a := 110880) (by decide) (by omega)
              (by simpa [Rat.cast_div, Rat.cast_ofNat] using hreal) bound_110880
      · -- ¬ 5 ∣ n
        have hG : G n ≤ ((31 : ℚ) ^ 29 / 16 ^ 30) * ((13 : ℚ) ^ 29 / 9 ^ 30) *
            1 * ((8 : ℚ) ^ 29 / 7 ^ 30) * ((12 : ℚ) ^ 29 / 11 ^ 30) :=
          G_prod_bound hn0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (fun _ => G_two_pow_le _) (fun _ => G_three_pow_le _)
            (fun h => (h5 (Nat.dvd_of_mem_primeFactors h)).elim)
            (fun _ => G_seven_pow_le _) (fun _ => G_eleven_pow_le _)
        by_cases hlt55 : n < 55440
        · have hreal := sigma_ratio_of_G (B := (3850 : ℚ) / 1000) hn0 (by omega : n ≤ 55440)
            hG (by norm_num) (by norm_num)
          exact finish_from_const (a := 7560) (by decide) hlo
            (by simpa [Rat.cast_div, Rat.cast_ofNat] using hreal) bound_7560_mult
        · have hreal := sigma_ratio_of_G (B := (4188 : ℚ) / 1000) hn0 (by omega : n ≤ 720720)
            hG (by norm_num) (by norm_num)
          exact finish_from_const (a := 55440) (by decide) (by omega)
            (by simpa [Rat.cast_div, Rat.cast_ofNat] using hreal) bound_55440
    · -- ¬ 3 ∣ n
      have hG : G n ≤ ((31 : ℚ) ^ 29 / 16 ^ 30) * 1 *
          ((6 : ℚ) ^ 29 / 5 ^ 30) * ((8 : ℚ) ^ 29 / 7 ^ 30) * ((12 : ℚ) ^ 29 / 11 ^ 30) :=
        G_prod_bound hn0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun _ => G_two_pow_le _)
          (fun h => (h3 (Nat.dvd_of_mem_primeFactors h)).elim)
          (fun _ => G_five_pow_le _) (fun _ => G_seven_pow_le _) (fun _ => G_eleven_pow_le _)
      have hreal := sigma_ratio_of_G (B := (3850 : ℚ) / 1000) hn0 (by omega : n ≤ 720720)
        hG (by norm_num) (by norm_num)
      exact finish_from_const (a := 7560) (by decide) hlo
        (by simpa [Rat.cast_div, Rat.cast_ofNat] using hreal) bound_7560_mult
  · -- ¬ 4 ∣ n (so if 2 ∈ n.primeFactors then n.factorization 2 = 1)
    have hG : G n ≤ ((3 : ℚ) ^ 29 / 2 ^ 30) * ((13 : ℚ) ^ 29 / 9 ^ 30) *
        ((6 : ℚ) ^ 29 / 5 ^ 30) * ((8 : ℚ) ^ 29 / 7 ^ 30) * ((12 : ℚ) ^ 29 / 11 ^ 30) :=
      G_prod_bound hn0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun h2 => by
          have he1 : 1 ≤ n.factorization 2 :=
            Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
          have hlt2 : ¬ 2 ≤ n.factorization 2 := fun hle =>
            h4 (by simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr hle)
          have heq1 : n.factorization 2 = 1 := by omega
          rw [heq1]
          have : σ 1 (2 ^ 1) = 3 := by decide
          rw [G, this]; norm_num)
        (fun _ => G_three_pow_le _) (fun _ => G_five_pow_le _)
        (fun _ => G_seven_pow_le _) (fun _ => G_eleven_pow_le _)
    have hreal := sigma_ratio_of_G (B := (3850 : ℚ) / 1000) hn0 (by omega : n ≤ 720720)
      hG (by norm_num) (by norm_num)
    exact finish_from_const (a := 7560) (by decide) hlo
      (by simpa [Rat.cast_div, Rat.cast_ofNat] using hreal) bound_7560_mult
