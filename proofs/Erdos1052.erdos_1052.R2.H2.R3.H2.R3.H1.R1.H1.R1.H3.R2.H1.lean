import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R2

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H3.R2.H1`:
Modulo-3 prime factor weight bounds for odd exponents and even-valuation shift heads.
-/

open Finset

namespace OMA.Proof_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R2_H1

private def w3 (n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => p % 3 != 1)).length

private lemma w3_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : w3 (x * y) = w3 x + w3 y := by
  unfold w3
  have hperm := Nat.perm_primeFactorsList_mul hx hy
  rw [(hperm.filter _).length_eq, List.filter_append, List.length_append]

private lemma w3_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    w3 (∏ i ∈ s, f i) = ∑ i ∈ s, w3 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w3]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      w3_mul (hf i (Finset.mem_insert_self i s))
        (Finset.prod_ne_zero_iff.mpr fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma list_prod_mod_three_eq_one {L : List ℕ} (hL : ∀ p ∈ L, p % 3 = 1) :
    L.prod % 3 = 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hrest := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
    rw [List.prod_cons, Nat.mul_mod, hp, hrest]

private lemma w3_pos_of_mod_three_ne_one {n : ℕ} (hn : n ≠ 0) (hmod : n % 3 ≠ 1) :
    1 ≤ w3 n := by
  by_contra h
  have h0 : w3 n = 0 := by omega
  have hall : ∀ p ∈ n.primeFactorsList, p % 3 = 1 := by
    intro p hp
    by_contra hp1
    have hmem : p ∈ n.primeFactorsList.filter (fun q => q % 3 != 1) := by
      rw [List.mem_filter]
      exact ⟨hp, by simp [hp1]⟩
    have hpos : 0 < w3 n := List.length_pos_of_mem hmem
    omega
  have hprod := list_prod_mod_three_eq_one hall
  rw [Nat.prod_primeFactorsList hn] at hprod
  exact hmod hprod

private lemma pow_two_even_mod_three (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by ring
    rw [this, Nat.mul_mod, ih]

private lemma pow_two_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  have : 2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := by ring
  rw [this, Nat.mul_mod, pow_two_even_mod_three k]

private lemma odd_pow_add_one_factor (x : ℕ) (hx : 1 ≤ x) (j : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ (x + 1) * K = x ^ (2 * j + 1) + 1 ∧
      (x % 3 = 2 → K % 3 = (2 * j + 1) % 3) := by
  induction j with
  | zero =>
    exact ⟨1, le_rfl, by ring, fun _ => by simp⟩
  | succ j ih =>
    obtain ⟨K, hK1, hKeq, hKmod⟩ := ih
    refine ⟨K + x ^ (2 * j + 1) * (x - 1), by omega, ?_, ?_⟩
    · have hsub : (x + 1) * (x - 1) + 1 = x ^ 2 := by
        zify [hx]
        ring
      have hstep : (x + 1) * (K + x ^ (2 * j + 1) * (x - 1)) =
          (x + 1) * K + x ^ (2 * j + 1) * ((x + 1) * (x - 1)) := by ring
      rw [hstep, hKeq]
      have h2 : x ^ (2 * j + 1) + 1 + x ^ (2 * j + 1) * ((x + 1) * (x - 1)) =
          x ^ (2 * j + 1) * ((x + 1) * (x - 1) + 1) + 1 := by ring
      rw [h2, hsub]
      ring
    · intro hx3
      have hpow : x ^ (2 * j + 1) % 3 = 2 := by
        clear hKeq hKmod
        induction j with
        | zero => simpa using hx3
        | succ m ihm =>
          have : x ^ (2 * (m + 1) + 1) = x ^ (2 * m + 1) * (x * x) := by ring
          have hxx : (x * x) % 3 = 1 := by rw [Nat.mul_mod, hx3]
          rw [this, Nat.mul_mod, ihm, hxx]
      have hxm1 : (x - 1) % 3 = 1 := by omega
      have hK3 := hKmod hx3
      have hterm : (x ^ (2 * j + 1) * (x - 1)) % 3 = 2 := by
        rw [Nat.mul_mod, hpow, hxm1]
      omega

private lemma w3_prime_le_one {q : ℕ} (hq : q.Prime) :
    w3 q = if q % 3 = 1 then 0 else 1 := by
  unfold w3
  rw [Nat.primeFactorsList_prime hq]
  by_cases h : q % 3 = 1 <;> simp [h]

private lemma part1_odd : ∀ a : ℕ, Odd a → w3 a + 1 ≤ w3 (2 ^ a + 1) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro hodd
    by_cases ha1 : a = 1
    · subst ha1
      have h1 : w3 1 = 0 := by simp [w3]
      have h3 : w3 3 = 1 := by rw [w3_prime_le_one Nat.prime_three]; norm_num
      rw [h1]; simpa using h3.ge
    · have ha_gt1 : 1 < a := by
        obtain ⟨k, rfl⟩ := hodd
        omega
      set q := a.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ a := Nat.minFac_dvd a
      obtain ⟨m, hm⟩ := hq_dvd
      have hq_odd : Odd q := by
        rcases Nat.even_or_odd q with hev | hod
        · exfalso
          have h2 : 2 ∣ a := by
            obtain ⟨t, ht⟩ := hev
            exact ⟨t * m, by rw [hm, ht]; ring⟩
          obtain ⟨k, hk⟩ := hodd
          omega
        · exact hod
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with hev | hod
        · exfalso
          obtain ⟨t, ht⟩ := hev
          obtain ⟨k, hk⟩ := hodd
          have h2 : 2 ∣ a := ⟨q * t, by rw [hm, ht]; ring⟩
          omega
        · exact hod
      have hm_pos : 0 < m := by
        obtain ⟨k, hk⟩ := hm_odd; omega
      have hm_lt : m < a := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        rw [hm]
        nlinarith
      have hih := ih m hm_lt hm_odd
      obtain ⟨j, hj⟩ := hq_odd
      obtain ⟨k, hk⟩ := hm_odd
      obtain ⟨K, hK1, hKeq, hKmod⟩ :=
        odd_pow_add_one_factor (2 ^ m) (Nat.one_le_pow m 2 (by decide)) j
      have hx3 : 2 ^ m % 3 = 2 := by
        rw [hk]; exact pow_two_odd_mod_three k
      have hpow_eq : (2 ^ m + 1) * K = 2 ^ a + 1 := by
        rw [hKeq, hm, hj, ← pow_mul, mul_comm m (2 * j + 1)]
      have hw_split : w3 (2 ^ a + 1) = w3 (2 ^ m + 1) + w3 K := by
        rw [← hpow_eq, w3_mul (by positivity) (by omega)]
      have hw_a : w3 a = w3 q + w3 m := by
        rw [hm, w3_mul hq_prime.ne_zero (by omega)]
      have hw_qK : w3 q ≤ w3 K := by
        rw [w3_prime_le_one hq_prime]
        split_ifs with hq1
        · exact Nat.zero_le _
        · have hK3 : K % 3 ≠ 1 := by
            rw [hKmod hx3, ← hj]
            exact hq1
          exact w3_pos_of_mod_three_ne_one (by omega) hK3
      omega

private lemma part1 {a : ℕ} (_ha : 0 < a) :
    (if Odd a then w3 a else 0) + 1 ≤ w3 (2 ^ a + 1) := by
  split_ifs with hodd
  · exact part1_odd a hodd
  · rw [zero_add]
    have hev : Even a := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, hk⟩ := hev
    have h2a : 2 ^ a % 3 = 1 := by
      rw [hk, ← two_mul]; exact pow_two_even_mod_three k
    exact w3_pos_of_mod_three_ne_one (by positivity) (by omega)

private lemma odd_of_not_dvd_two {n : ℕ} (h : ¬ 2 ∣ n) : Odd n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hod
  · exact absurd ⟨k, by ring⟩ h
  · exact hod

private lemma ordCompl_two_eq_of_odd {n : ℕ} (hn : Odd n) : ordCompl[2] n = n := by
  have h2 : ¬ 2 ∣ n := by
    obtain ⟨k, rfl⟩ := hn; omega
  have hf : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2
  simp [hf]

private lemma ordCompl_two_mul_pow_two {n k : ℕ} (hn : Odd n) :
    ordCompl[2] (2 ^ k * n) = n := by
  have hn0 : n ≠ 0 := by obtain ⟨t, rfl⟩ := hn; omega
  have h2 : ¬ 2 ∣ n := by obtain ⟨t, rfl⟩ := hn; omega
  have hf : (2 ^ k * n).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2, add_zero]
  change (2 ^ k * n) / 2 ^ (2 ^ k * n).factorization 2 = n
  rw [hf]
  exact Nat.mul_div_cancel_left n (by positivity)

private lemma ordCompl_two_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordCompl[2] (x * y) = ordCompl[2] x * ordCompl[2] y := by
  have hx_eq := Nat.ordProj_mul_ordCompl_eq_self x 2
  have hy_eq := Nat.ordProj_mul_ordCompl_eq_self y 2
  have hxy_eq := Nat.ordProj_mul_ordCompl_eq_self (x * y) 2
  have hfx : (x * y).factorization 2 = x.factorization 2 + y.factorization 2 := by
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have h1 : 2 ^ (x * y).factorization 2 * ordCompl[2] (x * y) =
      2 ^ (x * y).factorization 2 * (ordCompl[2] x * ordCompl[2] y) := by
    calc 2 ^ (x * y).factorization 2 * ordCompl[2] (x * y)
        = x * y := hxy_eq
      _ = (2 ^ x.factorization 2 * ordCompl[2] x) * (2 ^ y.factorization 2 * ordCompl[2] y) := by
          rw [hx_eq, hy_eq]
      _ = (2 ^ x.factorization 2 * 2 ^ y.factorization 2) * (ordCompl[2] x * ordCompl[2] y) := by
          ring
      _ = 2 ^ (x * y).factorization 2 * (ordCompl[2] x * ordCompl[2] y) := by
          rw [← pow_add, hfx]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h1

private lemma ordCompl_two_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ordCompl[2] (∏ i ∈ s, f i) = ∏ i ∈ s, ordCompl[2] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ordCompl_two_mul (hf i (Finset.mem_insert_self i s))
        (Finset.prod_ne_zero_iff.mpr fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma ordCompl_two_ne_zero {n : ℕ} (hn : n ≠ 0) : ordCompl[2] n ≠ 0 := by
  intro h
  have h1 := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [h, mul_zero] at h1
  exact hn h1.symm

end OMA.Proof_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R2_H1

open OMA.Proof_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R2_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R2.H1 := by
  intro a c S ha hc hS heq
  classical
  refine ⟨part1 ha, ?_⟩
  change w3 (2 ^ a + 1) + w3 (ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) +
    (S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1 + x) = p) ∧
      ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧
        (1 + p = 2 * q ∨ 1 + p = 8 * q) ∧ Even ((1 + q).factorization 2))).card ≤
    w3 c + (if 3 ∈ S then 1 else 0)
  have hc0 : c ≠ 0 := by obtain ⟨k, rfl⟩ := hc; omega
  have h2notc : ¬ 2 ∣ c := by obtain ⟨k, rfl⟩ := hc; omega
  have h2notmem : 2 ∉ c.primeFactors := by
    intro h; exact h2notc (Nat.dvd_of_mem_primeFactors h)
  have hpf_eq : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hc0, Nat.primeFactors_pow 2 (by omega),
      Nat.prime_two.primeFactors, Finset.singleton_union]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hfac_other : ∀ p ∈ c.primeFactors, (2 ^ a * c).factorization p = c.factorization p := by
    intro p hp
    have hp2 : p ≠ 2 := fun h => h2notmem (h ▸ hp)
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hp2),
      zero_add]
  have hprod_split :
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (2 ^ a + 1) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
    rw [hpf_eq, Finset.prod_insert h2notmem, hfac2, add_comm 1 (2 ^ a)]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [hfac_other p hp]
  rw [hprod_split] at heq
  have hS_odd : ∀ p ∈ S, Odd p := by
    intro p hp
    have hp_pr := (hS p hp).1
    have hp_ndvd := (hS p hp).2
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hp_ndvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    exact odd_of_not_dvd_two fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h2).symm
  have hC_ne0 : (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hS1_ne0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hS_ne0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have h2a1_odd : Odd (2 ^ a + 1) := by
    obtain ⟨k, hk⟩ : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact ⟨k, by omega⟩
  have hord_eq : (2 ^ a + 1) * ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, ordCompl[2] (1 + p)) = c * (∏ p ∈ S, p) := by
    have h := congrArg (fun n => ordCompl[2] n) heq
    rw [ordCompl_two_mul (by positivity) hS1_ne0,
      ordCompl_two_mul (by positivity) hC_ne0,
      ordCompl_two_eq_of_odd h2a1_odd,
      ordCompl_two_prod S (fun p => 1 + p) (fun p _ => by positivity),
      ordCompl_two_mul (mul_ne_zero (by decide) (mul_ne_zero (by positivity) hc0)) hS_ne0,
      ordCompl_two_prod S (fun p => p) (fun p hp => (hS p hp).1.ne_zero)] at h
    have hrhs1 : ordCompl[2] (2 * (2 ^ a * c)) = c := by
      have : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by ring
      rw [this, ordCompl_two_mul_pow_two hc]
    have hrhs2 : ∏ p ∈ S, ordCompl[2] p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => ordCompl_two_eq_of_odd (hS_odd p hp)
    rw [hrhs1, hrhs2] at h
    exact h
  have hw_eq : w3 (2 ^ a + 1) +
      w3 (ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) +
      ∑ p ∈ S, w3 (ordCompl[2] (1 + p)) =
      w3 c + ∑ p ∈ S, w3 p := by
    have h := congrArg w3 hord_eq
    rw [w3_mul (mul_ne_zero (by positivity) (ordCompl_two_ne_zero hC_ne0)) (Finset.prod_ne_zero_iff.mpr fun p _ => ordCompl_two_ne_zero (by positivity)),
      w3_mul (by positivity) (ordCompl_two_ne_zero hC_ne0),
      w3_prod S (fun p => ordCompl[2] (1 + p)) (fun p _ => ordCompl_two_ne_zero (by positivity)),
      w3_mul hc0 hS_ne0,
      w3_prod S (fun p => p) (fun p hp => (hS p hp).1.ne_zero)] at h
    exact h
  set E := S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1 + x) = p) ∧
      ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧
        (1 + p = 2 * q ∨ 1 + p = 8 * q) ∧ Even ((1 + q).factorization 2))
  set Q_good := S.filter (fun q => q % 3 = 1 ∧ 1 ≤ w3 (ordCompl[2] (1 + q)))
  have hE_le_Q : E.card ≤ Q_good.card := by
    apply Finset.card_le_card_of_injOn (fun p => ordCompl[2] (1 + p))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨_, _, _, q, hqS, _, _, hq3, h1p, hqev⟩ := hp
      have hq_odd := hS_odd q hqS
      have hfp : ordCompl[2] (1 + p) = q := by
        rcases h1p with h1 | h1
        · rw [h1]; simpa using ordCompl_two_mul_pow_two (k := 1) hq_odd
        · rw [h1]; simpa using ordCompl_two_mul_pow_two (k := 3) hq_odd
      rw [Finset.mem_coe]
      dsimp only
      rw [hfp]
      simp only [Q_good, Finset.mem_filter]
      refine ⟨hqS, hq3, ?_⟩
      obtain ⟨k, hk⟩ := hqev
      have hdecomp := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
      have hpow3 : 2 ^ (1 + q).factorization 2 % 3 = 1 := by
        rw [hk, ← two_mul]; exact pow_two_even_mod_three k
      have hmod2 : ordCompl[2] (1 + q) % 3 = 2 := by
        have h1 := congrArg (· % 3) hdecomp
        rw [Nat.mul_mod, hpow3] at h1
        omega
      exact w3_pos_of_mod_three_ne_one (ordCompl_two_ne_zero (by positivity)) (by omega)
    · intro p1 hp1 p2 hp2 hfeq
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      obtain ⟨hp1S, _, _, q, hqS, _, _, _, h1p1, _⟩ := hp1
      have hp2S := hp2.1
      have hq_odd := hS_odd q hqS
      have hq_pr := (hS q hqS).1
      have hq_eq1 : ordCompl[2] (1 + p1) = q := by
        rcases h1p1 with h1 | h1
        · rw [h1]; simpa using ordCompl_two_mul_pow_two (k := 1) hq_odd
        · rw [h1]; simpa using ordCompl_two_mul_pow_two (k := 3) hq_odd
      have hq_eq2 : ordCompl[2] (1 + p2) = q := hfeq.symm.trans hq_eq1
      have hd1 : q ∣ 1 + p1 := hq_eq1 ▸ Nat.ordCompl_dvd (1 + p1) 2
      have hd2 : q ∣ 1 + p2 := hq_eq2 ▸ Nat.ordCompl_dvd (1 + p2) 2
      have hprod_dvd : (1 + p1) * (1 + p2) ∣ ∏ p ∈ S, (1 + p) := by
        have h1 : ∏ p ∈ S, (1 + p) = (1 + p1) * ∏ p ∈ S.erase p1, (1 + p) :=
          (Finset.mul_prod_erase S (fun p => 1 + p) hp1S).symm
        have hp2' : p2 ∈ S.erase p1 := Finset.mem_erase.mpr ⟨Ne.symm hne, hp2S⟩
        have h2 : ∏ p ∈ S.erase p1, (1 + p) = (1 + p2) * ∏ p ∈ (S.erase p1).erase p2, (1 + p) :=
          (Finset.mul_prod_erase (S.erase p1) (fun p => 1 + p) hp2').symm
        rw [h1, h2, ← mul_assoc]
        exact dvd_mul_right _ _
      have hq2_dvd_lhs : q ^ 2 ∣ 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
        rw [← heq, sq]
        exact dvd_mul_of_dvd_right (dvd_trans (mul_dvd_mul hd1 hd2) hprod_dvd) _
      have hfac_ge2 : 2 ≤ (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization q :=
        (hq_pr.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (by positivity) hc0)) hS_ne0)).mp hq2_dvd_lhs
      have hq_ndvd2 : ¬ q ∣ 2 := by
        intro h2
        have := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp h2
        obtain ⟨k, hk⟩ := hq_odd; omega
      have hfac_rhs : (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization q = 1 := by
        rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (by positivity) hc0)) hS_ne0,
          Nat.factorization_mul (by decide) (mul_ne_zero (by positivity) hc0),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hq_ndvd2,
          Nat.factorization_eq_zero_of_not_dvd (hS q hqS).2,
          zero_add, zero_add,
          ← Finset.mul_prod_erase S (fun p => p) hqS,
          Nat.factorization_mul hq_pr.ne_zero
            (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p (Finset.mem_of_mem_erase hp)).1.ne_zero),
          Finsupp.add_apply, hq_pr.factorization, Finsupp.single_eq_same,
          Nat.factorization_prod (fun p hp => (hS p (Finset.mem_of_mem_erase hp)).1.ne_zero),
          Finsupp.coe_finsetSum, Finset.sum_apply]
        have hzero : ∑ p ∈ S.erase q, p.factorization q = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          have hpne : p ≠ q := (Finset.mem_erase.mp hp).1
          rw [(hS p (Finset.mem_of_mem_erase hp)).1.factorization, Finsupp.single_apply, if_neg hpne]
        rw [hzero, add_zero]
      omega
  have hsum_le : ∑ p ∈ S, w3 p + Q_good.card ≤
      ∑ p ∈ S, w3 (ordCompl[2] (1 + p)) + (if 3 ∈ S then 1 else 0) := by
    have hQ_sum : Q_good.card = ∑ p ∈ S, if p ∈ Q_good then 1 else 0 := by
      rw [← Finset.sum_filter]
      have : S.filter (fun p => p ∈ Q_good) = Q_good := by
        ext p; simp only [Finset.mem_filter, Q_good]; tauto
      rw [this, Finset.card_eq_sum_ones]
    have h3_sum : (if 3 ∈ S then 1 else 0) = ∑ p ∈ S, if p = 3 then 1 else 0 := by
      rw [Finset.sum_ite_eq']
    rw [hQ_sum, h3_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp_pr := (hS p hp).1
    by_cases hp3 : p = 3
    · subst hp3
      have hnotQ : 3 ∉ Q_good := by simp [Q_good]
      have hw3_3 : w3 3 = 1 := by rw [w3_prime_le_one Nat.prime_three]; norm_num
      simp [hnotQ, hw3_3]
    · have hmod_ne0 : p % 3 ≠ 0 := by
        intro h0
        have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).mp h3dvd).symm
      by_cases hmod1 : p % 3 = 1
      · have hwp : w3 p = 0 := by rw [w3_prime_le_one hp_pr, if_pos hmod1]
        rw [hwp, zero_add, if_neg hp3, add_zero]
        by_cases hQ : p ∈ Q_good
        · simp only [if_pos hQ]
          exact (Finset.mem_filter.mp hQ).2.2
        · simp [hQ]
      · have hmod2 : p % 3 = 2 := by omega
        have hwp : w3 p = 1 := by rw [w3_prime_le_one hp_pr, if_neg hmod1]
        have hnotQ : p ∉ Q_good := by simp [Q_good, hmod1]
        rw [hwp, if_neg hnotQ, if_neg hp3, add_zero, add_zero]
        have h3dvd : 3 ∣ 1 + p := by omega
        have h3ord : 3 ∣ ordCompl[2] (1 + p) := by
          have hdecomp := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
          rw [← hdecomp] at h3dvd
          exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right _ (by decide)) h3dvd)
        have hord_mod : ordCompl[2] (1 + p) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3ord
        exact w3_pos_of_mod_three_ne_one (ordCompl_two_ne_zero (by positivity)) (by omega)
  omega
