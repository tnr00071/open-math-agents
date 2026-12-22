import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1
import Mathlib

/-! Primitive divisors of `2 ^ (q ^ j) + 1` at odd prime-power levels `j ≥ 2`. -/

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H3.R1.H1.R2.H2.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R4H1R1H1R1H3R1H1R2H2R1H1

private lemma two_mul_lt_eight_pow (k : ℕ) (hk : 2 ≤ k) : 2 * (k + 1) < 8 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have : m = 1 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have : 8 ^ (m + 1) = 8 * 8 ^ m := by rw [pow_succ, mul_comm]
      omega

private lemma pow_q_pow_mod (q k : ℕ) (hq : q.Prime) :
    ((2 ^ (q ^ k) : ℕ) : ZMod q) = (2 : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, Nat.cast_pow, ih, ZMod.pow_card]

private lemma exists_prim_div_pow {q j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hj : 2 ≤ j) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 2 ^ (q ^ j) ∧ orderOf (2 : ZMod p) = 2 * q ^ j := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  set e := q ^ (j - 1)
  have hqj : q ^ j = e * q := by
    dsimp only [e]
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have he3 : 3 ≤ e := by
    calc 3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (j - 1) := Nat.pow_le_pow_right hq.pos (by omega)
  set x := 2 ^ e
  have hx8 : 8 ≤ x := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he3
  have hdvd : 1 + x ∣ 1 + x ^ q := by
    simpa only [Nat.add_comm 1, one_pow] using hqodd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_gt_q : q < Q := by
    have h1 : 2 * q < 8 ^ (q - 1) := by
      have := two_mul_lt_eight_pow (q - 1) (by omega)
      have hsub : q - 1 + 1 = q := by omega
      rwa [hsub] at this
    have h2 : 8 ^ (q - 1) ≤ x ^ (q - 1) := Nat.pow_le_pow_left hx8 _
    have h3 : (1 + x) * q < 1 + x ^ q := by
      have hxq : x * x ^ (q - 1) = x ^ q := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      nlinarith
    rw [hQ] at h3
    nlinarith
  -- Find a prime factor p of Q with p ≠ q
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ p ≠ q := by
    by_cases hq3_eq : q = 3
    · subst hq3_eq
      have hQ_eq : Q = x ^ 2 - x + 1 := by
        have hmul : (1 + x) * (x ^ 2 - x + 1) = 1 + x ^ 3 := by
          zify [show x ≤ x ^ 2 by nlinarith]
          ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1 + x) (hQ.symm.trans hmul.symm)
      have h3x : (1 + x) % 3 = 0 := by
        have hmod := pow_q_pow_mod 3 (j - 1) Nat.prime_three
        have h0 : ((1 + x : ℕ) : ZMod 3) = 0 := by
          push_cast; dsimp only [x]; rw [hmod]; decide
        exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have hQmod9 : Q % 9 = 3 := by
        obtain ⟨t, ht⟩ : ∃ t, x = 3 * t + 2 := ⟨x / 3, by omega⟩
        rw [hQ_eq, ht]
        have hsub : (3 * t + 2) ^ 2 - (3 * t + 2) + 1 = 9 * t ^ 2 + 9 * t + 3 := by
          zify [show 3 * t + 2 ≤ (3 * t + 2) ^ 2 by nlinarith]
          ring
        rw [hsub]; omega
      have h3Q : 3 ∣ Q := by omega
      have h9Q : ¬ 9 ∣ Q := by omega
      have hQ3_gt1 : 1 < Q / 3 := by omega
      obtain ⟨p, hp, hpQ3⟩ := Nat.exists_prime_and_dvd hQ3_gt1.ne'
      have hpQ : p ∣ Q := hpQ3.trans (Nat.div_dvd_of_dvd h3Q)
      have hp3 : p ≠ 3 := by
        rintro rfl
        apply h9Q
        have h1 : 3 * 3 ∣ 3 * (Q / 3) := mul_dvd_mul_left 3 hpQ3
        rwa [Nat.mul_div_cancel' h3Q] at h1
      exact ⟨p, hp, hpQ, hp3⟩
    · have hndQ : ¬ q ∣ Q := by
        intro hqQ
        have hq_1xq : q ∣ 1 + x ^ q := hQ ▸ dvd_mul_of_dvd_right hqQ _
        haveI : Fact q.Prime := ⟨hq⟩
        have h0 : ((1 + 2 ^ (q ^ j) : ℕ) : ZMod q) = 0 := by
          apply (ZMod.natCast_eq_zero_iff _ _).mpr
          rwa [hqj, pow_mul]
        have hmod := pow_q_pow_mod q j hq
        rw [Nat.cast_add, Nat.cast_one, hmod] at h0
        have h30 : ((3 : ℕ) : ZMod q) = 0 := by
          have : (1 : ZMod q) + 2 = (3 : ℕ) := by norm_num
          rwa [← this]
        have hq3' : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
        exact hq3_eq ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3')
      have hQgt1 : 1 < Q := by omega
      obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd hQgt1.ne'
      exact ⟨p, hp, hpQ, fun h => hndQ (h ▸ hpQ)⟩
  obtain ⟨p, hp, hpQ, hpq⟩ := hex_p
  have hp_dvd : p ∣ 1 + 2 ^ (q ^ j) := by
    rw [hqj, pow_mul]
    exact hpQ.trans (hQ ▸ dvd_mul_left Q (1 + x))
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2pow : 2 ∣ 2 ^ (q ^ j) := dvd_pow_self 2 (by positivity)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp hp_dvd
    omega
  -- Show ¬ p ∣ 1 + x using geometric sum in ℤ
  have hQ_z : (Q : ℤ) = ∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * (x : ℤ) ^ i := by
    have hsum : ((1 : ℤ) + (x : ℤ)) * ∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * (x : ℤ) ^ i = 1 + (x : ℤ) ^ q := by
      have hg := geom_sum_mul (-(x : ℤ)) q
      have h1 : (-(x : ℤ)) ^ q = -(x : ℤ) ^ q := hqodd.neg_pow (x : ℤ)
      have h2 : ∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i = ∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * (x : ℤ) ^ i := by
        refine Finset.sum_congr rfl (fun i _ => by rw [neg_eq_neg_one_mul, mul_pow])
      rw [h2, h1] at hg
      linarith
    have hQ' : ((1 : ℤ) + (x : ℤ)) * (Q : ℤ) = 1 + (x : ℤ) ^ q := by exact_mod_cast hQ.symm
    exact mul_left_cancel₀ (by positivity : (1 : ℤ) + (x : ℤ) ≠ 0) (hQ'.trans hsum.symm)
  haveI : Fact p.Prime := ⟨hp⟩
  have hnd_1x : ¬ p ∣ 1 + x := by
    intro hpx
    have hxZ : (x : ZMod p) = -1 := by
      have h0 : ((1 + x : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
      push_cast at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hQZ : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Q p).mpr hpQ
    have hcast : ((Q : ℤ) : ZMod p) = ∑ i ∈ Finset.range q, (-1 : ZMod p) ^ i * (x : ZMod p) ^ i := by
      rw [hQ_z]; push_cast; rfl
    rw [Int.cast_natCast, hQZ, hxZ] at hcast
    have hsum1 : ∑ i ∈ Finset.range q, (-1 : ZMod p) ^ i * (-1 : ZMod p) ^ i = (q : ZMod p) := by
      calc ∑ i ∈ Finset.range q, (-1 : ZMod p) ^ i * (-1 : ZMod p) ^ i
          = ∑ i ∈ Finset.range q, ((-1 : ZMod p) * (-1 : ZMod p)) ^ i :=
            Finset.sum_congr rfl (fun i _ => (mul_pow _ _ _).symm)
        _ = ∑ _i ∈ Finset.range q, (1 : ZMod p) := by simp
        _ = (q : ZMod p) := by simp
    rw [hsum1] at hcast
    have hp_dvd_q : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hcast.symm
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q)
  -- Determine orderOf (2 : ZMod p) = 2 * q ^ j
  have h2qj : (2 : ZMod p) ^ (q ^ j) = -1 := by
    have h0 : ((1 + 2 ^ (q ^ j) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_right h0
  have h2_2qj : (2 : ZMod p) ^ (2 * q ^ j) = 1 := by
    rw [mul_comm, pow_mul, h2qj]; ring
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = (1 : ZMod p) - (-1 : ZMod p) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  set d := orderOf (2 : ZMod p)
  have hd_dvd : d ∣ 2 * q ^ j := orderOf_dvd_of_pow_eq_one h2_2qj
  have hd_nd : ¬ d ∣ q ^ j := fun h => hneg1_ne1 (h2qj ▸ orderOf_dvd_iff_pow_eq_one.mp h)
  have hd_even : 2 ∣ d := by
    by_contra hodd
    have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
    exact hd_nd (hcop.dvd_of_dvd_mul_left hd_dvd)
  obtain ⟨d', hd'⟩ := hd_even
  have hd'_dvd : d' ∣ q ^ j := by
    rw [hd'] at hd_dvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) hd_dvd
  obtain ⟨r, hrle, hr_eq⟩ := (Nat.dvd_prime_pow hq).mp hd'_dvd
  have hr_eq_j : r = j := by
    by_contra hne
    have hr_le_j1 : r ≤ j - 1 := by omega
    have hpow_dvd : q ^ r ∣ e := Nat.pow_dvd_pow q hr_le_j1
    obtain ⟨t, ht⟩ := hpow_dvd
    have ht_odd : Odd t := by
      rcases Nat.even_or_odd t with heven | hodd
      · have he_even : Even e := ht ▸ heven.mul_left (q ^ r)
        have he_odd : Odd e := hqodd.pow
        exact absurd he_even (Nat.not_even_iff_odd.mpr he_odd)
      · exact hodd
    have h2d'_sq : ((2 : ZMod p) ^ d') ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd']
      exact pow_orderOf_eq_one (2 : ZMod p)
    have h2d'_ne1 : (2 : ZMod p) ^ d' ≠ 1 := by
      intro h1
      have hdd' : d ∣ d' := orderOf_dvd_of_pow_eq_one h1
      have hd'_pos : 0 < d' := by rw [hr_eq]; positivity
      have := Nat.le_of_dvd hd'_pos hdd'
      omega
    have h2d' : (2 : ZMod p) ^ d' = -1 := by
      have hmul : ((2 : ZMod p) ^ d' - 1) * ((2 : ZMod p) ^ d' + 1) = 0 := by
        calc ((2 : ZMod p) ^ d' - 1) * ((2 : ZMod p) ^ d' + 1)
            = ((2 : ZMod p) ^ d') ^ 2 - 1 := by ring
          _ = 0 := by rw [h2d'_sq, sub_self]
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) h2d'_ne1
      · exact eq_neg_of_add_eq_zero_left h2
    have h2e : (2 : ZMod p) ^ e = -1 := by
      rw [ht, ← hr_eq, pow_mul, h2d', ht_odd.neg_one_pow]
    have h0 : ((1 + x : ℕ) : ZMod p) = 0 := by
      dsimp only [x]; push_cast; rw [h2e]; ring
    exact hnd_1x ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  refine ⟨p, hp, hp2, hp_dvd, ?_⟩
  change d = 2 * q ^ j
  rw [hd', hr_eq, hr_eq_j]

end OMA.P_R4H1R1H1R1H3R1H1R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1.H1 := by
  intro n hn ha_odd q j hq hq2 hj hqj_dvd
  obtain ⟨p, hp, hp2, hp_dvd, hord⟩ :=
    OMA.P_R4H1R1H1R1H3R1H1R2H2R1H1.exists_prim_div_pow hq hq2 hj
  obtain ⟨m, hm_eq⟩ := hqj_dvd
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with he | ho
    · exact absurd (hm_eq ▸ he.mul_left (q ^ j)) (Nat.not_even_iff_odd.mpr ha_odd)
    · exact ho
  have hdvd_2a : 1 + 2 ^ (q ^ j) ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hm_eq, pow_mul]
    simpa only [Nat.add_comm 1, one_pow] using hm_odd.nat_add_dvd_pow_add_pow (2 ^ (q ^ j)) 1
  have h2mem : 2 ∈ n.primeFactors := by
    have hpos : 0 < n.factorization 2 := by obtain ⟨k, hk⟩ := ha_odd; omega
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr hpos, hn.2.ne'⟩
  have hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n := by
    have h1 := OMA.R_Erdos1052_erdos_1052_R4.usig_of_perfect hn
    have h2 := OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hn.2.ne'
    rw [← h2, h1]
  have hp_2n : p ∣ 2 * n := by
    have h1 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h2mem
    exact (hp_dvd.trans hdvd_2a).trans h1
  have hp_n : p ∣ n := (hp.dvd_mul.mp hp_2n).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp_n, hn.2.ne'⟩, hord⟩
