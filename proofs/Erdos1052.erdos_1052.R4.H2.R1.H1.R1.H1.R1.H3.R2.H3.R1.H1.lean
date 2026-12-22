import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H3_R1
import Mathlib

/-! Cyclotomic factor `x^4 - x^3 + x^2 - x + 1` produces a prime divisor `p ≡ 1 (mod 5^k)` of `1 + q^e`. -/

-- Step Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H1.R1.H3.R2.H3.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R4H2R1H1R1H1R1H3R2H3R1H1

private lemma exists_prime_5pow {q m : ℕ} (hq : q.Prime) (hm : 0 < m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 1 + q ^ (5 * m) ∧ (orderOf (q : ZMod p)).factorization 5 = (5 * m).factorization 5 := by
  set x : ℕ := q ^ m
  have hx2 : 2 ≤ x := by
    calc 2 ≤ q := hq.two_le
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right hq.pos hm
  set N : ℕ := x ^ 3 * (x - 1) + x * (x - 1) + 1
  have hN_mul : (1 + x) * N = 1 + x ^ 5 := by
    dsimp only [N]
    zify [show 1 ≤ x by omega]
    ring
  have hN_ge11 : 11 ≤ N := by
    dsimp only [N]
    have h1 : 8 ≤ x ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ x ^ 3 := Nat.pow_le_pow_left hx2 3
    have h2 : 1 ≤ x - 1 := by omega
    nlinarith
  -- Show ¬ 25 ∣ N
  have hN_n25 : ¬ 25 ∣ N := by
    intro h25
    have h5 : 5 ∣ N := (by norm_num : 5 ∣ 25).trans h25
    have hNz : (N : ℤ) = (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - (x : ℤ) + 1 := by
      dsimp only [N]; zify [show 1 ≤ x by omega]; ring
    have hx4 : x % 5 = 4 := by
      have hN0 : (N : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff N 5).mpr h5
      have hNz5 : (N : ZMod 5) = (x : ZMod 5) ^ 4 - (x : ZMod 5) ^ 3 + (x : ZMod 5) ^ 2 - (x : ZMod 5) + 1 := by
        simpa using congrArg (Int.cast (R := ZMod 5)) hNz
      have hmod : (x : ZMod 5) = ((x % 5 : ℕ) : ZMod 5) := by
        conv_lhs => rw [← Nat.div_add_mod x 5]
        push_cast
        have h50 : (5 : ZMod 5) = 0 := rfl
        rw [h50, zero_mul, zero_add]
      rw [hmod, hN0] at hNz5
      have hlt : x % 5 < 5 := Nat.mod_lt x (by norm_num)
      interval_cases h : x % 5
      · exact absurd hNz5 (by decide)
      · exact absurd hNz5 (by decide)
      · exact absurd hNz5 (by decide)
      · exact absurd hNz5 (by decide)
      · rfl
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (x : ℤ) = 5 * t - 1 := ⟨(x / 5 : ℕ) + 1, by omega⟩
    have h25z : (25 : ℤ) ∣ (N : ℤ) := by exact_mod_cast h25
    rw [hNz, ht] at h25z
    have hexp : (5 * t - 1) ^ 4 - (5 * t - 1) ^ 3 + (5 * t - 1) ^ 2 - (5 * t - 1) + 1 =
        25 * (25 * t ^ 4 - 25 * t ^ 3 + 10 * t ^ 2 - 2 * t) + 5 := by ring
    rw [hexp] at h25z
    omega
  -- Hence N has a prime factor p ≠ 5
  have hexp_ne5 : ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p ∣ N := by
    by_cases h5 : 5 ∣ N
    · set M := N / 5
      have hM_eq : 5 * M = N := Nat.mul_div_cancel' h5
      have hM_gt1 : 1 < M := by omega
      obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
      have hp5 : p ≠ 5 := by
        rintro rfl
        apply hN_n25
        have : 5 * 5 ∣ 5 * M := mul_dvd_mul_left 5 hpM
        rwa [hM_eq] at this
      exact ⟨p, hp, hp5, hpM.trans (Nat.div_dvd_of_dvd h5)⟩
    · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
      exact ⟨p, hp, fun h => h5 (h ▸ hpN), hpN⟩
  obtain ⟨p, hp, hp5, hpN⟩ := hexp_ne5
  have hp_dvd_e : p ∣ 1 + q ^ (5 * m) := by
    rw [mul_comm, pow_mul]
    exact hpN.trans ⟨1 + x, by rw [mul_comm, hN_mul]⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hodd : N % 2 = 1 := by
      have h0 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases h0 with h | h
      · have h1 : (x ^ 3 * (x - 1) + x * (x - 1) + 1) % 2 = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
          rw [hk]; ring_nf; omega
        exact h1
      · have h1 : (x ^ 3 * (x - 1) + x * (x - 1) + 1) % 2 = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, x - 1 = 2 * k := ⟨(x - 1) / 2, by omega⟩
          rw [hk]; ring_nf; omega
        exact h1
    have := Nat.dvd_iff_mod_eq_zero.mp hpN
    omega
  -- Show x^2 ≠ 1 in ZMod p
  have hxZ_sq : (x : ZMod p) ^ 2 ≠ 1 := by
    intro hsq
    have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
    have hNz : (N : ZMod p) = (x : ZMod p) ^ 4 - (x : ZMod p) ^ 3 + (x : ZMod p) ^ 2 - (x : ZMod p) + 1 := by
      have h1 : (N : ℤ) = (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - (x : ℤ) + 1 := by
        dsimp only [N]; zify [show 1 ≤ x by omega]; ring
      have h2 := congrArg (Int.cast (R := ZMod p)) h1
      simpa using h2
    have hmul : ((x : ZMod p) - 1) * ((x : ZMod p) + 1) = 0 := by
      calc ((x : ZMod p) - 1) * ((x : ZMod p) + 1) = (x : ZMod p) ^ 2 - 1 := by ring
        _ = 0 := by rw [hsq, sub_self]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · have hx1 : (x : ZMod p) = 1 := sub_eq_zero.mp h1
      rw [hx1] at hNz
      have : (1 : ZMod p) = 0 := by simpa [hN0] using hNz.symm
      exact one_ne_zero this
    · have hxneg : (x : ZMod p) = -1 := eq_neg_of_add_eq_zero_left h2
      rw [hxneg] at hNz
      have h50 : (5 : ZMod p) = 0 := by
        calc (5 : ZMod p) = (-1 : ZMod p) ^ 4 - (-1) ^ 3 + (-1) ^ 2 - (-1) + 1 := by norm_num
          _ = (N : ZMod p) := hNz.symm
          _ = 0 := hN0
      have hd5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h50)
      exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd5)
  have hq2e : (q : ZMod p) ^ (2 * (5 * m)) = 1 := by
    have h0 : ((1 + q ^ (5 * m) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_e
    push_cast at h0
    have hqe : (q : ZMod p) ^ (5 * m) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [mul_comm, pow_mul, hqe]; ring
  have hq2m : (q : ZMod p) ^ (2 * m) ≠ 1 := by
    rwa [mul_comm, pow_mul, ← Nat.cast_pow]
  set d := orderOf (q : ZMod p)
  have hd_pos : 0 < d := by
    apply orderOf_pos_iff.mpr
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * (5 * m), by omega, hq2e⟩
  have hd_dvd : d ∣ 2 * (5 * m) := orderOf_dvd_of_pow_eq_one hq2e
  have hd_nd : ¬ d ∣ 2 * m := fun h => hq2m (orderOf_dvd_iff_pow_eq_one.mp h)
  -- Compare 5-adic valuations of d and 5 * m
  have hle : d.factorization 5 ≤ (5 * m).factorization 5 := by
    have h1 := (Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity : 2 * (5 * m) ≠ 0)).mpr hd_dvd 5
    rw [Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2), zero_add] at h1
    exact h1
  have hge : (5 * m).factorization 5 ≤ d.factorization 5 := by
    by_contra hlt
    push_neg at hlt
    have hle_2m : d.factorization ≤ (2 * m).factorization := by
      intro r
      by_cases hr5 : r = 5
      · subst hr5
        rw [Nat.factorization_mul (by norm_num) hm.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2), zero_add]
        rw [Nat.factorization_mul (by norm_num) hm.ne', Finsupp.add_apply,
          (by norm_num : Nat.Prime 5).factorization, Finsupp.single_eq_same] at hlt
        omega
      · have h1 := (Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity : 2 * (5 * m) ≠ 0)).mpr hd_dvd r
        have hrew : 2 * (5 * m) = 5 * (2 * m) := by ring
        rw [hrew, Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
          (by norm_num : Nat.Prime 5).factorization, Finsupp.single_eq_of_ne hr5, zero_add] at h1
        exact h1
    exact hd_nd ((Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity)).mp hle_2m)
  exact ⟨p, hp, hp_dvd_e, le_antisymm hle hge⟩

end OMA.P_R4H2R1H1R1H1R1H3R2H3R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H3_R1.H1 := by
  intro q e k hq he hk h5k
  have h5e : 5 ∣ e := (dvd_pow_self 5 hk.ne').trans h5k
  obtain ⟨m, rfl⟩ := h5e
  have hm : 0 < m := Nat.pos_of_mul_pos_left he
  obtain ⟨p, hp, hpe, hord⟩ := OMA.P_R4H2R1H1R1H1R1H3R2H3R1H1.exists_prime_5pow hq hm
  haveI : Fact p.Prime := ⟨hp⟩
  have hqZ_ne : (q : ZMod p) ≠ 0 := by
    intro h0
    have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    have h1 : p ∣ q ^ (5 * m) := hpq.trans (dvd_pow_self q (by omega))
    have h2 : p ∣ 1 := (Nat.dvd_add_left h1).mp hpe
    exact hp.not_dvd_one h2
  have hd_dvd_p1 : orderOf (q : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hqZ_ne)
  have hk_le : k ≤ (orderOf (q : ZMod p)).factorization 5 := by
    rw [hord]
    exact ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization (by positivity)).mp h5k
  have hd_pos : orderOf (q : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hk_le
    simp at hk_le
    omega
  have h5k_d : 5 ^ k ∣ orderOf (q : ZMod p) :=
    ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hd_pos).mpr hk_le
  exact ⟨p, hp, hpe, h5k_d.trans hd_dvd_p1⟩
