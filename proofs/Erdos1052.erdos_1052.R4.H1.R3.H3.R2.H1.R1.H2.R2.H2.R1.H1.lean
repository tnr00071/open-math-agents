import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-! Distinct prime divisors `q ≡ 1 (mod 5)` of `1 + p^e`, one for each 5-adic level `1 .. v_5(e)`. -/

-- Step Erdos1052.erdos_1052.R4.H1.R3.H3.R2.H1.R1.H2.R2.H2.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R4H1R3H3R2H1R1H2R2H2R1H1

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

end OMA.P_R4H1R3H3R2H1R1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro p e hp he
  set v := padicValNat 5 e with hv_def
  have hv_eq : v = e.factorization 5 := (Nat.factorization_def e (by norm_num : Nat.Prime 5)).symm
  have h5v_dvd : 5 ^ v ∣ e := ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization he.ne').mpr (by omega)
  set r := e / 5 ^ v
  have hr_eq : 5 ^ v * r = e := Nat.mul_div_cancel' h5v_dvd
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hr_eq.symm ▸ he)
  have hr_nd5 : ¬ 5 ∣ r := by
    intro h5r
    have hpow : 5 ^ (v + 1) ∣ e := by
      rw [← hr_eq, pow_succ]
      exact mul_dvd_mul_left (5 ^ v) h5r
    have hle := ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization he.ne').mp hpow
    omega
  set T := (1 + p ^ e).primeFactors.filter (fun q => q % 5 = 1)
  -- For each j ∈ Finset.range v, construct a prime q ∈ T with (orderOf (p : ZMod q)).factorization 5 = j + 1
  have hchoose : ∀ j ∈ Finset.range v, ∃ q ∈ T, (orderOf (p : ZMod q)).factorization 5 = j + 1 := by
    intro j hj
    have hjlt : j < v := Finset.mem_range.mp hj
    set m := 5 ^ j * r
    have hm_pos : 0 < m := by positivity
    obtain ⟨q, hqp, hqdvd, hord⟩ := OMA.P_R4H1R3H3R2H1R1H2R2H2R1H1.exists_prime_5pow hp hm_pos
    have hord_eq : (orderOf (p : ZMod q)).factorization 5 = j + 1 := by
      rw [hord]
      have h5m : 5 * m = 5 ^ (j + 1) * r := by dsimp [m]; ring
      rw [h5m, Nat.factorization_mul (by positivity) hr_pos.ne', Finsupp.add_apply,
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hr_nd5, add_zero]
    -- Show 1 + p^(5*m) | 1 + p^e since e = (5*m) * 5^(v - 1 - j) and 5^(v-1-j) is odd!
    have hdvd_e : 1 + p ^ (5 * m) ∣ 1 + p ^ e := by
      have he_eq : e = (5 * m) * 5 ^ (v - 1 - j) := by
        rw [← hr_eq]
        have hpow : 5 ^ v = 5 * 5 ^ j * 5 ^ (v - 1 - j) := by
          rw [← pow_succ', ← pow_add, show j + 1 + (v - 1 - j) = v by omega]
        dsimp [m]; rw [hpow]; ring
      have hodd5 : Odd (5 ^ (v - 1 - j)) := Odd.pow (by decide : Odd 5)
      rw [he_eq, pow_mul p (5 * m) (5 ^ (v - 1 - j)),
        Nat.add_comm 1 (p ^ (5 * m)), Nat.add_comm 1 ((p ^ (5 * m)) ^ (5 ^ (v - 1 - j)))]
      simpa only [one_pow] using hodd5.nat_add_dvd_pow_add_pow (p ^ (5 * m)) 1
    have hqe : q ∣ 1 + p ^ e := hqdvd.trans hdvd_e
    haveI : Fact q.Prime := ⟨hqp⟩
    have hpZ_ne : (p : ZMod q) ≠ 0 := by
      intro h0
      have hqp' : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
      have h1 : q ∣ p ^ e := hqp'.trans (dvd_pow_self p he.ne')
      exact hqp.not_dvd_one ((Nat.dvd_add_left h1).mp hqe)
    have hd_dvd_q1 : orderOf (p : ZMod q) ∣ q - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hpZ_ne)
    have hd_ne : orderOf (p : ZMod q) ≠ 0 := by
      intro h0; rw [h0] at hord_eq; simp at hord_eq
    have h5d : 5 ∣ orderOf (p : ZMod q) :=
      ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization hd_ne).mpr (by omega)
    have h5q1 : 5 ∣ q - 1 := h5d.trans hd_dvd_q1
    have hqmod5 : q % 5 = 1 := by
      have := hqp.two_le; omega
    have hqT : q ∈ T := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqe, by positivity⟩, hqmod5⟩
    exact ⟨q, hqT, hord_eq⟩
  let f : ℕ → ℕ := fun j => if h : j ∈ Finset.range v then (hchoose j h).choose else 0
  have hf_mem : ∀ j ∈ Finset.range v, f j ∈ T := fun j hj => by
    simp only [f, dif_pos hj]; exact (hchoose j hj).choose_spec.1
  have hf_ord : ∀ j ∈ Finset.range v, (orderOf (p : ZMod (f j))).factorization 5 = j + 1 := fun j hj => by
    have hfj : f j = (hchoose j hj).choose := dif_pos hj
    rw [hfj]
    exact (hchoose j hj).choose_spec.2
  have hf_inj : Set.InjOn f (Finset.range v : Set ℕ) := by
    intro j1 hj1 j2 hj2 hfeq
    have h1 := hf_ord j1 hj1
    have h2 := hf_ord j2 hj2
    rw [hfeq] at h1
    omega
  have hle := Finset.card_le_card_of_injOn f hf_mem hf_inj
  simpa only [Finset.card_range] using hle
