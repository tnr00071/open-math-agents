import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1
import Mathlib

/-! Distinct prime divisors `q ≡ 1 (mod 9)` of `1 + p^a`, one for each 3-adic level `2 .. v_3(a)`. -/

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H1.R1.H3.R2.H2.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R4H1R1H1R1H1R1H3R2H2R1H1

private lemma exists_prime_3pow {p m : ℕ} (hp : p.Prime) (hm : 3 ≤ m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 1 + p ^ (3 * m) ∧ (orderOf (p : ZMod q)).factorization 3 = (3 * m).factorization 3 := by
  set x : ℕ := p ^ m
  have hx8 : 8 ≤ x := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  set N : ℕ := x * (x - 1) + 1
  have hN_mul : (1 + x) * N = 1 + x ^ 3 := by
    dsimp only [N]; zify [show 1 ≤ x by omega]; ring
  have hN_ge57 : 57 ≤ N := by
    dsimp only [N]
    have h1 : 7 ≤ x - 1 := by omega
    nlinarith
  have hN_n9 : ¬ 9 ∣ N := by
    intro h9
    have h3 : 3 ∣ N := (by norm_num : 3 ∣ 9).trans h9
    have hNz : (N : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) + 1 := by
      dsimp only [N]; zify [show 1 ≤ x by omega]; ring
    have hx2 : x % 3 = 2 := by
      have hN0 : (N : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff N 3).mpr h3
      have hNz3 : (N : ZMod 3) = (x : ZMod 3) ^ 2 - (x : ZMod 3) + 1 := by
        simpa using congrArg (Int.cast (R := ZMod 3)) hNz
      have hmod : (x : ZMod 3) = ((x % 3 : ℕ) : ZMod 3) := by
        conv_lhs => rw [← Nat.div_add_mod x 3]
        push_cast
        have h30 : (3 : ZMod 3) = 0 := rfl
        rw [h30, zero_mul, zero_add]
      rw [hmod, hN0] at hNz3
      have hlt : x % 3 < 3 := Nat.mod_lt x (by norm_num)
      interval_cases h : x % 3
      · exact absurd hNz3 (by decide)
      · exact absurd hNz3 (by decide)
      · rfl
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (x : ℤ) = 3 * t - 1 := ⟨(x / 3 : ℕ) + 1, by omega⟩
    have h9z : (9 : ℤ) ∣ (N : ℤ) := by exact_mod_cast h9
    rw [hNz, ht] at h9z
    have hexp : (3 * t - 1) ^ 2 - (3 * t - 1) + 1 = 9 * (t ^ 2 - t) + 3 := by ring
    rw [hexp] at h9z
    omega
  have hexq_ne3 : ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ N := by
    by_cases h3 : 3 ∣ N
    · set M := N / 3
      have hM_eq : 3 * M = N := Nat.mul_div_cancel' h3
      have hM_gt1 : 1 < M := by omega
      obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
      have hq3 : q ≠ 3 := by
        rintro rfl
        apply hN_n9
        have : 3 * 3 ∣ 3 * M := mul_dvd_mul_left 3 hqM
        rwa [hM_eq] at this
      exact ⟨q, hq, hq3, hqM.trans (Nat.div_dvd_of_dvd h3)⟩
    · obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
      exact ⟨q, hq, fun h => h3 (h ▸ hqN), hqN⟩
  obtain ⟨q, hq, hq3, hqN⟩ := hexq_ne3
  have hq_dvd_e : q ∣ 1 + p ^ (3 * m) := by
    rw [mul_comm, pow_mul]
    exact hqN.trans ⟨1 + x, by rw [mul_comm, hN_mul]⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hxZ_sq : (x : ZMod q) ^ 2 ≠ 1 := by
    intro hsq
    have hN0 : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hqN
    have hNz : (N : ZMod q) = (x : ZMod q) ^ 2 - (x : ZMod q) + 1 := by
      have h1 : (N : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) + 1 := by dsimp only [N]; zify [show 1 ≤ x by omega]; ring
      simpa using congrArg (Int.cast (R := ZMod q)) h1
    have hmul : ((x : ZMod q) - 1) * ((x : ZMod q) + 1) = 0 := by
      calc ((x : ZMod q) - 1) * ((x : ZMod q) + 1) = (x : ZMod q) ^ 2 - 1 := by ring
        _ = 0 := by rw [hsq, sub_self]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · have hx1 : (x : ZMod q) = 1 := sub_eq_zero.mp h1
      rw [hx1] at hNz
      exact one_ne_zero (by simpa [hN0] using hNz.symm : (1 : ZMod q) = 0)
    · have hxneg : (x : ZMod q) = -1 := eq_neg_of_add_eq_zero_left h2
      rw [hxneg] at hNz
      have h30 : (3 : ZMod q) = 0 := by
        calc (3 : ZMod q) = (-1 : ZMod q) ^ 2 - (-1) + 1 := by norm_num
          _ = (N : ZMod q) := hNz.symm
          _ = 0 := hN0
      have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h30)
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3)
  have hp2e : (p : ZMod q) ^ (2 * (3 * m)) = 1 := by
    have h0 : ((1 + p ^ (3 * m) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_e
    push_cast at h0
    have hpe : (p : ZMod q) ^ (3 * m) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [mul_comm, pow_mul, hpe]; ring
  have hp2m : (p : ZMod q) ^ (2 * m) ≠ 1 := by
    rwa [mul_comm, pow_mul, ← Nat.cast_pow]
  set d := orderOf (p : ZMod q)
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * (3 * m), by omega, hp2e⟩)
  have hd_dvd : d ∣ 2 * (3 * m) := orderOf_dvd_of_pow_eq_one hp2e
  have hd_nd : ¬ d ∣ 2 * m := fun h => hp2m (orderOf_dvd_iff_pow_eq_one.mp h)
  have hle : d.factorization 3 ≤ (3 * m).factorization 3 := by
    have h1 := (Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity : 2 * (3 * m) ≠ 0)).mpr hd_dvd 3
    rw [Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add] at h1
    exact h1
  have hge : (3 * m).factorization 3 ≤ d.factorization 3 := by
    by_contra hlt
    push_neg at hlt
    have hle_2m : d.factorization ≤ (2 * m).factorization := by
      intro r
      by_cases hr3 : r = 3
      · subst hr3
        rw [Nat.factorization_mul (by norm_num) (by omega : m ≠ 0), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add]
        rw [Nat.factorization_mul (by norm_num) (by omega : m ≠ 0), Finsupp.add_apply,
          Nat.prime_three.factorization, Finsupp.single_eq_same] at hlt
        omega
      · have h1 := (Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity : 2 * (3 * m) ≠ 0)).mpr hd_dvd r
        have hrew : 2 * (3 * m) = 3 * (2 * m) := by ring
        rw [hrew, Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
          Nat.prime_three.factorization, Finsupp.single_eq_of_ne hr3, zero_add] at h1
        exact h1
    exact hd_nd ((Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity)).mp hle_2m)
  exact ⟨q, hq, hq_dvd_e, le_antisymm hle hge⟩

end OMA.P_R4H1R1H1R1H1R1H3R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  classical
  intro p a hp ha
  have hapos : 0 < a := by obtain ⟨k, rfl⟩ := ha; omega
  set v := a.factorization 3
  by_cases hv1 : v ≤ 1
  · omega
  have h3v_dvd : 3 ^ v ∣ a := (Nat.prime_three.pow_dvd_iff_le_factorization hapos.ne').mpr le_rfl
  set r := a / 3 ^ v
  have hr_eq : 3 ^ v * r = a := Nat.mul_div_cancel' h3v_dvd
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hr_eq.symm ▸ hapos)
  have hr_nd3 : ¬ 3 ∣ r := by
    intro h3r
    have hpow : 3 ^ (v + 1) ∣ a := by
      rw [← hr_eq, pow_succ]; exact mul_dvd_mul_left (3 ^ v) h3r
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hapos.ne').mp hpow
    omega
  set T := (1 + p ^ a).primeFactors.filter fun q => q % 9 = 1
  -- For each j ∈ Finset.Ico 1 v, pick q ∈ T with (orderOf (p : ZMod q)).factorization 3 = j + 1 >= 2
  have hchoose : ∀ j ∈ Finset.Ico 1 v, ∃ q ∈ T, (orderOf (p : ZMod q)).factorization 3 = j + 1 := by
    intro j hj
    obtain ⟨hj1, hjv⟩ := Finset.mem_Ico.mp hj
    set m := 3 ^ j * r
    have hm3 : 3 ≤ m := by
      dsimp only [m]
      have h1 : 3 ^ 1 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
      nlinarith
    obtain ⟨q, hqp, hqdvd, hord⟩ := OMA.P_R4H1R1H1R1H1R1H3R2H2R1H1.exists_prime_3pow hp hm3
    have hord_eq : (orderOf (p : ZMod q)).factorization 3 = j + 1 := by
      rw [hord]
      have h3m : 3 * m = 3 ^ (j + 1) * r := by dsimp [m]; ring
      rw [h3m, Nat.factorization_mul (by positivity) hr_pos.ne', Finsupp.add_apply,
        Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hr_nd3, add_zero]
    have hdvd_a : 1 + p ^ (3 * m) ∣ 1 + p ^ a := by
      have ha_eq : a = (3 * m) * 3 ^ (v - 1 - j) := by
        rw [← hr_eq]
        have hpow : 3 ^ v = 3 * 3 ^ j * 3 ^ (v - 1 - j) := by
          rw [← pow_succ', ← pow_add, show j + 1 + (v - 1 - j) = v by omega]
        dsimp [m]; rw [hpow]; ring
      have hodd3 : Odd (3 ^ (v - 1 - j)) := Odd.pow (by decide : Odd 3)
      rw [ha_eq, pow_mul p (3 * m) (3 ^ (v - 1 - j)),
        Nat.add_comm 1 (p ^ (3 * m)), Nat.add_comm 1 ((p ^ (3 * m)) ^ (3 ^ (v - 1 - j)))]
      simpa only [one_pow] using hodd3.nat_add_dvd_pow_add_pow (p ^ (3 * m)) 1
    have hqa : q ∣ 1 + p ^ a := hqdvd.trans hdvd_a
    haveI : Fact q.Prime := ⟨hqp⟩
    have hpZ_ne : (p : ZMod q) ≠ 0 := by
      intro h0
      have hqp' : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
      have h1 : q ∣ p ^ a := hqp'.trans (dvd_pow_self p hapos.ne')
      exact hqp.not_dvd_one ((Nat.dvd_add_left h1).mp hqa)
    have hd_dvd_q1 : orderOf (p : ZMod q) ∣ q - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hpZ_ne)
    have hd_ne : orderOf (p : ZMod q) ≠ 0 := by
      intro h0; rw [h0] at hord_eq; simp at hord_eq
    have h9d : 9 ∣ orderOf (p : ZMod q) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
      exact (Nat.prime_three.pow_dvd_iff_le_factorization hd_ne).mpr (by omega)
    have h9q1 : 9 ∣ q - 1 := h9d.trans hd_dvd_q1
    have hqmod9 : q % 9 = 1 := by have := hqp.two_le; omega
    have hqT : q ∈ T := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqa, by positivity⟩, hqmod9⟩
    exact ⟨q, hqT, hord_eq⟩
  let f : ℕ → ℕ := fun j => if h : j ∈ Finset.Ico 1 v then (hchoose j h).choose else 0
  have hf_mem : ∀ j ∈ Finset.Ico 1 v, f j ∈ T := fun j hj => by
    simp only [f, dif_pos hj]; exact (hchoose j hj).choose_spec.1
  have hf_ord : ∀ j ∈ Finset.Ico 1 v, (orderOf (p : ZMod (f j))).factorization 3 = j + 1 := fun j hj => by
    have hfj : f j = (hchoose j hj).choose := dif_pos hj
    rw [hfj]
    exact (hchoose j hj).choose_spec.2
  have hf_inj : Set.InjOn f (Finset.Ico 1 v : Set ℕ) := by
    intro j1 hj1 j2 hj2 hfeq
    have h1 := hf_ord j1 hj1
    have h2 := hf_ord j2 hj2
    rw [hfeq] at h1
    omega
  have hle := Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [Nat.card_Ico] at hle
  omega
