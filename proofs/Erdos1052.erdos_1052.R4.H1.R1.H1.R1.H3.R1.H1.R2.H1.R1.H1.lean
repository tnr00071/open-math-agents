import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1
import Mathlib

/-! Primitive divisor count for `2^a + 1` with `a` odd. -/

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R4H1R1H1R1H3R1H1R2H1R1H1

private lemma exists_prim_div {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ q + 1 ∧ orderOf (2 : ZMod p) = 2 * q := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hq_mod6 : q % 6 = 1 ∨ q % 6 = 5 := by
    have h2 : q % 2 = 1 := by obtain ⟨k, rfl⟩ := hqodd; omega
    have h3 : ¬ 3 ∣ q := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd; omega
    omega
  have hmod9 : (2 ^ q + 1) % 9 = 3 ∨ (2 ^ q + 1) % 9 = 6 := by
    rcases hq_mod6 with h1 | h5
    · left
      obtain ⟨k, hk⟩ : ∃ k, q = 6 * k + 1 := ⟨q / 6, by omega⟩
      rw [hk, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
    · right
      obtain ⟨k, hk⟩ : ∃ k, q = 6 * k + 5 := ⟨q / 6, by omega⟩
      rw [hk, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
  have h3dvd : 3 ∣ 2 ^ q + 1 := by omega
  have h9nd : ¬ 9 ∣ 2 ^ q + 1 := by omega
  set m := (2 ^ q + 1) / 3
  have hm_eq : 3 * m = 2 ^ q + 1 := Nat.mul_div_cancel' h3dvd
  have hm_gt1 : 1 < m := by
    have hq5 : 5 ≤ q := by omega
    have hpow : 2 ^ 5 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq5
    omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_gt1.ne'
  have hp_dvd : p ∣ 2 ^ q + 1 := hpm.trans (Nat.div_dvd_of_dvd h3dvd)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hpow).mp hp_dvd
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    apply h9nd
    have : 3 * 3 ∣ 3 * m := mul_dvd_mul_left 3 hpm
    rwa [hm_eq] at this
  haveI : Fact p.Prime := ⟨hp⟩
  have h2q : (2 : ZMod p) ^ q = -1 := by
    have h0 : ((2 ^ q + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2_2q : (2 : ZMod p) ^ (2 * q) = 1 := by
    rw [mul_comm, pow_mul, h2q]; ring
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = (1 : ZMod p) - (-1 : ZMod p) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  set d := orderOf (2 : ZMod p)
  have hd_dvd : d ∣ 2 * q := orderOf_dvd_of_pow_eq_one h2_2q
  have hd_nd_q : ¬ d ∣ q := fun h => hneg1_ne1 (h2q ▸ orderOf_dvd_iff_pow_eq_one.mp h)
  have hd_even : 2 ∣ d := by
    by_contra hodd
    have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
    exact hd_nd_q (hcop.dvd_of_dvd_mul_left hd_dvd)
  obtain ⟨d', hd'⟩ := hd_even
  have hd'_q : d' ∣ q := by
    rw [hd'] at hd_dvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) hd_dvd
  rcases hq.eq_one_or_self_of_dvd d' hd'_q with h1 | hself
  · exfalso
    have hd2 : d = 2 := by rw [hd', h1]
    have h22 : (2 : ZMod p) ^ 2 = 1 := by
      rw [← hd2]
      exact pow_orderOf_eq_one (2 : ZMod p)
    have h30 : (3 : ZMod p) = 0 := by
      calc (3 : ZMod p) = (2 : ZMod p) ^ 2 - 1 := by norm_num
        _ = 0 := by rw [h22, sub_self]
    have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h30)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3)
  · exact ⟨p, hp, hp_dvd, show d = 2 * q by rw [hd', hself]⟩

end OMA.P_R4H1R1H1R1H3R1H1R2H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1.H1 := by
  classical
  intro a ha
  have hapos : 0 < a := by obtain ⟨k, rfl⟩ := ha; omega
  set Q := a.primeFactors.filter (fun q => 3 < q)
  set T := (2 ^ a + 1).primeFactors.filter fun p =>
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ orderOf (2 : ZMod p) = 2 * q
  have hsub : (2 * a).primeFactors ⊆ ({2, 3} : Finset ℕ) ∪ Q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 2 * a := Nat.dvd_of_mem_primeFactors hq
    by_cases hle : q ≤ 3
    · apply Finset.mem_union_left
      have := hqp.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · apply Finset.mem_union_right
      have hqa : q ∣ a := (hqp.dvd_mul.mp hqd).resolve_left (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqa, hapos.ne'⟩, by omega⟩
  have hcard1 : (2 * a).primeFactors.card ≤ 2 + Q.card := by
    calc (2 * a).primeFactors.card
        ≤ (({2, 3} : Finset ℕ) ∪ Q).card := Finset.card_le_card hsub
      _ ≤ ({2, 3} : Finset ℕ).card + Q.card := Finset.card_union_le _ _
      _ = 2 + Q.card := by rw [show ({2, 3} : Finset ℕ).card = 2 by decide]
  -- Inject Q into T using exists_prim_div
  have hchoose : ∀ q ∈ Q, ∃ p ∈ T, orderOf (2 : ZMod p) = 2 * q := by
    intro q hq
    obtain ⟨hqpf, hq3⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqa : q ∣ a := Nat.dvd_of_mem_primeFactors hqpf
    obtain ⟨m, rfl⟩ := hqa
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with he | ho
      · exact absurd (he.mul_left q) (Nat.not_even_iff_odd.mpr ha)
      · exact ho
    obtain ⟨p, hpp, hpq, hord⟩ := OMA.P_R4H1R1H1R1H3R1H1R2H1R1H1.exists_prim_div hqp hq3
    have hpa : p ∣ 2 ^ (q * m) + 1 := by
      rw [pow_mul]
      exact hpq.trans (by simpa only [one_pow] using hmodd.nat_add_dvd_pow_add_pow (2 ^ q) 1)
    have hpT : p ∈ T := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpa, by positivity⟩, q, hqp, hq3, hord⟩
    exact ⟨p, hpT, hord⟩
  let f : ℕ → ℕ := fun q => if h : q ∈ Q then (hchoose q h).choose else 0
  have hf_mem : ∀ q ∈ Q, f q ∈ T := fun q hq => by
    simp only [f, dif_pos hq]; exact (hchoose q hq).choose_spec.1
  have hf_ord : ∀ q ∈ Q, orderOf (2 : ZMod (f q)) = 2 * q := fun q hq => by
    have hfq : f q = (hchoose q hq).choose := dif_pos hq
    rw [hfq]
    exact (hchoose q hq).choose_spec.2
  have hf_inj : Set.InjOn f (Q : Set ℕ) := by
    intro q1 hq1 q2 hq2 hfeq
    have h1 := hf_ord q1 hq1
    have h2 := hf_ord q2 hq2
    rw [hfeq] at h1
    omega
  have hQleT : Q.card ≤ T.card := Finset.card_le_card_of_injOn f hf_mem hf_inj
  omega
