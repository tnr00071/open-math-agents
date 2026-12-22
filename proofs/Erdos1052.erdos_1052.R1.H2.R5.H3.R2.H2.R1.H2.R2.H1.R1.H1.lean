import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R5.H3.R2.H2.R1.H2.R2.H1.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R1H2R5H3R2H2R1H2R2H1R1H1

private lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have h1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  have h2 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne'
  rw [← h2, h1.2]

end OMA.P_R1H2R5H3R2H2R1H2R2H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1) with hSdef
  set roots := S.filter (fun p => ∀ q ∈ S, ¬ q ∣ p + 1) with hRdef
  set nonroots := S.filter (fun p => ∃ q ∈ S, q ∣ p + 1) with hNRdef
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.P_R1H2R5H3R2H2R1H2R2H1R1H1.prod_eq_two_mul hn
  -- Choose for each p in nonroots some q in S with q | p + 1
  have hchoose : ∀ p ∈ nonroots, ∃ q ∈ S, q ∣ p + 1 := fun p hp => (Finset.mem_filter.mp hp).2
  let f : ℕ → ℕ := fun p => if h : p ∈ nonroots then (hchoose p h).choose else 0
  have hf_mem : ∀ p ∈ nonroots, f p ∈ S := fun p hp => by
    simp only [f, dif_pos hp]; exact (hchoose p hp).choose_spec.1
  have hf_dvd : ∀ p ∈ nonroots, f p ∣ p + 1 := fun p hp => by
    simp only [f, dif_pos hp]; exact (hchoose p hp).choose_spec.2
  -- f is injective on nonroots because each q in S has n.factorization q = 1 and q ≠ 2
  have hf_inj : Set.InjOn f (nonroots : Set ℕ) := by
    intro p1 hp1 p2 hp2 hfeq
    by_contra hne
    set q := f p1
    have hqS : q ∈ S := hf_mem p1 hp1
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
    have hq_mod : q % 3 = 1 := (Finset.mem_filter.mp hqS).2.1
    have hq_fac : n.factorization q = 1 := (Finset.mem_filter.mp hqS).2.2
    have hq2 : q ≠ 2 := by omega
    have hd1 : q ∣ p1 + 1 := hf_dvd p1 hp1
    have hd2 : q ∣ p2 + 1 := hfeq ▸ hf_dvd p2 hp2
    have hp1S : p1 ∈ S := (Finset.mem_filter.mp hp1).1
    have hp2S : p2 ∈ S := (Finset.mem_filter.mp hp2).1
    have hp1n : p1 ∈ n.primeFactors := (Finset.mem_filter.mp hp1S).1
    have hp2n : p2 ∈ n.primeFactors := (Finset.mem_filter.mp hp2S).1
    have hp1f : n.factorization p1 = 1 := (Finset.mem_filter.mp hp1S).2.2
    have hp2f : n.factorization p2 = 1 := (Finset.mem_filter.mp hp2S).2.2
    have hsub : ({p1, p2} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hq2_dvd : q * q ∣ 2 * n := by
      rw [← hprod]
      have hpair : q * q ∣ (1 + p1 ^ n.factorization p1) * (1 + p2 ^ n.factorization p2) := by
        rw [hp1f, hp2f, pow_one, pow_one, Nat.add_comm 1 p1, Nat.add_comm 1 p2]
        exact mul_dvd_mul hd1 hd2
      have hfin := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
      rw [Finset.prod_pair hne] at hfin
      exact hpair.trans hfin
    have hcop : Nat.Coprime (q * q) 2 :=
      ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).mul_left
        ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2)
    have hq2_n : q ^ 2 ∣ n := by
      rw [pow_two]
      exact hcop.dvd_of_dvd_mul_left hq2_dvd
    have hle : 2 ≤ n.factorization q := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mp hq2_n
    omega
  -- For each p in nonroots, 2 * f p <= p + 1, hence 1 / (p - 1) <= (1/2) * (1 / (f p - 1))
  have hterm : ∀ p ∈ nonroots, (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / 2 : ℚ) * (1 / ((f p : ℚ) - 1)) := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hqS : f p ∈ S := hf_mem p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
    have hqp : (f p).Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
    have hp3 : p % 3 = 1 := (Finset.mem_filter.mp hpS).2.1
    have hq3 : f p % 3 = 1 := (Finset.mem_filter.mp hqS).2.1
    have hp_ge7 : 7 ≤ p := by
      have := hpp.two_le; by_contra hc; interval_cases p <;> first | omega | norm_num at hpp
    have hq_ge7 : 7 ≤ f p := by
      have := hqp.two_le; by_contra hc; set q := f p; interval_cases q <;> first | omega | norm_num at hqp
    have h2p : 2 ∣ p + 1 := even_iff_two_dvd.mp ((hpp.odd_of_ne_two (by omega)).add_one)
    have hcop : Nat.Coprime 2 (f p) := (Nat.coprime_primes Nat.prime_two hqp).mpr (by omega)
    have h2q : 2 * f p ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2p (hf_dvd p hp)
    have hle_nat : 2 * f p ≤ p + 1 := Nat.le_of_dvd (by omega) h2q
    have hle_q : (2 : ℚ) * ((f p : ℚ) - 1) ≤ (p : ℚ) - 1 := by
      have hcast : (2 : ℚ) * (f p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hle_nat
      linarith
    have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge7
      linarith
    have hq1_pos : (0 : ℚ) < (f p : ℚ) - 1 := by
      have : (7 : ℚ) ≤ (f p : ℚ) := by exact_mod_cast hq_ge7
      linarith
    rw [div_le_iff₀ hp1_pos]
    have h2 : (1 / 2 : ℚ) * (1 / ((f p : ℚ) - 1)) * ((p : ℚ) - 1) =
        ((p : ℚ) - 1) / (2 * ((f p : ℚ) - 1)) := by field_simp
    rw [h2, le_div_iff₀ (by positivity)]
    linarith
  -- Sum over nonroots <= (1/2) * sum over S
  have hnr_sum : (∑ p ∈ nonroots, (1 : ℚ) / ((p : ℚ) - 1)) ≤
      (1 / 2 : ℚ) * ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) := by
    calc (∑ p ∈ nonroots, (1 : ℚ) / ((p : ℚ) - 1))
        ≤ ∑ p ∈ nonroots, (1 / 2 : ℚ) * (1 / ((f p : ℚ) - 1)) := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℚ) * ∑ p ∈ nonroots, (1 : ℚ) / ((f p : ℚ) - 1) := (Finset.mul_sum ..).symm
      _ = (1 / 2 : ℚ) * ∑ q ∈ nonroots.image f, (1 : ℚ) / ((q : ℚ) - 1) := by
          rw [Finset.sum_image hf_inj]
      _ ≤ (1 / 2 : ℚ) * ∑ q ∈ S, (1 : ℚ) / ((q : ℚ) - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact hf_mem p hp
          · intro q hq _
            have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
            have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqp.two_le
            have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
            positivity
  have hpart : (∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)) =
      (∑ p ∈ roots, (1 : ℚ) / ((p : ℚ) - 1)) + ∑ p ∈ nonroots, (1 : ℚ) / ((p : ℚ) - 1) := by
    have hcompl : nonroots = S.filter (fun p => ¬ ∀ q ∈ S, ¬ q ∣ p + 1) := by
      ext p; simp [nonroots]
    rw [hcompl, Finset.sum_filter_add_sum_filter_not]
  linarith
