import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Valuation allocation between `1 + p ^ d` and its cofactor `2 * n / (1 + p ^ d)`. -/

-- Step Erdos1052.erdos_1052.R1.H2.R4.H3.R2.H1.R1.H2.R1.H2.R1.H1
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn _ p hp d hd q _
  have h1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  have h2 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne'
  have hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n := by
    rw [← h2, h1.2]
  obtain ⟨k, hk_odd, hfac⟩ := hd
  have hdvd1 : 1 + p ^ d ∣ 1 + p ^ n.factorization p := by
    rw [hfac, pow_mul]
    simpa only [Nat.add_comm 1, one_pow] using hk_odd.nat_add_dvd_pow_add_pow (p ^ d) 1
  have hdvd2 : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  have hdvd : 1 + p ^ d ∣ 2 * n := hdvd1.trans hdvd2
  have hne1 : 1 + p ^ d ≠ 0 := by positivity
  have hne2 : 2 * n / (1 + p ^ d) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by have := hn.2; omega) hdvd) (by positivity)).ne'
  have hmul : (1 + p ^ d) * (2 * n / (1 + p ^ d)) = 2 * n := Nat.mul_div_cancel' hdvd
  have hval : ((1 + p ^ d) * (2 * n / (1 + p ^ d))).factorization q =
      (1 + p ^ d).factorization q + (2 * n / (1 + p ^ d)).factorization q := by
    rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply]
  rw [hmul, Nat.factorization_mul (by norm_num) hn.2.ne', Finsupp.add_apply] at hval
  omega
