import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R3.H3.R1.H1.R2.H3.R1.H1
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1.H1 := by
  intro n hn q hq hq2 hp1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hn0).symm.trans
      (OMA.R_Erdos1052_erdos_1052_R4.usig_of_perfect hn)
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hp_mem : 2 * q - 1 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hsplit : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) =
      (1 + (2 * q - 1) ^ n.factorization (2 * q - 1)) *
        ∏ r ∈ n.primeFactors.erase (2 * q - 1), (1 + r ^ n.factorization r) :=
    (Finset.mul_prod_erase n.primeFactors (fun r => 1 + r ^ n.factorization r) hp_mem).symm
  have hterm : 1 + (2 * q - 1) ^ n.factorization (2 * q - 1) = 2 * q := by
    rw [hp1, pow_one]
    have := hqp.two_le
    omega
  rw [hsplit, hterm] at hprod
  -- Compare q-adic valuations of both sides of 2 * q * ∏_{r ≠ 2q-1} (1 + r^{v_r}) = 2 * n
  have hrest_ne : ∏ r ∈ n.primeFactors.erase (2 * q - 1), (1 + r ^ n.factorization r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r _ => by positivity)
  have hval : (2 * q * ∏ r ∈ n.primeFactors.erase (2 * q - 1), (1 + r ^ n.factorization r)).factorization q =
      (2 * n).factorization q := by rw [hprod]
  rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hqp.ne_zero) hrest_ne,
    Nat.factorization_mul (by norm_num) hqp.ne_zero,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    hqp.factorization, Finsupp.single_eq_same] at hval
  have hrest_pos : 0 < (∏ r ∈ n.primeFactors.erase (2 * q - 1), (1 + r ^ n.factorization r)).factorization q := by
    omega
  have hq_dvd_rest : q ∣ ∏ r ∈ n.primeFactors.erase (2 * q - 1), (1 + r ^ n.factorization r) :=
    (hqp.dvd_iff_one_le_factorization hrest_ne).mpr hrest_pos
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hq_dvd_rest
  obtain ⟨hne, hr_mem⟩ := Finset.mem_erase.mp hr
  exact ⟨r, hr_mem, hne, by simpa only [Nat.add_comm] using hqr⟩
