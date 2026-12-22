import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1
import Mathlib

/-! Removing the full power of three from a unitary perfect number identifies the cofactor deficit. -/

-- Step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2.H2.R1.H2
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1.H2 := by
  intro n hn h3n
  dsimp only
  set a := n.factorization 3
  set m := n / 3 ^ a
  set s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  have ha_pos : 0 < a := Nat.prime_three.factorization_pos_of_dvd hn.2.ne' h3n
  have h3a_dvd : 3 ^ a ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl
  have hm_eq : 3 ^ a * m = n := Nat.mul_div_cancel' h3a_dvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm_eq.symm ▸ hn.2)
  have h3_nd_m : ¬ 3 ∣ m := by
    intro h3m
    have hpow : 3 ^ (a + 1) ∣ n := by
      rw [← hm_eq, pow_succ]
      exact mul_dvd_mul_left (3 ^ a) h3m
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp hpow
    omega
  have hcop : Nat.Coprime (3 ^ a) m :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3_nd_m).pow_left a
  have husig_n : (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R4.usig_of_perfect hn
  have husig_mul : (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      (∑ d ∈ (3 ^ a).divisors, if Nat.Coprime d (3 ^ a / d) then d else 0) *
      (∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0) := by
    rw [← hm_eq]
    exact OMA.R_Erdos1052_erdos_1052_R4.usig_mul_of_coprime hcop
  have husig_3a : (∑ d ∈ (3 ^ a).divisors, if Nat.Coprime d (3 ^ a / d) then d else 0) = 1 + 3 ^ a :=
    OMA.R_Erdos1052_erdos_1052_R4.usig_prime_pow Nat.prime_three ha_pos.ne'
  have husig_m : (∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0) = s :=
    OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hm_pos.ne'
  have hbal : (1 + 3 ^ a) * s = 2 * (3 ^ a * m) := by
    rw [← husig_3a, ← husig_m, ← husig_mul, husig_n, hm_eq]
  have hs_pos : 0 < s := Finset.prod_pos (fun _ _ => by positivity)
  have hs_lt : s < 2 * m := by
    have h3a_pos : 0 < 3 ^ a := by positivity
    nlinarith
  have hs_eq : s = 3 ^ a * (2 * m - s) := by
    zify [hs_lt.le]
    have hbalz : ((1 : ℤ) + (3 : ℤ) ^ a) * (s : ℤ) = 2 * ((3 : ℤ) ^ a * (m : ℤ)) := by
      exact_mod_cast hbal
    linarith
  exact ⟨h3_nd_m, hs_lt, hs_eq⟩
