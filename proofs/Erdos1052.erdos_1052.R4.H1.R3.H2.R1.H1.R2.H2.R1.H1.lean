import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1.R2.H2.R1.H1
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1.H1 := by
  intro D
  refine ⟨4 * D + 4, ?_⟩
  intro a b m ha hb hm hcop hn
  dsimp only
  set S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) with hSdef
  have hpos_n : 2 ^ a * 3 ^ b * m ≠ 0 := hn.2.ne'
  have hprod_n : (∑ d ∈ (2 ^ a * 3 ^ b * m).divisors,
      if Nat.Coprime d (2 ^ a * 3 ^ b * m / d) then d else 0) = 2 * (2 ^ a * 3 ^ b * m) :=
    OMA.R_Erdos1052_erdos_1052_R4.usig_of_perfect hn
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by norm_num)
  have hcop_2m : Nat.Coprime m 2 := hcop.coprime_dvd_right (by norm_num : 2 ∣ 6)
  have hcop_3m : Nat.Coprime m 3 := hcop.coprime_dvd_right (by norm_num : 3 ∣ 6)
  have hcop_23m : Nat.Coprime (2 ^ a * 3 ^ b) m :=
    (hcop_2m.symm.pow_left a).mul_left (hcop_3m.symm.pow_left b)
  rw [OMA.R_Erdos1052_erdos_1052_R4.usig_mul_of_coprime hcop_23m,
    OMA.R_Erdos1052_erdos_1052_R4.usig_mul_of_coprime hcop23,
    OMA.R_Erdos1052_erdos_1052_R4.usig_prime_pow Nat.prime_two (by omega),
    OMA.R_Erdos1052_erdos_1052_R4.usig_prime_pow Nat.prime_three (by omega),
    OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hm.ne'] at hprod_n
  have hS_eq : (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = S :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm _ _)
  rw [hS_eq] at hprod_n
  have hS_le : S ≤ 2 * m := by
    have h1 : 2 ^ a * 3 ^ b * S ≤ (1 + 2 ^ a) * (1 + 3 ^ b) * S := by
      apply Nat.mul_le_mul_right S
      exact Nat.mul_le_mul (by omega) (by omega)
    rw [hprod_n] at h1
    have hpos23 : 0 < 2 ^ a * 3 ^ b := by positivity
    have h2 : 2 ^ a * 3 ^ b * S ≤ 2 ^ a * 3 ^ b * (2 * m) := by linarith
    exact Nat.le_of_mul_le_mul_left h2 hpos23
  have hdiff : (2 * m - S) * (2 ^ a * 3 ^ b) = (2 ^ a + 3 ^ b + 1) * S := by
    have hsub : (2 * m - S) * (2 ^ a * 3 ^ b) + S * (2 ^ a * 3 ^ b) = 2 * m * (2 ^ a * 3 ^ b) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hS_le]
    nlinarith
  have hpow2 : 4 * D + 4 < 2 ^ a := by
    have h1 : 2 ^ (4 * D + 4) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have h2 : 4 * D + 4 < 2 ^ (4 * D + 4) := Nat.lt_two_pow_self
    omega
  have hpow3 : 4 * D + 4 < 3 ^ b := by
    have h1 : 2 ^ (4 * D + 4) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have h2 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
    have h3 : 4 * D + 4 < 2 ^ (4 * D + 4) := Nat.lt_two_pow_self
    omega
  have hmain : 2 * D * (2 ^ a + 3 ^ b + 1) < 2 ^ a * 3 ^ b := by
    have ha1 : (4 * D + 2) * 2 ^ a < 3 ^ b * 2 ^ a := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have hb1 : (4 * D + 2) * 3 ^ b < 2 ^ a * 3 ^ b := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have h2pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
    have h3pos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
    nlinarith
  have hfinal : D * (2 * m - S) * (2 ^ a * 3 ^ b) < m * (2 ^ a * 3 ^ b) := by
    calc D * (2 * m - S) * (2 ^ a * 3 ^ b)
        = D * ((2 * m - S) * (2 ^ a * 3 ^ b)) := by ring
      _ = D * ((2 ^ a + 3 ^ b + 1) * S) := by rw [hdiff]
      _ ≤ D * ((2 ^ a + 3 ^ b + 1) * (2 * m)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ hS_le)
      _ = (2 * D * (2 ^ a + 3 ^ b + 1)) * m := by ring
      _ < (2 ^ a * 3 ^ b) * m := Nat.mul_lt_mul_of_pos_right hmain hm
      _ = m * (2 ^ a * 3 ^ b) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfinal
