import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Odd-prime valuation budget combining the factor supplied by `2` with distinct odd sources in `T`. -/

-- Step Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n r hn hr hr2 T hT h2T hTdvd
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n := by
    have h1 := OMA.R_Erdos1052_erdos_1052_R4.usig_of_perfect hn
    have h2 := OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hn.2.ne'
    rw [← h2, h1]
  have hval : ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization r = n.factorization r := by
    have h := congrArg (fun m => m.factorization r) hprod
    rw [Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)),
      zero_add] at h
    exact h
  have hT_le : T.card ≤ ∑ q ∈ T, (1 + q ^ n.factorization q).factorization r := by
    calc T.card = ∑ _q ∈ T, 1 := by simp
      _ ≤ ∑ q ∈ T, (1 + q ^ n.factorization q).factorization r := by
          apply Finset.sum_le_sum
          intro q hq
          exact hr.factorization_pos_of_dvd (by positivity) (hTdvd q hq)
  by_cases h2n : 2 ∈ n.primeFactors
  · have hsub : insert 2 T ⊆ n.primeFactors := Finset.insert_subset h2n hT
    have hsum := Finset.sum_le_sum_of_subset (f := fun q => (1 + q ^ n.factorization q).factorization r) hsub
    rw [Finset.sum_insert h2T, hval] at hsum
    omega
  · have h2fac0 : n.factorization 2 = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact h2n
    have h120 : (1 + 2 ^ n.factorization 2).factorization r = 0 := by
      rw [h2fac0, pow_zero]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))
    have hsum := Finset.sum_le_sum_of_subset (f := fun q => (1 + q ^ n.factorization q).factorization r) hT
    rw [hval] at hsum
    omega
