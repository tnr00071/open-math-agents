import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Valuation bound at 3 for `Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1`. -/

-- Step Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c a U S hcodd hS heq
  have hcpos : 0 < c := by obtain ⟨k, rfl⟩ := hcodd; omega
  have hSpos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hS1pos : 0 < ∏ p ∈ S, (1 + p) := Finset.prod_pos (fun p _ => by omega)
  have hRpos : 0 < 2 * (2 ^ a * c) * ∏ p ∈ S, p := by positivity
  have hUpos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, zero_mul] at heq
    omega
  have hval : (U * ∏ p ∈ S, (1 + p)).factorization 3 = (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 3 := by
    rw [heq]
  have h2a0 : (2 ^ a).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp (Nat.prime_three.dvd_of_dvd_pow h)
      omega)
  rw [Nat.factorization_mul hUpos.ne' hS1pos.ne', Nat.factorization_mul (by positivity) hSpos.ne',
    Nat.factorization_mul (by norm_num) (by positivity), Nat.factorization_mul (by positivity) hcpos.ne',
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), h2a0,
    zero_add, zero_add,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finsupp.finsetSum_apply] at hval
  have hcard_le : (S.filter (fun p => 3 ∣ 1 + p)).card ≤ ∑ p ∈ S, (1 + p).factorization 3 := by
    calc (S.filter (fun p => 3 ∣ 1 + p)).card
        = ∑ _p ∈ S.filter (fun p => 3 ∣ 1 + p), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => 3 ∣ 1 + p), (1 + p).factorization 3 := by
          apply Finset.sum_le_sum
          intro p hp
          exact Nat.prime_three.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ S, (1 + p).factorization 3 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hP_le : (∑ p ∈ S, p.factorization 3) ≤ 1 := by
    by_cases h3 : 3 ∈ S
    · rw [Finset.sum_eq_single 3]
      · rw [Nat.prime_three.factorization, Finsupp.single_eq_same]
      · intro p hp hne
        rw [(hS p hp).factorization, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd h3 hnot
    · rw [Finset.sum_eq_zero]
      · omega
      · intro p hp
        have hne : 3 ≠ p := fun h => h3 (h ▸ hp)
        rw [(hS p hp).factorization, Finsupp.single_eq_of_ne hne]
  omega
