import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2_H2_R1
import Mathlib

/-! Cumulative prime-expansion bound for `Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2.R2.H2.R1.H1`. -/

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2.R2.H2.R1.H1
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2_H2_R1.H1 := by
  intro x e m hx hm heq d
  dsimp only
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
  have hP_pos : 0 < ∏ p ∈ m.primeFactors, (1 + p) ^ m.factorization p :=
    Finset.prod_pos (fun p _ => by positivity)
  set S := (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)
  set expand : (ℕ → ℕ) → (ℕ → ℕ) := fun v r =>
    x.factorization r + ∑ p ∈ S, v p * (1 + p).factorization r
  have hfac_eq : ∀ r : ℕ,
      x.factorization r + ∑ p ∈ m.primeFactors, m.factorization p * (1 + p).factorization r =
      (2 ^ e * m).factorization r := by
    intro r
    rw [← heq, Nat.factorization_mul hx.ne' hP_pos.ne', Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  induction d with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact ⟨Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    set v := expand^[d] (fun _ => 0)
    have hstep : ∀ r : ℕ, expand v r ≤ (2 ^ e * m).factorization r := by
      intro r
      rw [← hfac_eq r]
      dsimp only [expand]
      apply Nat.add_le_add_left
      calc ∑ p ∈ S, v p * (1 + p).factorization r
          ≤ ∑ p ∈ S, m.factorization p * (1 + p).factorization r := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hp_prime, hp2⟩ := (Finset.mem_filter.mp hp).2
            exact Nat.mul_le_mul_right _ (ih.2 p hp_prime (by omega))
        _ ≤ ∑ p ∈ S ∪ m.primeFactors, m.factorization p * (1 + p).factorization r :=
            Finset.sum_le_sum_of_subset Finset.subset_union_left
        _ = ∑ p ∈ m.primeFactors, m.factorization p * (1 + p).factorization r := by
            symm
            apply Finset.sum_subset Finset.subset_union_right
            intro p _ hpm
            have h0 : m.factorization p = 0 := by
              rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
              exact hpm
            rw [h0, zero_mul]
    constructor
    · have h2 := hstep 2
      have hm2 : m.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨k, rfl⟩ := hm; omega)
      rw [Nat.factorization_mul (by positivity) hm_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.prime_two.factorization, Finsupp.single_eq_same, mul_one, hm2, add_zero] at h2
      exact h2
    · intro r hr hr2
      have hr_le := hstep r
      have h2e0 : (2 ^ e).factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
          omega)
      rw [Nat.factorization_mul (by positivity) hm_pos.ne', Finsupp.add_apply, h2e0, zero_add] at hr_le
      exact hr_le
