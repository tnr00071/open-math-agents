import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! An odd prime dividing `1 + x ^ 2` is congruent to `1` modulo `4`. -/

-- Step Erdos1052.erdos_1052.R4.H1.R1.H3.R1.H1.R1.H1.R1.H3
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro n x
  dsimp only
  intro hgcd
  set s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd s (1 + x ^ 2) ≠ 1)
  have hps : p ∣ s := hpgcd.trans (Nat.gcd_dvd_left s (1 + x ^ 2))
  have hpx : p ∣ 1 + x ^ 2 := hpgcd.trans (Nat.gcd_dvd_right s (1 + x ^ 2))
  have hp2 : p ≠ 2 := by
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hps
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq2 : q ≠ 2 := (Finset.mem_filter.mp hq).2.1
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    exact hpeq ▸ hq2
  have hp_mod4 : p % 4 = 1 := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(x : ZMod p), ?_⟩
      have h0 : ((1 + x ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
      push_cast at h0
      have hx2 : (x : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
      rw [← sq, hx2]
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨(x : ZMod p), by
      have h0 : ((1 + x ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
      push_cast at h0
      have hx2 : (x : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
      simpa [sq] using hx2.symm⟩
    have hodd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
    omega
  exact ⟨p, hp, hp_mod4, hps, hpx⟩
