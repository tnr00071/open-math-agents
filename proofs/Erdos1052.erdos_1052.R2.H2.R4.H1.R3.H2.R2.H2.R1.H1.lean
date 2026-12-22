import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R3.H2.R2.H2.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H2R4H1R3H2R2H2R1H1

private lemma not_dvd_succ_of_max {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hle : q ≤ p) : ¬ p ∣ 1 + q := by
  intro hd
  have h2q : 2 ∣ 1 + q := even_iff_two_dvd.mp (by rw [Nat.add_comm]; exact (hq.odd_of_ne_two (by omega)).add_one)
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2p : 2 * p ∣ 1 + q := hcop.mul_dvd_of_dvd_of_dvd h2q hd
  have := Nat.le_of_dvd (by omega) h2p
  omega

private lemma foldl_invariant (Q x e : ℕ) (hQ : 0 < Q) :
    ∀ (L : List ℕ) (m : ℕ) (n : ℕ) (T : Finset ℕ),
      L = (List.range m).reverse →
      0 < n →
      (∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x) →
      (∀ p ∈ T, p < m) →
      n * (∏ p ∈ T, (1 + p)) = Q * 2 ^ e * ∏ p ∈ T, p →
      L.foldl (fun (n p : ℕ) =>
        if Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p
        then n / p * (1 + p) else n) n = Q * 2 ^ e := by
  intro L m
  induction m generalizing L with
  | zero =>
    intro n T hL _ _ hlt heq
    subst hL
    have hT : T = ∅ := Finset.eq_empty_of_forall_notMem (fun p hp => by have := hlt p hp; omega)
    subst hT
    simpa using heq
  | succ k ih =>
    intro n T hL hn hT hlt heq
    have hrev : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
      rw [List.range_succ, List.reverse_append]; rfl
    rw [hL, hrev, List.foldl_cons]
    have hTpos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (hT q hq).1.pos)
    have hT1pos : 0 < ∏ q ∈ T, (1 + q) := Finset.prod_pos (fun q _ => by omega)
    have hRpos : 0 < Q * 2 ^ e * ∏ q ∈ T, q := by positivity
    by_cases hkT : k ∈ T
    · obtain ⟨hkp, hk3, hkx⟩ := hT k hkT
      -- k is strictly greater than all other elements of T, so k does not divide any 1 + q for q in T
      have hnd1 : ¬ k ∣ ∏ q ∈ T, (1 + q) := by
        intro hd
        obtain ⟨q, hqT, hkq⟩ := (Prime.dvd_finsetProd_iff hkp.prime _).mp hd
        have hqle : q ≤ k := by have := hlt q hqT; omega
        exact not_dvd_succ_of_max hkp hk3 (hT q hqT).1 (hT q hqT).2.1 hqle hkq
      have hval : (n * ∏ q ∈ T, (1 + q)).factorization k = (Q * 2 ^ e * ∏ q ∈ T, q).factorization k := by
        rw [heq]
      have h2e0 : (2 ^ e).factorization k = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hkp Nat.prime_two).mp (hkp.dvd_of_dvd_pow h); omega)
      rw [Nat.factorization_mul hn.ne' hT1pos.ne', Nat.factorization_mul (by positivity) hTpos.ne',
        Nat.factorization_mul hQ.ne' (by positivity), Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero, h2e0, add_zero,
        Nat.factorization_prod (fun q hq => (hT q hq).1.ne_zero), Finsupp.finsetSum_apply] at hval
      have hsum : (∑ q ∈ T, q.factorization k) = 1 := by
        rw [Finset.sum_eq_single k]
        · rw [hkp.factorization, Finsupp.single_eq_same]
        · intro q hq hne; rw [(hT q hq).1.factorization, Finsupp.single_eq_of_ne hne.symm]
        · intro hnot; exact absurd hkT hnot
      rw [hsum] at hval
      have hcond : Nat.Prime k ∧ 3 ≤ k ∧ ¬ k ∣ x ∧ Q.factorization k < n.factorization k :=
        ⟨hkp, hk3, hkx, by omega⟩
      rw [if_pos hcond]
      have hk_dvd : k ∣ n := (hkp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
      set n' := n / k * (1 + k)
      have hn' : 0 < n' := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn hk_dvd) hkp.pos) (by omega)
      have heq' : n' * (∏ q ∈ T.erase k, (1 + q)) = Q * 2 ^ e * ∏ q ∈ T.erase k, q := by
        have hmul : k * (n / k) = n := Nat.mul_div_cancel' hk_dvd
        have hs1 := Finset.mul_prod_erase T (fun q => 1 + q) hkT
        have hs2 := Finset.mul_prod_erase T (fun q => q) hkT
        apply Nat.eq_of_mul_eq_mul_left hkp.pos
        calc k * (n' * ∏ q ∈ T.erase k, (1 + q))
            = (k * (n / k)) * ((1 + k) * ∏ q ∈ T.erase k, (1 + q)) := by dsimp only [n']; ring
          _ = n * ∏ q ∈ T, (1 + q) := by rw [hmul, hs1]
          _ = Q * 2 ^ e * ∏ q ∈ T, q := heq
          _ = Q * 2 ^ e * (k * ∏ q ∈ T.erase k, q) := by rw [hs2]
          _ = k * (Q * 2 ^ e * ∏ q ∈ T.erase k, q) := by ring
      exact ih (List.range k).reverse n' (T.erase k) rfl hn'
        (fun q hq => hT q (Finset.mem_of_mem_erase hq))
        (fun q hq => by
          obtain ⟨hne, hqT⟩ := Finset.mem_erase.mp hq
          have := hlt q hqT; omega)
        heq'
    · -- k not in T: show Q.factorization k < n.factorization k is impossible when k.Prime and 3 <= k
      have hcond_false : ¬ (Nat.Prime k ∧ 3 ≤ k ∧ ¬ k ∣ x ∧ Q.factorization k < n.factorization k) := by
        rintro ⟨hkp, hk3, -, hltfac⟩
        have hval : (n * ∏ q ∈ T, (1 + q)).factorization k = (Q * 2 ^ e * ∏ q ∈ T, q).factorization k := by
          rw [heq]
        have h2e0 : (2 ^ e).factorization k = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => by
            have := (Nat.prime_dvd_prime_iff_eq hkp Nat.prime_two).mp (hkp.dvd_of_dvd_pow h); omega)
        rw [Nat.factorization_mul hn.ne' hT1pos.ne', Nat.factorization_mul (by positivity) hTpos.ne',
          Nat.factorization_mul hQ.ne' (by positivity), Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
          h2e0, add_zero, Nat.factorization_prod (fun q hq => (hT q hq).1.ne_zero), Finsupp.finsetSum_apply] at hval
        have hsum0 : (∑ q ∈ T, q.factorization k) = 0 := Finset.sum_eq_zero (fun q hq => by
          have hne : k ≠ q := fun h => hkT (h ▸ hq)
          rw [(hT q hq).1.factorization, Finsupp.single_eq_of_ne hne])
        rw [hsum0, add_zero] at hval
        omega
      rw [if_neg hcond_false]
      exact ih (List.range k).reverse n T rfl hn hT
        (fun q hq => by
          have hne : q ≠ k := fun h => hkT (h ▸ hq)
          have := hlt q hq; omega)
        heq

end OMA.P_R2H2R4H1R3H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1.H1 := by
  intro A Q x e hA hQ T hT heq
  have hlt : ∀ p ∈ T, p < A + 1 := by
    by_cases hne : T.Nonempty
    · set q := T.max' hne
      have hqT : q ∈ T := Finset.max'_mem T hne
      obtain ⟨hqp, hq3, -⟩ := hT q hqT
      have hnd1 : ¬ q ∣ ∏ r ∈ T, (1 + r) := by
        intro hd
        obtain ⟨r, hrT, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
        exact OMA.P_R2H2R4H1R3H2R2H2R1H1.not_dvd_succ_of_max hqp hq3 (hT r hrT).1 (hT r hrT).2.1
          (Finset.le_max' T r hrT) hqr
      have hq_dvd_A : q ∣ A := by
        have h1 : q ∣ A * ∏ r ∈ T, (1 + r) := by
          rw [heq]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hqT) _
        exact (hqp.dvd_mul.mp h1).resolve_right hnd1
      have hqleA : q ≤ A := Nat.le_of_dvd hA hq_dvd_A
      intro p hp
      have := Finset.le_max' T p hp
      omega
    · intro p hp
      exact absurd ⟨p, hp⟩ hne
  exact OMA.P_R2H2R4H1R3H2R2H2R1H1.foldl_invariant Q x e hQ (List.range (A + 1)).reverse (A + 1) A T rfl hA hT hlt heq
