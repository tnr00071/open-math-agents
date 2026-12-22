import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R7.H2.R1.H2.R2.H2.R1.H1
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2_H2_R1.H1 := by
  intro b u T hu hT heq
  dsimp only
  set F := u.primeFactors.filter (fun p => ¬ p ∣ 5 * b) with hFdef
  have hTpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hT p hp).1.pos)
  have hT1pos : 0 < ∏ p ∈ T, (1 + p) := Finset.prod_pos (fun p _ => by omega)
  have hb0 : 5 * b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at heq
    have : 0 < 4 * u * ∏ p ∈ T, (1 + p) := by positivity
    omega
  have hu_dvd : u ∣ 5 * b * ∏ p ∈ T, p := ⟨4 * ∏ p ∈ T, (1 + p), by linarith⟩
  have hFsub : F ⊆ T := by
    intro p hp
    obtain ⟨hp_pf, hnd⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp_pf
    have hpr : p ∣ 5 * b * ∏ q ∈ T, q := hpu.trans hu_dvd
    rcases hpp.dvd_mul.mp hpr with h1 | h2
    · exact absurd h1 hnd
    · obtain ⟨q, hqT, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h2
      rwa [(Nat.prime_dvd_prime_iff_eq hpp (hT q hqT).1).mp hpq]
  have hFprod_dvd : (∏ p ∈ F, p) ∣ u := by
    have hgen : ∀ G : Finset ℕ, (∀ p ∈ G, p.Prime ∧ p ∣ u) → (∏ p ∈ G, p) ∣ u := by
      intro G
      induction G using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s has ih =>
        intro hG
        rw [Finset.prod_insert has]
        obtain ⟨hap, hau⟩ := hG a (Finset.mem_insert_self a s)
        have hsu : (∏ p ∈ s, p) ∣ u := ih (fun p hp => hG p (Finset.mem_insert_of_mem hp))
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right (fun p hp =>
            (Nat.coprime_primes hap (hG p (Finset.mem_insert_of_mem hp)).1).mpr (fun h => has (h ▸ hp)))
        exact hcop.mul_dvd_of_dvd_of_dvd hau hsu
    exact hgen F (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
       Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩)
  obtain ⟨d, hd_eq⟩ := hFprod_dvd
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd_eq
    omega
  have hF_fac_one : ∀ p ∈ F, u.factorization p = 1 := by
    intro p hp
    have hp_pf := (Finset.mem_filter.mp hp).1
    have hnd := (Finset.mem_filter.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hp_pf
    have hge1 : 1 ≤ u.factorization p := hpp.factorization_pos_of_dvd hu.ne' (Nat.dvd_of_mem_primeFactors hp_pf)
    have hle1 : u.factorization p ≤ 1 := by
      have hv := (Nat.factorization_le_iff_dvd hu.ne' (mul_ne_zero hb0 hTpos.ne')).mpr hu_dvd p
      rw [Nat.factorization_mul hb0 hTpos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, zero_add,
        Nat.factorization_prod (fun q hq => (hT q hq).1.ne_zero), Finsupp.finsetSum_apply] at hv
      have hsum : (∑ q ∈ T, q.factorization p) = 1 := by
        rw [Finset.sum_eq_single p]
        · rw [hpp.factorization, Finsupp.single_eq_same]
        · intro q hq hne
          rw [(hT q hq).1.factorization, Finsupp.single_eq_of_ne hne.symm]
        · intro hnot; exact absurd (hFsub hp) hnot
      omega
    omega
  have hd_cop_T : Nat.Coprime d (∏ q ∈ T, q) := by
    refine Nat.coprime_of_dvd (fun p hpp hpd hpT => ?_)
    obtain ⟨q, hqT, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpT
    have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hT q hqT).1).mp hpq
    subst hp_eq
    have hpu : p ∣ u := hd_eq ▸ dvd_mul_of_dvd_right hpd _
    have hpF : p ∈ F := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpu, hu.ne'⟩, (hT p hqT).2⟩
    have hsq : p * p ∣ u := by
      rw [hd_eq]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem id hpF) hpd
    have hge2 : 2 ≤ u.factorization p :=
      (hpp.pow_dvd_iff_le_factorization hu.ne').mp (by simpa [pow_two] using hsq)
    have h1 := hF_fac_one p hpF
    omega
  have hd_dvd : d ∣ 5 * b := by
    have hd_mul : d ∣ 5 * b * ∏ q ∈ T, q := (hd_eq ▸ dvd_mul_left d _).trans hu_dvd
    exact hd_cop_T.dvd_of_dvd_mul_right hd_mul
  have hnot_dvd : ∀ p ∈ T \ F, ¬ p ∣ u := by
    intro p hp hpu
    obtain ⟨hpT, hpNF⟩ := Finset.mem_sdiff.mp hp
    exact hpNF (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hT p hpT).1, hpu, hu.ne'⟩, (hT p hpT).2⟩)
  have hbal : 4 * d * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T \ F, (1 + p)) = 5 * b * ∏ p ∈ T \ F, p := by
    have hFpos : 0 < ∏ p ∈ F, p := Finset.prod_pos (fun p hp => (hT p (hFsub hp)).1.pos)
    have hs1 : (∏ p ∈ T, (1 + p)) = (∏ p ∈ F, (1 + p)) * ∏ p ∈ T \ F, (1 + p) := by
      rw [mul_comm, Finset.prod_sdiff hFsub]
    have hs2 : (∏ p ∈ T, p) = (∏ p ∈ F, p) * ∏ p ∈ T \ F, p := by
      rw [mul_comm, Finset.prod_sdiff hFsub]
    rw [hd_eq, hs1, hs2] at heq
    have heq' : (∏ p ∈ F, p) * (4 * d * (∏ p ∈ F, (1 + p)) * ∏ p ∈ T \ F, (1 + p)) =
        (∏ p ∈ F, p) * (5 * b * ∏ p ∈ T \ F, p) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hFpos heq'
  refine ⟨hFsub, d, hd_dvd, by rw [hd_eq, mul_comm], hnot_dvd, hbal⟩
