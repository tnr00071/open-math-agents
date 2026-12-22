import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1
import Mathlib

/-! A closed prime set containing `2` captures every prime factor of a unitary perfect number. -/

-- Step Erdos1052.erdos_1052.R1.H2.R5.H2.R2.H2.R2.H2.R1.H3
-- Credit: @tnr00071

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1.H3 := by
  classical
  intro n hn S h2S hclosed
  have h1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  have h2 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne'
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n := by
    rw [← h2, h1.2]
  -- First show 2 ∈ n.primeFactors
  have h2n : 2 ∈ n.primeFactors := by
    by_contra h2not
    have hodd_all : ∀ q ∈ n.primeFactors, q ≠ 2 := fun q hq heq => h2not (heq ▸ hq)
    have hcard_lt2 : n.primeFactors.card < 2 := by
      by_contra hge2
      push_neg at hge2
      obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp (show 1 < n.primeFactors.card by omega)
      have h2_1 : 2 ∣ 1 + p1 ^ n.factorization p1 :=
        even_iff_two_dvd.mp (by
          rw [Nat.add_comm]
          exact ((Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two (hodd_all p1 hp1)).pow.add_one)
      have h2_2 : 2 ∣ 1 + p2 ^ n.factorization p2 :=
        even_iff_two_dvd.mp (by
          rw [Nat.add_comm]
          exact ((Nat.prime_of_mem_primeFactors hp2).odd_of_ne_two (hodd_all p2 hp2)).pow.add_one)
      have hsub : ({p1, p2} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h4_prod : 4 ∣ 2 * n := by
        rw [← hprod]
        have hpair : 2 * 2 ∣ (1 + p1 ^ n.factorization p1) * (1 + p2 ^ n.factorization p2) :=
          mul_dvd_mul h2_1 h2_2
        have hfin := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
        rw [Finset.prod_pair hne] at hfin
        exact hpair.trans hfin
      have h2_dvd_n : 2 ∣ n := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (show 2 * 2 ∣ 2 * n from h4_prod)
      exact h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_n, hn.2.ne'⟩)
    have hprod_n : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hn.2.ne'
    interval_cases hcard : n.primeFactors.card
    · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      have hn1 : n = 1 := by
        rw [hempty, Finset.prod_empty] at hprod_n
        exact hprod_n.symm
      rw [hempty, Finset.prod_empty, hn1] at hprod
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
      have hn_eq : n = p ^ n.factorization p := by
        rw [hp_eq, Finset.prod_singleton] at hprod_n
        exact hprod_n.symm
      rw [hp_eq, Finset.prod_singleton] at hprod
      rw [← hn_eq] at hprod
      have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpe : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
      have hn_ge2 : 2 ≤ n := by
        rw [hn_eq]
        calc 2 ≤ p := hpp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos hpe
      omega
  -- Now prove n.primeFactors ⊆ S by contradiction
  by_contra hnot
  set A := n.primeFactors ∩ S
  set T := n.primeFactors \ S
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hTe
    exact hnot (Finset.sdiff_eq_empty_iff_subset.mp hTe)
  have hdisj : Disjoint A T := Finset.disjoint_left.mpr (fun q hqA hqT =>
    (Finset.mem_sdiff.mp hqT).2 (Finset.mem_inter.mp hqA).2)
  have hunion : A ∪ T = n.primeFactors := by
    ext q; simp only [A, T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  set nA := ∏ q ∈ A, q ^ n.factorization q
  set nT := ∏ q ∈ T, q ^ n.factorization q
  set uA := ∏ q ∈ A, (1 + q ^ n.factorization q)
  set uT := ∏ q ∈ T, (1 + q ^ n.factorization q)
  have hn_split : nA * nT = n := by
    dsimp only [nA, nT]
    rw [← Finset.prod_union hdisj, hunion]
    exact Nat.factorization_prod_pow_eq_self hn.2.ne'
  have hu_split : uA * uT = 2 * n := by
    dsimp only [uA, uT]
    rw [← Finset.prod_union hdisj, hunion]
    exact hprod
  have hnA_pos : 0 < nA := Finset.prod_pos (fun q hq => by
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1).pos; positivity)
  have hnT_pos : 0 < nT := Finset.prod_pos (fun q hq => by
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos; positivity)
  have hcop : Nat.Coprime uA nT := by
    apply Nat.coprime_of_dvd
    intro r hr hru hrn
    obtain ⟨q, hqA, hrq⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hru
    have hrS : r ∈ S := hclosed q (Finset.mem_inter.mp hqA).2
      (Nat.mem_primeFactors.mpr ⟨hr, hrq, by positivity⟩)
    obtain ⟨t, htT, hrt⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hrn
    have hrt' : r ∣ t := hr.dvd_of_dvd_pow hrt
    have hreq : r = t := (Nat.prime_dvd_prime_iff_eq hr
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp htT).1)).mp hrt'
    exact (Finset.mem_sdiff.mp htT).2 (hreq ▸ hrS)
  have hnT_dvd_uT : nT ∣ uT := by
    have h1 : nT ∣ uA * uT := by rw [hu_split, ← hn_split]; exact ⟨2 * nA, by ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hnT_lt_uT : nT < uT := by
    obtain ⟨t0, ht0⟩ := hTne
    exact Finset.prod_lt_prod (fun q hq => by
        have := (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos; positivity)
      (fun q _ => by omega) ⟨t0, ht0, by omega⟩
  have h2nT_le_uT : 2 * nT ≤ uT := by
    obtain ⟨k, hk⟩ := hnT_dvd_uT
    have hk2 : 2 ≤ k := by nlinarith
    nlinarith
  have hAne : A.Nonempty := ⟨2, Finset.mem_inter.mpr ⟨h2n, h2S⟩⟩
  have hnA_lt_uA : nA < uA := by
    obtain ⟨a0, ha0⟩ := hAne
    exact Finset.prod_lt_prod (fun q hq => by
        have := (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1).pos; positivity)
      (fun q _ => by omega) ⟨a0, ha0, by omega⟩
  nlinarith
