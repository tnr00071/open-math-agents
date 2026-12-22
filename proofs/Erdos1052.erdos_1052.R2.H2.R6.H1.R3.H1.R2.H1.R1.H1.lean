import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R6.H1.R3.H1.R2.H1.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H2R6H1R3H1R2H1R1H1

private lemma sum_factorization_le {c b : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hS : ∀ p ∈ S, p.Prime) (hdvd : (∏ p ∈ S, (1 + p)) ∣ 2 ^ b * c * ∏ p ∈ S, p)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    (S.filter (fun p => r ∣ 1 + p)).card ≤ c.factorization r + 1 := by
  classical
  have hL : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hP : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have hR : 2 ^ b * c * ∏ p ∈ S, p ≠ 0 := by positivity
  have hv := (Nat.factorization_le_iff_dvd hL hR).mpr hdvd r
  rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) hP, Nat.factorization_mul (by positivity) hc.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))),
    zero_add, Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finsupp.finsetSum_apply] at hv
  have hcard_le : (S.filter (fun p => r ∣ 1 + p)).card ≤ ∑ p ∈ S, (1 + p).factorization r := by
    calc (S.filter (fun p => r ∣ 1 + p)).card
        = ∑ _p ∈ S.filter (fun p => r ∣ 1 + p), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => r ∣ 1 + p), (1 + p).factorization r := by
          apply Finset.sum_le_sum
          intro p hp
          exact hr.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ S, (1 + p).factorization r :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hP_le : (∑ p ∈ S, p.factorization r) ≤ 1 := by
    by_cases hrS : r ∈ S
    · rw [Finset.sum_eq_single r]
      · rw [hr.factorization, Finsupp.single_eq_same]
      · intro p hp hne
        rw [(hS p hp).factorization, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd hrS hnot
    · rw [Finset.sum_eq_zero]
      · omega
      · intro p hp
        have hne : r ≠ p := fun h => hrS (h ▸ hp)
        rw [(hS p hp).factorization, Finsupp.single_eq_of_ne hne]
  omega

private lemma sum_fac_le_self (c : ℕ) (hc : 0 < c) :
    (∑ r ∈ c.primeFactors, c.factorization r) ≤ c := by
  have h1 : ∀ r ∈ c.primeFactors, c.factorization r ≤ r ^ c.factorization r := fun r hr => by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h2 : c.factorization r < 2 ^ c.factorization r := Nat.lt_two_pow_self
    have h3 : 2 ^ c.factorization r ≤ r ^ c.factorization r := Nat.pow_le_pow_left hrp.two_le _
    omega
  have hprod : ∏ r ∈ c.primeFactors, r ^ c.factorization r = c := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hc.ne'
  -- Stronger: sum_{r in F} a_r <= prod_{r in F} a_r when all a_r >= 2!
  have hgen : ∀ (F : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ F, 2 ≤ f x) → (∑ x ∈ F, f x) ≤ ∏ x ∈ F, f x := by
    intro F f hf
    induction F using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      have hfa := hf a (Finset.mem_cons_self a s)
      have hs := ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
      by_cases hse : s = ∅
      · subst hse; simp
      · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hse
        have hfb := hf b (Finset.mem_cons_of_mem hb)
        have hsp : 2 ≤ ∏ x ∈ s, f x := by
          rw [← Finset.mul_prod_erase s f hb]
          have h1 : 1 ≤ ∏ x ∈ s.erase b, f x :=
            Finset.one_le_prod' (fun x hx => by have := hf x (Finset.mem_cons_of_mem (Finset.mem_of_mem_erase hx)); omega)
          nlinarith
        nlinarith
  calc (∑ r ∈ c.primeFactors, c.factorization r)
      ≤ ∑ r ∈ c.primeFactors, r ^ c.factorization r := Finset.sum_le_sum h1
    _ ≤ ∏ r ∈ c.primeFactors, r ^ c.factorization r := hgen _ _ (fun r hr => by
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hpos : 1 ≤ c.factorization r :=
          hrp.factorization_pos_of_dvd hc.ne' (Nat.dvd_of_mem_primeFactors hr)
        calc 2 ≤ r := hrp.two_le
          _ = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ c.factorization r := Nat.pow_le_pow_right hrp.pos hpos)
    _ = c := hprod

private lemma remove_bad_primes {S : Finset ℕ} (R : Finset ℕ)
    (hcap : ∀ r ∈ R, (S.filter (fun p => r ∣ 1 + p)).card ≤ 1 + (fun _ => 0) r) : True := trivial

private lemma shrink_for_primes {S : Finset ℕ} (R : Finset ℕ) (cap : ℕ → ℕ)
    (hcap : ∀ r ∈ R, (S.filter (fun p => r ∣ 1 + p)).card ≤ cap r + 1) :
    ∃ T ⊆ S, S.card ≤ T.card + ∑ r ∈ R, cap r ∧
      ∀ r ∈ R, (T.filter (fun p => r ∣ 1 + p)).card ≤ 1 := by
  classical
  induction R using Finset.cons_induction with
  | empty =>
    exact ⟨S, Finset.Subset.refl _, by simp, by simp⟩
  | cons r s hrs ih =>
    obtain ⟨T0, hT0sub, hT0card, hT0ok⟩ := ih (fun x hx => hcap x (Finset.mem_cons_of_mem hx))
    set A := T0.filter (fun p => r ∣ 1 + p)
    have hA_le : A.card ≤ cap r + 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hT0sub)).trans (hcap r (Finset.mem_cons_self r s))
    by_cases hA1 : A.card ≤ 1
    · refine ⟨T0, hT0sub, ?_, ?_⟩
      · rw [Finset.sum_cons]; omega
      · intro x hx
        rcases Finset.mem_cons.mp hx with rfl | hxs
        · exact hA1
        · exact hT0ok x hxs
    · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p0, hp0A⟩ := hAne
      set D := A.erase p0
      set T1 := T0 \ D
      have hDsub : D ⊆ T0 := (Finset.erase_subset p0 A).trans (Finset.filter_subset _ _)
      have hDcard : D.card ≤ cap r := by rw [Finset.card_erase_of_mem hp0A]; omega
      have hT1sub : T1 ⊆ S := Finset.sdiff_subset.trans hT0sub
      have hT1card : S.card ≤ T1.card + ∑ x ∈ Finset.cons r s hrs, cap x := by
        rw [Finset.sum_cons, Finset.card_sdiff, Finset.inter_eq_left.mpr hDsub]
        have : D.card ≤ T0.card := Finset.card_le_card hDsub
        omega
      refine ⟨T1, hT1sub, hT1card, ?_⟩
      intro x hx
      rcases Finset.mem_cons.mp hx with rfl | hxs
      · have hfilt : T1.filter (fun p => x ∣ 1 + p) ⊆ {p0} := by
          intro p hp
          obtain ⟨hpT1, hpr⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpT0, hpND⟩ := Finset.mem_sdiff.mp hpT1
          have hpA : p ∈ A := Finset.mem_filter.mpr ⟨hpT0, hpr⟩
          by_contra hne
          rw [Finset.mem_singleton] at hne
          exact hpND (Finset.mem_erase.mpr ⟨hne, hpA⟩)
        exact (Finset.card_le_card hfilt).trans (by simp)
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hT0ok x hxs)

end OMA.P_R2H2R6H1R3H1R2H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1.H1 := by
  intro c b S hc hS hdvd
  classical
  set R := c.primeFactors.erase 2
  have hcap : ∀ r ∈ R, (S.filter (fun p => r ∣ 1 + p)).card ≤ c.factorization r + 1 := by
    intro r hr
    obtain ⟨hr2, hrpf⟩ := Finset.mem_erase.mp hr
    exact OMA.P_R2H2R6H1R3H1R2H1R1H1.sum_factorization_le hc hS hdvd
      (Nat.prime_of_mem_primeFactors hrpf) hr2
  obtain ⟨T, hTsub, hTcard, hTok⟩ :=
    OMA.P_R2H2R6H1R3H1R2H1R1H1.shrink_for_primes R (fun r => c.factorization r) hcap
  have hsum_le : (∑ r ∈ R, c.factorization r) ≤ c :=
    (Finset.sum_le_sum_of_subset (Finset.erase_subset 2 _)).trans
      (OMA.P_R2H2R6H1R3H1R2H1R1H1.sum_fac_le_self c hc)
  refine ⟨T, hTsub, by omega, ?_⟩
  intro p hp q hq hpq r hr hpr hqr
  by_contra hr2
  have hpair_sub : ({p, q} : Finset ℕ) ⊆ T.filter (fun x => r ∣ 1 + x) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp, hpr⟩
    · exact Finset.mem_filter.mpr ⟨hq, hqr⟩
  have hcard2 : 2 ≤ (T.filter (fun x => r ∣ 1 + x)).card := by
    calc 2 = ({p, q} : Finset ℕ).card := (Finset.card_pair hpq).symm
      _ ≤ (T.filter (fun x => r ∣ 1 + x)).card := Finset.card_le_card hpair_sub
  by_cases hrc : r ∣ c
  · have hrR : r ∈ R := Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrc, hc.ne'⟩⟩
    have := hTok r hrR
    omega
  · have hle := OMA.P_R2H2R6H1R3H1R2H1R1H1.sum_factorization_le hc hS hdvd hr hr2
    rw [Nat.factorization_eq_zero_of_not_dvd hrc, zero_add] at hle
    have hleT : (T.filter (fun x => r ∣ 1 + x)).card ≤ (S.filter (fun x => r ∣ 1 + x)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hTsub)
    omega
