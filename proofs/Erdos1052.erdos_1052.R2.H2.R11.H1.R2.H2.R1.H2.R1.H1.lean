import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R2.H2.R1.H2.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H2R11H1R2H2R1H2R1H1

private lemma step_induction (E : Finset ℕ) (D : ℕ) (hD : 0 < D)
    (hD3 : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 3) :
    ∀ (n : ℕ) (T : Finset ℕ) (A : ℕ), T.card = n → 0 < A →
      (∀ q ∈ T, q.Prime ∧ 3 < q ∧ q ∉ E) →
      A * (∏ q ∈ T, (q + 1)) = D * ∏ q ∈ T, q →
      Relation.ReflTransGen (fun x y : ℕ => ∃ q : ℕ, q.Prime ∧ q ∉ E ∧ q ∣ x ∧ ¬ q ^ 2 ∣ x ∧
        (∀ p : ℕ, p.Prime → p ∣ x → p ≤ q) ∧ y = x / q * (q + 1)) A D := by
  intro n
  induction n with
  | zero =>
    intro T A hcard _ _ heq
    have hT : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT
    simp only [Finset.prod_empty, mul_one] at heq
    rw [heq]
  | succ k ih =>
    intro T A hcard hA hT heq
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    set q := T.max' hne with hq_def
    have hqT : q ∈ T := Finset.max'_mem T hne
    have hq_max : ∀ r ∈ T, r ≤ q := fun r hr => Finset.le_max' T r hr
    obtain ⟨hqp, hq3, hqE⟩ := hT q hqT
    have hq_nd_D : ¬ q ∣ D := fun hd => by have := hD3 q hqp hd; omega
    have hq_nd_prod1 : ¬ q ∣ ∏ r ∈ T, (r + 1) := by
      intro hd
      obtain ⟨r, hrT, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
      have hrp := (hT r hrT).1
      have hr3 := (hT r hrT).2.1
      have h2r : 2 ∣ r + 1 := even_iff_two_dvd.mp ((hrp.odd_of_ne_two (by omega)).add_one)
      have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr (by omega)
      have h2q : 2 * q ∣ r + 1 := hcop.mul_dvd_of_dvd_of_dvd h2r hqr
      have hle : 2 * q ≤ r + 1 := Nat.le_of_dvd (by omega) h2q
      have hrm := hq_max r hrT
      omega
    have hq_dvd_A : q ∣ A := by
      have h1 : q ∣ A * ∏ r ∈ T, (r + 1) := by
        rw [heq]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hqT) D
      exact (hqp.dvd_mul.mp h1).resolve_right hq_nd_prod1
    have hq2_nd_A : ¬ q ^ 2 ∣ A := by
      intro hq2
      have h1 : q ^ 2 ∣ D * ∏ r ∈ T, r := by
        rw [← heq]
        exact dvd_mul_of_dvd_left hq2 _
      rw [← Finset.mul_prod_erase T (fun r => r) hqT, ← mul_assoc, pow_two] at h1
      have h2 : q ∣ D * ∏ r ∈ T.erase q, r := by
        have h1' : q * q ∣ q * (D * ∏ r ∈ T.erase q, r) := by
          simpa only [mul_assoc, mul_left_comm] using h1
        exact Nat.dvd_of_mul_dvd_mul_left hqp.pos h1'
      rcases hqp.dvd_mul.mp h2 with hD' | hP'
      · exact hq_nd_D hD'
      · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hP'
        obtain ⟨hne', hrT⟩ := Finset.mem_erase.mp hr
        exact hne' ((Nat.prime_dvd_prime_iff_eq hqp (hT r hrT).1).mp hqr).symm
    have hq_top : ∀ p : ℕ, p.Prime → p ∣ A → p ≤ q := by
      intro p hpp hpA
      have h1 : p ∣ D * ∏ r ∈ T, r := by
        rw [← heq]
        exact dvd_mul_of_dvd_left hpA _
      rcases hpp.dvd_mul.mp h1 with hD' | hP'
      · have := hD3 p hpp hD'; omega
      · obtain ⟨r, hrT, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hP'
        have heq_pr := (Nat.prime_dvd_prime_iff_eq hpp (hT r hrT).1).mp hpr
        rw [heq_pr]
        exact hq_max r hrT
    set A' := A / q * (q + 1)
    have hA'_pos : 0 < A' := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hA hq_dvd_A) hqp.pos) (by omega)
    have heq' : A' * (∏ r ∈ T.erase q, (r + 1)) = D * ∏ r ∈ T.erase q, r := by
      have hmul : q * (A / q) = A := Nat.mul_div_cancel' hq_dvd_A
      have hs1 := Finset.mul_prod_erase T (fun r => r + 1) hqT
      have hs2 := Finset.mul_prod_erase T (fun r => r) hqT
      apply Nat.eq_of_mul_eq_mul_left hqp.pos
      calc q * (A' * ∏ r ∈ T.erase q, (r + 1))
          = (q * (A / q)) * ((q + 1) * ∏ r ∈ T.erase q, (r + 1)) := by dsimp only [A']; ring
        _ = A * ∏ r ∈ T, (r + 1) := by rw [hmul, hs1]
        _ = D * ∏ r ∈ T, r := heq
        _ = D * (q * ∏ r ∈ T.erase q, r) := by rw [hs2]
        _ = q * (D * ∏ r ∈ T.erase q, r) := by ring
    have hstep : ∃ q' : ℕ, q'.Prime ∧ q' ∉ E ∧ q' ∣ A ∧ ¬ q' ^ 2 ∣ A ∧
        (∀ p : ℕ, p.Prime → p ∣ A → p ≤ q') ∧ A' = A / q' * (q' + 1) :=
      ⟨q, hqp, hqE, hq_dvd_A, hq2_nd_A, hq_top, rfl⟩
    have hcard' : (T.erase q).card = k := by
      rw [Finset.card_erase_of_mem hqT, hcard]; omega
    exact Relation.ReflTransGen.head hstep (ih (T.erase q) A' hcard' hA'_pos
      (fun r hr => hT r (Finset.mem_of_mem_erase hr)) heq')

end OMA.P_R2H2R11H1R2H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1_H2_R1.H1 := by
  intro E T A D hA hD hD3 hT heq
  exact OMA.P_R2H2R11H1R2H2R1H2R1H1.step_induction E D hD hD3 T.card T A rfl hA hT heq
