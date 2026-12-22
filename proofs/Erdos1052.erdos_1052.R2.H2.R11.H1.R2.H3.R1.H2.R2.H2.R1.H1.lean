import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2_H2_R1
import Mathlib

/-! Descending prime-removal path recovery for reduced fractions `x / y`. -/

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R2.H3.R1.H2.R2.H2.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H2R11H1R2H3R1H2R2H2R1H1

private lemma not_dvd_succ_of_max {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hle : r ≤ p) : ¬ p ∣ r + 1 := by
  intro hd
  have h2r : 2 ∣ r + 1 := even_iff_two_dvd.mp ((hr.odd_of_ne_two hr2).add_one)
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have h2p : 2 * p ∣ r + 1 := hcop.mul_dvd_of_dvd_of_dvd h2r hd
  have := Nat.le_of_dvd (by omega) h2p
  have := hp.two_le
  omega

private lemma path_aux (y : ℕ) (S : Finset ℕ) (hy : 0 < y) :
    ∀ (n : ℕ) (x u : ℕ) (B : Finset ℕ),
      B.card = n →
      0 < x →
      (∀ q ∈ B, q.Prime ∧ q ≠ 2 ∧ q ∉ S) →
      (∀ q ∈ B, q < u) →
      x * (∏ q ∈ B, (q + 1)) = y * (∏ q ∈ B, q) →
      ∃ b, Relation.ReflTransGen
        (fun x z : ℕ × ℕ =>
          let q := (x.1 / Nat.gcd x.1 y).primeFactors.sup id
          2 < q ∧ q < x.2 ∧ q ∉ S ∧ q ∣ x.1 ∧ z = (x.1 / q * (q + 1), q))
        (x, u) (y, b) := by
  intro n
  induction n with
  | zero =>
    intro x u B hcard _ _ _ heq
    have hB : B = ∅ := Finset.card_eq_zero.mp hcard
    subst hB
    simp only [Finset.prod_empty, mul_one] at heq
    subst heq
    exact ⟨u, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    intro x u B hcard hx hB hu heq
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    set q := B.max' hBne
    have hqB : q ∈ B := Finset.max'_mem B hBne
    obtain ⟨hqp, hq2, hqS⟩ := hB q hqB
    have hq3 : 2 < q := by have := hqp.two_le; omega
    have hqu : q < u := hu q hqB
    set g := Nat.gcd x y
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
    set x0 := x / g
    set y0 := y / g
    have hx_eq : g * x0 = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hy_eq : g * y0 = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have hx0_pos : 0 < x0 := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) hg_pos
    have hcop_xy : Nat.Coprime x0 y0 := Nat.coprime_div_gcd_div_gcd hg_pos
    have heq0 : x0 * (∏ r ∈ B, (r + 1)) = y0 * (∏ r ∈ B, r) := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (x0 * ∏ r ∈ B, (r + 1)) = (g * x0) * ∏ r ∈ B, (r + 1) := by ring
        _ = x * ∏ r ∈ B, (r + 1) := by rw [hx_eq]
        _ = y * ∏ r ∈ B, r := heq
        _ = (g * y0) * ∏ r ∈ B, r := by rw [hy_eq]
        _ = g * (y0 * ∏ r ∈ B, r) := by ring
    have hq_nd_succ : ¬ q ∣ ∏ r ∈ B, (r + 1) := by
      intro hd
      obtain ⟨r, hrB, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
      exact not_dvd_succ_of_max hqp hq2 (hB r hrB).1 (hB r hrB).2.1 (Finset.le_max' B r hrB) hqr
    have hq_dvd_x0 : q ∣ x0 := by
      have h1 : q ∣ x0 * ∏ r ∈ B, (r + 1) := by
        rw [heq0]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hqB) _
      exact (hqp.dvd_mul.mp h1).resolve_right hq_nd_succ
    have hq_dvd_x : q ∣ x := hq_dvd_x0.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y))
    have hsup_eq : x0.primeFactors.sup id = q := by
      apply le_antisymm
      · apply Finset.sup_le
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpx0 : p ∣ x0 := Nat.dvd_of_mem_primeFactors hp
        have hp_nd_y0 : ¬ p ∣ y0 := fun hpy0 =>
          hpp.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hpx0 hpy0)
        have hp_prod : p ∣ ∏ r ∈ B, r := by
          have h1 : p ∣ y0 * ∏ r ∈ B, r := by
            rw [← heq0]; exact dvd_mul_of_dvd_left hpx0 _
          exact (hpp.dvd_mul.mp h1).resolve_left hp_nd_y0
        obtain ⟨r, hrB, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hp_prod
        have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hpp (hB r hrB).1).mp hpr
        simpa only [id_eq, hpeqr] using Finset.le_max' B r hrB
      · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hqp, hq_dvd_x0, hx0_pos.ne'⟩)
    set x' := x / q * (q + 1)
    have hx'pos : 0 < x' := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hx hq_dvd_x) hqp.pos) (by omega)
    have hcard' : (B.erase q).card = n := by rw [Finset.card_erase_of_mem hqB]; omega
    have heq' : x' * (∏ r ∈ B.erase q, (r + 1)) = y * (∏ r ∈ B.erase q, r) := by
      have hmul : q * (x / q) = x := Nat.mul_div_cancel' hq_dvd_x
      have hs1 := Finset.mul_prod_erase B (fun r => r + 1) hqB
      have hs2 := Finset.mul_prod_erase B (fun r => r) hqB
      apply Nat.eq_of_mul_eq_mul_left hqp.pos
      calc q * (x' * ∏ r ∈ B.erase q, (r + 1))
          = (q * (x / q)) * ((q + 1) * ∏ r ∈ B.erase q, (r + 1)) := by dsimp only [x']; ring
        _ = x * ∏ r ∈ B, (r + 1) := by rw [hmul, hs1]
        _ = y * ∏ r ∈ B, r := heq
        _ = y * (q * ∏ r ∈ B.erase q, r) := by rw [hs2]
        _ = q * (y * ∏ r ∈ B.erase q, r) := by ring
    obtain ⟨b, hpath⟩ := ih x' q (B.erase q) hcard' hx'pos
      (fun r hr => hB r (Finset.mem_of_mem_erase hr))
      (fun r hr => by
        obtain ⟨hne, hrB⟩ := Finset.mem_erase.mp hr
        have hle := Finset.le_max' B r hrB
        omega)
      heq'
    refine ⟨b, Relation.ReflTransGen.head ?_ hpath⟩
    dsimp only
    change 2 < x0.primeFactors.sup id ∧ x0.primeFactors.sup id < u ∧
      x0.primeFactors.sup id ∉ S ∧ x0.primeFactors.sup id ∣ x ∧
      (x', q) = (x / x0.primeFactors.sup id * (x0.primeFactors.sup id + 1), x0.primeFactors.sup id)
    rw [hsup_eq]
    exact ⟨hq3, hqu, hqS, hq_dvd_x, rfl⟩

end OMA.P_R2H2R11H1R2H3R1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro x y B S hx hy hB heq
  have hu : ∀ r ∈ B, r < x + 1 := by
    by_cases hBne : B.Nonempty
    · set q := B.max' hBne
      have hqB : q ∈ B := Finset.max'_mem B hBne
      obtain ⟨hqp, hq2, -⟩ := hB q hqB
      have hnd : ¬ q ∣ ∏ r ∈ B, (r + 1) := by
        intro hd
        obtain ⟨r, hrB, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
        exact OMA.P_R2H2R11H1R2H3R1H2R2H2R1H1.not_dvd_succ_of_max hqp hq2 (hB r hrB).1 (hB r hrB).2.1
          (Finset.le_max' B r hrB) hqr
      have hq_dvd_x : q ∣ x := by
        have h1 : q ∣ x * ∏ r ∈ B, (r + 1) := by
          rw [heq]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hqB) _
        exact (hqp.dvd_mul.mp h1).resolve_right hnd
      have hqle : q ≤ x := Nat.le_of_dvd hx hq_dvd_x
      intro r hr
      have := Finset.le_max' B r hr
      omega
    · intro r hr; exact absurd ⟨r, hr⟩ hBne
  exact OMA.P_R2H2R11H1R2H3R1H2R2H2R1H1.path_aux y S hy B.card x (x + 1) B rfl hx hB hu heq
