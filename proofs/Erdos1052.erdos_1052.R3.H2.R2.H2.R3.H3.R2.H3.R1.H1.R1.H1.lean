import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.H1`:
Every unitary perfect number `n` with exactly 4 simple odd primes and `v_2(n) % 4 = 2`
equals `87360 = 2^6 * 3 * 5 * 7 * 13`.
-/

namespace OMA.P_R3R1H1R1H1

open Finset Real
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2 (ucnt1052_formula)
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1 (euler oddBound simple_collision)

private def mass (p e : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ e
private def gain (p : ℕ) : ℚ := (p : ℚ) * ((p : ℚ) + 1) / ((p : ℚ) ^ 2 + 1)
private def loss (p e : ℕ) : ℚ := mass p e / mass p 2
private def odds (n : ℕ) : Finset ℕ := n.primeFactors.erase 2
private def simple (n : ℕ) : Finset ℕ := (odds n).filter (fun p => n.factorization p = 1)

private lemma positive_mass (p e : ℕ) : 0 < mass p e := by unfold mass; positivity
private lemma one_le_mass (p e : ℕ) : 1 ≤ mass p e := by
  unfold mass; exact le_add_of_nonneg_right (by positivity)
private lemma gain_nonneg (p : ℕ) : 0 ≤ gain p := by unfold gain; positivity
private lemma loss_nonneg (p e : ℕ) : 0 ≤ loss p e := by
  unfold loss; exact div_nonneg (positive_mass p e).le (positive_mass p 2).le

private lemma mass_le {p e b : ℕ} (hp : p.Prime) (hb : b ≤ e) : mass p e ≤ mass p b := by
  unfold mass
  have h : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
  exact add_le_add_right (one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (p : ℚ) ^ b)
    (pow_le_pow_right₀ h hb)) 1

private lemma cancel_gain {p : ℕ} (hp : p.Prime) : mass p 2 * gain p = mass p 1 := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold mass gain
  field_simp

private lemma cancel_loss (p e : ℕ) : mass p 2 * loss p e = mass p e := by
  unfold loss
  field_simp [(positive_mass p 2).ne']

private lemma gain_anti {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) : gain q ≤ gain p := by
  unfold gain
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (0 : ℚ) ≤ ((q : ℚ) - p) * ((p : ℚ) * q - p - q - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

private lemma oddBound_tight (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) < (1215854204 : ℚ) / 1000000000 := by
  let P := (insert 2 S).subtype Nat.Prime
  have ha : (∏ p ∈ P, ((1 : ℝ) + 1 / (p : ℝ) ^ 2)) ≤ 15 / Real.pi ^ 2 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds euler
    filter_upwards [Filter.eventually_ge_atTop P] with T hT
    exact Finset.prod_le_prod_of_subset_of_one_le hT (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have eq : (∏ p ∈ P, (1 + 1 / (p : ℝ) ^ 2)) =
      ∏ p ∈ insert 2 S, (1 + 1 / (p : ℝ) ^ 2) := by
    apply Finset.prod_subtype_of_mem (fun p : ℕ => (1 : ℝ) + 1 / (p : ℝ) ^ 2)
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact (hS p h).1
  rw [eq, Finset.prod_insert (by intro h; exact (hS 2 h).2 rfl)] at ha
  have hp := Real.pi_gt_d20
  have hp2 : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by
    nlinarith [sq_nonneg (Real.pi - 3.14159265358979323846)]
  have hb : 15 / Real.pi ^ 2 < (5 / 4 : ℝ) * (1215854204 / 1000000000) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hz := ha.trans_lt hb
  norm_num at hz
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  linarith

private lemma prod_indicator {S U : Finset ℕ} (h : S ⊆ U) (f : ℕ → ℚ) :
    (∏ p ∈ U, if p ∈ S then f p else 1) = ∏ p ∈ S, f p := by
  rw [← prod_filter]
  congr 1
  ext p
  exact ⟨fun x => (mem_filter.mp x).2, fun x => mem_filter.mpr ⟨h x, x⟩⟩

private lemma envelope_gen (S D : Finset ℕ) (e eD : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
    (hD : ∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ 2 ≤ eD p ∧ (p ∈ S → eD p ≤ e p))
    (hdisj : ∀ p ∈ D, p ∈ S → e p ≠ 1) :
    (∏ p ∈ S, mass p (e p)) ≤ (1215854204 / 1000000000 : ℚ) *
      (∏ p ∈ S.filter (fun p => e p = 1), gain p) * ∏ p ∈ D, loss p (eD p) := by
  let T := S.filter (fun p => e p = 1)
  let U := S ∪ D
  have sU : S ⊆ U := subset_union_left
  have dU : D ⊆ U := subset_union_right
  have tU : T ⊆ U := (filter_subset _ _).trans sU
  have hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact ⟨(hS p h).1, (hS p h).2.1⟩
    · exact ⟨(hD p h).1, (hD p h).2.1⟩
  have point (p : ℕ) (hp : p ∈ U) :
      (if p ∈ S then mass p (e p) else 1) ≤
        mass p 2 * (if p ∈ T then gain p else 1) * (if p ∈ D then loss p (eD p) else 1) := by
    by_cases h : p ∈ S
    · rw [if_pos h]
      by_cases t : p ∈ T
      · have he := (mem_filter.mp t).2
        have nd : p ∉ D := fun hd => hdisj p hd h he
        simp [t, nd, cancel_gain (hU p hp).1, he]
      · have he : e p ≠ 1 := fun h1 => t (mem_filter.mpr ⟨h, h1⟩)
        have ep := (hS p h).2.2
        rw [if_neg t, mul_one]
        by_cases d : p ∈ D
        · rw [if_pos d, cancel_loss]
          exact mass_le (hU p hp).1 ((hD p d).2.2.2 h)
        · rw [if_neg d, mul_one]
          exact mass_le (hU p hp).1 (by omega)
    · have t : p ∉ T := fun ht => h (mem_filter.mp ht).1
      rw [if_neg h, if_neg t, mul_one]
      by_cases d : p ∈ D
      · rw [if_pos d, cancel_loss]
        exact one_le_mass p (eD p)
      · rw [if_neg d, mul_one]
        exact one_le_mass p 2
  have all := prod_le_prod (fun p (_ : p ∈ U) =>
    show 0 ≤ (if p ∈ S then mass p (e p) else 1) by
      split_ifs <;> first | positivity | exact (positive_mass _ _).le) point
  simp only [prod_mul_distrib, prod_indicator sU, prod_indicator tU, prod_indicator dU] at all
  exact all.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (oddBound_tight U hU).le (prod_nonneg fun p _ => gain_nonneg p))
    (prod_nonneg fun p _ => loss_nonneg p (eD p)))

private lemma odd_data {n p : ℕ} (h : p ∈ odds n) : p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
  obtain ⟨h2, hmem⟩ := mem_erase.mp h
  refine ⟨Nat.prime_of_mem_primeFactors hmem, h2, ?_⟩
  rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]

private lemma mem_pf_of_pos {n p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]

private lemma full_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, mass p (n.factorization p)) = 2 := by
  have num : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast ucnt1052_formula n hn
  have den : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast (show ∏ p ∈ n.primeFactors, p ^ n.factorization p = n from
      Nat.prod_factorization_pow_eq_self hn.2.ne')
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      refine prod_congr rfl fun p hp => ?_
      have h : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      unfold mass; field_simp; ring
    _ = _ := by rw [prod_div_distrib, num, den]; field_simp

private lemma lower_mass {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hb : 0 < b)
    (h : b ≤ n.factorization 2) :
    2 / (mass 2 b) ≤ ∏ p ∈ odds n, mass p (n.factorization p) := by
  have h2 : 2 ∈ n.primeFactors := mem_pf_of_pos (lt_of_lt_of_le hb h)
  have eq := (mul_prod_erase n.primeFactors (fun p => mass p (n.factorization p)) h2).trans
    (full_mass hn)
  rw [div_le_iff₀ (positive_mass _ _), mul_comm, ← eq]
  exact mul_le_mul_of_nonneg_right (mass_le Nat.prime_two h)
    (prod_nonneg fun p _ => (positive_mass _ _).le)

private lemma dvd_not_pow_of_fac {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hp : p ∈ n.primeFactors)
    (hd : r ^ (n.factorization r + 1) ∣ 1 + p ^ n.factorization p) : False := by
  have h1 : 1 + p ^ n.factorization p ∣ ∏ v ∈ n.primeFactors, (1 + v ^ n.factorization v) :=
    Finset.dvd_prod_of_mem _ hp
  rw [ucnt1052_formula n hn] at h1
  have h2 : r ^ (n.factorization r + 1) ∣ 2 * n := hd.trans h1
  have exp := (hr.pow_dvd_iff_le_factorization (by have := hn.2; positivity : 2 * n ≠ 0)).mp h2
  have nd : ¬ r ∣ 2 := fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd] at exp
  omega

private lemma collision_two_plus_one {n r p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hs : n.factorization r = 2)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hd : p ≠ q)
    (d1 : r ^ 2 ∣ 1 + p ^ n.factorization p) (d2 : r ∣ 1 + q ^ n.factorization q) : False := by
  let f := fun v => 1 + v ^ n.factorization v
  have div : r ^ 3 ∣ ∏ v ∈ n.primeFactors, f v := by
    rw [← mul_prod_erase _ f hp, ← mul_prod_erase _ f (mem_erase.mpr ⟨Ne.symm hd, hq⟩)]
    obtain ⟨a, ha⟩ : r ^ 2 ∣ f p := d1
    obtain ⟨b, hb⟩ : r ∣ f q := d2
    refine ⟨a * b * (((n.primeFactors.erase p).erase q).prod f), ?_⟩
    rw [ha, hb]; ring
  rw [ucnt1052_formula n hn] at div
  have exp := (hr.pow_dvd_iff_le_factorization (by have := hn.2; positivity : 2 * n ≠ 0)).mp div
  have nd : ¬ r ∣ 2 := fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd, hs] at exp
  omega

-- Fast kernel-evaluable primality and loss product checker
private def hasNoDivAux (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if q < d * d then true
    else if q % d == 0 then false
    else hasNoDivAux q fuel (d + 2)

private def isOddPrime (q : ℕ) : Bool :=
  decide (3 ≤ q) && (q % 2 == 1) && hasNoDivAux q 100 3

private lemma hasNoDivAux_sound {q : ℕ} : ∀ fuel d, d % 2 = 1 →
    hasNoDivAux q fuel d = true → ∀ m, d ≤ m → m % 2 = 1 → m * m ≤ q → ¬ m ∣ q := by
  intro fuel
  induction fuel with
  | zero => intro d _ h; simp [hasNoDivAux] at h
  | succ fuel ih =>
    intro d hd h m hdm hm2 hmq
    simp only [hasNoDivAux] at h
    split_ifs at h with hlt hmod
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · by_cases hmeq : m = d
      · subst hmeq
        intro hdvd
        have : q % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at hmod
      · exact ih (d + 2) (by omega) h m (by omega) hm2 hmq

private lemma isOddPrime_sound {q : ℕ} (h : isOddPrime q = true) : q.Prime ∧ q ≠ 2 := by
  simp only [isOddPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hq3, hqodd⟩, hnodiv⟩ := h
  refine ⟨?_, by omega⟩
  by_contra hnp
  have hm_sq : q.minFac * q.minFac ≤ q := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < q) hnp
  have hm_dvd : q.minFac ∣ q := Nat.minFac_dvd q
  have hm_pr : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hm2 : q.minFac ≠ 2 := by
    intro h2
    rw [h2] at hm_dvd
    omega
  have hm_odd : q.minFac % 2 = 1 := by
    rcases hm_pr.eq_two_or_odd with h2 | ho
    · exact absurd h2 hm2
    · exact ho
  have hm3 : 3 ≤ q.minFac := by have := hm_pr.two_le; omega
  exact hasNoDivAux_sound 100 3 (by norm_num) hnodiv q.minFac hm3 hm_odd hm_sq hm_dvd

private def stepLoss (bad2 bad3 : ℕ → Bool) (acc q : ℕ) : ℕ :=
  if bad2 q && isOddPrime q then
    let e := if bad3 q then 4 else 3
    let qe := q ^ e
    let num := (qe + 1) * (q * q)
    let den := (q * q + 1) * qe
    (acc * num + den - 1) / den
  else acc

private def foldLoss (bad2 bad3 : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | acc, _, 0 => acc
  | acc, q, k + 1 => foldLoss bad2 bad3 (stepLoss bad2 bad3 acc q) (q + 2) k

private def Dset (bad2 : ℕ → Bool) (start k : ℕ) : Finset ℕ :=
  ((Finset.range k).image (fun i => start + 2 * i)).filter (fun q => bad2 q && isOddPrime q)

private lemma Dset_zero (bad2 : ℕ → Bool) (start : ℕ) : Dset bad2 start 0 = ∅ := by
  simp [Dset]

private lemma Dset_succ (bad2 : ℕ → Bool) (start k : ℕ) :
    Dset bad2 start (k + 1) =
      if bad2 start && isOddPrime start then insert start (Dset bad2 (start + 2) k)
      else Dset bad2 (start + 2) k := by
  ext r
  by_cases hc : (bad2 start && isOddPrime start) = true
  · rw [if_pos hc]
    simp only [Dset, Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hcond⟩
      cases i with
      | zero => exact Or.inl (by omega)
      | succ j => exact Or.inr ⟨⟨j, by omega, by omega⟩, hcond⟩
    · rintro (rfl | ⟨⟨j, hj, rfl⟩, hcond⟩)
      · exact ⟨⟨0, by omega, by omega⟩, hc⟩
      · exact ⟨⟨j + 1, by omega, by omega⟩, hcond⟩
  · rw [if_neg hc]
    simp only [Dset, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hcond⟩
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero] at hcond
        exact absurd hcond hc
      | succ j => exact ⟨⟨j, by omega, by omega⟩, hcond⟩
    · rintro ⟨⟨j, hj, rfl⟩, hcond⟩
      exact ⟨⟨j + 1, by omega, by omega⟩, hcond⟩

private lemma mem_Dset_ge (bad2 : ℕ → Bool) (k start r : ℕ) (h : r ∈ Dset bad2 start k) :
    start ≤ r := by
  simp only [Dset, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h
  obtain ⟨⟨i, _, rfl⟩, _⟩ := h
  omega

private lemma mem_Dset_spec (bad2 : ℕ → Bool) (k start r : ℕ) (h : r ∈ Dset bad2 start k) :
    bad2 r = true ∧ isOddPrime r = true := by
  simp only [Dset, Finset.mem_filter] at h
  exact Bool.and_eq_true _ _ |>.mp h.2

private lemma loss_eq_div {q e : ℕ} (hq : q ≠ 0) :
    loss q e = (((q ^ e + 1) * (q * q) : ℕ) : ℚ) / (((q * q + 1) * q ^ e : ℕ) : ℚ) := by
  unfold loss mass
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  push_cast
  field_simp

private lemma foldLoss_sound (bad2 bad3 : ℕ → Bool) (P : ℕ) (hP : 0 < P) :
    ∀ k start (acc : ℕ),
      ((acc : ℚ) / P) * (∏ r ∈ Dset bad2 start k, loss r (if bad3 r then 4 else 3)) ≤
        (foldLoss bad2 bad3 acc start k : ℚ) / P := by
  intro k
  induction k with
  | zero => intro start acc; simp [Dset_zero, foldLoss]
  | succ k ih =>
    intro start acc
    rw [Dset_succ]
    simp only [foldLoss, stepLoss]
    by_cases hc : (bad2 start && isOddPrime start) = true
    · rw [if_pos hc, if_pos hc]
      have hnot : start ∉ Dset bad2 (start + 2) k := by
        intro hmem
        have := mem_Dset_ge bad2 k (start + 2) start hmem; omega
      rw [Finset.prod_insert hnot, ← mul_assoc]
      have hpr := isOddPrime_sound (Bool.and_eq_true _ _ |>.mp hc).2
      set e := if bad3 start then 4 else 3
      set qe := start ^ e
      set num := (qe + 1) * (start * start)
      set den := (start * start + 1) * qe
      have hden_pos : 0 < den := by
        have : 0 < start := hpr.1.pos
        positivity
      have hstep : ((acc : ℚ) / P) * loss start e ≤ (((acc * num + den - 1) / den : ℕ) : ℚ) / P := by
        rw [loss_eq_div hpr.1.ne_zero]
        change ((acc : ℚ) / P) * ((num : ℚ) / (den : ℚ)) ≤ _
        have hP' : (0 : ℚ) < P := by exact_mod_cast hP
        have hden' : (0 : ℚ) < den := by exact_mod_cast hden_pos
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hP' hden') hP']
        have hnat : acc * num ≤ ((acc * num + den - 1) / den) * den := by
          have hdm := Nat.div_add_mod (acc * num + den - 1) den
          have hmod := Nat.mod_lt (acc * num + den - 1) hden_pos
          rw [Nat.mul_comm] at hdm
          omega
        have hq : ((acc * num : ℕ) : ℚ) ≤ ((((acc * num + den - 1) / den) * den : ℕ) : ℚ) := by
          exact_mod_cast hnat
        push_cast at hq
        nlinarith
      have hprod_nn : 0 ≤ ∏ r ∈ Dset bad2 (start + 2) k, loss r (if bad3 r then 4 else 3) :=
        Finset.prod_nonneg (fun r _ => loss_nonneg r _)
      calc (((acc : ℚ) / P) * loss start e) *
              (∏ r ∈ Dset bad2 (start + 2) k, loss r (if bad3 r then 4 else 3))
          ≤ ((((acc * num + den - 1) / den : ℕ) : ℚ) / P) *
              (∏ r ∈ Dset bad2 (start + 2) k, loss r (if bad3 r then 4 else 3)) :=
            mul_le_mul_of_nonneg_right hstep hprod_nn
        _ ≤ _ := ih (start + 2) ((acc * num + den - 1) / den)
    · rw [if_neg hc, if_neg hc]
      exact ih (start + 2) acc

private def acc0 : ℕ := 2018604061983
private def prec : ℕ := 1000000000000

private def bad2A (q : ℕ) : Bool := (q != 13) && ((q * q + 1) % 5 == 0)
private def bad3A (q : ℕ) : Bool :=
  ((q ^ 3 + 1) % 3 == 0) || ((q ^ 3 + 1) % 5 == 0) || ((q ^ 3 + 1) % 7 == 0)

private def bad2B (q : ℕ) : Bool :=
  (q != 13) && (((q * q + 1) % 5 == 0) || ((q != 31) && ((q * q + 1) % 13 == 0)))
private def bad3B (q : ℕ) : Bool :=
  bad3A q || ((q != 31) && ((q ^ 3 + 1) % 13 == 0))

private def bad2C (q : ℕ) : Bool :=
  (q != 13) && (((q * q + 1) % 5 == 0) ||
    ((q != 31) && ((q * q + 1) % 13 == 0)) ||
    ((q != 41) && ((q * q + 1) % 29 == 0)))
private def bad3C (q : ℕ) : Bool :=
  bad3B q || ((q != 41) && ((q ^ 3 + 1) % 29 == 0))

private theorem checkA29_lt :
    ((foldLoss bad2A bad3A acc0 11 95 * ((29 ^ 3 + 1) * (29 * 29)) +
      (29 * 29 + 1) * (29 ^ 3) - 1) / ((29 * 29 + 1) * (29 ^ 3))) * 16385 < 32768 * prec := by
  decide +kernel

private theorem checkA31_lt :
    ((foldLoss bad2A bad3A acc0 11 95 * ((31 ^ 3 + 1) * (31 * 31)) +
      (31 * 31 + 1) * (31 ^ 3) - 1) / ((31 * 31 + 1) * (31 ^ 3))) * 16385 < 32768 * prec := by
  decide +kernel

private theorem checkB41_lt :
    ((foldLoss bad2B bad3B acc0 11 195 * ((41 ^ 3 + 1) * (41 * 41)) +
      (41 * 41 + 1) * (41 ^ 3) - 1) / ((41 * 41 + 1) * (41 ^ 3))) * 16385 < 32768 * prec := by
  decide +kernel

private theorem checkC_lt :
    foldLoss bad2C bad3C acc0 11 12495 * 4194305 < 8388608 * prec := by
  decide +kernel

private lemma base_le_acc0 :
    (1215854204 / 1000000000 : ℚ) * (∏ p ∈ ({3, 5, 7, 13} : Finset ℕ), gain p) ≤
      (acc0 : ℚ) / prec := by
  rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 13} : Finset ℕ)),
    Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 13} : Finset ℕ)),
    Finset.prod_insert (by decide : (7 : ℕ) ∉ ({13} : Finset ℕ)), Finset.prod_singleton]
  unfold gain acc0 prec
  norm_num

private lemma four_gain_bound {S : Finset ℕ} (hcard : S.card = 4)
    (hodd : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hlb : (128 / 65 : ℚ) ≤ (1215854204 / 1000000000 : ℚ) * ∏ p ∈ S, gain p) :
    3 ∈ S ∧ 5 ∈ S ∧ 7 ∈ S ∧ ∃ p4 ∈ S, S = {3, 5, 7, p4} ∧ p4 ∈ ({11, 13, 17, 19} : Finset ℕ) := by
  have hsorted : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} := by
    have hlen : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hcard]
    rcases hlist : S.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
      rw [hlist] at hnd
      have hpw : [a, b, c, d].Pairwise (· ≤ ·) := hlist ▸ S.pairwise_sort (· ≤ ·)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd
      have hab : a < b := lt_of_le_of_ne hpw.1.1 hnd.1.1
      have hbc : b < c := lt_of_le_of_ne hpw.2.1.1 hnd.2.1.1
      have hcd : c < d := lt_of_le_of_ne hpw.2.2.1 hnd.2.2.1
      refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
      ext x
      rw [← Finset.mem_sort (· ≤ ·), hlist]
      simp [Finset.mem_insert, Finset.mem_singleton]
    · simp [hlist] at hlen
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := hsorted
  have haS : a ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hbS : b ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hcS : c ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hdS : d ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have ha_p := hodd a haS
  have hb_p := hodd b hbS
  have hc_p := hodd c hcS
  have hd_p := hodd d hdS
  have ha3 : 3 ≤ a := by have := ha_p.1.two_le; omega
  have hprod_eq : ∏ p ∈ ({a, b, c, d} : Finset ℕ), gain p = gain a * gain b * gain c * gain d := by
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    ring
  rw [hprod_eq] at hlb
  have hmul4 : ∀ {a0 b0 c0 d0 : ℕ}, 3 ≤ a0 → 3 ≤ b0 → 3 ≤ c0 → 3 ≤ d0 →
      a0 ≤ a → b0 ≤ b → c0 ≤ c → d0 ≤ d →
      gain a * gain b * gain c * gain d ≤ gain a0 * gain b0 * gain c0 * gain d0 := by
    intro a0 b0 c0 d0 ha0 hb0 hc0 hd0 h1 h2 h3 h4
    have g1 := gain_anti ha0 h1
    have g2 := gain_anti hb0 h2
    have g3 := gain_anti hc0 h3
    have g4 := gain_anti hd0 h4
    have p1 := mul_le_mul g1 g2 (gain_nonneg b) (gain_nonneg a0)
    have p2 := mul_le_mul p1 g3 (gain_nonneg c) (mul_nonneg (gain_nonneg a0) (gain_nonneg b0))
    exact mul_le_mul p2 g4 (gain_nonneg d) (mul_nonneg (mul_nonneg (gain_nonneg a0) (gain_nonneg b0)) (gain_nonneg c0))
  have ha_eq : a = 3 := by
    by_contra hne
    have ha5 : 5 ≤ a := by
      by_contra hlt; interval_cases a <;> first | omega | (exact absurd ha_p.1 (by norm_num))
    have hb7 : 7 ≤ b := by
      by_contra hlt; interval_cases b <;> first | omega | (exact absurd hb_p.1 (by norm_num))
    have hc11 : 11 ≤ c := by
      by_contra hlt; interval_cases c <;> first | omega | (exact absurd hc_p.1 (by norm_num))
    have hd13 : 13 ≤ d := by
      by_contra hlt; interval_cases d <;> first | omega | (exact absurd hd_p.1 (by norm_num))
    have hle := hmul4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha5 hb7 hc11 hd13
    have hbad : (1215854204 / 1000000000 : ℚ) * (gain 5 * gain 7 * gain 11 * gain 13) < 128 / 65 := by
      unfold gain; norm_num
    nlinarith
  subst ha_eq
  have hb_eq : b = 5 := by
    by_contra hne
    have hb7 : 7 ≤ b := by
      by_contra hlt; interval_cases b <;> first | omega | (exact absurd hb_p.1 (by norm_num))
    have hc11 : 11 ≤ c := by
      by_contra hlt; interval_cases c <;> first | omega | (exact absurd hc_p.1 (by norm_num))
    have hd13 : 13 ≤ d := by
      by_contra hlt; interval_cases d <;> first | omega | (exact absurd hd_p.1 (by norm_num))
    have hle := hmul4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl hb7 hc11 hd13
    have hbad : (1215854204 / 1000000000 : ℚ) * (gain 3 * gain 7 * gain 11 * gain 13) < 128 / 65 := by
      unfold gain; norm_num
    nlinarith
  subst hb_eq
  have hc_eq : c = 7 := by
    by_contra hne
    have hc11 : 11 ≤ c := by
      by_contra hlt; interval_cases c <;> first | omega | (exact absurd hc_p.1 (by norm_num))
    have hd13 : 13 ≤ d := by
      by_contra hlt; interval_cases d <;> first | omega | (exact absurd hd_p.1 (by norm_num))
    have hle := hmul4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl hc11 hd13
    have hbad : (1215854204 / 1000000000 : ℚ) * (gain 3 * gain 5 * gain 11 * gain 13) < 128 / 65 := by
      unfold gain; norm_num
    nlinarith
  subst hc_eq
  have hd_lt23 : d < 23 := by
    by_contra hge
    have hd23 : 23 ≤ d := by omega
    have hle := hmul4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl hd23
    have hbad : (1215854204 / 1000000000 : ℚ) * (gain 3 * gain 5 * gain 7 * gain 23) < 128 / 65 := by
      unfold gain; norm_num
    nlinarith
  have hd_mem : d ∈ ({11, 13, 17, 19} : Finset ℕ) := by
    interval_cases d <;> first
      | omega
      | (simp; done)
      | (exact absurd hd_p.1 (by norm_num); done)
  exact ⟨by simp, by simp, by simp, d, by simp, rfl, hd_mem⟩

private theorem main_proof (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hcard : (simple n).card = 4) (ha4 : n.factorization 2 % 4 = 2) : n = 87360 := by
  set a := n.factorization 2
  -- Step 1: 6 ≤ a
  have ha6 : 6 ≤ a := by
    have h2n_ne : 2 * n ≠ 0 := by have := hn.2; positivity
    have hform := ucnt1052_formula n hn
    have hfac2 : (2 * n).factorization 2 = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      rw [← hform, Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    have h2n_val : (2 * n).factorization 2 = a + 1 := by
      rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
        Nat.prime_two.factorization]
      simp [a]; omega
    have hge1 : ∀ p ∈ simple n, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      have hpO : p ∈ odds n := (mem_filter.mp hp).1
      obtain ⟨hpr, hp2, _⟩ := odd_data hpO
      have hodd_p : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hp2).pow
      have h2d : 2 ∣ 1 + p ^ n.factorization p := by
        obtain ⟨k, hk⟩ := hodd_p; exact ⟨k + 1, by omega⟩
      exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2d
    have hsub : simple n ⊆ n.primeFactors := (filter_subset _ _).trans (erase_subset _ _)
    have hsum_ge : 4 ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      calc 4 = ∑ _p ∈ simple n, 1 := by simp [hcard]
        _ ≤ ∑ p ∈ simple n, (1 + p ^ n.factorization p).factorization 2 := sum_le_sum hge1
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    omega
  -- Step 2: 5 ∣ 1 + 2^a
  have h5_2a : 5 ∣ 1 + 2 ^ a := by
    obtain ⟨k, hk⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
    rw [hk, pow_add, pow_mul]
    have hmod : (1 + (2 ^ 4) ^ k * 2 ^ 2) % 5 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
    exact Nat.dvd_of_mod_eq_zero hmod
  have h2_mem : 2 ∈ n.primeFactors := mem_pf_of_pos (by omega : 0 < a)
  -- Step 3: simple n = {3, 5, 7, 13}
  have hlo6 : (128 / 65 : ℚ) ≤ ∏ p ∈ odds n, mass p (n.factorization p) := by
    have h := lower_mass hn (by norm_num : 0 < 6) ha6
    have hv : 2 / mass 2 6 = (128 : ℚ) / 65 := by unfold mass; norm_num
    rwa [hv] at h
  have hup_empty := envelope_gen (odds n) ∅ n.factorization (fun _ => 2)
    (fun _ h => odd_data h) (by simp) (by simp)
  simp only [prod_empty, mul_one] at hup_empty
  have hlb_simp : (128 / 65 : ℚ) ≤ (1215854204 / 1000000000 : ℚ) * ∏ p ∈ simple n, gain p :=
    hlo6.trans hup_empty
  obtain ⟨h3S, h5S, h7S, p4, hp4S, hSeq, hp4mem⟩ :=
    four_gain_bound hcard (fun p hp => let d := odd_data (mem_filter.mp hp).1; ⟨d.1, d.2.1⟩) hlb_simp
  have hfac3 : n.factorization 3 = 1 := (mem_filter.mp h3S).2
  have hfac5 : n.factorization 5 = 1 := (mem_filter.mp h5S).2
  have hfac7 : n.factorization 7 = 1 := (mem_filter.mp h7S).2
  have hfacp4 : n.factorization p4 = 1 := (mem_filter.mp hp4S).2
  have h5_pf : 5 ∈ n.primeFactors := (mem_erase.mp (mem_filter.mp h5S).1).2
  have hp4_pf : p4 ∈ n.primeFactors := (mem_erase.mp (mem_filter.mp hp4S).1).2
  have hp4_eq : p4 = 13 := by
    simp only [mem_insert, mem_singleton] at hp4mem
    rcases hp4mem with rfl | rfl | rfl | rfl
    · exfalso
      exact simple_collision hn (by norm_num : Nat.Prime 3) (by norm_num) hfac3
        h5_pf hp4_pf (by norm_num) (by rw [hfac5]; norm_num) (by rw [hfacp4]; norm_num)
    · rfl
    · exfalso
      exact dvd_not_pow_of_fac hn (by norm_num : Nat.Prime 3) (by norm_num) hp4_pf
        (by rw [hfac3, hfacp4]; norm_num)
    · exfalso
      exact simple_collision hn (by norm_num : Nat.Prime 5) (by norm_num) hfac5
        h2_mem hp4_pf (by norm_num) h5_2a (by rw [hfacp4]; norm_num)
  subst hp4_eq
  have hfac13 : n.factorization 13 = 1 := hfacp4
  have h13_pf : 13 ∈ n.primeFactors := hp4_pf
  have h3_pf : 3 ∈ n.primeFactors := (mem_erase.mp (mem_filter.mp h3S).1).2
  have h7_pf : 7 ∈ n.primeFactors := (mem_erase.mp (mem_filter.mp h7S).1).2
  -- Step 4: If a = 6 then n = 87360
  by_cases ha_eq6 : a = 6
  · have hsub5 : ({2, 3, 5, 7, 13} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hprod5 : ∏ p ∈ ({2, 3, 5, 7, 13} : Finset ℕ), mass p (n.factorization p) = 2 := by
      rw [prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7, 13} : Finset ℕ)),
        prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 13} : Finset ℕ)),
        prod_insert (by decide : (5 : ℕ) ∉ ({7, 13} : Finset ℕ)),
        prod_insert (by decide : (7 : ℕ) ∉ ({13} : Finset ℕ)), prod_singleton]
      rw [show n.factorization 2 = 6 from ha_eq6, hfac3, hfac5, hfac7, hfac13]
      unfold mass; norm_num
    have hfull := full_mass hn
    rw [← prod_sdiff hsub5, hprod5] at hfull
    have hsdiff_eq1 : ∏ p ∈ n.primeFactors \ ({2, 3, 5, 7, 13} : Finset ℕ),
        mass p (n.factorization p) = 1 := by linarith
    have hsdiff_empty : n.primeFactors \ ({2, 3, 5, 7, 13} : Finset ℕ) = ∅ := by
      by_contra hne
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hq_pf : q ∈ n.primeFactors := (mem_sdiff.mp hq).1
      have hq_gt1 : 1 < mass q (n.factorization q) := by
        unfold mass
        have hq_pos : (0 : ℚ) < (q : ℚ) ^ n.factorization q := by
          have := (Nat.prime_of_mem_primeFactors hq_pf).pos; positivity
        linarith [one_div_pos.mpr hq_pos]
      have hprod_gt1 : 1 < ∏ p ∈ n.primeFactors \ ({2, 3, 5, 7, 13} : Finset ℕ),
          mass p (n.factorization p) := by
        rw [← mul_prod_erase _ _ hq]
        have hrest : 1 ≤ ∏ p ∈ (n.primeFactors \ ({2, 3, 5, 7, 13} : Finset ℕ)).erase q,
            mass p (n.factorization p) := Finset.one_le_prod (fun p _ => one_le_mass p _)
        nlinarith
      linarith
    have hpf_eq : n.primeFactors = ({2, 3, 5, 7, 13} : Finset ℕ) :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff_empty) hsub5
    have hprod_n := Nat.prod_factorization_pow_eq_self hn.2.ne'
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7, 13} : Finset ℕ)),
      prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 13} : Finset ℕ)),
      prod_insert (by decide : (5 : ℕ) ∉ ({7, 13} : Finset ℕ)),
      prod_insert (by decide : (7 : ℕ) ∉ ({13} : Finset ℕ)), prod_singleton] at hprod_n
    rw [show n.factorization 2 = 6 from ha_eq6, hfac3, hfac5, hfac7, hfac13] at hprod_n
    norm_num at hprod_n
    omega
  -- Step 5: a ≠ 6 ⇒ contradiction
  exfalso
  have ha10 : 10 ≤ a := by omega
  have ha_ne10 : a ≠ 10 := by
    intro h10
    exact dvd_not_pow_of_fac hn (by norm_num : Nat.Prime 5) (by norm_num) h2_mem
      (by rw [hfac5, show n.factorization 2 = 10 from h10]; norm_num)
  have ha14 : 14 ≤ a := by omega
  -- Helper: any q ∉ {2, 3, 5, 7, 13} in n.primeFactors has e ≥ 2 and avoids 3, 5, 7
  have hrep_ge2 : ∀ q ∈ odds n, q ∉ ({3, 5, 7, 13} : Finset ℕ) → 2 ≤ n.factorization q := by
    intro q hq hnot
    have hpos := (odd_data hq).2.2
    have hne1 : n.factorization q ≠ 1 := by
      intro h1
      have : q ∈ simple n := mem_filter.mpr ⟨hq, h1⟩
      rw [hSeq] at this; exact hnot this
    omega
  have hno3 : ∀ q ∈ odds n, q ∉ ({3, 5, 7, 13} : Finset ℕ) → ¬ 3 ∣ 1 + q ^ n.factorization q := by
    intro q hq hnot hd
    have hq5 : q ≠ 5 := fun h => hnot (by subst h; simp)
    exact simple_collision hn (by norm_num : Nat.Prime 3) (by norm_num) hfac3
      h5_pf (mem_erase.mp hq).2 (Ne.symm hq5) (by rw [hfac5]; norm_num) hd
  have hno5 : ∀ q ∈ odds n, q ∉ ({3, 5, 7, 13} : Finset ℕ) → ¬ 5 ∣ 1 + q ^ n.factorization q := by
    intro q hq hnot hd
    exact simple_collision hn (by norm_num : Nat.Prime 5) (by norm_num) hfac5
      h2_mem (mem_erase.mp hq).2 (Ne.symm (mem_erase.mp hq).1) h5_2a hd
  have hno7 : ∀ q ∈ odds n, q ∉ ({3, 5, 7, 13} : Finset ℕ) → ¬ 7 ∣ 1 + q ^ n.factorization q := by
    intro q hq hnot hd
    have hq13 : q ≠ 13 := fun h => hnot (by subst h; simp)
    exact simple_collision hn (by norm_num : Nat.Prime 7) (by norm_num) hfac7
      h13_pf (mem_erase.mp hq).2 (Ne.symm hq13) (by rw [hfac13]; norm_num) hd
  -- Helper: from envelope + foldLoss + optional extra prime r (with e_r ≥ 3), get contradiction
  have hlower_of_ge : ∀ b : ℕ, 0 < b → b ≤ a →
      2 / mass 2 b ≤ ∏ p ∈ odds n, mass p (n.factorization p) :=
    fun b hb hba => lower_mass hn hb hba
  -- Stage A: force n.factorization 29 = 2 and n.factorization 31 = 2
  have hD_A : ∀ p ∈ Dset bad2A 11 95, p.Prime ∧ p ≠ 2 ∧
      2 ≤ (if bad3A p then 4 else 3) ∧
      (p ∈ odds n → (if bad3A p then 4 else 3) ≤ n.factorization p) := by
    intro p hp
    have hge11 := mem_Dset_ge bad2A 95 11 p hp
    obtain ⟨hb2, hpr⟩ := mem_Dset_spec bad2A 95 11 p hp
    obtain ⟨hprime, hp2⟩ := isOddPrime_sound hpr
    simp only [bad2A, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb2
    obtain ⟨hp13, h5d⟩ := hb2
    have hnotS : p ∉ ({3, 5, 7, 13} : Finset ℕ) := by simp; omega
    refine ⟨hprime, hp2, by split_ifs <;> omega, fun hpO => ?_⟩
    have he2 := hrep_ge2 p hpO hnotS
    have he_ne2 : n.factorization p ≠ 2 := by
      intro h2
      apply hno5 p hpO hnotS
      rw [h2, sq]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    split_ifs with hb3
    · have he_ne3 : n.factorization p ≠ 3 := by
        intro h3
        simp only [bad3A, Bool.or_eq_true, beq_iff_eq] at hb3
        rcases hb3 with (h3d | h5d') | h7d
        · exact hno3 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
        · exact hno5 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
        · exact hno7 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
      omega
    · omega
  have hlo14 : (32768 / 16385 : ℚ) ≤ ∏ p ∈ odds n, mass p (n.factorization p) := by
    have h := hlower_of_ge 14 (by norm_num) ha14
    have hv : 2 / mass 2 14 = (32768 : ℚ) / 16385 := by unfold mass; norm_num
    rwa [hv] at h
  have hforce_extra : ∀ (bad2 bad3 : ℕ → Bool) (k r : ℕ),
      r.Prime → r ≠ 2 → r ∉ ({3, 5, 7, 13} : Finset ℕ) → r ∉ Dset bad2 11 k →
      (∀ p ∈ Dset bad2 11 k, p.Prime ∧ p ≠ 2 ∧ 2 ≤ (if bad3 p then 4 else 3) ∧
        (p ∈ odds n → (if bad3 p then 4 else 3) ≤ n.factorization p)) →
      (∀ p ∈ Dset bad2 11 k, p ∉ ({3, 5, 7, 13} : Finset ℕ)) →
      ((foldLoss bad2 bad3 acc0 11 k * ((r ^ 3 + 1) * (r * r)) +
        (r * r + 1) * (r ^ 3) - 1) / ((r * r + 1) * (r ^ 3))) * 16385 < 32768 * prec →
      n.factorization r = 2 := by
    intro bad2 bad3 k r hrp hr2 hrS hrnot hD hDnotS hcheck
    by_contra hne2
    set D := insert r (Dset bad2 11 k)
    let eD : ℕ → ℕ := fun p => if p = r then 3 else if bad3 p then 4 else 3
    have hD' : ∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ 2 ≤ eD p ∧ (p ∈ odds n → eD p ≤ n.factorization p) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine ⟨hrp, hr2, by simp [eD], fun hpO => ?_⟩
        have := hrep_ge2 p hpO hrS; simp [eD]; omega
      · have hne : p ≠ r := fun h => hrnot (h ▸ hp')
        simpa [eD, hne] using hD p hp'
    have hdisj : ∀ p ∈ D, p ∈ odds n → n.factorization p ≠ 1 := by
      intro p hp hpO h1
      have hm : p ∈ simple n := mem_filter.mpr ⟨hpO, h1⟩
      rw [hSeq] at hm
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hrS hm
      · exact hDnotS p hp' hm
    have henv := envelope_gen (odds n) D n.factorization eD (fun _ h => odd_data h) hD' hdisj
    change _ ≤ _ * (∏ p ∈ simple n, gain p) * _ at henv
    rw [hSeq] at henv
    have hprodD : ∏ p ∈ D, loss p (eD p) =
        loss r 3 * ∏ p ∈ Dset bad2 11 k, loss p (if bad3 p then 4 else 3) := by
      rw [Finset.prod_insert hrnot]
      simp only [eD, ite_true]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      have hne : p ≠ r := fun h => hrnot (h ▸ hp)
      simp [hne]
    rw [hprodD] at henv
    have hfold := foldLoss_sound bad2 bad3 prec (by unfold prec; norm_num) k 11 acc0
    have hprod_nn : 0 ≤ ∏ p ∈ Dset bad2 11 k, loss p (if bad3 p then 4 else 3) :=
      Finset.prod_nonneg (fun p _ => loss_nonneg p _)
    have hbound1 : ∏ p ∈ odds n, mass p (n.factorization p) ≤
        ((foldLoss bad2 bad3 acc0 11 k : ℚ) / prec) * loss r 3 := by
      calc ∏ p ∈ odds n, mass p (n.factorization p)
          ≤ ((1215854204 / 1000000000 : ℚ) * ∏ p ∈ ({3, 5, 7, 13} : Finset ℕ), gain p) *
              (loss r 3 * ∏ p ∈ Dset bad2 11 k, loss p (if bad3 p then 4 else 3)) := henv
        _ ≤ ((acc0 : ℚ) / prec) *
              (loss r 3 * ∏ p ∈ Dset bad2 11 k, loss p (if bad3 p then 4 else 3)) :=
            mul_le_mul_of_nonneg_right base_le_acc0 (mul_nonneg (loss_nonneg r 3) hprod_nn)
        _ = (((acc0 : ℚ) / prec) * ∏ p ∈ Dset bad2 11 k, loss p (if bad3 p then 4 else 3)) *
              loss r 3 := by ring
        _ ≤ ((foldLoss bad2 bad3 acc0 11 k : ℚ) / prec) * loss r 3 :=
            mul_le_mul_of_nonneg_right hfold (loss_nonneg r 3)
    set v := foldLoss bad2 bad3 acc0 11 k
    set num := (r ^ 3 + 1) * (r * r)
    set den := (r * r + 1) * (r ^ 3)
    have hden_pos : 0 < den := by have := hrp.pos; positivity
    have hstep_r : ((v : ℚ) / prec) * loss r 3 ≤ (((v * num + den - 1) / den : ℕ) : ℚ) / prec := by
      rw [loss_eq_div hrp.ne_zero]
      change ((v : ℚ) / prec) * ((num : ℚ) / (den : ℚ)) ≤ _
      have hP' : (0 : ℚ) < prec := by unfold prec; norm_num
      have hden' : (0 : ℚ) < den := by exact_mod_cast hden_pos
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hP' hden') hP']
      have hnat : v * num ≤ ((v * num + den - 1) / den) * den := by
        have hdm := Nat.div_add_mod (v * num + den - 1) den
        have hmod := Nat.mod_lt (v * num + den - 1) hden_pos
        rw [Nat.mul_comm] at hdm
        omega
      have hq : ((v * num : ℕ) : ℚ) ≤ ((((v * num + den - 1) / den) * den : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq; nlinarith
    have hlt_q : (((v * num + den - 1) / den : ℕ) : ℚ) / prec < 32768 / 16385 := by
      rw [div_lt_div_iff₀ (by unfold prec; norm_num) (by norm_num)]
      exact_mod_cast hcheck
    linarith
  have hD_A_notS : ∀ p ∈ Dset bad2A 11 95, p ∉ ({3, 5, 7, 13} : Finset ℕ) := by
    intro p hp
    have hge := mem_Dset_ge bad2A 95 11 p hp
    have hb2 := (mem_Dset_spec bad2A 95 11 p hp).1
    simp only [bad2A, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb2
    simp; omega
  have hfac29 : n.factorization 29 = 2 := by
    apply hforce_extra bad2A bad3A 95 29 (by norm_num) (by norm_num) (by decide)
    · intro hmem; have := (mem_Dset_spec bad2A 95 11 29 hmem).1; norm_num [bad2A] at this
    · exact hD_A
    · exact hD_A_notS
    · exact checkA29_lt
  have hfac31 : n.factorization 31 = 2 := by
    apply hforce_extra bad2A bad3A 95 31 (by norm_num) (by norm_num) (by decide)
    · intro hmem; have := (mem_Dset_spec bad2A 95 11 31 hmem).1; norm_num [bad2A] at this
    · exact hD_A
    · exact hD_A_notS
    · exact checkA31_lt
  have h31_pf : 31 ∈ n.primeFactors := mem_pf_of_pos (by omega : 0 < n.factorization 31)
  have hno13 : ∀ q ∈ n.primeFactors, q ≠ 31 → ¬ 13 ∣ 1 + q ^ n.factorization q := by
    intro q hq hq31 hd
    exact simple_collision hn (by norm_num : Nat.Prime 13) (by norm_num) hfac13
      h31_pf hq (Ne.symm hq31) (by rw [hfac31]; norm_num) hd
  -- Stage B: force n.factorization 41 = 2
  have hD_B : ∀ p ∈ Dset bad2B 11 195, p.Prime ∧ p ≠ 2 ∧
      2 ≤ (if bad3B p then 4 else 3) ∧
      (p ∈ odds n → (if bad3B p then 4 else 3) ≤ n.factorization p) := by
    intro p hp
    have hge11 := mem_Dset_ge bad2B 195 11 p hp
    obtain ⟨hb2, hpr⟩ := mem_Dset_spec bad2B 195 11 p hp
    obtain ⟨hprime, hp2⟩ := isOddPrime_sound hpr
    simp only [bad2B, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb2
    obtain ⟨hp13, hcond2⟩ := hb2
    have hnotS : p ∉ ({3, 5, 7, 13} : Finset ℕ) := by simp; omega
    refine ⟨hprime, hp2, by split_ifs <;> omega, fun hpO => ?_⟩
    have he2 := hrep_ge2 p hpO hnotS
    have hp_pf : p ∈ n.primeFactors := (mem_erase.mp hpO).2
    have he_ne2 : n.factorization p ≠ 2 := by
      intro h2
      rcases hcond2 with h5d | ⟨hp31, h13d⟩
      · exact hno5 p hpO hnotS (by rw [h2, sq]; exact Nat.dvd_of_mod_eq_zero (by omega))
      · exact hno13 p hp_pf hp31 (by rw [h2, sq]; exact Nat.dvd_of_mod_eq_zero (by omega))
    split_ifs with hb3
    · have he_ne3 : n.factorization p ≠ 3 := by
        intro h3
        simp only [bad3B, bad3A, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
          beq_iff_eq] at hb3
        rcases hb3 with ((h3d | h5d') | h7d) | ⟨hp31, h13d⟩
        · exact hno3 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
        · exact hno5 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
        · exact hno7 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
        · exact hno13 p hp_pf hp31 (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
      omega
    · omega
  have hD_B_notS : ∀ p ∈ Dset bad2B 11 195, p ∉ ({3, 5, 7, 13} : Finset ℕ) := by
    intro p hp
    have hge := mem_Dset_ge bad2B 195 11 p hp
    have hb2 := (mem_Dset_spec bad2B 195 11 p hp).1
    simp only [bad2B, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb2
    simp; omega
  have hfac41 : n.factorization 41 = 2 := by
    apply hforce_extra bad2B bad3B 195 41 (by norm_num) (by norm_num) (by decide)
    · intro hmem; have := (mem_Dset_spec bad2B 195 11 41 hmem).1; norm_num [bad2B] at this
    · exact hD_B
    · exact hD_B_notS
    · exact checkB41_lt
  have h41_pf : 41 ∈ n.primeFactors := mem_pf_of_pos (by omega : 0 < n.factorization 41)
  have hno29 : ∀ q ∈ n.primeFactors, q ≠ 41 → ¬ 29 ∣ 1 + q ^ n.factorization q := by
    intro q hq hq41 hd
    exact collision_two_plus_one hn (by norm_num : Nat.Prime 29) (by norm_num) hfac29
      h41_pf hq (Ne.symm hq41) (by rw [hfac41]; norm_num) hd
  -- Exclude a = 14 (29 | 2^14+1) and a = 18 (13 | 2^18+1), hence 22 ≤ a
  have ha_ne14 : a ≠ 14 := by
    intro h14
    exact hno29 2 h2_mem (by norm_num) (by rw [show n.factorization 2 = 14 from h14]; norm_num)
  have ha_ne18 : a ≠ 18 := by
    intro h18
    exact hno13 2 h2_mem (by norm_num) (by rw [show n.factorization 2 = 18 from h18]; norm_num)
  have ha22 : 22 ≤ a := by omega
  -- Stage C: final contradiction for 22 ≤ a (abstract k so Lean never unfolds 12495)
  have hstageC : ∀ k : ℕ, foldLoss bad2C bad3C acc0 11 k * 4194305 < 8388608 * prec → False := by
    intro k hcheckC
    have hD_C : ∀ p ∈ Dset bad2C 11 k, p.Prime ∧ p ≠ 2 ∧
        2 ≤ (if bad3C p then 4 else 3) ∧
        (p ∈ odds n → (if bad3C p then 4 else 3) ≤ n.factorization p) := by
      intro p hp
      have hge11 := mem_Dset_ge bad2C k 11 p hp
      obtain ⟨hb2, hpr⟩ := mem_Dset_spec bad2C k 11 p hp
      obtain ⟨hprime, hp2⟩ := isOddPrime_sound hpr
      simp only [bad2C, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb2
      obtain ⟨hp13, hcond2⟩ := hb2
      have hnotS : p ∉ ({3, 5, 7, 13} : Finset ℕ) := by simp; omega
      refine ⟨hprime, hp2, by split_ifs <;> omega, fun hpO => ?_⟩
      have he2 := hrep_ge2 p hpO hnotS
      have hp_pf : p ∈ n.primeFactors := (mem_erase.mp hpO).2
      have he_ne2 : n.factorization p ≠ 2 := by
        intro h2
        rcases hcond2 with (h5d | ⟨hp31, h13d⟩) | ⟨hp41, h29d⟩
        · exact hno5 p hpO hnotS (by rw [h2, sq]; exact Nat.dvd_of_mod_eq_zero (by omega))
        · exact hno13 p hp_pf hp31 (by rw [h2, sq]; exact Nat.dvd_of_mod_eq_zero (by omega))
        · exact hno29 p hp_pf hp41 (by rw [h2, sq]; exact Nat.dvd_of_mod_eq_zero (by omega))
      split_ifs with hb3
      · have he_ne3 : n.factorization p ≠ 3 := by
          intro h3
          simp only [bad3C, bad3B, bad3A, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
            beq_iff_eq] at hb3
          rcases hb3 with (((h3d | h5d') | h7d) | ⟨hp31, h13d⟩) | ⟨hp41, h29d⟩
          · exact hno3 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
          · exact hno5 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
          · exact hno7 p hpO hnotS (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
          · exact hno13 p hp_pf hp31 (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
          · exact hno29 p hp_pf hp41 (by rw [h3]; exact Nat.dvd_of_mod_eq_zero (by omega))
        omega
      · omega
    have hD_C_disj : ∀ p ∈ Dset bad2C 11 k, p ∈ odds n → n.factorization p ≠ 1 := by
      intro p hp hpO h1
      have hge := mem_Dset_ge bad2C k 11 p hp
      have hb2 := (mem_Dset_spec bad2C k 11 p hp).1
      simp only [bad2C, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb2
      have hm : p ∈ simple n := mem_filter.mpr ⟨hpO, h1⟩
      rw [hSeq] at hm; simp at hm; omega
    have henvC := envelope_gen (odds n) (Dset bad2C 11 k) n.factorization
      (fun p => if bad3C p then 4 else 3) (fun _ h => odd_data h) hD_C hD_C_disj
    change _ ≤ _ * (∏ p ∈ simple n, gain p) * _ at henvC
    rw [hSeq] at henvC
    have hlo22 : (8388608 / 4194305 : ℚ) ≤ ∏ p ∈ odds n, mass p (n.factorization p) := by
      have h := hlower_of_ge 22 (by norm_num) ha22
      have hv : 2 / mass 2 22 = (8388608 : ℚ) / 4194305 := by unfold mass; norm_num
      rwa [hv] at h
    have hprodC_nn : 0 ≤ ∏ p ∈ Dset bad2C 11 k, loss p (if bad3C p then 4 else 3) :=
      Finset.prod_nonneg (fun p _ => loss_nonneg p _)
    have hfoldC := foldLoss_sound bad2C bad3C prec (by unfold prec; norm_num) k 11 acc0
    have hubC : ∏ p ∈ odds n, mass p (n.factorization p) ≤
        (foldLoss bad2C bad3C acc0 11 k : ℚ) / prec :=
      henvC.trans ((mul_le_mul_of_nonneg_right base_le_acc0 hprodC_nn).trans hfoldC)
    have hltC : (foldLoss bad2C bad3C acc0 11 k : ℚ) / prec < 8388608 / 4194305 := by
      rw [div_lt_div_iff₀ (by unfold prec; norm_num) (by norm_num)]
      exact_mod_cast hcheckC
    linarith
  exact hstageC 12495 checkC_lt

end OMA.P_R3R1H1R1H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1.H1 := by
  intro n hn hcard ha4
  exact OMA.P_R3R1H1R1H1.main_proof n hn hcard ha4
