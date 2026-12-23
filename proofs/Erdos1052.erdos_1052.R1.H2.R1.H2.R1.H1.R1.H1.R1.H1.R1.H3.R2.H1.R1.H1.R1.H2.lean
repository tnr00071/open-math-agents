import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H2`:
In the WitegCross odd-exponent branch (`4 ∣ w - 1`, `Odd (n.factorization w)`,
`2100 ≤ w ≤ 24989`, `2^42 ≤ z`, `128 ≤ padicValNat 2 n`), deterministic backward
closure from `w + 1 ∣ w^e + 1 ∣ 2 * n` leaves only `w ∈ {7933, 16381}`, and both
remaining bases are excluded by exact finite abundance bounds verified in the kernel.
-/

namespace OMA.P_WitegCrossH2

open Finset

/- Part 1: Deterministic 5-step backward-closure filter (`w = 7933 ∨ w = 16381`) -/

private def primesLe163 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

private def primesLe163No31 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

private def hasSmallDiv : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: ds, p =>
    if p == d then false
    else if p % d == 0 then true
    else hasSmallDiv ds p

private def oddPart : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n % 2 == 0 && 0 < n then oddPart f (n / 2) else n

private def chainFails : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x =>
    let m := oddPart 20 (x + 1)
    if m == 1 || m == 31 || m == 223 || m == 607 || m == 6913 then false
    else if Nat.blt m 2100 then true
    else if hasSmallDiv primesLe163No31 m then true
    else if m % 31 == 0 || m % 223 == 0 || m % 607 == 0 then true
    else chainFails f m

private def checkAllW : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let w := 2101 + 4 * k
    let ok := hasSmallDiv primesLe163 w || w == 7933 || w == 16381 || chainFails 5 w
    if ok then checkAllW k else false

private theorem kernel_checkAllW : checkAllW 5723 = true := by
  decide +kernel

private lemma blt_false_of_le {a b : ℕ} (h : a ≤ b) : Nat.blt b a = false :=
  Bool.eq_false_iff.mpr (fun hm => Nat.not_lt.mpr h (Nat.blt_eq.mp hm))

private lemma ble_false_of_lt {a b : ℕ} (h : a < b) : Nat.ble b a = false :=
  Bool.eq_false_iff.mpr (fun hm => Nat.not_le.mpr h (Nat.ble_eq.mp hm))

private lemma checkAllW_at : ∀ K k : ℕ, k < K → checkAllW K = true →
    let w := 2101 + 4 * k
    (hasSmallDiv primesLe163 w || w == 7933 || w == 16381 || chainFails 5 w) = true
  | 0, _, hk, _ => by omega
  | K + 1, k, hk, hchk => by
    unfold checkAllW at hchk
    by_cases hkeq : k = K
    · subst hkeq
      dsimp only at hchk ⊢
      split_ifs at hchk with h
      · exact h
    · have hrest : checkAllW K = true := by
        dsimp only at hchk
        split_ifs at hchk
        · exact hchk
      exact checkAllW_at K k (by omega) hrest

private lemma hasSmallDiv_false_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ ds : List ℕ, (∀ d ∈ ds, 1 < d) → hasSmallDiv ds p = false
  | [], _ => rfl
  | d :: ds, hds => by
    unfold hasSmallDiv
    by_cases hpd : p = d
    · simp [hpd]
    · have hndvd : ¬ d ∣ p := by
        intro hd
        rcases hp.eq_one_or_self_of_dvd d hd with h1 | hself
        · have := hds d (by simp); omega
        · exact hpd hself.symm
      have hmod : p % d ≠ 0 := fun hm => hndvd (Nat.dvd_of_mod_eq_zero hm)
      have hbeq1 : (p == d) = false := beq_false_of_ne hpd
      have hbeq2 : (p % d == 0) = false := beq_false_of_ne hmod
      simp only [hbeq1, hbeq2, Bool.false_eq_true, ↓reduceIte]
      exact hasSmallDiv_false_of_prime hp ds (fun x hx => hds x (by simp [hx]))

private lemma hasSmallDiv_true_exists {m : ℕ} :
    ∀ ds : List ℕ, hasSmallDiv ds m = true → ∃ d ∈ ds, d ∣ m
  | [], h => by simp [hasSmallDiv] at h
  | d :: ds, h => by
    unfold hasSmallDiv at h
    by_cases hmd : m = d
    · simp [hmd] at h
    · have hbeq1 : (m == d) = false := beq_false_of_ne hmd
      simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hdvd : m % d = 0
      · exact ⟨d, by simp, Nat.dvd_of_mod_eq_zero hdvd⟩
      · have hbeq2 : (m % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨q, hqds, hqd⟩ := hasSmallDiv_true_exists ds h
        exact ⟨q, by simp [hqds], hqd⟩

private lemma hasSmallDiv_false_not_dvd {m : ℕ} :
    ∀ ds : List ℕ, (∀ d ∈ ds, d < m) → hasSmallDiv ds m = false → ∀ d ∈ ds, ¬ d ∣ m
  | [], _, _, _, h => by simp at h
  | d :: ds, hlt, h, q, hq => by
    have hdm : d < m := hlt d (by simp)
    have hbeq1 : (m == d) = false := beq_false_of_ne (by omega)
    unfold hasSmallDiv at h
    simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at h
    have hnd : ¬ d ∣ m := by
      intro hd
      have hm0 : m % d = 0 := Nat.mod_eq_zero_of_dvd hd
      simp [hm0] at h
    have hbeq2 : (m % d == 0) = false := beq_false_of_ne (fun hm0 => hnd (Nat.dvd_of_mod_eq_zero hm0))
    simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at h
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hnd
    · exact hasSmallDiv_false_not_dvd ds (fun x hx => hlt x (by simp [hx])) h q hq'

private lemma oddPart_dvd : ∀ f n : ℕ, oddPart f n ∣ n
  | 0, n => dvd_refl n
  | f + 1, n => by
    unfold oddPart
    by_cases h : n % 2 = 0 ∧ 0 < n
    · have hcond : (n % 2 == 0 && 0 < n) = true := by simp [h.1, h.2]
      simp only [hcond, ↓reduceIte]
      exact (oddPart_dvd f (n / 2)).trans ⟨2, by omega⟩
    · have hcond : (n % 2 == 0 && 0 < n) = false := by
        cases h1 : (n % 2 == 0) <;> cases h2 : decide (0 < n) <;> simp_all
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact dvd_refl n

private lemma oddPart_pos : ∀ f n : ℕ, 0 < n → 0 < oddPart f n
  | 0, _, hn => hn
  | f + 1, n, hn => by
    unfold oddPart
    by_cases h2 : n % 2 = 0
    · have hcond : (n % 2 == 0 && 0 < n) = true := by simp [h2, hn]
      simp only [hcond, ↓reduceIte]
      exact oddPart_pos f (n / 2) (by omega)
    · have hcond : (n % 2 == 0 && 0 < n) = false := by simp [h2]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact hn

private lemma oddPart_le : ∀ f n : ℕ, oddPart f n ≤ n
  | 0, _ => le_refl _
  | f + 1, n => by
    unfold oddPart
    by_cases h : n % 2 = 0 ∧ 0 < n
    · have hcond : (n % 2 == 0 && 0 < n) = true := by simp [h.1, h.2]
      simp only [hcond, ↓reduceIte]
      exact le_trans (oddPart_le f (n / 2)) (Nat.div_le_self n 2)
    · have hcond : (n % 2 == 0 && 0 < n) = false := by
        cases h1 : (n % 2 == 0) <;> cases h2 : decide (0 < n) <;> simp_all
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact le_refl _

private lemma oddPart_odd : ∀ f n : ℕ, 0 < n → n < 2 ^ f → ¬ 2 ∣ oddPart f n
  | 0, n, hn, hlt => by simp at hlt; omega
  | f + 1, n, hn, hlt => by
    unfold oddPart
    by_cases h2 : n % 2 = 0
    · have hcond : (n % 2 == 0 && 0 < n) = true := by simp [h2, hn]
      simp only [hcond, ↓reduceIte]
      have hlt' : n / 2 < 2 ^ f := by rw [pow_succ'] at hlt; omega
      exact oddPart_odd f (n / 2) (by omega) hlt'
    · have hcond : (n % 2 == 0 && 0 < n) = false := by simp [h2]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      intro hd; exact h2 (Nat.mod_eq_zero_of_dvd hd)

private lemma oddPart_le_half {f n : ℕ} (hn : 0 < n) (heven : 2 ∣ n) :
    oddPart (f + 1) n ≤ n / 2 := by
  unfold oddPart
  have hcond : (n % 2 == 0 && 0 < n) = true := by
    simp [Nat.mod_eq_zero_of_dvd heven, hn]
  simp only [hcond, ↓reduceIte]
  exact oddPart_le f (n / 2)

private lemma primesLe163No31_spec :
    ∀ d ∈ primesLe163No31, d.Prime ∧ d < 2100 ∧ d ≠ 31 ∧ d ≠ 223 ∧ d ≠ 607 := by
  decide +kernel

private lemma primesLe163_complete :
    ∀ d : ℕ, d ≤ 163 → d.Prime → d = 31 ∨ d ∈ primesLe163No31 := by
  decide +kernel

private lemma dvd_31_223_607_lt2100 :
    ∀ d : ℕ, d < 2100 → d ∣ 31 * 223 * 607 → d = 1 ∨ d = 31 ∨ d = 223 ∨ d = 607 := by
  decide +kernel

private lemma dvd_31_223_607_le403 :
    ∀ d : ℕ, d ≤ 403 → d ∣ 31 * 223 * 607 → d = 1 ∨ d = 31 ∨ d = 223 := by
  decide +kernel

private lemma dvd_31_223_607_of_sqfree {m : ℕ} (hm0 : 0 < m)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ m → q = 31 ∨ q = 223 ∨ q = 607)
    (hsq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ m) :
    m ∣ 31 * 223 * 607 := by
  rw [← Nat.prod_factorization_pow_eq_self hm0.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  have hsub : m.primeFactors ⊆ ({31, 223, 607} : Finset ℕ) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rcases hfac q hqp hqd with rfl | rfl | rfl <;> simp
  have hpow1 : ∏ q ∈ m.primeFactors, q ^ m.factorization q = ∏ q ∈ m.primeFactors, q := by
    apply Finset.prod_congr rfl
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hpos := hqp.factorization_pos_of_dvd hm0.ne' hqd
    have hlt2 : m.factorization q < 2 := by
      by_contra hge
      have h2 : 2 ≤ m.factorization q := by omega
      exact hsq q hqp ((pow_dvd_pow q h2).trans (Nat.ordProj_dvd m q))
    have : m.factorization q = 1 := by omega
    rw [this, pow_one]
  rw [hpow1]
  have hprod_all : (∏ q ∈ ({31, 223, 607} : Finset ℕ), q) = 31 * 223 * 607 := by decide
  rw [← hprod_all]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

private lemma prime_of_no_small_div {m : ℕ} (hm_lo : 2100 ≤ m) (hm_hi : m ≤ 12495)
    (hno : hasSmallDiv primesLe163No31 m = false) (h31 : ¬ 31 ∣ m) : m.Prime := by
  by_contra hnp
  set d := m.minFac
  have hdp : d.Prime := Nat.minFac_prime (by omega)
  have hdd : d ∣ m := Nat.minFac_dvd m
  have hsq : d ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : d ≤ 163 := by nlinarith
  rcases primesLe163_complete d hd_le hdp with h31' | hmem
  · exact h31 (h31' ▸ hdd)
  · exact hasSmallDiv_false_not_dvd primesLe163No31
      (fun x hx => by have := (primesLe163No31_spec x hx).2.1; omega) hno d hmem hdd

set_option maxHeartbeats 600000 in
private lemma chainFails_sound {w : ℕ} {Pbase : Finset ℕ}
    (hw_lo : 2100 ≤ w) (hw_hi : w ≤ 24989)
    (hstep : ∀ x : ℕ, (x = w ∨ x ∈ Pbase) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ x + 1 → q < w →
        (q = 31 ∨ q = 223 ∨ q = 607 ∨ (2100 ≤ q ∧ q ∈ Pbase)) ∧ ¬ q ^ 2 ∣ x + 1) :
    ∀ f x : ℕ, 2100 ≤ x → x ≤ w → Odd x → (x = w ∨ x ∈ Pbase) →
      chainFails f x = true → False
  | 0, _, _, _, _, _, h => by simp [chainFails] at h
  | f + 1, x, hx_lo, hx_le, hx_odd, hx_mem, hchk => by
    unfold chainFails at hchk
    set m := oddPart 20 (x + 1)
    have hx1_pos : 0 < x + 1 := by omega
    have hx1_even : 2 ∣ x + 1 := by rcases hx_odd with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
    have hm_dvd : m ∣ x + 1 := oddPart_dvd 20 (x + 1)
    have hm_pos : 0 < m := oddPart_pos 20 (x + 1) hx1_pos
    have hx1_lt20 : x + 1 < 2 ^ 20 := by
      have : 24990 < 2 ^ 20 := by decide
      omega
    have hm_odd : ¬ 2 ∣ m := oddPart_odd 20 (x + 1) hx1_pos hx1_lt20
    have hm_le_half : m ≤ (x + 1) / 2 := oddPart_le_half hx1_pos hx1_even
    have hm_lt_x : m < x := by omega
    have hm_lt_w : m < w := lt_of_lt_of_le hm_lt_x hx_le
    have hm_le12495 : m ≤ 12495 := by omega
    have hm_q : ∀ q : ℕ, q.Prime → q ∣ m →
        (q = 31 ∨ q = 223 ∨ q = 607 ∨ (2100 ≤ q ∧ q ∈ Pbase)) ∧ ¬ q ^ 2 ∣ m := by
      intro q hqp hqm
      have hq2 : q ≠ 2 := fun h => hm_odd (h ▸ hqm)
      have hql : q < w := lt_of_le_of_lt (Nat.le_of_dvd hm_pos hqm) hm_lt_w
      obtain ⟨h1, h2⟩ := hstep x hx_mem q hqp hq2 (hqm.trans hm_dvd) hql
      exact ⟨h1, fun hsq => h2 (hsq.trans hm_dvd)⟩
    have hnot_stop : (m == 1 || m == 31 || m == 223 || m == 607 || m == 6913) = false := by
      by_contra ht
      have ht' : (m == 1 || m == 31 || m == 223 || m == 607 || m == 6913) = true := by
        cases h : (m == 1 || m == 31 || m == 223 || m == 607 || m == 6913) <;> simp_all
      simp only [ht', ↓reduceIte] at hchk
      exact Bool.false_ne_true hchk
    simp only [hnot_stop, Bool.false_eq_true, ↓reduceIte] at hchk
    have hm_ne_list : m ≠ 1 ∧ m ≠ 31 ∧ m ≠ 223 ∧ m ≠ 607 ∧ m ≠ 6913 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot_stop
      exact ⟨hnot_stop.1.1.1.1, hnot_stop.1.1.1.2, hnot_stop.1.1.2, hnot_stop.1.2, hnot_stop.2⟩
    by_cases hm_lt2100 : m < 2100
    · have hfac : ∀ q : ℕ, q.Prime → q ∣ m → q = 31 ∨ q = 223 ∨ q = 607 := by
        intro q hqp hqm
        have hql : q < 2100 := lt_of_le_of_lt (Nat.le_of_dvd hm_pos hqm) hm_lt2100
        rcases (hm_q q hqp hqm).1 with h | h | h | ⟨hge, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · omega
      have hsq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ m := fun q hqp h2 =>
        (hm_q q hqp ((dvd_pow_self q (by decide : 2 ≠ 0)).trans h2)).2 h2
      have hdvd := dvd_31_223_607_of_sqfree hm_pos hfac hsq
      rcases dvd_31_223_607_lt2100 m hm_lt2100 hdvd with hm1 | hm31 | hm223 | hm607 <;> omega
    · have hblt : Nat.blt m 2100 = false := blt_false_of_le (by omega)
      simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hsd : hasSmallDiv primesLe163No31 m = true
      · obtain ⟨d, hdmem, hdd⟩ := hasSmallDiv_true_exists primesLe163No31 hsd
        obtain ⟨hdp, hd2100, hne31, hne223, hne607⟩ := primesLe163No31_spec d hdmem
        rcases (hm_q d hdp hdd).1 with h | h | h | ⟨hge, _⟩
        · exact hne31 h
        · exact hne223 h
        · exact hne607 h
        · omega
      · have hsd_f : hasSmallDiv primesLe163No31 m = false := Bool.eq_false_iff.mpr hsd
        simp only [hsd_f, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hdiv3 : m % 31 = 0 ∨ m % 223 = 0 ∨ m % 607 = 0
        · have hcontra : ∀ d : ℕ, (d = 31 ∨ d = 223 ∨ d = 607) → d ∣ m → False := by
            intro d hd hdm
            have hd_prime : d.Prime := by rcases hd with rfl | rfl | rfl <;> norm_num
            have hd_ge31 : 31 ≤ d := by rcases hd with rfl | rfl | rfl <;> omega
            set r := m / d
            have hmr : d * r = m := Nat.mul_div_cancel' hdm
            have hr_pos : 0 < r := by
              by_contra h0
              have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
              rw [hr0, mul_zero] at hmr; omega
            have hr_le403 : r ≤ 403 := by nlinarith
            have hfac_r : ∀ q : ℕ, q.Prime → q ∣ r → q = 31 ∨ q = 223 ∨ q = 607 := by
              intro q hqp hqr
              have hql : q ≤ 403 := le_trans (Nat.le_of_dvd hr_pos hqr) hr_le403
              have hqm : q ∣ m := hqr.trans ⟨d, by linarith⟩
              rcases (hm_q q hqp hqm).1 with h | h | h | ⟨hge, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · omega
            have hsq_r : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ r := fun q hqp h2 =>
              (hm_q q hqp ((dvd_pow_self q (by decide : 2 ≠ 0)).trans (h2.trans ⟨d, by linarith⟩))).2
                (h2.trans ⟨d, by linarith⟩)
            have hr_dvd := dvd_31_223_607_of_sqfree hr_pos hfac_r hsq_r
            have hnd_r : ¬ d ∣ r := fun hdr => by
              have hsqd : d ^ 2 ∣ m := by
                rcases hdr with ⟨t, ht⟩
                exact ⟨t, by rw [← hmr, ht, sq]; ring⟩
              exact (hm_q d hd_prime hdm).2 hsqd
            rcases dvd_31_223_607_le403 r hr_le403 hr_dvd with hr1 | hr31 | hr223
            · rw [hr1, mul_one] at hmr
              rcases hd with rfl | rfl | rfl
              · exact hm_ne_list.2.1 hmr.symm
              · exact hm_ne_list.2.2.1 hmr.symm
              · exact hm_ne_list.2.2.2.1 hmr.symm
            · rw [hr31] at hmr hnd_r
              rcases hd with rfl | rfl | rfl
              · exact hnd_r (dvd_refl 31)
              · exact hm_ne_list.2.2.2.2 (by linarith only [hmr])
              · linarith only [hmr, hm_le12495]
            · rw [hr223] at hmr hnd_r
              rcases hd with rfl | rfl | rfl
              · exact hm_ne_list.2.2.2.2 (by linarith only [hmr])
              · exact hnd_r (dvd_refl 223)
              · linarith only [hmr, hm_le12495]
          rcases hdiv3 with h | h | h
          · exact hcontra 31 (Or.inl rfl) (Nat.dvd_of_mod_eq_zero h)
          · exact hcontra 223 (Or.inr (Or.inl rfl)) (Nat.dvd_of_mod_eq_zero h)
          · exact hcontra 607 (Or.inr (Or.inr rfl)) (Nat.dvd_of_mod_eq_zero h)
        · push_neg at hdiv3
          have hcond : (m % 31 == 0 || m % 223 == 0 || m % 607 == 0) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨hdiv3.1, hdiv3.2.1⟩, hdiv3.2.2⟩
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
          have hmp : m.Prime := prime_of_no_small_div (by omega) hm_le12495 hsd_f
            (fun h31 => hdiv3.1 (Nat.mod_eq_zero_of_dvd h31))
          have hm_mem : m ∈ Pbase := by
            rcases (hm_q m hmp (dvd_refl m)).1 with h | h | h | ⟨_, hmem⟩
            · omega
            · omega
            · omega
            · exact hmem
          have hm_odd' : Odd m := Nat.odd_iff.mpr (by omega)
          exact chainFails_sound hw_lo hw_hi hstep f m (by omega) (le_of_lt hm_lt_w) hm_odd'
            (Or.inr hm_mem) hchk

/- Part 2: Pure-Bool structural Graham kernel solver for `w = 7933` and `w = 16381` -/

private def lim43 : ℕ := 8796093022207 -- 2^43 - 1

private def powMod16 (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e =>
    if e == 0 then 1 % m
    else
      let r := powMod16 m f a (e / 16)
      let r2 := (r * r) % m
      let r4 := (r2 * r2) % m
      let r8 := (r4 * r4) % m
      let r16 := (r8 * r8) % m
      (r16 * a ^ (e % 16)) % m

private lemma powMod16_eq (m : ℕ) : ∀ f a e : ℕ, e < 16 ^ f → powMod16 m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]; rfl
  | f + 1, a, e, h => by
    unfold powMod16
    by_cases he : e = 0
    · simp [he]
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
      rw [powMod16_eq m f a (e / 16) hlt]
      have hstep : ∀ x : ℕ,
          let r2 := (x * x) % m
          let r4 := (r2 * r2) % m
          let r8 := (r4 * r4) % m
          let r16 := (r8 * r8) % m
          r16 % m = x ^ 16 % m := by
        intro x
        dsimp only
        have h2 : (x * x) % m = x ^ 2 % m := by rw [sq]
        have h4 : (x ^ 2 % m * (x ^ 2 % m)) % m = x ^ 4 % m := by rw [← Nat.mul_mod, ← pow_add]
        have h8 : (x ^ 4 % m * (x ^ 4 % m)) % m = x ^ 8 % m := by rw [← Nat.mul_mod, ← pow_add]
        have h16' : (x ^ 8 % m * (x ^ 8 % m)) % m = x ^ 16 % m := by rw [← Nat.mul_mod, ← pow_add]
        rw [h2, h4, h8, h16', Nat.mod_mod]
      have h16 := hstep (a ^ (e / 16) % m)
      dsimp only at h16 ⊢
      rw [Nat.mul_mod, h16, ← Nat.pow_mod, ← Nat.mul_mod]
      conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']

private def fastGcd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, a, b => if b == 0 then (if a == 0 then 1 else a) else fastGcd f b (a % b)

private lemma fastGcd_spec : ∀ f a b : ℕ, 0 < fastGcd f a b ∧ fastGcd f a b ∣ a ∧ fastGcd f a b ∣ b
  | 0, a, b => ⟨Nat.zero_lt_one, one_dvd a, one_dvd b⟩
  | f + 1, a, b => by
    unfold fastGcd
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha; simp
      · have hbeq : (a == 0) = false := beq_false_of_ne ha
        simp only [beq_self_eq_true, ↓reduceIte, hbeq, Bool.false_eq_true]
        exact ⟨Nat.pos_of_ne_zero ha, dvd_refl a, dvd_zero a⟩
    · have hbeq : (b == 0) = false := beq_false_of_ne hb
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpos, hdb, hdmod⟩ := fastGcd_spec f b (a % b)
      refine ⟨hpos, ?_, hdb⟩
      have hd := Nat.dvd_add (dvd_mul_of_dvd_left hdb (a / b)) hdmod
      rwa [Nat.div_add_mod] at hd

private def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   223, 233, 13367]

private def notPrimeFast (p : ℕ) : Bool :=
  if Nat.blt p 2 then true
  else if hasSmallDiv smallPrimes p then true
  else if powMod16 p 11 2 (p - 1) != 1 then true
  else false

private lemma fermat_powMod16_eq_one {p a : ℕ} (hp : p.Prime) (hp_lt : p - 1 < 16 ^ 11) (ha : ¬ p ∣ a) :
    powMod16 p 11 a (p - 1) = 1 := by
  rw [powMod16_eq p 11 a (p - 1) hp_lt]
  have : Fact p.Prime := ⟨hp⟩
  have hne : (a : ZMod p) ≠ 0 := fun h0 => ha ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have hferm : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hferm
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod

private lemma notPrimeFast_false_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hplt : p < lim43) :
    notPrimeFast p = false := by
  unfold notPrimeFast
  have hge2 : Nat.blt p 2 = false := blt_false_of_le (by omega)
  have hsd : hasSmallDiv smallPrimes p = false :=
    hasSmallDiv_false_of_prime hp smallPrimes (by decide)
  have hnd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp16 : p - 1 < 16 ^ 11 := by
    have : lim43 ≤ 16 ^ 11 := by decide
    omega
  have hf2 : powMod16 p 11 2 (p - 1) = 1 := fermat_powMod16_eq_one hp hp16 hnd2
  simp [hge2, hsd, hf2]

private def checkPow2 (step : ℕ → ℕ → List ℕ → ℕ → Bool)
    (w q0 n d H hMax1 : ℕ) (kept : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | kf + 1, val2 =>
    if Nat.blt hMax1 val2 then true
    else
      let p := val2 - 1
      let okThis :=
        if Nat.blt p H || p == q0 || p == w || notPrimeFast p then true
        else step (n * (p + 1)) (d * p) (p :: kept) (p + 1)
      if okThis then checkPow2 step w q0 n d H hMax1 kept kf (val2 * 2)
      else false

private def checkPowW (step : ℕ → ℕ → List ℕ → ℕ → Bool)
    (w q0 n d H hMax1 kFuel : ℕ) (kept : List ℕ) : ℕ → ℕ → Bool
  | 0, valW =>
    if Nat.blt hMax1 valW then true
    else checkPow2 step w q0 n d H hMax1 kept kFuel (valW * 2)
  | rem + 1, valW =>
    if Nat.blt hMax1 valW then true
    else if checkPow2 step w q0 n d H hMax1 kept kFuel (valW * 2) then
      checkPowW step w q0 n d H hMax1 kFuel kept rem (valW * w)
    else false

private def checkSubs (step : ℕ → ℕ → List ℕ → ℕ → Bool)
    (w q0 n d H hMax1 kFuel : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], prodVal, kept =>
    if Nat.blt hMax1 prodVal then true
    else checkPowW step w q0 n d H hMax1 kFuel kept 2 prodVal
  | q :: qs, prodVal, kept =>
    if Nat.blt hMax1 prodVal then true
    else if checkSubs step w q0 n d H hMax1 kFuel qs prodVal (q :: kept) then
      checkSubs step w q0 n d H hMax1 kFuel qs (prodVal * q) kept
    else false

private def checkWiteg (w q0 loNum loDen : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, num, den, tops, H =>
    let g := fastGcd 80 num den
    let n := num / g
    let d := den / g
    if Nat.ble (2 * d) n then true
    else if Nat.ble (loNum * d) (loDen * n) then false
    else
      let m := tops.length + 6
      if Nat.blt (n * (H - 1) ^ m * loDen) (loNum * d * (H - 3) ^ m) then true
      else
        let diff := loNum * d - n * loDen
        let hRaw := (2 * m * loNum * d) / diff + 4
        let hMin := 2 * m + 4
        let hMax := if Nat.ble hRaw hMin then hMin else hRaw
        let hMax1 := hMax + 1
        if Nat.ble loNum hMax1 then false
        else checkSubs (checkWiteg w q0 loNum loDen fuel) w q0 n d H hMax1 44 tops 1 []

private theorem kernel_w7933 :
    checkWiteg 7933 3967 998486870474 499243435246 40 1073741824 536977087 [223, 607] 2100 = true := by
  decide +kernel

private theorem kernel_w16381 :
    checkWiteg 16381 8191 8791262068682 4395631034350 40 68719476736 34371000481 [31, 223, 607] 2100 = true := by
  decide +kernel

/- Part 3: Universal forest-peeling and geometric envelope lemmas -/

private lemma ratio_nonneg {a : ℕ} (ha : 2 ≤ a) :
    (0 : ℚ) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have haQ : (2 : ℚ) ≤ a := by exact_mod_cast ha
  exact div_nonneg (by linarith) (by linarith)

private lemma ratio_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have haQ : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma two_mul_dvd_succ {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p + 1) : 2 * q ∣ p + 1 := by
  have h2dvd : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · omega
  have hcop : Nat.Coprime 2 q :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)
  exact hcop.mul_dvd_of_dvd_of_dvd h2dvd hd

/-- Forest-peeling inequality with free slots `S`:
    `∏_{p ∈ rem} (p+1)/p ≤ (∏_{q ∈ S} q/(q-1)) * (∏_{p ∈ roots_S(rem)} (p+1)/(p-1))`. -/
private lemma forest_peel_aux :
    ∀ n : ℕ, ∀ (rem S : Finset ℕ),
      rem.card = n →
      (∀ p ∈ rem, p.Prime ∧ 5 ≤ p) →
      (∀ q ∈ S, q.Prime ∧ 5 ≤ q) →
      Disjoint S rem →
      (∀ q ∈ S ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
      (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
        (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
        (∏ p ∈ rem.filter (fun p => ∀ q ∈ S ∪ rem, ¬ q ∣ p + 1), (((p : ℚ) + 1) / ((p : ℚ) - 1))) := by
  intro n
  induction n with
  | zero =>
    intro rem S hcard _ hS _ _
    have hrem : rem = ∅ := Finset.card_eq_zero.mp hcard
    subst hrem
    simp only [Finset.prod_empty, Finset.filter_empty, mul_one]
    apply Finset.one_le_prod
    intro q hq
    have hqQ : (5 : ℚ) ≤ q := by exact_mod_cast (hS q hq).2
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  | succ n ih =>
    intro rem S hcard hrem hS hdisj huniq
    have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
    set p := rem.min' hne
    have hp_mem : p ∈ rem := Finset.min'_mem rem hne
    have hpp : p.Prime := (hrem p hp_mem).1
    have hp5 : 5 ≤ p := (hrem p hp_mem).2
    set rem' := rem.erase p
    have hcard' : rem'.card = n := by rw [Finset.card_erase_of_mem hp_mem, hcard]; rfl
    have hrem' : ∀ r ∈ rem', r.Prime ∧ 5 ≤ r := fun r hr => hrem r (Finset.mem_of_mem_erase hr)
    have hp_lt : ∀ r ∈ rem', p < r := fun r hr => by
      have hne_rp : r ≠ p := (Finset.mem_erase.mp hr).1
      have hle := Finset.min'_le rem r (Finset.mem_of_mem_erase hr)
      omega
    have hno_rem'_dvd_p : ∀ r ∈ rem', ¬ r ∣ p + 1 := by
      intro r hr hrp
      have h2r : 2 * r ≤ p + 1 :=
        Nat.le_of_dvd (by omega) (two_mul_dvd_succ hpp (by omega) (hrem' r hr).1 (by have := (hrem' r hr).2; omega) hrp)
      have := hp_lt r hr
      omega
    have hprod_split :
        (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) =
          (((p : ℚ) + 1) / (p : ℚ)) * (∏ r ∈ rem', (((r : ℚ) + 1) / (r : ℚ))) :=
      (Finset.mul_prod_erase rem _ hp_mem).symm
    have hcancel : (((p : ℚ) + 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) =
        ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      have hpQ : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      have h1 : (p : ℚ) ≠ 0 := by linarith
      have h2 : (p : ℚ) - 1 ≠ 0 := by linarith
      field_simp
    have hroots_nn : ∀ T : Finset ℕ, (∀ x ∈ T, 5 ≤ x) →
        (0 : ℚ) ≤ ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      fun T hT => Finset.prod_nonneg (fun x hx => ratio_nonneg (by have := hT x hx; omega))
    have hS_nn : ∀ T : Finset ℕ, (∀ x ∈ T, 5 ≤ x) →
        (0 : ℚ) ≤ ∏ x ∈ T, ((x : ℚ) / ((x : ℚ) - 1)) :=
      fun T hT => Finset.prod_nonneg (fun x hx => by
        have hxQ : (5 : ℚ) ≤ x := by exact_mod_cast hT x hx
        exact div_nonneg (by linarith) (by linarith))
    by_cases hparent : ∃ q ∈ S, q ∣ p + 1
    · obtain ⟨q, hqS, hqp⟩ := hparent
      have hqp_pr : q.Prime := (hS q hqS).1
      have hq5 : 5 ≤ q := (hS q hqS).2
      set S' := insert p (S.erase q)
      have hp_not_Sq : p ∉ S.erase q := fun hm =>
        (Finset.disjoint_left.mp hdisj) (Finset.mem_of_mem_erase hm) hp_mem
      have hS' : ∀ x ∈ S', x.Prime ∧ 5 ≤ x := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨hpp, hp5⟩
        · exact hS x (Finset.mem_of_mem_erase hx')
      have hdisj' : Disjoint S' rem' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact (Finset.mem_erase.mp hx2).1 rfl
        · exact (Finset.disjoint_left.mp hdisj) (Finset.mem_of_mem_erase hx1') (Finset.mem_of_mem_erase hx2)
      have huniq' : ∀ x ∈ S' ∪ rem', (∑ r ∈ rem', (r + 1).factorization x) ≤ 1 := by
        intro x hx
        have hx_old : x ∈ S ∪ rem := by
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · exact Finset.mem_union_right _ hp_mem
            · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hx1')
          · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hx2)
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p rem)
          (fun _ _ _ => Nat.zero_le _)) (huniq x hx_old)
      have hno_q_rem' : ∀ r ∈ rem', ¬ q ∣ r + 1 := by
        intro r hr hqr
        have hne_pr : p ≠ r := (Finset.mem_erase.mp hr).1.symm
        have hpair : ({p, r} : Finset ℕ) ⊆ rem := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hp_mem
          · exact Finset.mem_of_mem_erase hr
        have hsum := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _))
          (huniq q (Finset.mem_union_left _ hqS))
        rw [Finset.sum_pair hne_pr] at hsum
        have hp1 : 1 ≤ (p + 1).factorization q := hqp_pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) hqp
        have hr1 : 1 ≤ (r + 1).factorization q := hqp_pr.factorization_pos_of_dvd (Nat.succ_ne_zero r) hqr
        exact absurd (Nat.add_le_add hp1 hr1) (Nat.not_le.mpr (Nat.lt_succ_of_le hsum))
      have hroots_eq :
          rem'.filter (fun r => ∀ x ∈ S' ∪ rem', ¬ x ∣ r + 1) =
          rem.filter (fun r => ∀ x ∈ S ∪ rem, ¬ x ∣ r + 1) := by
        ext r
        simp only [Finset.mem_filter, rem', Finset.mem_erase]
        constructor
        · rintro ⟨⟨hne, hrm⟩, hall⟩
          refine ⟨hrm, fun x hx hxr => ?_⟩
          rcases Finset.mem_union.mp hx with hxS | hxR
          · by_cases hxq : x = q
            · subst hxq; exact hno_q_rem' r (Finset.mem_erase.mpr ⟨hne, hrm⟩) hxr
            · exact hall x (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxq, hxS⟩))) hxr
          · by_cases hxp : x = p
            · subst hxp; exact hall p (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hxr
            · exact hall x (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxp, hxR⟩)) hxr
        · rintro ⟨hrm, hall⟩
          have hne : r ≠ p := by
            rintro rfl
            exact hall q (Finset.mem_union_left _ hqS) hqp
          refine ⟨⟨hne, hrm⟩, fun x hx hxr => ?_⟩
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · exact hall p (Finset.mem_union_right _ hp_mem) hxr
            · exact hall x (Finset.mem_union_left _ (Finset.mem_of_mem_erase hx1')) hxr
          · exact hall x (Finset.mem_union_right _ (Finset.mem_of_mem_erase hx2)) hxr
      have hih := ih rem' S' hcard' hrem' hS' hdisj' huniq'
      rw [hroots_eq, Finset.prod_insert hp_not_Sq] at hih
      rw [hprod_split]
      have hS_split : (∏ x ∈ S, ((x : ℚ) / ((x : ℚ) - 1))) =
          ((q : ℚ) / ((q : ℚ) - 1)) * (∏ x ∈ S.erase q, ((x : ℚ) / ((x : ℚ) - 1))) :=
        (Finset.mul_prod_erase S _ hqS).symm
      rw [hS_split]
      have h2q : 2 * q ≤ p + 1 :=
        Nat.le_of_dvd (by omega) (two_mul_dvd_succ hpp (by omega) hqp_pr (by omega) hqp)
      have hstep_rat : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have hqQ : (5 : ℚ) ≤ q := by exact_mod_cast hq5
        have h2qQ : 2 * (q : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast h2q
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ))
      have hrearr :
          (((p : ℚ) + 1) / (p : ℚ)) *
            (((p : ℚ) / ((p : ℚ) - 1)) * (∏ x ∈ S.erase q, ((x : ℚ) / ((x : ℚ) - 1))) *
              (∏ r ∈ rem.filter (fun r => ∀ x ∈ S ∪ rem, ¬ x ∣ r + 1), (((r : ℚ) + 1) / ((r : ℚ) - 1)))) =
          (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
            ((∏ x ∈ S.erase q, ((x : ℚ) / ((x : ℚ) - 1))) *
              (∏ r ∈ rem.filter (fun r => ∀ x ∈ S ∪ rem, ¬ x ∣ r + 1), (((r : ℚ) + 1) / ((r : ℚ) - 1)))) := by
        rw [← hcancel]; ring
      rw [hrearr] at hmul
      have hrest_nn :
          (0 : ℚ) ≤ (∏ x ∈ S.erase q, ((x : ℚ) / ((x : ℚ) - 1))) *
            (∏ r ∈ rem.filter (fun r => ∀ x ∈ S ∪ rem, ¬ x ∣ r + 1), (((r : ℚ) + 1) / ((r : ℚ) - 1))) :=
        mul_nonneg (hS_nn _ (fun x hx => (hS x (Finset.mem_of_mem_erase hx)).2))
          (hroots_nn _ (fun r hr => (hrem r (Finset.mem_filter.mp hr).1).2))
      exact hmul.trans (by
        have hle := mul_le_mul_of_nonneg_right hstep_rat hrest_nn
        linarith)
    · -- No q ∈ S divides p + 1, so p IS a root!
      push_neg at hparent
      set S' := insert p S
      have hp_not_S : p ∉ S := fun hm => (Finset.disjoint_left.mp hdisj) hm hp_mem
      have hS' : ∀ x ∈ S', x.Prime ∧ 5 ≤ x := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨hpp, hp5⟩
        · exact hS x hx'
      have hdisj' : Disjoint S' rem' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact (Finset.mem_erase.mp hx2).1 rfl
        · exact (Finset.disjoint_left.mp hdisj) hx1' (Finset.mem_of_mem_erase hx2)
      have huniq' : ∀ x ∈ S' ∪ rem', (∑ r ∈ rem', (r + 1).factorization x) ≤ 1 := by
        intro x hx
        have hx_old : x ∈ S ∪ rem := by
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · exact Finset.mem_union_right _ hp_mem
            · exact Finset.mem_union_left _ hx1'
          · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hx2)
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p rem)
          (fun _ _ _ => Nat.zero_le _)) (huniq x hx_old)
      have hroots_eq :
          rem.filter (fun r => ∀ x ∈ S ∪ rem, ¬ x ∣ r + 1) =
          insert p (rem'.filter (fun r => ∀ x ∈ S' ∪ rem', ¬ x ∣ r + 1)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert, rem', Finset.mem_erase]
        constructor
        · rintro ⟨hrm, hall⟩
          by_cases hrp : r = p
          · exact Or.inl hrp
          · right
            refine ⟨⟨hrp, hrm⟩, fun x hx hxr => ?_⟩
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
              · exact hall p (Finset.mem_union_right _ hp_mem) hxr
              · exact hall x (Finset.mem_union_left _ hx1') hxr
            · exact hall x (Finset.mem_union_right _ (Finset.mem_of_mem_erase hx2)) hxr
        · rintro (rfl | ⟨⟨hne, hrm⟩, hall⟩)
          · refine ⟨hp_mem, fun x hx hxp => ?_⟩
            rcases Finset.mem_union.mp hx with hxS | hxR
            · exact hparent x hxS hxp
            · by_cases hxp' : x = p
              · subst hxp'; exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
                  ((Nat.dvd_add_right (dvd_refl p)).mp hxp)
              · exact hno_rem'_dvd_p x (Finset.mem_erase.mpr ⟨hxp', hxR⟩) hxp
          · refine ⟨hrm, fun x hx hxr => ?_⟩
            rcases Finset.mem_union.mp hx with hxS | hxR
            · exact hall x (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxS)) hxr
            · by_cases hxp : x = p
              · subst hxp; exact hall p (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hxr
              · exact hall x (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxp, hxR⟩)) hxr
      have hp_not_roots' : p ∉ rem'.filter (fun r => ∀ x ∈ S' ∪ rem', ¬ x ∣ r + 1) := fun hm =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
      have hih := ih rem' S' hcard' hrem' hS' hdisj' huniq'
      rw [Finset.prod_insert hp_not_S] at hih
      rw [hprod_split, hroots_eq, Finset.prod_insert hp_not_roots']
      have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ))
      have hrearr :
          (((p : ℚ) + 1) / (p : ℚ)) *
            (((p : ℚ) / ((p : ℚ) - 1)) * (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
              (∏ r ∈ rem'.filter (fun r => ∀ x ∈ S' ∪ rem', ¬ x ∣ r + 1), (((r : ℚ) + 1) / ((r : ℚ) - 1)))) =
          (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
            ((((p : ℚ) + 1) / ((p : ℚ) - 1)) *
              (∏ r ∈ rem'.filter (fun r => ∀ x ∈ S' ∪ rem', ¬ x ∣ r + 1), (((r : ℚ) + 1) / ((r : ℚ) - 1)))) := by
        rw [← hcancel]; ring
      rwa [hrearr] at hmul

private lemma forest_peel {rem : Finset ℕ}
    (hrem : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p)
    (huniq : ∀ q ∈ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      ∏ p ∈ rem.filter (fun p => ∀ r ∈ rem, ¬ r ∣ p + 1), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
  have h := forest_peel_aux rem.card rem ∅ rfl hrem (by simp) (Finset.disjoint_empty_left _) (by simpa using huniq)
  simpa using h

/-- Exact telescoping product bound over powers of 2 times a fixed `M`:
    `∏_{p ∈ S} (p+1)/(p-1) ≤ U / (U - 4)` whenever `p + 1 = 2^k * M ≥ U ≥ 5`. -/
private lemma prod_pow2_mul_le :
    ∀ n : ℕ, ∀ (S : Finset ℕ) (M U : ℕ),
      S.card = n → 1 ≤ M → 5 ≤ U →
      (∀ p ∈ S, U ≤ p + 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * M) →
      (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ (U : ℚ) / ((U : ℚ) - 4) := by
  intro n
  induction n with
  | zero =>
    intro S M U hcard _ hU _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp only [Finset.prod_empty]
    have hUQ : (5 : ℚ) ≤ U := by exact_mod_cast hU
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  | succ n ih =>
    intro S M U hcard hM hU hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p := S.min' hne
    have hp_mem : p ∈ S := Finset.min'_mem S hne
    obtain ⟨hUp, k0, hk0, hpk0⟩ := hS p hp_mem
    set S' := S.erase p
    have hcard' : S'.card = n := by rw [Finset.card_erase_of_mem hp_mem, hcard]; rfl
    have hS' : ∀ q ∈ S', 2 * (p + 1) ≤ q + 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ q + 1 = 2 ^ k * M := by
      intro q hq
      have hqm := Finset.mem_of_mem_erase hq
      have hne_qp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hle_pq : p ≤ q := Finset.min'_le S q hqm
      obtain ⟨_, k, hk, hqk⟩ := hS q hqm
      have hk0_lt : k0 < k := by
        by_contra hge
        have hpow : 2 ^ k ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ k * M ≤ 2 ^ k0 * M := Nat.mul_le_mul_right M hpow
        omega
      have hpow : 2 ^ (k0 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 2 ^ (k0 + 1) * M ≤ 2 ^ k * M := Nat.mul_le_mul_right M hpow
      rw [pow_succ', mul_assoc] at hmul
      exact ⟨by omega, k, hk, hqk⟩
    have hih := ih S' M (2 * (p + 1)) hcard' hM (by omega) hS'
    rw [← Finset.mul_prod_erase S _ hp_mem]
    have hpQ : (4 : ℚ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    have hUQ : (5 : ℚ) ≤ U := by exact_mod_cast hU
    have hUpQ : (U : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hUp
    have hsimp : ((2 * (p + 1) : ℕ) : ℚ) / (((2 * (p + 1) : ℕ) : ℚ) - 4) = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      push_cast
      have h1 : 2 * ((p : ℚ) + 1) - 4 = 2 * ((p : ℚ) - 1) := by ring
      rw [h1]
      have h2 : (p : ℚ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hsimp] at hih
    have hp2 : 2 ≤ p := by omega
    have hmul := mul_le_mul_of_nonneg_left hih (ratio_nonneg hp2)
    have hsq : (((p : ℚ) + 1) / ((p : ℚ) - 1)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        ((p : ℚ) + 1) / ((p : ℚ) - 3) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith
    have hanti : ((p : ℚ) + 1) / ((p : ℚ) - 3) ≤ (U : ℚ) / ((U : ℚ) - 4) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact hmul.trans (hsq.trans hanti)

/-- Exact telescoping product bound over geometric progression `r^a * B` (`5 ≤ r`, `1 ≤ c ≤ 4`):
    `∏_{a ∈ A} (r^a * B) / (r^a * B - c) ≤ U / (U - (c + 1))`. -/
private lemma prod_geom_le :
    ∀ n : ℕ, ∀ (A : Finset ℕ) (r B c U : ℕ),
      A.card = n → 5 ≤ r → 1 ≤ B → 1 ≤ c → c ≤ 4 → c + 2 ≤ U →
      (∀ a ∈ A, U ≤ r ^ a * B) →
      (∏ a ∈ A, (((r ^ a * B : ℕ) : ℚ) / (((r ^ a * B : ℕ) : ℚ) - (c : ℚ)))) ≤
        (U : ℚ) / ((U : ℚ) - ((c + 1 : ℕ) : ℚ)) := by
  intro n
  induction n with
  | zero =>
    intro A r B c U hcard _ _ _ _ hU _
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hA
    simp only [Finset.prod_empty]
    have hUQ : ((c + 1 : ℕ) : ℚ) < U := by exact_mod_cast (show c + 1 < U by omega)
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  | succ n ih =>
    intro A r B c U hcard hr hB hc1 hc4 hU hA
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    set a0 := A.min' hne
    have ha0_mem : a0 ∈ A := Finset.min'_mem A hne
    have hUa0 : U ≤ r ^ a0 * B := hA a0 ha0_mem
    set u := r ^ a0 * B
    set A' := A.erase a0
    have hcard' : A'.card = n := by rw [Finset.card_erase_of_mem ha0_mem, hcard]; rfl
    have hA' : ∀ a ∈ A', 5 * u ≤ r ^ a * B := by
      intro a ha
      have ham := Finset.mem_of_mem_erase ha
      have hne_a : a ≠ a0 := (Finset.mem_erase.mp ha).1
      have hle_a : a0 ≤ a := Finset.min'_le A a ham
      have hpow : r ^ (a0 + 1) ≤ r ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : r ^ (a0 + 1) * B ≤ r ^ a * B := Nat.mul_le_mul_right B hpow
      rw [pow_succ', mul_assoc] at hmul
      have h5 : 5 * u ≤ r * u := Nat.mul_le_mul_right u hr
      exact le_trans h5 hmul
    have hih := ih A' r B c (5 * u) hcard' hr hB hc1 hc4 (by omega) hA'
    rw [← Finset.mul_prod_erase A _ ha0_mem]
    have huQ : ((c + 2 : ℕ) : ℚ) ≤ u := by exact_mod_cast (le_trans hU hUa0)
    have hcQ1 : (1 : ℚ) ≤ c := by exact_mod_cast hc1
    have hcQ4 : (c : ℚ) ≤ 4 := by exact_mod_cast hc4
    have hUQ : ((c + 2 : ℕ) : ℚ) ≤ U := by exact_mod_cast hU
    have hUuQ : (U : ℚ) ≤ u := by exact_mod_cast hUa0
    push_cast at huQ hUQ ⊢
    have hnn : (0 : ℚ) ≤ (u : ℚ) / ((u : ℚ) - (c : ℚ)) := div_nonneg (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hih hnn
    have hstep : ((u : ℚ) / ((u : ℚ) - (c : ℚ))) * ((5 * (u : ℚ)) / (5 * (u : ℚ) - ((c : ℚ) + 1))) ≤
        (u : ℚ) / ((u : ℚ) - ((c : ℚ) + 1)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      have hcu : (0 : ℚ) ≤ (4 - (c : ℚ)) * (u : ℚ) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hanti : (u : ℚ) / ((u : ℚ) - ((c : ℚ) + 1)) ≤ (U : ℚ) / ((U : ℚ) - ((c : ℚ) + 1)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h5cast : ((5 * u : ℕ) : ℚ) = 5 * (u : ℚ) := by push_cast; ring
    have hc1cast : ((c + 1 : ℕ) : ℚ) = (c : ℚ) + 1 := by push_cast; ring
    rw [h5cast, hc1cast] at hmul
    have hres := hmul.trans (hstep.trans hanti)
    simpa [u] using hres

/-- Combined envelope bound for `WitegCross H2` with repeated primes `w` and `z`:
    `∏_{p ∈ rem} (p+1)/p ≤ ((H-1)/(H-3))^(tops.card + 6) * (w^3 / (w^3 - 3)) * (z / (z - 4))`. -/
private theorem rem_prod_le_wz {rem tops : Finset ℕ} {H w z : ℕ}
    (hH : 5 ≤ H) (hw_pr : w.Prime) (hw5 : 5 ≤ w) (hz_pr : z.Prime) (hz5 : 5 ≤ z) (hwz : w ≠ z)
    (hrem : ∀ p ∈ rem, p.Prime ∧ H ≤ p)
    (hclosed : ∀ p ∈ rem, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ w → q ≠ z → q ∣ p + 1 → q ∈ tops ∨ q ∈ rem)
    (huniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ w → q ≠ z → (∑ p ∈ rem, (p + 1).factorization q) ≤ 1)
    (htop_ne : ∀ q ∈ tops, q.Prime ∧ q ≠ 2 ∧ q ≠ w ∧ q ≠ z)
    (hrem_ne : ∀ p ∈ rem, p ≠ 2 ∧ p ≠ w ∧ p ≠ z) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ (tops.card + 6) *
      (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) *
      ((z : ℚ) / ((z : ℚ) - 4)) := by
  have hpeel := forest_peel
    (fun p hp => ⟨(hrem p hp).1, le_trans hH (hrem p hp).2⟩)
    (fun q hq => huniq q (hrem q hq).1 (hrem_ne q hq).1 (hrem_ne q hq).2.1 (hrem_ne q hq).2.2)
  set roots := rem.filter (fun p => ∀ r ∈ rem, ¬ r ∣ p + 1)
  -- Partition roots into R_tops (divisible by some q ∈ tops) and R_pure (only 2, w, z divide p + 1)
  set R_tops := roots.filter (fun p => ∃ q ∈ tops, q ∣ p + 1)
  set R_pure := roots.filter (fun p => ¬ ∃ q ∈ tops, q ∣ p + 1)
  have hroots_split : (∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1))) =
      (∏ p ∈ R_tops, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_pure, (((p : ℚ) + 1) / ((p : ℚ) - 1))) :=
    (Finset.prod_filter_mul_prod_filter_not roots (fun p => ∃ q ∈ tops, q ∣ p + 1) _).symm
  -- 1) Bound R_tops: at most tops.card elements, each ≥ H!
  have hR_tops_card : R_tops.card ≤ tops.card := by
    have hchoose : ∀ p ∈ R_tops, ∃ q ∈ tops, q ∣ p + 1 := fun p hp => (Finset.mem_filter.mp hp).2
    choose f hf_mem hf_dvd using hchoose
    have hinj : Set.InjOn (fun p => if hp : p ∈ R_tops then f p hp else 0) (R_tops : Set ℕ) := by
      intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe] at hp1 hp2
      simp only [dif_pos hp1, dif_pos hp2] at heq
      by_contra hne
      set q := f p1 hp1
      have hq_mem : q ∈ tops := hf_mem p1 hp1
      have hq1 : q ∣ p1 + 1 := hf_dvd p1 hp1
      have hq2 : q ∣ p2 + 1 := heq ▸ hf_dvd p2 hp2
      have hp1_rem : p1 ∈ rem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1
      have hp2_rem : p2 ∈ rem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1
      have hpair : ({p1, p2} : Finset ℕ) ⊆ rem := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      obtain ⟨hqp, hq2', hqw, hqz⟩ := htop_ne q hq_mem
      have hsum := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _))
        (huniq q hqp hq2' hqw hqz)
      rw [Finset.sum_pair hne] at hsum
      have h1 : 1 ≤ (p1 + 1).factorization q := hqp.factorization_pos_of_dvd (Nat.succ_ne_zero p1) hq1
      have h2 : 1 ≤ (p2 + 1).factorization q := hqp.factorization_pos_of_dvd (Nat.succ_ne_zero p2) hq2
      exact absurd (Nat.add_le_add h1 h2) (Nat.not_le.mpr (Nat.lt_succ_of_le hsum))
    have hmaps : Set.MapsTo (fun p => if hp : p ∈ R_tops then f p hp else 0) (R_tops : Set ℕ) (tops : Set ℕ) := by
      intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      simp only [dif_pos hp]
      exact hf_mem p hp
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  have hR_tops_le : (∏ p ∈ R_tops, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.card := by
    have h1 : (∏ p ∈ R_tops, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
        ∏ _p ∈ R_tops, (((H : ℚ) + 1) / ((H : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun p hp => ratio_nonneg (by have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2; omega))
        (fun p hp => ratio_anti (by omega) (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2)
    rw [Finset.prod_const] at h1
    have hge1 : (1 : ℚ) ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
      have hHQ : (5 : ℚ) ≤ H := by exact_mod_cast hH
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact h1.trans (pow_le_pow_right₀ hge1 hR_tops_card)
  -- 2) Every p ∈ R_pure has p + 1 = 2^k * w^a * z^b (with k ≥ 1)!
  have hpure_form : ∀ p ∈ R_pure,
      let k := (p + 1).factorization 2
      let a := (p + 1).factorization w
      let b := (p + 1).factorization z
      1 ≤ k ∧ p + 1 = 2 ^ k * (w ^ a * z ^ b) := by
    intro p hp
    have hp_roots := (Finset.mem_filter.mp hp).1
    have hp_no_tops := (Finset.mem_filter.mp hp).2
    have hp_rem := (Finset.mem_filter.mp hp_roots).1
    have hp_no_rem := (Finset.mem_filter.mp hp_roots).2
    have hpp := (hrem p hp_rem).1
    have hp5 : 5 ≤ p := le_trans hH (hrem p hp_rem).2
    have h2p : 2 ∣ p + 1 := by
      rcases hpp.eq_two_or_odd with rfl | hodd
      · omega
      · omega
    have hk1 : 1 ≤ (p + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) h2p
    have hrec := Nat.prod_factorization_pow_eq_self (show p + 1 ≠ 0 by omega)
    rw [Finsupp.prod, Nat.support_factorization] at hrec
    have hsub : (p + 1).primeFactors ⊆ ({2, w, z} : Finset ℕ) := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      by_cases h2 : q = 2
      · simp [h2]
      · by_cases hw : q = w
        · simp [hw]
        · by_cases hz : q = z
          · simp [hz]
          · rcases hclosed p hp_rem q hqp h2 hw hz hqd with ht | hr
            · exact absurd ⟨q, ht, hqd⟩ hp_no_tops
            · exact absurd hqd (hp_no_rem q hr)
    have hprod_eq : (∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q) =
        2 ^ (p + 1).factorization 2 * (w ^ (p + 1).factorization w * z ^ (p + 1).factorization z) := by
      rw [Finset.prod_subset hsub]
      · have h2w : (2 : ℕ) ≠ w := by omega
        have h2z : (2 : ℕ) ≠ z := by omega
        rw [Finset.prod_insert (by simp [h2w, h2z]), Finset.prod_pair hwz]
      · intro x _ hnot
        have h0 : (p + 1).factorization x = 0 := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnot
          exact hnot
        rw [h0, pow_zero]
    exact ⟨hk1, by rw [← hprod_eq, hrec]⟩
  -- Split R_pure into R_z (b ≥ 1) and R_noz (b = 0), then R_noz into R_w0, R_w1, R_w2, R_w3!
  set R_z := R_pure.filter (fun p => 1 ≤ (p + 1).factorization z)
  set R_noz := R_pure.filter (fun p => ¬ 1 ≤ (p + 1).factorization z)
  have hpure_split : (∏ p ∈ R_pure, (((p : ℚ) + 1) / ((p : ℚ) - 1))) =
      (∏ p ∈ R_z, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_noz, (((p : ℚ) + 1) / ((p : ℚ) - 1))) :=
    (Finset.prod_filter_mul_prod_filter_not R_pure _ _).symm
  -- Split R_noz into a = 0, 1, 2 and a ≥ 3:
  set R_w012 := R_noz.filter (fun p => (p + 1).factorization w ≤ 2)
  set R_w3 := R_noz.filter (fun p => ¬ (p + 1).factorization w ≤ 2)
  have hnoz_split : (∏ p ∈ R_noz, (((p : ℚ) + 1) / ((p : ℚ) - 1))) =
      (∏ p ∈ R_w012, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_w3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) :=
    (Finset.prod_filter_mul_prod_filter_not R_noz _ _).symm
  -- Bound R_w012 via fibers a = 0, 1, 2:
  have hR_w012_le : (∏ p ∈ R_w012, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 3)) ^ 3 := by
    have hfib : (∏ p ∈ R_w012, (((p : ℚ) + 1) / ((p : ℚ) - 1))) =
        ∏ a ∈ ({0, 1, 2} : Finset ℕ),
          ∏ p ∈ R_w012.filter (fun p => (p + 1).factorization w = a), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun p => (p + 1).factorization w)]
      intro p hp
      have ha : (p + 1).factorization w ≤ 2 := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hfib]
    calc (∏ a ∈ ({0, 1, 2} : Finset ℕ),
            ∏ p ∈ R_w012.filter (fun p => (p + 1).factorization w = a), (((p : ℚ) + 1) / ((p : ℚ) - 1)))
        ≤ ∏ _a ∈ ({0, 1, 2} : Finset ℕ), (((H : ℚ) + 1) / ((H : ℚ) - 3)) := by
          apply Finset.prod_le_prod
          · intro a _
            exact Finset.prod_nonneg (fun p hp => by
              have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).1
              exact ratio_nonneg (by have := (hrem p hpr).2; omega))
          · intro a _
            have hbound := prod_pow2_mul_le _ (R_w012.filter (fun p => (p + 1).factorization w = a))
              (w ^ a) (H + 1) rfl (pow_pos (Nat.lt_of_lt_of_le (by decide) hw5) a) (by omega) (fun p hp => by
                have hpa : (p + 1).factorization w = a := (Finset.mem_filter.mp hp).2
                have hp_noz := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
                have hp_pure := (Finset.mem_filter.mp hp_noz).1
                have hpb0 : (p + 1).factorization z = 0 := by have := (Finset.mem_filter.mp hp_noz).2; omega
                have hp_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_pure).1).1
                obtain ⟨hk1, hform⟩ := hpure_form p hp_pure
                rw [hpa, hpb0, pow_zero, mul_one] at hform
                exact ⟨by have := (hrem p hp_rem).2; omega, (p + 1).factorization 2, hk1, hform⟩)
            have hHeq : ((H + 1 : ℕ) : ℚ) / (((H + 1 : ℕ) : ℚ) - 4) = ((H : ℚ) + 1) / ((H : ℚ) - 3) := by
              push_cast; ring_nf
            rwa [hHeq] at hbound
      _ = (((H : ℚ) + 1) / ((H : ℚ) - 3)) ^ 3 := by
          rw [Finset.prod_const]; rfl
  -- Bound R_w3 via fibers over a ≥ 3 and prod_geom_le:
  have hR_w3_le : (∏ p ∈ R_w3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) := by
    set A := R_w3.image (fun p => (p + 1).factorization w)
    have hfib : (∏ p ∈ R_w3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) =
        ∏ a ∈ A, ∏ p ∈ R_w3.filter (fun p => (p + 1).factorization w = a), (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      (Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
    rw [hfib]
    have h1 : (∏ a ∈ A, ∏ p ∈ R_w3.filter (fun p => (p + 1).factorization w = a), (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
        ∏ a ∈ A, (((w ^ a * 1 : ℕ) : ℚ) / (((w ^ a * 1 : ℕ) : ℚ) - (2 : ℕ))) := by
      apply Finset.prod_le_prod
      · intro a _
        exact Finset.prod_nonneg (fun p hp => by
          have hp_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).1
          exact ratio_nonneg (by have := (hrem p hp_rem).2; omega))
      · intro a ha
        obtain ⟨p0, hp0_mem, hp0_eq⟩ := Finset.mem_image.mp ha
        have ha3 : 3 ≤ a := by have := (Finset.mem_filter.mp hp0_mem).2; omega
        have hwa_ge : 5 ≤ 2 * w ^ a := by
          have : 5 ≤ w ^ a := le_trans hw5 (le_self_pow₀ (by omega) (by omega))
          omega
        have hbound := prod_pow2_mul_le _ (R_w3.filter (fun p => (p + 1).factorization w = a))
          (w ^ a) (2 * w ^ a) rfl (pow_pos (Nat.lt_of_lt_of_le (by decide) hw5) a) hwa_ge (fun p hp => by
            have hpa : (p + 1).factorization w = a := (Finset.mem_filter.mp hp).2
            have hp_noz := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            have hp_pure := (Finset.mem_filter.mp hp_noz).1
            have hpb0 : (p + 1).factorization z = 0 := by have := (Finset.mem_filter.mp hp_noz).2; omega
            obtain ⟨hk1, hform⟩ := hpure_form p hp_pure
            rw [hpa, hpb0, pow_zero, mul_one] at hform
            have h2k : 2 ≤ 2 ^ (p + 1).factorization 2 := by
              simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk1
            exact ⟨by rw [hform]; exact Nat.mul_le_mul_right _ h2k, (p + 1).factorization 2, hk1, hform⟩)
        have hsimp : ((2 * w ^ a : ℕ) : ℚ) / (((2 * w ^ a : ℕ) : ℚ) - 4) =
            ((w ^ a * 1 : ℕ) : ℚ) / (((w ^ a * 1 : ℕ) : ℚ) - (2 : ℕ)) := by
          push_cast
          have hwQ : (5 : ℚ) ≤ w ^ a := by
            exact_mod_cast le_trans hw5 (le_self_pow₀ (by omega) (by omega))
          have h1' : 2 * (w : ℚ) ^ a - 4 = 2 * ((w : ℚ) ^ a - 2) := by ring
          rw [h1']
          have h2' : (w : ℚ) ^ a - 2 ≠ 0 := by linarith
          field_simp
        rwa [hsimp] at hbound
    have hgeom := prod_geom_le A.card A w 1 2 (w ^ 3) rfl hw5 (by decide) (by decide) (by decide)
      (by have : 5 ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left hw5 3; omega) (fun a ha => by
        obtain ⟨p0, hp0_mem, hp0_eq⟩ := Finset.mem_image.mp ha
        have ha3 : 3 ≤ a := by have := (Finset.mem_filter.mp hp0_mem).2; omega
        rw [mul_one]
        exact Nat.pow_le_pow_right (by omega) ha3)
    have hcast : ((w ^ 3 : ℕ) : ℚ) / (((w ^ 3 : ℕ) : ℚ) - ((2 + 1 : ℕ) : ℚ)) =
        ((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3) := by push_cast; ring_nf
    rw [hcast] at hgeom
    exact h1.trans hgeom
  -- Bound R_z via fibers over b ≥ 1, then a ≥ 0, using prod_pow2_mul_le + prod_geom_le twice:
  have hR_z_le : (∏ p ∈ R_z, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ (z : ℚ) / ((z : ℚ) - 4) := by
    set Bset := R_z.image (fun p => (p + 1).factorization z)
    have hfibB : (∏ p ∈ R_z, (((p : ℚ) + 1) / ((p : ℚ) - 1))) =
        ∏ b ∈ Bset, ∏ p ∈ R_z.filter (fun p => (p + 1).factorization z = b), (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      (Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
    rw [hfibB]
    have h1 : (∏ b ∈ Bset, ∏ p ∈ R_z.filter (fun p => (p + 1).factorization z = b), (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
        ∏ b ∈ Bset, (((z ^ b * 1 : ℕ) : ℚ) / (((z ^ b * 1 : ℕ) : ℚ) - (3 : ℕ))) := by
      apply Finset.prod_le_prod
      · intro b _
        exact Finset.prod_nonneg (fun p hp => by
          have hp_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1
          exact ratio_nonneg (by have := (hrem p hp_rem).2; omega))
      · intro b hb
        obtain ⟨p0, hp0_mem, hp0_eq⟩ := Finset.mem_image.mp hb
        have hb1 : 1 ≤ b := by have := (Finset.mem_filter.mp hp0_mem).2; omega
        set Sb := R_z.filter (fun p => (p + 1).factorization z = b)
        set Aset := Sb.image (fun p => (p + 1).factorization w)
        have hfibA : (∏ p ∈ Sb, (((p : ℚ) + 1) / ((p : ℚ) - 1))) =
            ∏ a ∈ Aset, ∏ p ∈ Sb.filter (fun p => (p + 1).factorization w = a), (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
          (Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
        rw [hfibA]
        have hA_le : (∏ a ∈ Aset, ∏ p ∈ Sb.filter (fun p => (p + 1).factorization w = a), (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
            ∏ a ∈ Aset, (((w ^ a * z ^ b : ℕ) : ℚ) / (((w ^ a * z ^ b : ℕ) : ℚ) - (2 : ℕ))) := by
          apply Finset.prod_le_prod
          · intro a _
            exact Finset.prod_nonneg (fun p hp => by
              have hp_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).1
              exact ratio_nonneg (by have := (hrem p hp_rem).2; omega))
          · intro a _
            have hzb5 : 5 ≤ z ^ b := le_trans hz5 (le_self_pow₀ (by omega) (by omega))
            have hwa1 : 1 ≤ w ^ a := pow_pos (Nat.lt_of_lt_of_le (by decide) hw5) a
            have hMge5 : 5 ≤ w ^ a * z ^ b := le_trans hzb5 (Nat.le_mul_of_pos_left _ hwa1)
            have hbound := prod_pow2_mul_le _ (Sb.filter (fun p => (p + 1).factorization w = a))
              (w ^ a * z ^ b) (2 * (w ^ a * z ^ b)) rfl (by omega) (by omega) (fun p hp => by
                have hpa : (p + 1).factorization w = a := (Finset.mem_filter.mp hp).2
                have hpb : (p + 1).factorization z = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                have hp_pure := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
                obtain ⟨hk1, hform⟩ := hpure_form p hp_pure
                rw [hpa, hpb] at hform
                have h2k : 2 ≤ 2 ^ (p + 1).factorization 2 := by
                  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk1
                exact ⟨by rw [hform]; exact Nat.mul_le_mul_right _ h2k, (p + 1).factorization 2, hk1, hform⟩)
            have hsimp : ((2 * (w ^ a * z ^ b) : ℕ) : ℚ) / (((2 * (w ^ a * z ^ b) : ℕ) : ℚ) - 4) =
                ((w ^ a * z ^ b : ℕ) : ℚ) / (((w ^ a * z ^ b : ℕ) : ℚ) - (2 : ℕ)) := by
              push_cast
              have hMQ : (5 : ℚ) ≤ (w : ℚ) ^ a * (z : ℚ) ^ b := by exact_mod_cast hMge5
              have h1' : 2 * ((w : ℚ) ^ a * (z : ℚ) ^ b) - 4 = 2 * ((w : ℚ) ^ a * (z : ℚ) ^ b - 2) := by ring
              rw [h1']
              have h2' : (w : ℚ) ^ a * (z : ℚ) ^ b - 2 ≠ 0 := by linarith
              field_simp
            rwa [hsimp] at hbound
        have hzb5 : 5 ≤ z ^ b := le_trans hz5 (le_self_pow₀ (by omega) (by omega))
        have hgeomA := prod_geom_le Aset.card Aset w (z ^ b) 2 (z ^ b) rfl hw5 (by omega)
          (by decide) (by decide) (by omega) (fun a _ => Nat.le_mul_of_pos_left _ (pow_pos (by omega) a))
        have hcastA : ((z ^ b : ℕ) : ℚ) / (((z ^ b : ℕ) : ℚ) - ((2 + 1 : ℕ) : ℚ)) =
            ((z ^ b * 1 : ℕ) : ℚ) / (((z ^ b * 1 : ℕ) : ℚ) - (3 : ℕ)) := by push_cast; ring_nf
        rw [hcastA] at hgeomA
        exact hA_le.trans hgeomA
    have hgeomB := prod_geom_le Bset.card Bset z 1 3 z rfl hz5 (by decide) (by decide) (by decide)
      (by omega) (fun b hb => by
        obtain ⟨p0, hp0_mem, hp0_eq⟩ := Finset.mem_image.mp hb
        have hb1 : 1 ≤ b := by have := (Finset.mem_filter.mp hp0_mem).2; omega
        rw [mul_one]
        exact le_self_pow₀ (by omega) (by omega))
    have hcastB : (z : ℚ) / ((z : ℚ) - ((3 + 1 : ℕ) : ℚ)) = (z : ℚ) / ((z : ℚ) - 4) := by
      push_cast; ring_nf
    rw [hcastB] at hgeomB
    exact h1.trans hgeomB
  -- Combine all 4 factors and bound (H+1)/(H-1) ≤ (H-1)/(H-3) and (H+1)/(H-3) ≤ ((H-1)/(H-3))^2!
  have hHQ : (5 : ℚ) ≤ H := by exact_mod_cast hH
  have hrat1 : ((H : ℚ) + 1) / ((H : ℚ) - 1) ≤ ((H : ℚ) - 1) / ((H : ℚ) - 3) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hrat2 : ((H : ℚ) + 1) / ((H : ℚ) - 3) ≤ (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by linarith) (pow_pos (by linarith) 2)]; nlinarith
  have hR_tops_le' : (∏ p ∈ R_tops, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ tops.card :=
    hR_tops_le.trans (pow_le_pow_left₀ (ratio_nonneg (by omega)) hrat1 _)
  have hR_w012_le' : (∏ p ∈ R_w012, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ 6 := by
    have h1 := hR_w012_le.trans (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hrat2 3)
    rw [← pow_mul] at h1
    exact h1
  have hnn_tops : (0 : ℚ) ≤ ∏ p ∈ R_tops, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg (fun p hp => ratio_nonneg (by have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2; omega))
  have hnn_pure : (0 : ℚ) ≤ ∏ p ∈ R_pure, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg (fun p hp => ratio_nonneg (by have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2; omega))
  have hnn_z : (0 : ℚ) ≤ ∏ p ∈ R_z, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg (fun p hp => ratio_nonneg (by have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).2; omega))
  have hnn_noz : (0 : ℚ) ≤ ∏ p ∈ R_noz, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg (fun p hp => ratio_nonneg (by have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).2; omega))
  have hnn_w012 : (0 : ℚ) ≤ ∏ p ∈ R_w012, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg (fun p hp => ratio_nonneg (by have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).2; omega))
  have hnn_w3 : (0 : ℚ) ≤ ∏ p ∈ R_w3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg (fun p hp => ratio_nonneg (by have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).2; omega))
  have hnn_H : (0 : ℚ) ≤ ((H : ℚ) - 1) / ((H : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hwQ : (5 : ℚ) ≤ w := by exact_mod_cast hw5
  have hw3_gt : (3 : ℚ) < (w : ℚ) ^ 3 := by nlinarith [sq_nonneg (w : ℚ)]
  have hzQ : (5 : ℚ) ≤ z := by exact_mod_cast hz5
  have hnn_w3b : (0 : ℚ) ≤ (w : ℚ) ^ 3 / ((w : ℚ) ^ 3 - 3) := div_nonneg (by positivity) (by linarith)
  have hnn_zb : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 4) := div_nonneg (by linarith) (by linarith)
  have hnoz_bound : (∏ p ∈ R_noz, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ 6 * (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) := by
    rw [hnoz_split]
    exact mul_le_mul hR_w012_le' hR_w3_le hnn_w3 (pow_nonneg hnn_H 6)
  have hpure_bound : (∏ p ∈ R_pure, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      ((z : ℚ) / ((z : ℚ) - 4)) * ((((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ 6 * (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3))) := by
    rw [hpure_split]
    exact mul_le_mul hR_z_le hnoz_bound hnn_noz hnn_zb
  have hroots_bound : (∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ tops.card *
        ((z : ℚ) / ((z : ℚ) - 4) * ((((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ 6 * ((w : ℚ) ^ 3 / ((w : ℚ) ^ 3 - 3)))) := by
    rw [hroots_split]
    exact mul_le_mul hR_tops_le' hpure_bound hnn_pure (pow_nonneg hnn_H _)
  have htot := hpeel.trans hroots_bound
  have hrearr :
      (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ tops.card *
        ((z : ℚ) / ((z : ℚ) - 4) * ((((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ 6 * ((w : ℚ) ^ 3 / ((w : ℚ) ^ 3 - 3)))) =
      (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ (tops.card + 6) *
        ((w : ℚ) ^ 3 / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) := by
    rw [pow_add]; ring
  rwa [hrearr] at htot

/-- Elementary rational bound `((u + 2)/u)^m ≤ u / (u - 2m)` for `2m < u`. -/
private lemma pow_ratio_le_linear {u m : ℕ} (hu : 2 * m < u) :
    (((u : ℚ) + 2) / (u : ℚ)) ^ m ≤ (u : ℚ) / ((u : ℚ) - 2 * m) := by
  have hu0 : (0 : ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  cases m with
  | zero => simp [hu0.ne']
  | succ m =>
    have hden : (0 : ℚ) < (u : ℚ) - 2 * ((m + 1 : ℕ) : ℚ) := by
      have : (2 * (m + 1) : ℚ) < u := by exact_mod_cast hu
      push_cast at this ⊢; linarith
    have hbern : ∀ k : ℕ, 2 * k ≤ u → 1 - 2 * (k : ℚ) / (u : ℚ) ≤ (1 - 2 / (u : ℚ)) ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hih := ih (by omega)
        have h1 : 0 ≤ 1 - 2 / (u : ℚ) := by
          have : (2 : ℚ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
          rw [sub_nonneg, div_le_one hu0]; exact this
        have h2 : (1 - 2 / (u : ℚ)) * (1 - 2 * (k : ℚ) / (u : ℚ)) ≤ (1 - 2 / (u : ℚ)) ^ (k + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_left hih h1
        have h3 : 1 - 2 * ((k + 1 : ℕ) : ℚ) / (u : ℚ) ≤
            (1 - 2 / (u : ℚ)) * (1 - 2 * (k : ℚ) / (u : ℚ)) := by
          push_cast
          have hpos : (0 : ℚ) ≤ 4 * (k : ℚ) / ((u : ℚ) * (u : ℚ)) := by positivity
          have hid : (1 - 2 / (u : ℚ)) * (1 - 2 * (k : ℚ) / (u : ℚ)) -
              (1 - 2 * ((k : ℚ) + 1) / (u : ℚ)) = 4 * (k : ℚ) / ((u : ℚ) * (u : ℚ)) := by
            field_simp; ring
          linarith
        exact h3.trans h2
    have hprod_le1 : (((u : ℚ) + 2) / (u : ℚ)) * (1 - 2 / (u : ℚ)) ≤ 1 := by
      have : (((u : ℚ) + 2) / (u : ℚ)) * (1 - 2 / (u : ℚ)) = 1 - 4 / ((u : ℚ) * (u : ℚ)) := by
        field_simp; ring
      rw [this]
      have : (0 : ℚ) ≤ 4 / ((u : ℚ) * (u : ℚ)) := by positivity
      linarith
    have hpow_le1 : (((u : ℚ) + 2) / (u : ℚ)) ^ (m + 1) * (1 - 2 / (u : ℚ)) ^ (m + 1) ≤ 1 := by
      rw [← mul_pow]
      have hnn : 0 ≤ (((u : ℚ) + 2) / (u : ℚ)) * (1 - 2 / (u : ℚ)) := by
        have : (2 : ℚ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
        have : 0 ≤ 1 - 2 / (u : ℚ) := by rw [sub_nonneg, div_le_one hu0]; exact this
        positivity
      exact pow_le_one₀ hnn hprod_le1
    have hlin : ((u : ℚ) - 2 * ((m + 1 : ℕ) : ℚ)) / (u : ℚ) = 1 - 2 * ((m + 1 : ℕ) : ℚ) / (u : ℚ) := by field_simp
    have hmul : (((u : ℚ) + 2) / (u : ℚ)) ^ (m + 1) * (((u : ℚ) - 2 * ((m + 1 : ℕ) : ℚ)) / (u : ℚ)) ≤ 1 := by
      rw [hlin]
      exact (mul_le_mul_of_nonneg_left (hbern (m + 1) (by omega)) (by positivity)).trans hpow_le1
    rw [le_div_iff₀ hden]
    have hmul2 := mul_le_mul_of_nonneg_right hmul hu0.le
    have hsimp : (((u : ℚ) + 2) / (u : ℚ)) ^ (m + 1) * (((u : ℚ) - 2 * ((m + 1 : ℕ) : ℚ)) / (u : ℚ)) * (u : ℚ) =
        (((u : ℚ) + 2) / (u : ℚ)) ^ (m + 1) * ((u : ℚ) - 2 * ((m + 1 : ℕ) : ℚ)) := by field_simp
    linarith

/- Part 4: Soundness of `checkPow2`, `checkPowW`, `checkSubs`, `checkWiteg` -/

private lemma checkPow2_sound {step : ℕ → ℕ → List ℕ → ℕ → Bool} {w q0 n d H hMax1 : ℕ} {kept : List ℕ} :
    ∀ kf val2 : ℕ,
      checkPow2 step w q0 n d H hMax1 kept kf val2 = true →
      ∀ k : ℕ, k < kf → val2 * 2 ^ k ≤ hMax1 →
        let p := val2 * 2 ^ k - 1
        H ≤ p → p ≠ q0 → p ≠ w → notPrimeFast p = false →
        step (n * (p + 1)) (d * p) (p :: kept) (p + 1) = true := by
  intro kf
  induction kf with
  | zero => intro _ _ k hk; omega
  | succ kf ih =>
    intro val2 hchk k hk hle p hpH hneQ hneW hpr
    unfold checkPow2 at hchk
    have hng : Nat.blt hMax1 val2 = false :=
      blt_false_of_le (le_trans (Nat.le_mul_of_pos_right val2 (pow_pos (by decide) k)) hle)
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hchk
    cases k with
    | zero =>
      dsimp only [p] at hpH hneQ hneW hpr ⊢
      simp only [pow_zero, mul_one] at hle hpH hneQ hneW hpr ⊢
      have hlt : Nat.blt (val2 - 1) H = false := blt_false_of_le hpH
      have hq' : (val2 - 1 == q0) = false := beq_false_of_ne hneQ
      have hw' : (val2 - 1 == w) = false := beq_false_of_ne hneW
      have hcond : (Nat.blt (val2 - 1) H || (val2 - 1 == q0) || (val2 - 1 == w) || notPrimeFast (val2 - 1)) = false := by
        simp [hlt, hq', hw', hpr]
      rw [hcond] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hsub : step (n * (val2 - 1 + 1)) (d * (val2 - 1)) ((val2 - 1) :: kept) (val2 - 1 + 1) = true
      · exact hsub
      · simp [hsub] at hchk
    | succ k' =>
      have hrest : checkPow2 step w q0 n d H hMax1 kept kf (val2 * 2) = true := by
        split_ifs at hchk <;> first | exact hchk | exact absurd hchk Bool.false_ne_true
      have heq : val2 * 2 * 2 ^ k' = val2 * 2 ^ (k' + 1) := by rw [pow_succ']; ring
      have hle' : val2 * 2 * 2 ^ k' ≤ hMax1 := by rwa [heq]
      have hres := ih (val2 * 2) hrest k' (by omega) hle'
      dsimp only at hres
      rw [heq] at hres
      exact hres hpH hneQ hneW hpr

private lemma checkPowW_sound {step : ℕ → ℕ → List ℕ → ℕ → Bool} {w q0 n d H hMax1 kFuel : ℕ} {kept : List ℕ}
    (hw : 1 ≤ w) :
    ∀ rem valW : ℕ,
      checkPowW step w q0 n d H hMax1 kFuel kept rem valW = true →
      ∀ t : ℕ, t ≤ rem → valW * w ^ t ≤ hMax1 →
        checkPow2 step w q0 n d H hMax1 kept kFuel (valW * w ^ t * 2) = true := by
  intro rem
  induction rem with
  | zero =>
    intro valW hchk t ht hle
    have ht0 : t = 0 := by omega
    subst ht0
    unfold checkPowW at hchk
    have hng : Nat.blt hMax1 valW = false := blt_false_of_le (by simpa using hle)
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hchk
    simpa using hchk
  | succ rem ih =>
    intro valW hchk t ht hle
    unfold checkPowW at hchk
    have hng : Nat.blt hMax1 valW = false :=
      blt_false_of_le (le_trans (Nat.le_mul_of_pos_right valW (pow_pos (by omega) t)) hle)
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hchk
    cases t with
    | zero =>
      simp only [pow_zero, mul_one]
      split_ifs at hchk with h2
      · exact h2
    | succ t' =>
      have hrec : checkPowW step w q0 n d H hMax1 kFuel kept rem (valW * w) = true := by
        split_ifs at hchk
        · exact hchk
      have heq : valW * w * w ^ t' = valW * w ^ (t' + 1) := by rw [pow_succ']; ring
      have hres := ih (valW * w) hrec t' (by omega) (by rwa [heq])
      rwa [heq] at hres

private lemma list_prod_pos {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) : 1 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))

private lemma checkSubs_sound {step : ℕ → ℕ → List ℕ → ℕ → Bool} {w q0 n d H hMax1 kFuel : ℕ} :
    ∀ (qs : List ℕ) (prodVal : ℕ) (kept : List ℕ),
      (∀ x ∈ qs, 1 ≤ x) →
      qs.Nodup → kept.Nodup → (∀ x ∈ qs, x ∉ kept) →
      checkSubs step w q0 n d H hMax1 kFuel qs prodVal kept = true →
      ∀ (sub : List ℕ), sub.Sublist qs → prodVal * sub.prod ≤ hMax1 →
        ∃ kept' : List ℕ,
          kept'.Nodup ∧
          (∀ x, x ∈ kept' ↔ x ∈ kept ∨ (x ∈ qs ∧ x ∉ sub)) ∧
          checkPowW step w q0 n d H hMax1 kFuel kept' 2 (prodVal * sub.prod) = true := by
  intro qs
  induction qs with
  | nil =>
    intro prodVal kept _ _ hknd _ hchk sub hsub hle
    cases hsub
    unfold checkSubs at hchk
    have hng : Nat.blt hMax1 prodVal = false := blt_false_of_le (by simpa using hle)
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hchk
    exact ⟨kept, hknd, fun x => by simp, by simpa using hchk⟩
  | cons q qs ih =>
    intro prodVal kept hpos hqnd hknd hdisj hchk sub hsub hle
    have hq_not_qs : q ∉ qs := (List.nodup_cons.mp hqnd).1
    have hqs_nd : qs.Nodup := (List.nodup_cons.mp hqnd).2
    have hsub_pos : 1 ≤ sub.prod := list_prod_pos (fun x hx => hpos x (hsub.subset hx))
    have hng : Nat.blt hMax1 prodVal = false :=
      blt_false_of_le (le_trans (Nat.le_mul_of_pos_right prodVal hsub_pos) hle)
    unfold checkSubs at hchk
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hchk
    have hleft : checkSubs step w q0 n d H hMax1 kFuel qs prodVal (q :: kept) = true := by
      split_ifs at hchk with h1
      · exact h1
    have hright : checkSubs step w q0 n d H hMax1 kFuel qs (prodVal * q) kept = true := by
      split_ifs at hchk
      · exact hchk
    cases hsub with
    | cons _ hsub' =>
      have hq_not_sub : q ∉ sub := fun hm => hq_not_qs (hsub'.subset hm)
      have hdisj' : ∀ x ∈ qs, x ∉ q :: kept := by
        intro x hx hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hq_not_qs hx
        · exact hdisj x (by simp [hx]) hm'
      have hknd' : (q :: kept).Nodup := List.nodup_cons.mpr ⟨hdisj q (by simp), hknd⟩
      obtain ⟨kept', hnd', hmem', hpow'⟩ := ih prodVal (q :: kept)
        (fun x hx => hpos x (by simp [hx])) hqs_nd hknd' hdisj' hleft sub hsub' hle
      refine ⟨kept', hnd', ?_, hpow'⟩
      intro x
      rw [hmem']
      constructor
      · rintro (hx | ⟨hxqs, hxns⟩)
        · rcases List.mem_cons.mp hx with rfl | hxk
          · exact Or.inr ⟨by simp, hq_not_sub⟩
          · exact Or.inl hxk
        · exact Or.inr ⟨by simp [hxqs], hxns⟩
      · rintro (hxk | ⟨hxqqs, hxns⟩)
        · exact Or.inl (by simp [hxk])
        · rcases List.mem_cons.mp hxqqs with rfl | hxqs
          · exact Or.inl (by simp)
          · exact Or.inr ⟨hxqs, hxns⟩
    | cons_cons _ hsub' =>
      rename_i sub'
      have hdisj' : ∀ x ∈ qs, x ∉ kept := fun x hx => hdisj x (by simp [hx])
      have hmul_eq : prodVal * (q :: sub').prod = prodVal * q * sub'.prod := by
        rw [List.prod_cons, mul_assoc]
      have hle' : prodVal * q * sub'.prod ≤ hMax1 := by rwa [← hmul_eq]
      obtain ⟨kept', hnd', hmem', hpow'⟩ := ih (prodVal * q) kept
        (fun x hx => hpos x (by simp [hx])) hqs_nd hknd hdisj' hright sub' hsub' hle'
      refine ⟨kept', hnd', ?_, by rwa [hmul_eq]⟩
      intro x
      rw [hmem']
      constructor
      · rintro (hxk | ⟨hxqs, hxns⟩)
        · exact Or.inl hxk
        · refine Or.inr ⟨by simp [hxqs], fun hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hq_not_qs hxqs
          · exact hxns hm'
      · rintro (hxk | ⟨hxqqs, hxns⟩)
        · exact Or.inl hxk
        · rcases List.mem_cons.mp hxqqs with rfl | hxqs
          · exact absurd (by simp) hxns
          · exact Or.inr ⟨hxqs, fun hm => hxns (by simp [hm])⟩

set_option maxHeartbeats 800000 in
private lemma checkWiteg_sound {w z q0 loNum loDen : ℕ}
    (hw_pr : w.Prime) (hw_ge : 7933 ≤ w) (hz_pr : z.Prime) (hz_ge : 2 ^ 42 ≤ z) (hwz : w ≠ z)
    (hloNum_eq : loNum = 2 * w ^ 3) (hloNum_lt : loNum ≤ lim43) (hloDen_pos : 0 < loDen) :
    ∀ fuel : ℕ, ∀ (num den H : ℕ) (tops : List ℕ) (rem : Finset ℕ),
      0 < num → 0 < den → 5 ≤ H →
      tops.Nodup → (∀ q ∈ tops, q.Prime ∧ q ≠ 2 ∧ q ≠ w ∧ q ≠ z) →
      (∀ q ∈ tops, q ∉ rem) →
      (∀ p ∈ rem, p.Prime ∧ H ≤ p ∧ p ≠ 2 ∧ p ≠ q0 ∧ p ≠ w ∧ p ≠ z) →
      (∀ p ∈ rem, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ w → q ≠ z → q ∣ p + 1 → q ∈ tops ∨ q ∈ rem) →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ w → q ≠ z → (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
      (loNum : ℚ) / (loDen : ℚ) * (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) ≤
        ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) →
      ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) < (2 : ℚ) →
      checkWiteg w q0 loNum loDen fuel num den tops H = true →
      False := by
  have hz5 : 5 ≤ z := le_trans (by decide : 5 ≤ 2 ^ 42) hz_ge
  have hTail_pos : (0 : ℚ) < (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) := by
    have hwQ : (5 : ℚ) ≤ w := by exact_mod_cast (show 5 ≤ w by omega)
    have hw3_gt : (3 : ℚ) < (w : ℚ) ^ 3 := by nlinarith [sq_nonneg (w : ℚ)]
    have hzQ : (5 : ℚ) ≤ z := by exact_mod_cast hz5
    exact mul_pos (div_pos (by positivity) (by linarith)) (div_pos (by linarith) (by linarith))
  have hTail_ge1 : (1 : ℚ) ≤ (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) := by
    have hwQ : (5 : ℚ) ≤ w := by exact_mod_cast (show 5 ≤ w by omega)
    have hw3_gt : (3 : ℚ) < (w : ℚ) ^ 3 := by nlinarith [sq_nonneg (w : ℚ)]
    have hzQ : (5 : ℚ) ≤ z := by exact_mod_cast hz5
    have h1 : (1 : ℚ) ≤ (w : ℚ) ^ 3 / ((w : ℚ) ^ 3 - 3) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have h2 : (1 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 4) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchk
    simp [checkWiteg] at hchk
  | succ fuel ih =>
    intro num den H tops rem hnum hden hH htopnd htop2 htopdisj hrem hclosed huniq hlo hhi hchk
    unfold checkWiteg at hchk
    set g := fastGcd 80 num den
    set n := num / g
    set d := den / g
    set m := tops.length + 6
    set diff := loNum * d - n * loDen
    set hRaw := (2 * m * loNum * d) / diff + 4
    set hMin := 2 * m + 4
    set hMax := if Nat.ble hRaw hMin then hMin else hRaw
    have hhMax_ge_raw : hRaw ≤ hMax := by
      dsimp only [hMax]
      by_cases hle : hRaw ≤ hMin
      · have : Nat.ble hRaw hMin = true := Nat.ble_eq.mpr hle
        simp [this, hle]
      · have : Nat.ble hRaw hMin = false := ble_false_of_lt (Nat.lt_of_not_ge hle)
        simp [this]
    have hhMax_ge_min : hMin ≤ hMax := by
      dsimp only [hMax]
      by_cases hle : hRaw ≤ hMin
      · have : Nat.ble hRaw hMin = true := Nat.ble_eq.mpr hle
        simp [this]
      · have : Nat.ble hRaw hMin = false := ble_false_of_lt (Nat.lt_of_not_ge hle)
        simp [this]; omega
    change (if Nat.ble (2 * d) n then true
      else if Nat.ble (loNum * d) (loDen * n) then false
      else if Nat.blt (n * (H - 1) ^ m * loDen) (loNum * d * (H - 3) ^ m) then true
      else if Nat.ble loNum (hMax + 1) then false
      else checkSubs (checkWiteg w q0 loNum loDen fuel) w q0 n d H (hMax + 1) 44 tops 1 []) = true at hchk
    obtain ⟨hgpos, hgn, hgd⟩ := fastGcd_spec 80 num den
    have hn_eq : num = g * n := (Nat.mul_div_cancel' hgn).symm
    have hd_eq : den = g * d := (Nat.mul_div_cancel' hgd).symm
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hn_eq; exact hnum.ne' hn_eq)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hd_eq; exact hden.ne' hd_eq)
    have hfrac_eq : (num : ℚ) / (den : ℚ) = (n : ℚ) / (d : ℚ) := by
      have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
      rw [hn_eq, hd_eq, Nat.cast_mul, Nat.cast_mul]
      field_simp
    rw [hfrac_eq] at hlo hhi
    have hrem_prod_ge1 : (1 : ℚ) ≤ ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := by
      apply Finset.one_le_prod
      intro p hp
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (hrem p hp).1.pos
      exact (le_div_iff₀ hp0).mpr (by linarith)
    -- Branch 1: cur >= 2 contradicts hhi!
    have hnot_hi : ¬ 2 * d ≤ n := by
      intro hge
      have hgeQ : (2 : ℚ) ≤ (n : ℚ) / (d : ℚ) := by
        rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
        have : ((2 * d : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hge
        push_cast at this; linarith
      have hcur_le : (n : ℚ) / (d : ℚ) ≤ ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) :=
        le_mul_of_one_le_right (by positivity) hrem_prod_ge1
      linarith
    have hble_hi : Nat.ble (2 * d) n = false := ble_false_of_lt (Nat.lt_of_not_ge hnot_hi)
    -- Branch 2: cur >= lo returns false!
    have hnot_lo : ¬ loNum * d ≤ loDen * n := by
      intro hge
      have hble_lo : Nat.ble (loNum * d) (loDen * n) = true := Nat.ble_eq.mpr hge
      simp only [hble_hi, hble_lo, Bool.false_eq_true, ↓reduceIte] at hchk
    have hble_lo : Nat.ble (loNum * d) (loDen * n) = false := ble_false_of_lt (Nat.lt_of_not_ge hnot_lo)
    simp only [hble_hi, hble_lo, Bool.false_eq_true, ↓reduceIte] at hchk
    have htops_fin_card : tops.toFinset.card = tops.length := List.toFinset_card_of_nodup htopnd
    have henv : (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
        (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ m *
        (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) := by
      have h1 := rem_prod_le_wz hH hw_pr (by omega) hz_pr hz5 hwz
        (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1⟩)
        (fun p hp q hq hq2 hqw hqz hd => by
          rcases hclosed p hp q hq hq2 hqw hqz hd with ht | hr
          · exact Or.inl (List.mem_toFinset.mpr ht)
          · exact Or.inr hr)
        huniq
        (fun q hq => htop2 q (List.mem_toFinset.mp hq))
        (fun p hp => ⟨(hrem p hp).2.2.1, (hrem p hp).2.2.2.2.1, (hrem p hp).2.2.2.2.2⟩)
      simpa only [htops_fin_card, m] using h1
    -- Branch 3: envelope prunes!
    have hloDenQ : (0 : ℚ) < loDen := by exact_mod_cast hloDen_pos
    have hnot_prune : ¬ n * (H - 1) ^ m * loDen < loNum * d * (H - 3) ^ m := by
      intro hlt
      have hltQ : ((n : ℚ) / (d : ℚ)) * (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ m < (loNum : ℚ) / (loDen : ℚ) := by
        have hHQ : (5 : ℚ) ≤ H := by exact_mod_cast hH
        have hsub1 : ((H - 1 : ℕ) : ℚ) = (H : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hsub3 : ((H - 3 : ℕ) : ℚ) = (H : ℚ) - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        rw [div_pow, div_mul_div_comm,
          div_lt_div_iff₀ (mul_pos (by exact_mod_cast hd_pos) (pow_pos (by linarith) m)) hloDenQ]
        have hltR : ((n * (H - 1) ^ m * loDen : ℕ) : ℚ) < ((loNum * d * (H - 3) ^ m : ℕ) : ℚ) := by
          exact_mod_cast hlt
        simp only [Nat.cast_mul, Nat.cast_pow, hsub1, hsub3] at hltR
        linarith
      have hmul1 := mul_le_mul_of_nonneg_left henv (by positivity : (0 : ℚ) ≤ (n : ℚ) / (d : ℚ))
      have hmul2 := mul_lt_mul_of_pos_right hltQ hTail_pos
      have hrearr1 : ((n : ℚ) / (d : ℚ)) * ((((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ m *
          (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4))) =
          (((n : ℚ) / (d : ℚ)) * (((H : ℚ) - 1) / ((H : ℚ) - 3)) ^ m) *
          ((((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4))) := by ring
      have hrearr2 : ((loNum : ℚ) / (loDen : ℚ)) * ((((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4))) =
          (loNum : ℚ) / (loDen : ℚ) * (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) := by ring
      rw [hrearr1] at hmul1
      rw [hrearr2] at hmul2
      linarith
    have hblt_prune : Nat.blt (n * (H - 1) ^ m * loDen) (loNum * d * (H - 3) ^ m) = false :=
      Bool.eq_false_iff.mpr (fun h => hnot_prune (Nat.blt_eq.mp h))
    simp only [hblt_prune, Bool.false_eq_true, ↓reduceIte] at hchk
    have hhMax_lt : ¬ loNum ≤ hMax + 1 := by
      intro hge
      have hble_lim : Nat.ble loNum (hMax + 1) = true := Nat.ble_eq.mpr hge
      simp only [hble_lim, ↓reduceIte] at hchk
      exact Bool.false_ne_true hchk
    have hble_lim : Nat.ble loNum (hMax + 1) = false :=
      Bool.eq_false_iff.mpr (fun h => hhMax_lt (Nat.ble_eq.mp h))
    simp only [hble_lim, Bool.false_eq_true, ↓reduceIte] at hchk
    -- Now rem MUST be nonempty!
    have hrem_ne : rem.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      rw [Finset.prod_empty, mul_one] at hlo
      have hlo_lt : (loNum : ℚ) / (loDen : ℚ) ≤ (n : ℚ) / (d : ℚ) := by
        have h1 : (loNum : ℚ) / (loDen : ℚ) ≤
            (loNum : ℚ) / (loDen : ℚ) * ((((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4))) :=
          le_mul_of_one_le_right (by positivity) hTail_ge1
        linarith
      rw [div_le_div_iff₀ hloDenQ (by exact_mod_cast hd_pos)] at hlo_lt
      have : loNum * d ≤ loDen * n := by
        have h2 : ((loNum * d : ℕ) : ℚ) ≤ ((loDen * n : ℕ) : ℚ) := by
          simp only [Nat.cast_mul]; linarith
        exact_mod_cast h2
      exact hnot_lo this
    set p := rem.min' hrem_ne
    have hp_mem : p ∈ rem := Finset.min'_mem rem hrem_ne
    have hpp : p.Prime := (hrem p hp_mem).1
    have hpH : H ≤ p := (hrem p hp_mem).2.1
    have hp_ne2 : p ≠ 2 := (hrem p hp_mem).2.2.1
    have hp_neQ : p ≠ q0 := (hrem p hp_mem).2.2.2.1
    have hp_neW : p ≠ w := (hrem p hp_mem).2.2.2.2.1
    have hp_neZ : p ≠ z := (hrem p hp_mem).2.2.2.2.2
    have hp5 : 5 ≤ p := le_trans hH hpH
    have hdiff_pos : 0 < diff := by
      have : n * loDen < loNum * d := by rw [mul_comm]; exact Nat.lt_of_not_ge hnot_lo
      exact Nat.sub_pos_of_lt this
    have hp_le_hMax : p ≤ hMax := by
      by_contra hgt_p
      have hp_ge : hMax + 1 ≤ p := by omega
      have hHmax_ge5 : 5 ≤ hMax := by omega
      have henv_hmax : (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) ≤
          (((hMax : ℚ) - 1) / ((hMax : ℚ) - 3)) ^ m *
          (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) := by
        have h1 := rem_prod_le_wz hHmax_ge5 hw_pr (by omega) hz_pr hz5 hwz
          (fun r hr => ⟨(hrem r hr).1, le_trans (by omega : hMax ≤ p) (Finset.min'_le rem r hr)⟩)
          (fun r hr q hq hq2 hqw hqz hd => by
            rcases hclosed r hr q hq hq2 hqw hqz hd with ht | hrr
            · exact Or.inl (List.mem_toFinset.mpr ht)
            · exact Or.inr hrr)
          huniq
          (fun q hq => htop2 q (List.mem_toFinset.mp hq))
          (fun r hr => ⟨(hrem r hr).2.2.1, (hrem r hr).2.2.2.2.1, (hrem r hr).2.2.2.2.2⟩)
        simpa only [htops_fin_card, m] using h1
      set u := hMax - 3
      have hu_gt : 2 * m < u := by omega
      have hpow_lin := pow_ratio_le_linear hu_gt
      have hu_eq : (((hMax : ℚ) - 1) / ((hMax : ℚ) - 3)) = (((u : ℚ) + 2) / (u : ℚ)) := by
        have : (u : ℚ) = (hMax : ℚ) - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        rw [this]; ring_nf
      rw [hu_eq] at henv_hmax
      have hdiv_gt : 2 * m * loNum * d < diff * u := by
        have h1 : (2 * m * loNum * d) / diff + 1 ≤ u := by omega
        have h2 : (2 * m * loNum * d) < diff * ((2 * m * loNum * d) / diff + 1) := by
          rw [Nat.mul_comm diff, Nat.add_mul, Nat.one_mul]
          exact Nat.lt_div_mul_add hdiff_pos
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left diff h1)
      have hstrict : ((n : ℚ) / (d : ℚ)) * ((u : ℚ) / ((u : ℚ) - 2 * m)) < (loNum : ℚ) / (loDen : ℚ) := by
        have hu_den : (0 : ℚ) < (u : ℚ) - 2 * m := sub_pos.mpr (by exact_mod_cast hu_gt)
        rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hloDenQ]
        have hdivQ : ((2 * m * loNum * d : ℕ) : ℚ) < ((diff * u : ℕ) : ℚ) := by exact_mod_cast hdiv_gt
        have hdiffQ : (diff : ℚ) = (loNum : ℚ) * (d : ℚ) - (n : ℚ) * (loDen : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul]
        simp only [Nat.cast_mul, Nat.cast_ofNat, hdiffQ] at hdivQ
        have hid : ((loNum : ℚ) * (d : ℚ) - (n : ℚ) * (loDen : ℚ)) * (u : ℚ) -
            2 * (m : ℚ) * (loNum : ℚ) * (d : ℚ) =
            (loNum : ℚ) * ((d : ℚ) * ((u : ℚ) - 2 * (m : ℚ))) - (n : ℚ) * (u : ℚ) * (loDen : ℚ) := by ring
        linarith only [hdivQ, hid]
      have hmul1 := mul_le_mul_of_nonneg_left henv_hmax (by positivity : (0 : ℚ) ≤ (n : ℚ) / (d : ℚ))
      have hmul_pow : ((n : ℚ) / (d : ℚ)) * (((u : ℚ) + 2) / (u : ℚ)) ^ m ≤
          ((n : ℚ) / (d : ℚ)) * ((u : ℚ) / ((u : ℚ) - 2 * m)) :=
        mul_le_mul_of_nonneg_left hpow_lin (by positivity)
      have hstrict' := lt_of_le_of_lt hmul_pow hstrict
      have hmul2 := mul_lt_mul_of_pos_right hstrict' hTail_pos
      have hrearr1 : ((n : ℚ) / (d : ℚ)) * ((((u : ℚ) + 2) / (u : ℚ)) ^ m *
          (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4))) =
          (((n : ℚ) / (d : ℚ)) * (((u : ℚ) + 2) / (u : ℚ)) ^ m) *
          ((((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4))) := by ring
      have hrearr2 : ((loNum : ℚ) / (loDen : ℚ)) * ((((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4))) =
          (loNum : ℚ) / (loDen : ℚ) * (((w : ℚ) ^ 3) / ((w : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) := by ring
      rw [hrearr1] at hmul1
      rw [hrearr2] at hmul2
      linarith
    -- Since p + 1 ≤ hMax + 1 < loNum = 2 * w^3 ≤ lim43 = 2^43 - 1, z ∤ p + 1 and v_w(p + 1) ≤ 2!
    have hp1_lt_loNum : p + 1 < loNum := by omega
    have hp1_lt_lim : p + 1 < lim43 := by omega
    have hno_z : ¬ z ∣ p + 1 := by
      intro hzp
      have h2z : 2 * z ≤ p + 1 :=
        Nat.le_of_dvd (by omega) (two_mul_dvd_succ hpp hp_ne2 hz_pr (by omega) hzp)
      have hlim_eq : lim43 = 2 * 2 ^ 42 - 1 := by decide
      omega
    set a := (p + 1).factorization w
    set k := (p + 1).factorization 2
    have ha_le2 : a ≤ 2 := by
      by_contra hge
      have h3 : 3 ≤ a := by omega
      have hw3 : w ^ 3 ∣ p + 1 := (pow_dvd_pow w h3).trans (Nat.ordProj_dvd (p + 1) w)
      have h2p : 2 ∣ p + 1 := by rcases hpp.eq_two_or_odd with hp2 | hodd <;> omega
      have hcop : Nat.Coprime 2 (w ^ 3) :=
        Nat.Coprime.pow_right 3 (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hw_pr).mp h; omega))
      have h2w3 : 2 * w ^ 3 ≤ p + 1 := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hw3)
      omega
    have hk_pos : 1 ≤ k := by
      have h2p : 2 ∣ p + 1 := by rcases hpp.eq_two_or_odd with hp2 | hodd <;> omega
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2p
    -- Factor p + 1 = sub.prod * w^a * 2^k!
    set sub := tops.filter (fun q => decide (q ∣ p + 1))
    have hsub_sublist : sub.Sublist tops := List.filter_sublist
    have hsub_nd : sub.Nodup := htopnd.filter _
    have hp_factor_eq : p + 1 = sub.prod * w ^ a * 2 ^ k := by
      have hrec := Nat.prod_factorization_pow_eq_self (show p + 1 ≠ 0 by omega)
      rw [Finsupp.prod, Nat.support_factorization] at hrec
      have hpf_eq : (p + 1).primeFactors \ ({2, w} : Finset ℕ) = sub.toFinset := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset, sub, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hqpf, hqne⟩
          have hqp := Nat.prime_of_mem_primeFactors hqpf
          have hqd := Nat.dvd_of_mem_primeFactors hqpf
          have hqne2 : q ≠ 2 := fun h => hqne (Or.inl h)
          have hqnew : q ≠ w := fun h => hqne (Or.inr h)
          have hqnez : q ≠ z := fun h => hno_z (h ▸ hqd)
          rcases hclosed p hp_mem q hqp hqne2 hqnew hqnez hqd with hqt | hqr
          · exact ⟨hqt, hqd⟩
          · have hle := Finset.min'_le rem q hqr
            have h2q : 2 * q ≤ p + 1 :=
              Nat.le_of_dvd (by omega) (two_mul_dvd_succ hpp hp_ne2 hqp hqne2 hqd)
            omega
        · rintro ⟨hqt, hqd⟩
          obtain ⟨hqp, hq2, hqw, _⟩ := htop2 q hqt
          exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩, by tauto⟩
      have hunion : (p + 1).primeFactors =
          (({2, w} : Finset ℕ) ∩ (p + 1).primeFactors) ∪ ((p + 1).primeFactors \ ({2, w} : Finset ℕ)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj_u : Disjoint (({2, w} : Finset ℕ) ∩ (p + 1).primeFactors) ((p + 1).primeFactors \ ({2, w} : Finset ℕ)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
      rw [hunion, Finset.prod_union hdisj_u, hpf_eq] at hrec
      have h2w_prod : (∏ q ∈ ({2, w} : Finset ℕ) ∩ (p + 1).primeFactors, q ^ (p + 1).factorization q) = 2 ^ k * w ^ a := by
        rw [Finset.prod_subset Finset.inter_subset_left]
        · rw [Finset.prod_pair (by omega : (2 : ℕ) ≠ w)]
        · intro x hx hnot
          have hx_not_pf : x ∉ (p + 1).primeFactors := fun hm => hnot (Finset.mem_inter.mpr ⟨hx, hm⟩)
          have h0 : (p + 1).factorization x = 0 := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hx_not_pf
            exact hx_not_pf
          rw [h0, pow_zero]
      have hsub_prod : (∏ q ∈ sub.toFinset, q ^ (p + 1).factorization q) = sub.prod := by
        have heq1 : (∏ q ∈ sub.toFinset, q ^ (p + 1).factorization q) = ∏ q ∈ sub.toFinset, q := by
          apply Finset.prod_congr rfl
          intro q hq
          have hq_mem : q ∈ sub := List.mem_toFinset.mp hq
          have hqt : q ∈ tops := (List.mem_filter.mp hq_mem).1
          have hqd : q ∣ p + 1 := of_decide_eq_true (List.mem_filter.mp hq_mem).2
          obtain ⟨hqp, hq2, hqw, hqz⟩ := htop2 q hqt
          have hpos := hqp.factorization_pos_of_dvd (by omega) hqd
          have hle1 : (p + 1).factorization q ≤ 1 :=
            le_trans (Finset.single_le_sum (f := fun r => (r + 1).factorization q)
              (fun _ _ => Nat.zero_le _) hp_mem) (huniq q hqp hq2 hqw hqz)
          have h1 : (p + 1).factorization q = 1 := by omega
          rw [h1, pow_one]
        rw [heq1, List.prod_toFinset _ hsub_nd]; simp
      rw [h2w_prod, hsub_prod] at hrec
      linarith [hrec]
    -- Apply checkSubs_sound -> checkPowW_sound -> checkPow2_sound!
    have hsub_le : 1 * sub.prod ≤ hMax + 1 := by
      have h1 : sub.prod ≤ p + 1 := by
        rw [hp_factor_eq, mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by decide) k))
      simp only [one_mul]; omega
    obtain ⟨kept', hkept_nd, hkept_mem, hpowW⟩ := checkSubs_sound tops 1 []
      (fun q hq => by have := (htop2 q hq).1.pos; omega) htopnd List.nodup_nil (by simp)
      hchk sub hsub_sublist hsub_le
    have hvalW_le : 1 * sub.prod * w ^ a ≤ hMax + 1 := by
      have h1 : sub.prod * w ^ a ≤ p + 1 := by
        rw [hp_factor_eq]
        exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) k)
      simp only [one_mul]; omega
    have hpow2 := checkPowW_sound (by omega : 1 ≤ w) 2 (1 * sub.prod) hpowW a ha_le2 hvalW_le
    simp only [one_mul] at hpow2
    have hk_lt_fuel : k - 1 < 44 := by
      have h2k_le : 2 ^ k ≤ hMax + 1 := by
        have hsp : 0 < sub.prod := list_prod_pos (fun x hx => by
          have := (htop2 x (hsub_sublist.subset hx)).1.pos; omega)
        have hwa : 0 < w ^ a := pow_pos (by omega) a
        have hle : 2 ^ k ≤ sub.prod * w ^ a * 2 ^ k := Nat.le_mul_of_pos_left _ (Nat.mul_pos hsp hwa)
        omega
      by_contra hge
      have hpow : 2 ^ 44 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hlim : lim43 < 2 ^ 44 := by decide
      omega
    have hval2_eq : sub.prod * w ^ a * 2 * 2 ^ (k - 1) = p + 1 := by
      have hk1 : k = (k - 1) + 1 := by omega
      calc sub.prod * w ^ a * 2 * 2 ^ (k - 1)
          = sub.prod * w ^ a * (2 * 2 ^ (k - 1)) := by ring
        _ = sub.prod * w ^ a * 2 ^ ((k - 1) + 1) := by rw [pow_succ']
        _ = sub.prod * w ^ a * 2 ^ k := by rw [← hk1]
        _ = p + 1 := hp_factor_eq.symm
    have hnotp : notPrimeFast p = false := notPrimeFast_false_of_prime hpp (by omega) (by omega)
    have hnext_chk := checkPow2_sound 44 (sub.prod * w ^ a * 2) hpow2 (k - 1) hk_lt_fuel
      (by rw [hval2_eq]; omega)
      (by rw [hval2_eq]; simpa using hpH)
      (by rw [hval2_eq]; simpa using hp_neQ)
      (by rw [hval2_eq]; simpa using hp_neW)
      (by rw [hval2_eq]; simpa using hnotp)
    rw [hval2_eq, Nat.add_sub_cancel] at hnext_chk
    -- Apply IH to rem' := rem.erase p with tops := p :: kept'!
    set rem' := rem.erase p
    have hp_not_kept' : p ∉ kept' := by
      intro hm
      rcases (hkept_mem p).mp hm with hnil | ⟨hpt, _⟩
      · simp at hnil
      · exact htopdisj p hpt hp_mem
    have hnd_next : (p :: kept').Nodup := List.nodup_cons.mpr ⟨hp_not_kept', hkept_nd⟩
    have htop2_next : ∀ q ∈ p :: kept', q.Prime ∧ q ≠ 2 ∧ q ≠ w ∧ q ≠ z := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqk
      · exact ⟨hpp, hp_ne2, hp_neW, hp_neZ⟩
      · rcases (hkept_mem q).mp hqk with hnil | ⟨hqt, _⟩
        · simp at hnil
        · exact htop2 q hqt
    have hdisj_next : ∀ q ∈ p :: kept', q ∉ rem' := by
      intro q hq hqr
      rcases List.mem_cons.mp hq with rfl | hqk
      · exact (Finset.mem_erase.mp hqr).1 rfl
      · rcases (hkept_mem q).mp hqk with hnil | ⟨hqt, _⟩
        · simp at hnil
        · exact htopdisj q hqt (Finset.mem_of_mem_erase hqr)
    have hrem_next : ∀ r ∈ rem', r.Prime ∧ p + 1 ≤ r ∧ r ≠ 2 ∧ r ≠ q0 ∧ r ≠ w ∧ r ≠ z := by
      intro r hr
      have hne_rp : r ≠ p := (Finset.mem_erase.mp hr).1
      have hr_mem := Finset.mem_of_mem_erase hr
      have hle := Finset.min'_le rem r hr_mem
      have hrr := hrem r hr_mem
      exact ⟨hrr.1, by omega, hrr.2.2⟩
    have hclosed_next : ∀ r ∈ rem', ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ w → q ≠ z → q ∣ r + 1 →
        q ∈ p :: kept' ∨ q ∈ rem' := by
      intro r hr q hq hq2 hqw hqz hqr
      rcases hclosed r (Finset.mem_of_mem_erase hr) q hq hq2 hqw hqz hqr with hqt | hqrem
      · left
        apply List.mem_cons_of_mem
        rw [hkept_mem]
        right
        refine ⟨hqt, ?_⟩
        intro hqsub
        have hqp : q ∣ p + 1 := of_decide_eq_true (List.mem_filter.mp hqsub).2
        have hne_pr : p ≠ r := (Finset.mem_erase.mp hr).1.symm
        have hpair : ({p, r} : Finset ℕ) ⊆ rem := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hp_mem
          · exact Finset.mem_of_mem_erase hr
        have hsum := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _))
          (huniq q hq hq2 hqw hqz)
        rw [Finset.sum_pair hne_pr] at hsum
        have hp1 : 1 ≤ (p + 1).factorization q := hq.factorization_pos_of_dvd (Nat.succ_ne_zero p) hqp
        have hr1 : 1 ≤ (r + 1).factorization q := hq.factorization_pos_of_dvd (Nat.succ_ne_zero r) hqr
        exact absurd (Nat.add_le_add hp1 hr1) (Nat.not_le.mpr (Nat.lt_succ_of_le hsum))
      · by_cases hqp : q = p
        · subst hqp; exact Or.inl (by simp)
        · exact Or.inr (Finset.mem_erase.mpr ⟨hqp, hqrem⟩)
    have huniq_next : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ w → q ≠ z → (∑ r ∈ rem', (r + 1).factorization q) ≤ 1 := by
      intro q hq hq2 hqw hqz
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p rem)
        (fun _ _ _ => Nat.zero_le _)) (huniq q hq hq2 hqw hqz)
    have hprod_step :
        ((n : ℚ) / (d : ℚ)) * (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) =
          (((n * (p + 1) : ℕ) : ℚ) / ((d * p : ℕ) : ℚ)) * (∏ r ∈ rem', (((r : ℚ) + 1) / (r : ℚ))) := by
      rw [← Finset.mul_prod_erase rem _ hp_mem]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hprod_step] at hlo hhi
    exact ih (n * (p + 1)) (d * p) (p + 1) (p :: kept') rem'
      (Nat.mul_pos hn_pos (Nat.succ_pos p)) (Nat.mul_pos hd_pos hpp.pos) (Nat.le_succ_of_le hp5)
      hnd_next htop2_next hdisj_next hrem_next hclosed_next huniq_next hlo hhi hnext_chk

/- Part 5: Unitary-perfect balance equation and dispatch -/

private lemma sum_unitary_divisors_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  have hn0 : 0 < n := hn.2
  have hsum_all : (∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d) = 2 * n := by
    have hprop := hn.1
    have hn_mem : n ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨dvd_refl n, hn0.ne'⟩, by rw [Nat.div_self hn0]; exact Nat.coprime_one_right n⟩
    have hsdiff : (n.divisors.filter (fun d => Nat.Coprime d (n / d))) \ {n} =
        Erdos1052.properUnitaryDivisors n := by
      ext d
      simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton,
        Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨⟨hdn, _⟩, hcop⟩, hne⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn0, Nat.lt_of_le_of_ne (Nat.le_of_dvd hn0 hdn) hne⟩, hdn, hcop⟩
      · rintro ⟨⟨_, hlt⟩, hdn, hcop⟩
        exact ⟨⟨⟨hdn, hn0.ne'⟩, hcop⟩, ne_of_lt hlt⟩
    rw [← Finset.add_sum_erase _ _ hn_mem]
    have herase : (n.divisors.filter (fun d => Nat.Coprime d (n / d))).erase n =
        Erdos1052.properUnitaryDivisors n := by
      rw [← hsdiff, Finset.sdiff_singleton_eq_erase]
    rw [herase, hprop]; omega
  rw [← hsum_all, Finset.prod_one_add]
  apply Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ n.factorization p)
  · intro T hT
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    have hsplit : (∏ p ∈ T, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) = n := by
      rw [mul_comm, Finset.prod_sdiff hTsub]
      have hrec := Nat.prod_factorization_pow_eq_self hn0.ne'
      rw [Finsupp.prod, Nat.support_factorization] at hrec
      exact hrec
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := ⟨_, hsplit.symm⟩
    have hpos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _)
    have hdiv_eq : n / (∏ p ∈ T, p ^ n.factorization p) = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_right hpos hsplit.symm
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨hdvd, hn0.ne'⟩, ?_⟩
    rw [hdiv_eq]
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hpp := Nat.prime_of_mem_primeFactors (hTsub hp)
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
  · intro T1 hT1 T2 hT2 heq
    have hT1s : T1 ⊆ n.primeFactors := Finset.mem_powerset.mp hT1
    have hT2s : T2 ⊆ n.primeFactors := Finset.mem_powerset.mp hT2
    ext p
    constructor <;> intro hp
    · have hpp := Nat.prime_of_mem_primeFactors (hT1s hp)
      have hpos := hpp.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (hT1s hp))
      have hdvd : p ∣ ∏ q ∈ T2, q ^ n.factorization q := by
        rw [← heq]
        exact (dvd_pow_self p hpos.ne').trans (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨q, hqT2, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hdvd
      have hqp := Nat.prime_of_mem_primeFactors (hT2s hqT2)
      have heq_pq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.prime.dvd_of_dvd_pow hpq)
      exact heq_pq ▸ hqT2
    · have hpp := Nat.prime_of_mem_primeFactors (hT2s hp)
      have hpos := hpp.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (hT2s hp))
      have hdvd : p ∣ ∏ q ∈ T1, q ^ n.factorization q := by
        rw [heq]
        exact (dvd_pow_self p hpos.ne').trans (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨q, hqT1, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hdvd
      have hqp := Nat.prime_of_mem_primeFactors (hT1s hqT1)
      have heq_pq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.prime.dvd_of_dvd_pow hpq)
      exact heq_pq ▸ hqT1
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, _⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdn; exact hn0.ne' hdn
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn0.ne'), ?_⟩
    have hrec := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod, Nat.support_factorization] at hrec
    conv_rhs => rw [← hrec]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpnd : ¬ p ∣ n / d := fun h => by
      have := Nat.dvd_gcd hpd h
      rw [hcop.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    have hvn : n.factorization p = d.factorization p + (n / d).factorization p := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hnd0 : n / d ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hn0.ne' hmul.symm
      conv_lhs => rw [← hmul]
      rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply]
    have hv0 : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpnd
    rw [hvn, hv0, add_zero]
  · intro _ _; rfl

end OMA.P_WitegCrossH2

open Finset OMA.P_WitegCrossH2

set_option maxHeartbeats 800000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro n w z hctx ha128 hz42 hw4 hodd_w
  obtain ⟨hn, hrep, hw_lo, hw_hi, hz_lo, hbase_dvd, hsmall⟩ := hctx
  have hn0 : 0 < n := hn.2
  have hw_info : w.Prime ∧ w ≠ 2 ∧ w ^ 2 ∣ n := (hrep w).mpr (Or.inl rfl)
  have hz_info : z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := (hrep z).mpr (Or.inr rfl)
  have hw_pr : w.Prime := hw_info.1
  have hz_pr : z.Prime := hz_info.1
  have hwz : w ≠ z := by omega
  set a := n.factorization 2
  set e := n.factorization w
  set f := n.factorization z
  have ha_ge : 128 ≤ a := by
    rw [show a = padicValNat 2 n from Nat.factorization_def n Nat.prime_two]; exact ha128
  have he_ge2 : 2 ≤ e := by
    have h1 := (hw_pr.pow_dvd_iff_le_factorization hn0.ne').mp hw_info.2.2
    exact h1
  have he_ge3 : 3 ≤ e := by rcases hodd_w with ⟨t, ht⟩; omega
  have hf_ge2 : 2 ≤ f := (hz_pr.pow_dvd_iff_le_factorization hn0.ne').mp hz_info.2.2
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0.ne').mpr (by omega), hn0.ne'⟩
  have hw_mem : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hw_pr, (hw_pr.dvd_iff_one_le_factorization hn0.ne').mpr (by omega), hn0.ne'⟩
  have hz_mem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz_pr, (hz_pr.dvd_iff_one_le_factorization hn0.ne').mpr (by omega), hn0.ne'⟩
  set P := ((n.primeFactors.erase 2).erase w).erase z
  have hP_spec : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ w ∧ p ≠ z ∧ n.factorization p = 1 := by
    intro p hp
    have hpz := Finset.mem_erase.mp hp
    have hpw := Finset.mem_erase.mp hpz.2
    have hp2 := Finset.mem_erase.mp hpw.2
    have hpp := Nat.prime_of_mem_primeFactors hp2.2
    have hpd := Nat.dvd_of_mem_primeFactors hp2.2
    have hpos := hpp.factorization_pos_of_dvd hn0.ne' hpd
    have hnot2 : ¬ p ^ 2 ∣ n := fun h2 => by
      rcases (hrep p).mp ⟨hpp, hp2.1, h2⟩ with rfl | rfl
      · exact hpw.1 rfl
      · exact hpz.1 rfl
    have hlt2 : n.factorization p < 2 := by
      by_contra hge
      exact hnot2 ((pow_dvd_pow p (by omega : 2 ≤ n.factorization p)).trans (Nat.ordProj_dvd n p))
    exact ⟨hpp, hp2.1, hpw.1, hpz.1, by omega⟩
  have hbal : (2 ^ a + 1) * (w ^ e + 1) * (z ^ f + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * w ^ e * z ^ f * (∏ p ∈ P, p) := by
    have hsum := sum_unitary_divisors_eq hn
    have hrec := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hrec
    have hw_e2 : w ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hw_info.2.1, hw_mem⟩
    have hz_ew : z ∈ (n.primeFactors.erase 2).erase w := Finset.mem_erase.mpr ⟨hwz.symm, Finset.mem_erase.mpr ⟨hz_info.2.1, hz_mem⟩⟩
    have hlhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
        (1 + 2 ^ a) * (1 + w ^ e) * (1 + z ^ f) * (∏ p ∈ P, (p + 1)) := by
      rw [← Finset.mul_prod_erase _ _ h2_mem, ← Finset.mul_prod_erase _ _ hw_e2,
        ← Finset.mul_prod_erase _ _ hz_ew]
      have hP1 : (∏ p ∈ P, (1 + p ^ n.factorization p)) = ∏ p ∈ P, (p + 1) := by
        apply Finset.prod_congr rfl
        intro p hp; rw [(hP_spec p hp).2.2.2.2, pow_one, add_comm]
      rw [hP1]; ring
    have hrhs : n = 2 ^ a * w ^ e * z ^ f * (∏ p ∈ P, p) := by
      rw [← hrec, ← Finset.mul_prod_erase _ _ h2_mem, ← Finset.mul_prod_erase _ _ hw_e2,
        ← Finset.mul_prod_erase _ _ hz_ew]
      have hP1 : (∏ p ∈ P, p ^ n.factorization p) = ∏ p ∈ P, p := by
        apply Finset.prod_congr rfl
        intro p hp; rw [(hP_spec p hp).2.2.2.2, pow_one]
      rw [hP1]; ring
    rw [hlhs, hrhs] at hsum
    have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
    rw [h2a1]
    have h1 : (2 ^ a + 1) * (w ^ e + 1) * (z ^ f + 1) * ∏ p ∈ P, (p + 1) =
        (1 + 2 ^ a) * (1 + w ^ e) * (1 + z ^ f) * ∏ p ∈ P, (p + 1) := by ring
    have h2 : 2 * 2 ^ a * w ^ e * z ^ f * ∏ p ∈ P, p =
        2 * (2 ^ a * w ^ e * z ^ f * ∏ p ∈ P, p) := by ring
    rw [h1, h2, hsum]
  -- Base primes in P
  set base : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have hbase_sub : base ⊆ P := by
    intro q hq
    simp only [base, Finset.mem_insert, Finset.mem_singleton] at hq
    have hqd : q ∣ n := hbase_dvd q (by rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    have hqp : q.Prime := by rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have hq2 : q ≠ 2 := by rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hqw : q ≠ w := by rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hqz : q ≠ z := by rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    exact Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hqw, Finset.mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hqp, hqd, hn0.ne'⟩⟩⟩⟩
  -- Factorization valuation bound from hbal for any prime r ≠ 2, w, z!
  have hP_prod_ne0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP_spec p hp).1.ne_zero)
  have hval_r : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ w → r ≠ z →
      (w ^ e + 1).factorization r + (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0 := by
    intro r hr hr2 hrw hrz
    have hv := congrArg (fun x : ℕ => x.factorization r) hbal
    rw [Nat.factorization_mul (by positivity : (2 ^ a + 1) * (w ^ e + 1) * (z ^ f + 1) ≠ 0)
        (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)),
      Nat.factorization_mul (by positivity : (2 ^ a + 1) * (w ^ e + 1) ≠ 0) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity : 2 ^ (a + 1) * w ^ e * z ^ f ≠ 0) hP_prod_ne0,
      Nat.factorization_mul (by positivity : 2 ^ (a + 1) * w ^ e ≠ 0) (pow_ne_zero f hz_pr.ne_zero),
      Nat.factorization_mul (by positivity) (pow_ne_zero e hw_pr.ne_zero)] at hv
    simp only [Finsupp.add_apply] at hv
    rw [Nat.factorization_prod (g := fun p => p + 1) (fun p _ => by omega),
      Nat.factorization_prod (g := fun p => p) (fun p hp => (hP_spec p hp).1.ne_zero),
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hv
    have hv2 : (2 ^ (a + 1)).factorization r = 0 := by
      rw [Nat.factorization_pow, Nat.prime_two.factorization, Finsupp.smul_apply]
      simp [hr2.symm]
    have hvw : (w ^ e).factorization r = 0 := by
      rw [Nat.factorization_pow, hw_pr.factorization, Finsupp.smul_apply]
      simp [hrw.symm]
    have hvz : (z ^ f).factorization r = 0 := by
      rw [Nat.factorization_pow, hz_pr.factorization, Finsupp.smul_apply]
      simp [hrz.symm]
    have hvP : (∑ p ∈ P, p.factorization r) = if r ∈ P then 1 else 0 := by
      have hterm : ∀ p ∈ P, p.factorization r = if p = r then 1 else 0 := by
        intro p hp
        by_cases hpr : p = r
        · subst hpr; simp [hr.factorization_self]
        · simp [hpr, (hP_spec p hp).1.factorization, Finsupp.single_eq_of_ne (Ne.symm hpr)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [hv2, hvw, hvz, hvP] at hv
    omega
  -- Split P = base ∪ Pbase (P \ base)
  set Pbase := P \ base
  have hPbase_ge : ∀ p ∈ Pbase, 2100 ≤ p := by
    intro p hp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpnb := (Finset.mem_sdiff.mp hp).2
    have hpp := (hP_spec p hpP).1
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpP)))
    by_contra hlt
    rcases hsmall p hpp hpd (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hP_spec 2 hpP).2.1 rfl
    · exact hpnb (by decide)
    · exact hpnb (by decide)
    · exact hpnb (by decide)
    · exact hpnb (by decide)
    · exact hpnb (by decide)
    · exact hpnb (by decide)
    · exact hpnb (by decide)
  -- Since Odd e, w + 1 ∣ w ^ e + 1!
  have hw1_dvd : w + 1 ∣ w ^ e + 1 := by
    simpa using hodd_w.nat_add_dvd_pow_add_pow w 1
  -- Primes {3, 5, 7, 19} are ALREADY supplied by base (5+1, 19+1, 223+1, 607+1)!
  have hbase_supp : ∀ r ∈ ({3, 5, 7, 19} : Finset ℕ), 1 ≤ ∑ p ∈ base, (p + 1).factorization r := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact le_trans ((show Nat.Prime 3 by decide).factorization_pos_of_dvd (by decide) (by decide : 3 ∣ 5 + 1))
        (Finset.single_le_sum (f := fun p => (p + 1).factorization 3) (fun _ _ => Nat.zero_le _) (show 5 ∈ base by decide))
    · exact le_trans ((show Nat.Prime 5 by decide).factorization_pos_of_dvd (by decide) (by decide : 5 ∣ 19 + 1))
        (Finset.single_le_sum (f := fun p => (p + 1).factorization 5) (fun _ _ => Nat.zero_le _) (show 19 ∈ base by decide))
    · exact le_trans ((show Nat.Prime 7 by decide).factorization_pos_of_dvd (by decide) (by decide : 7 ∣ 223 + 1))
        (Finset.single_le_sum (f := fun p => (p + 1).factorization 7) (fun _ _ => Nat.zero_le _) (show 223 ∈ base by decide))
    · exact le_trans ((show Nat.Prime 19 by decide).factorization_pos_of_dvd (by decide) (by decide : 19 ∣ 607 + 1))
        (Finset.single_le_sum (f := fun p => (p + 1).factorization 19) (fun _ _ => Nat.zero_le _) (show 607 ∈ base by decide))
  have hval_Pbase : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ w → r ≠ z →
      (w + 1).factorization r + (∑ p ∈ Pbase, (p + 1).factorization r) ≤
        if r ∈ ({31, 223, 607} : Finset ℕ) ∨ r ∈ Pbase then 1 else 0 := by
    intro r hr hr2 hrw hrz
    have hsplit : (∑ p ∈ P, (p + 1).factorization r) =
        (∑ p ∈ base, (p + 1).factorization r) + (∑ p ∈ Pbase, (p + 1).factorization r) := by
      rw [← Finset.sum_sdiff hbase_sub, add_comm]
    have h1 := hval_r r hr hr2 hrw hrz
    rw [hsplit] at h1
    have hwe : (w + 1).factorization r ≤ (w ^ e + 1).factorization r :=
      (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hw1_dvd r
    by_cases hr_supp : r ∈ ({3, 5, 7, 19} : Finset ℕ)
    · have hbs := hbase_supp r hr_supp
      have hnot : ¬ (r ∈ ({31, 223, 607} : Finset ℕ) ∨ r ∈ Pbase) := by
        rintro (h1' | h2')
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_supp h1'; omega
        · have := hPbase_ge r h2'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_supp; omega
      rw [if_neg hnot]
      have hle1 : (if r ∈ P then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    · by_cases hrP : r ∈ P
      · have hmem : r ∈ ({31, 223, 607} : Finset ℕ) ∨ r ∈ Pbase := by
          by_cases hrb : r ∈ base
          · left
            simp only [base, Finset.mem_insert, Finset.mem_singleton] at hrb hr_supp ⊢
            tauto
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hrP, hrb⟩)
        rw [if_pos hmem]
        rw [if_pos hrP] at h1
        omega
      · have hnot : ¬ (r ∈ ({31, 223, 607} : Finset ℕ) ∨ r ∈ Pbase) := by
          rintro (h1' | h2')
          · exact hrP (hbase_sub (by
              simp only [base, Finset.mem_insert, Finset.mem_singleton] at h1' ⊢; tauto))
          · exact hrP (Finset.mem_sdiff.mp h2').1
        rw [if_neg hnot, if_neg hrP] at *
        omega
  -- Part 1: Deduce w = 7933 ∨ w = 16381 via kernel_checkAllW + chainFails_sound!
  have hw_cases : w = 7933 ∨ w = 16381 := by
    have hw_mod4 : w % 4 = 1 := by
      rcases hw4 with ⟨t, ht⟩; omega
    set k := (w - 2101) / 4
    have hw_eq : w = 2101 + 4 * k := by omega
    have hk_lt : k < 5723 := by omega
    have hok := checkAllW_at 5723 k hk_lt kernel_checkAllW
    dsimp only at hok
    rw [← hw_eq] at hok
    have hsd_f : hasSmallDiv primesLe163 w = false :=
      hasSmallDiv_false_of_prime hw_pr primesLe163 (by decide)
    rw [hsd_f] at hok
    simp only [Bool.false_or] at hok
    by_cases h1 : w = 7933
    · exact Or.inl h1
    · by_cases h2 : w = 16381
      · exact Or.inr h2
      · have hb1 : (w == 7933) = false := beq_false_of_ne h1
        have hb2 : (w == 16381) = false := beq_false_of_ne h2
        simp only [hb1, hb2, Bool.false_or] at hok
        exfalso
        refine chainFails_sound (Pbase := Pbase) hw_lo hw_hi (fun x hx q hqp hq2 hqx hql => ?_) 5 w hw_lo (le_refl w)
          (Nat.odd_iff.mpr (by omega)) (Or.inl rfl) hok
        have hqw : q ≠ w := ne_of_lt hql
        have hqz : q ≠ z := by omega
        have hle := hval_Pbase q hqp hq2 hqw hqz
        have hpos : 1 ≤ (x + 1).factorization q := hqp.factorization_pos_of_dvd (by omega) hqx
        have hle_x : (x + 1).factorization q ≤ (w + 1).factorization q + ∑ p ∈ Pbase, (p + 1).factorization q := by
          rcases hx with rfl | hxm
          · omega
          · have := Finset.single_le_sum (f := fun p => (p + 1).factorization q) (fun _ _ => Nat.zero_le _) hxm
            omega
        have hmem : q ∈ ({31, 223, 607} : Finset ℕ) ∨ q ∈ Pbase := by
          by_contra hnot
          rw [if_neg hnot] at hle; omega
        have hnsq : ¬ q ^ 2 ∣ x + 1 := fun h2' => by
          have hv2 := (hqp.pow_dvd_iff_le_factorization (show x + 1 ≠ 0 by omega)).mp h2'
          rw [if_pos hmem] at hle; omega
        refine ⟨?_, hnsq⟩
        rcases hmem with h3 | hpb
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr ⟨hPbase_ge q hpb, hpb⟩))
  -- Exact rational product identity on P from hbal:
  have hprod_P_eq :
      (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) =
        (2 : ℚ) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) *
        ((w : ℚ) ^ e / ((w : ℚ) ^ e + 1)) * ((z : ℚ) ^ f / ((z : ℚ) ^ f + 1)) := by
    have hbalQ : (((2 ^ a + 1) * (w ^ e + 1) * (z ^ f + 1) * (∏ p ∈ P, (p + 1)) : ℕ) : ℚ) =
        ((2 ^ (a + 1) * w ^ e * z ^ f * (∏ p ∈ P, p) : ℕ) : ℚ) := by exact_mod_cast hbal
    rw [Finset.prod_div_distrib]
    have hden_pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (hP_spec p hp).1.pos)
    have hnum_c : (∏ p ∈ P, ((p : ℚ) + 1)) = ((∏ p ∈ P, (p + 1) : ℕ) : ℚ) := by push_cast; rfl
    have hden_c : (∏ p ∈ P, (p : ℚ)) = ((∏ p ∈ P, p : ℕ) : ℚ) := by push_cast; rfl
    rw [hnum_c, hden_c]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hbalQ
    rw [pow_succ'] at hbalQ
    have h2a : (0 : ℚ) < (2 : ℚ) ^ a + 1 := by positivity
    have hwe : (0 : ℚ) < (w : ℚ) ^ e + 1 := by positivity
    have hzf : (0 : ℚ) < (z : ℚ) ^ f + 1 := by positivity
    field_simp
    linarith
  have hprod_P_lt2 : (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) < (2 : ℚ) := by
    rw [hprod_P_eq]
    have h1 : (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h2 : (w : ℚ) ^ e / ((w : ℚ) ^ e + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h3 : (z : ℚ) ^ f / ((z : ℚ) ^ f + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h12 : (2 : ℚ) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) < 2 := by linarith
    have h123 : (2 : ℚ) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) * ((w : ℚ) ^ e / ((w : ℚ) ^ e + 1)) < 2 := by
      have : 0 ≤ (w : ℚ) ^ e / ((w : ℚ) ^ e + 1) := by positivity
      nlinarith
    have : 0 ≤ (z : ℚ) ^ f / ((z : ℚ) ^ f + 1) := by positivity
    nlinarith
  have hprod_P_lo :
      (2 : ℚ) * ((2 : ℚ) ^ 128 / ((2 : ℚ) ^ 128 + 1)) *
      ((w : ℚ) ^ 3 / ((w : ℚ) ^ 3 + 1)) * (((2 : ℚ) ^ 42) ^ 2 / (((2 : ℚ) ^ 42) ^ 2 + 1)) ≤
      (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) := by
    rw [hprod_P_eq]
    have hfrac_mono : ∀ x y : ℚ, 0 < x → x ≤ y → x / (x + 1) ≤ y / (y + 1) := by
      intro x y hx hxy
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have ha_le : (2 : ℚ) ^ 128 / ((2 : ℚ) ^ 128 + 1) ≤ (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) :=
      hfrac_mono _ _ (by positivity) (pow_le_pow_right₀ (by norm_num) ha_ge)
    have hw_le : (w : ℚ) ^ 3 / ((w : ℚ) ^ 3 + 1) ≤ (w : ℚ) ^ e / ((w : ℚ) ^ e + 1) :=
      hfrac_mono _ _ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ w by omega)) he_ge3)
    have hz_pow : ((2 : ℚ) ^ 42) ^ 2 ≤ (z : ℚ) ^ f := by
      have h1 : ((2 : ℚ) ^ 42) ^ 2 ≤ (z : ℚ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hz42) 2
      have h2 : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ f :=
        pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ z by omega)) hf_ge2
      exact h1.trans h2
    have hz_le : ((2 : ℚ) ^ 42) ^ 2 / (((2 : ℚ) ^ 42) ^ 2 + 1) ≤ (z : ℚ) ^ f / ((z : ℚ) ^ f + 1) :=
      hfrac_mono _ _ (by positivity) hz_pow
    have hm1 : (2 : ℚ) * ((2 : ℚ) ^ 128 / ((2 : ℚ) ^ 128 + 1)) ≤
        (2 : ℚ) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) := by linarith
    have hm2 := mul_le_mul hm1 hw_le (by positivity) (by positivity)
    exact mul_le_mul hm2 hz_le (by positivity) (by positivity)
  have hz_tail_le : (z : ℚ) / ((z : ℚ) - 4) ≤ ((2 : ℚ) ^ 42) / ((2 : ℚ) ^ 42 - 4) := by
    have hzQ : (2 : ℚ) ^ 42 ≤ z := by exact_mod_cast hz42
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hbase_prod : (∏ p ∈ base, (((p : ℚ) + 1) / (p : ℚ))) = (8388608 : ℚ) / 4196191 := by
    dsimp only [base]
    norm_num [Finset.prod_insert]
  -- Dispatch the two surviving odd bases w = 7933 (q0 = 3967) and w = 16381 (q0 = 8191)!
  rcases hw_cases with rfl | rfl
  · -- Case 1: w = 7933, q0 = 3967 ∈ Pbase, 3967 + 1 = 128 * 31 supplies 31!
    have hq0_mem : 3967 ∈ Pbase := by
      have hdvd : 3967 ∣ 7933 + 1 := by decide
      have hqp : Nat.Prime 3967 := by norm_num
      have hpos := hqp.factorization_pos_of_dvd (by decide) hdvd
      have hle := hval_Pbase 3967 hqp (by decide) (by decide) (by omega)
      have hmem : 3967 ∈ ({31, 223, 607} : Finset ℕ) ∨ 3967 ∈ Pbase := by
        by_contra hnot; rw [if_neg hnot] at hle; omega
      rcases hmem with h3 | hpb
      · simp at h3
      · exact hpb
    set rem := Pbase.erase 3967
    have h3967_not_base : 3967 ∉ base := by decide
    have hcore_sub : insert 3967 base ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact (Finset.mem_sdiff.mp hq0_mem).1
      · exact hbase_sub hxb
    have hsplit_P : (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) =
        ((1073741824 : ℚ) / 536977087) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
      have hrem_eq : P \ insert 3967 base = rem := by
        ext x
        simp only [rem, Pbase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun ⟨hxP, hne, hnb⟩ => ⟨hne, hxP, hnb⟩, fun ⟨hne, hxP, hnb⟩ => ⟨hxP, hne, hnb⟩⟩
      rw [← Finset.prod_sdiff hcore_sub, hrem_eq, mul_comm, Finset.prod_insert h3967_not_base, hbase_prod]
      norm_num
    have hlo_check :
        ((998486870474 : ℚ) / 499243435246) * (((7933 : ℚ) ^ 3) / ((7933 : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) ≤
          ((1073741824 : ℚ) / 536977087) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
      rw [← hsplit_P]
      have h1 : ((998486870474 : ℚ) / 499243435246) * (((7933 : ℚ) ^ 3) / ((7933 : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) ≤
          ((998486870474 : ℚ) / 499243435246) * (((7933 : ℚ) ^ 3) / ((7933 : ℚ) ^ 3 - 3)) * (((2 : ℚ) ^ 42) / ((2 : ℚ) ^ 42 - 4)) :=
        mul_le_mul_of_nonneg_left hz_tail_le (by norm_num)
      have h2 : ((998486870474 : ℚ) / 499243435246) * (((7933 : ℚ) ^ 3) / ((7933 : ℚ) ^ 3 - 3)) * (((2 : ℚ) ^ 42) / ((2 : ℚ) ^ 42 - 4)) ≤
          (2 : ℚ) * ((2 : ℚ) ^ 128 / ((2 : ℚ) ^ 128 + 1)) *
          ((7933 : ℚ) ^ 3 / ((7933 : ℚ) ^ 3 + 1)) * (((2 : ℚ) ^ 42) ^ 2 / (((2 : ℚ) ^ 42) ^ 2 + 1)) := by
        norm_num
      exact (h1.trans h2).trans hprod_P_lo
    have hclosed_rem : ∀ p ∈ rem, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 7933 → q ≠ z → q ∣ p + 1 →
        q ∈ ([223, 607] : List ℕ) ∨ q ∈ rem := by
      intro p hp q hq hq2 hqw hqz hqp
      have hp_pb := Finset.mem_of_mem_erase hp
      have hne_p3967 : p ≠ 3967 := (Finset.mem_erase.mp hp).1
      have hle := hval_Pbase q hq hq2 hqw hqz
      have hp1 : 1 ≤ (p + 1).factorization q := hq.factorization_pos_of_dvd (by omega) hqp
      have hsum_le : (p + 1).factorization q ≤ ∑ r ∈ Pbase, (r + 1).factorization q :=
        Finset.single_le_sum (f := fun r => (r + 1).factorization q) (fun _ _ => Nat.zero_le _) hp_pb
      have hmem : q ∈ ({31, 223, 607} : Finset ℕ) ∨ q ∈ Pbase := by
        by_contra hnot; rw [if_neg hnot] at hle; omega
      have hq_ne31 : q ≠ 31 := by
        rintro rfl
        have hpair : ({p, 3967} : Finset ℕ) ⊆ Pbase := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum2 : (∑ r ∈ ({p, 3967} : Finset ℕ), (r + 1).factorization 31) ≤
            ∑ r ∈ Pbase, (r + 1).factorization 31 :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne_p3967] at hsum2
        have h3967_31 : 1 ≤ (3967 + 1).factorization 31 :=
          (show Nat.Prime 31 by decide).factorization_pos_of_dvd (by decide) (by decide)
        rw [if_pos hmem] at hle; omega
      have hq_ne3967 : q ≠ 3967 := by
        rintro rfl
        have hw3967 : 1 ≤ (7933 + 1).factorization 3967 :=
          (show Nat.Prime 3967 by norm_num).factorization_pos_of_dvd (by decide) (by decide)
        rw [if_pos hmem] at hle; omega
      rcases hmem with h3 | hpb
      · left
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢
        rcases h3 with rfl | rfl | rfl
        · exact absurd rfl hq_ne31
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inr (Finset.mem_erase.mpr ⟨hq_ne3967, hpb⟩)
    exact checkWiteg_sound hw_pr (le_refl 7933) hz_pr hz42 hwz (by decide) (by decide) (by decide)
      40 1073741824 536977087 2100 [223, 607] rem
      (by decide) (by decide) (by decide) (by decide)
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact ⟨by norm_num, by decide, by decide, by omega⟩)
      (fun q hq hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr)).2 (by decide))
      (fun p hp => by
        have hpb := Finset.mem_of_mem_erase hp
        have hsp := hP_spec p (Finset.mem_sdiff.mp hpb).1
        exact ⟨hsp.1, hPbase_ge p hpb, hsp.2.1, (Finset.mem_erase.mp hp).1, hsp.2.2.1, hsp.2.2.2.1⟩)
      hclosed_rem
      (fun q hq hq2 hqw hqz => by
        have hle := hval_Pbase q hq hq2 hqw hqz
        have hsub : (∑ r ∈ rem, (r + 1).factorization q) ≤ ∑ r ∈ Pbase, (r + 1).factorization q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 3967 Pbase) (fun _ _ _ => Nat.zero_le _)
        have h1 : (if q ∈ ({31, 223, 607} : Finset ℕ) ∨ q ∈ Pbase then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega)
      (by simpa only [Nat.cast_ofNat] using hlo_check)
      (by simpa only [Nat.cast_ofNat, ← hsplit_P] using hprod_P_lt2) kernel_w7933
  · -- Case 2: w = 16381, q0 = 8191 ∈ Pbase!
    have hq0_mem : 8191 ∈ Pbase := by
      have hdvd : 8191 ∣ 16381 + 1 := by decide
      have hqp : Nat.Prime 8191 := by norm_num
      have hpos := hqp.factorization_pos_of_dvd (by decide) hdvd
      have hle := hval_Pbase 8191 hqp (by decide) (by decide) (by omega)
      have hmem : 8191 ∈ ({31, 223, 607} : Finset ℕ) ∨ 8191 ∈ Pbase := by
        by_contra hnot; rw [if_neg hnot] at hle; omega
      rcases hmem with h3 | hpb
      · simp at h3
      · exact hpb
    set rem := Pbase.erase 8191
    have h8191_not_base : 8191 ∉ base := by decide
    have hcore_sub : insert 8191 base ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact (Finset.mem_sdiff.mp hq0_mem).1
      · exact hbase_sub hxb
    have hsplit_P : (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) =
        ((68719476736 : ℚ) / 34371000481) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
      have hrem_eq : P \ insert 8191 base = rem := by
        ext x
        simp only [rem, Pbase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun ⟨hxP, hne, hnb⟩ => ⟨hne, hxP, hnb⟩, fun ⟨hne, hxP, hnb⟩ => ⟨hxP, hne, hnb⟩⟩
      rw [← Finset.prod_sdiff hcore_sub, hrem_eq, mul_comm, Finset.prod_insert h8191_not_base, hbase_prod]
      norm_num
    have hlo_check :
        ((8791262068682 : ℚ) / 4395631034350) * (((16381 : ℚ) ^ 3) / ((16381 : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) ≤
          ((68719476736 : ℚ) / 34371000481) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
      rw [← hsplit_P]
      have h1 : ((8791262068682 : ℚ) / 4395631034350) * (((16381 : ℚ) ^ 3) / ((16381 : ℚ) ^ 3 - 3)) * ((z : ℚ) / ((z : ℚ) - 4)) ≤
          ((8791262068682 : ℚ) / 4395631034350) * (((16381 : ℚ) ^ 3) / ((16381 : ℚ) ^ 3 - 3)) * (((2 : ℚ) ^ 42) / ((2 : ℚ) ^ 42 - 4)) :=
        mul_le_mul_of_nonneg_left hz_tail_le (by norm_num)
      have h2 : ((8791262068682 : ℚ) / 4395631034350) * (((16381 : ℚ) ^ 3) / ((16381 : ℚ) ^ 3 - 3)) * (((2 : ℚ) ^ 42) / ((2 : ℚ) ^ 42 - 4)) ≤
          (2 : ℚ) * ((2 : ℚ) ^ 128 / ((2 : ℚ) ^ 128 + 1)) *
          ((16381 : ℚ) ^ 3 / ((16381 : ℚ) ^ 3 + 1)) * (((2 : ℚ) ^ 42) ^ 2 / (((2 : ℚ) ^ 42) ^ 2 + 1)) := by
        norm_num
      exact (h1.trans h2).trans hprod_P_lo
    have hclosed_rem : ∀ p ∈ rem, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 16381 → q ≠ z → q ∣ p + 1 →
        q ∈ ([31, 223, 607] : List ℕ) ∨ q ∈ rem := by
      intro p hp q hq hq2 hqw hqz hqp
      have hp_pb := Finset.mem_of_mem_erase hp
      have hle := hval_Pbase q hq hq2 hqw hqz
      have hp1 : 1 ≤ (p + 1).factorization q := hq.factorization_pos_of_dvd (by omega) hqp
      have hsum_le : (p + 1).factorization q ≤ ∑ r ∈ Pbase, (r + 1).factorization q :=
        Finset.single_le_sum (f := fun r => (r + 1).factorization q) (fun _ _ => Nat.zero_le _) hp_pb
      have hmem : q ∈ ({31, 223, 607} : Finset ℕ) ∨ q ∈ Pbase := by
        by_contra hnot; rw [if_neg hnot] at hle; omega
      have hq_ne8191 : q ≠ 8191 := by
        rintro rfl
        have hw8191 : 1 ≤ (16381 + 1).factorization 8191 :=
          (show Nat.Prime 8191 by norm_num).factorization_pos_of_dvd (by decide) (by decide)
        rw [if_pos hmem] at hle; omega
      rcases hmem with h3 | hpb
      · left
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢
        rcases h3 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Finset.mem_erase.mpr ⟨hq_ne8191, hpb⟩)
    exact checkWiteg_sound hw_pr (by decide) hz_pr hz42 hwz (by decide) (by decide) (by decide)
      40 68719476736 34371000481 2100 [31, 223, 607] rem
      (by decide) (by decide) (by decide) (by decide)
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide, by omega⟩)
      (fun q hq hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr)).2 (by decide))
      (fun p hp => by
        have hpb := Finset.mem_of_mem_erase hp
        have hsp := hP_spec p (Finset.mem_sdiff.mp hpb).1
        exact ⟨hsp.1, hPbase_ge p hpb, hsp.2.1, (Finset.mem_erase.mp hp).1, hsp.2.2.1, hsp.2.2.2.1⟩)
      hclosed_rem
      (fun q hq hq2 hqw hqz => by
        have hle := hval_Pbase q hq hq2 hqw hqz
        have hsub : (∑ r ∈ rem, (r + 1).factorization q) ≤ ∑ r ∈ Pbase, (r + 1).factorization q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 8191 Pbase) (fun _ _ _ => Nat.zero_le _)
        have h1 : (if q ∈ ({31, 223, 607} : Finset ℕ) ∨ q ∈ Pbase then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega)
      (by simpa only [Nat.cast_ofNat] using hlo_check)
      (by simpa only [Nat.cast_ofNat, ← hsplit_P] using hprod_P_lt2) kernel_w16381

