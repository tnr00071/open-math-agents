import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H1_R1
import Mathlib

namespace OMA.P_R4H1R3H2R1H2R2H1R1H2

private def par (p : ℕ) : ℕ :=
  if h : ((p + 1).primeFactors.erase 2).Nonempty then
    ((p + 1).primeFactors.erase 2).min' h
  else 0

private def isMersenne (p : ℕ) : Prop :=
  ¬ ((p + 1).primeFactors.erase 2).Nonempty

private instance (p : ℕ) : Decidable (isMersenne p) := by
  unfold isMersenne; infer_instance

private def childSet (S : Finset ℕ) (x : ℕ) : Finset ℕ :=
  S.filter (fun p => ((p + 1).primeFactors.erase 2).Nonempty ∧ par p = x)

private def chainAux (S : Finset ℕ) : ℕ → ℕ → Finset ℕ
  | 0, x => {x}
  | n + 1, x =>
    if h : (childSet S x).Nonempty then
      insert x (chainAux S n ((childSet S x).min' h))
    else
      {x}

private def chain (S : Finset ℕ) (x : ℕ) : Finset ℕ :=
  chainAux S (S.sup id - x) x

private def rootAux : ℕ → ℕ → ℕ
  | 0, p => p
  | n + 1, p =>
    if ((p + 1).primeFactors.erase 2).Nonempty then
      rootAux n (par p)
    else
      p

private lemma par_spec {p : ℕ} (hp : ((p + 1).primeFactors.erase 2).Nonempty) :
    (par p).Prime ∧ par p ≠ 2 ∧ par p ∣ p + 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p + 1 → par p ≤ q := by
  have hmem : par p ∈ (p + 1).primeFactors.erase 2 := by
    simp only [par, dif_pos hp]
    exact Finset.min'_mem _ hp
  obtain ⟨hne2, hpf⟩ := Finset.mem_erase.mp hmem
  refine ⟨Nat.prime_of_mem_primeFactors hpf, hne2, Nat.dvd_of_mem_primeFactors hpf, ?_⟩
  intro q hqp hq2 hqd
  have hqmem : q ∈ (p + 1).primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩⟩
  simp only [par, dif_pos hp]
  exact Finset.min'_le _ q hqmem

private lemma isMersenne_of_pow_two {r k : ℕ} (hr : r + 1 = 2 ^ k) : isMersenne r := by
  rintro ⟨q, hq⟩
  obtain ⟨hq2, hpf⟩ := Finset.mem_erase.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hpf
  have hqd := Nat.dvd_of_mem_primeFactors hpf
  rw [hr] at hqd
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hqd))

private lemma mem_childSet_of_eq {S : Finset ℕ} {x y k : ℕ} (hyS : y ∈ S)
    (hxp : x.Prime) (hx2 : x ≠ 2) (hxy : y + 1 = 2 ^ k * x) :
    y ∈ childSet S x := by
  have hxd : x ∣ y + 1 := ⟨2 ^ k, by rw [mul_comm]; exact hxy⟩
  have hne : ((y + 1).primeFactors.erase 2).Nonempty :=
    ⟨x, Finset.mem_erase.mpr ⟨hx2, Nat.mem_primeFactors.mpr ⟨hxp, hxd, by omega⟩⟩⟩
  refine Finset.mem_filter.mpr ⟨hyS, hne, ?_⟩
  obtain ⟨hp, hp2, hpd, _⟩ := par_spec hne
  rw [hxy] at hpd
  rcases hp.dvd_mul.mp hpd with h2 | hx
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)) hp2
  · exact (Nat.prime_dvd_prime_iff_eq hp hxp).mp hx

private lemma two_mul_par_dvd {p : ℕ} (hp2 : p ≠ 2) (hprime : p.Prime)
    (hne : ((p + 1).primeFactors.erase 2).Nonempty) :
    2 * par p ∣ p + 1 := by
  obtain ⟨hpar_p, hpar_ne2, hpar_dvd, _⟩ := par_spec hne
  have h2dvd : 2 ∣ p + 1 := by
    rcases hprime.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · omega
  have hcop : Nat.Coprime 2 (par p) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpar_p).mp h
    exact hpar_ne2 this.symm
  exact hcop.mul_dvd_of_dvd_of_dvd h2dvd hpar_dvd

private lemma two_mul_par_sub_one_le {p : ℕ} (hp2 : p ≠ 2) (hprime : p.Prime)
    (hne : ((p + 1).primeFactors.erase 2).Nonempty) :
    2 * par p ≤ p + 1 :=
  Nat.le_of_dvd (by omega) (two_mul_par_dvd hp2 hprime hne)

private lemma par_lt {p : ℕ} (hp2 : p ≠ 2) (hprime : p.Prime)
    (hne : ((p + 1).primeFactors.erase 2).Nonempty) :
    par p < p := by
  obtain ⟨hpar_p, hpar_ne2, _, _⟩ := par_spec hne
  have hge3 : 3 ≤ par p := by have := hpar_p.two_le; omega
  have := two_mul_par_sub_one_le hp2 hprime hne
  omega

private lemma mersenne_eq_two_pow_sub_one {p : ℕ} (hprime : p.Prime) (hp2 : p ≠ 2)
    (hm : isMersenne p) :
    p + 1 = 2 ^ (p + 1).factorization 2 ∧ 2 ≤ (p + 1).factorization 2 := by
  have hpos : p + 1 ≠ 0 := by omega
  have hpf : (p + 1).primeFactors ⊆ {2} := by
    intro q hq
    rw [Finset.mem_singleton]
    by_contra hq2
    exact hm ⟨q, Finset.mem_erase.mpr ⟨hq2, hq⟩⟩
  have h2dvd : 2 ∣ p + 1 := by
    rcases hprime.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · omega
  have hprod := Nat.factorization_prod_pow_eq_self hpos
  rw [Finsupp.prod] at hprod
  have hsupp : (p + 1).factorization.support = {2} := by
    apply Finset.Subset.antisymm
    · rw [Nat.support_factorization]; exact hpf
    · rw [Finset.singleton_subset_iff, Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos⟩
  rw [hsupp, Finset.prod_singleton] at hprod
  have hk2 : 2 ≤ (p + 1).factorization 2 := by
    have hp3 : 3 ≤ p := by have := hprime.two_le; omega
    by_contra hlt
    push_neg at hlt
    interval_cases h : (p + 1).factorization 2
    · omega
    · omega
  exact ⟨hprod.symm, hk2⟩

private lemma not_prime_two_pow_sub_one_8_12 {k : ℕ} (hk1 : 8 ≤ k) (hk2 : k ≤ 12) :
    ¬ (2 ^ k - 1).Prime := by
  interval_cases k <;> norm_num

private lemma weierstrass_ineq {α : Type*} (s : Finset α) (a : α → ℚ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have ih' := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
    have h1 : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

private lemma geom_half_sum_eq (a b : ℕ) (ha : 1 ≤ a) (hab : a - 1 ≤ b) :
    ∑ k ∈ Finset.Icc a b, ((1 : ℚ) / 2) ^ (k - 1) =
      ((1 : ℚ) / 2) ^ (a - 1) * 2 - ((1 : ℚ) / 2) ^ b * 2 := by
  induction b with
  | zero =>
    have ha1 : a = 1 := by omega
    subst ha1
    simp
  | succ b ih =>
    by_cases h : a ≤ b + 1
    · have hab' : a - 1 ≤ b := by omega
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Icc a b := by simp
      rw [hIcc, Finset.sum_insert hnot, ih hab']
      simp only [Nat.add_sub_cancel]
      ring
    · have ha_eq : a - 1 = b + 1 := by omega
      have hIcc : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty h
      rw [hIcc, Finset.sum_empty, ha_eq]
      ring

private lemma geom_half_sum_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, ((1 : ℚ) / 2) ^ (k - 1) ≤ ((1 : ℚ) / 2) ^ (a - 1) * 2 := by
  by_cases hab : a - 1 ≤ b
  · rw [geom_half_sum_eq a b ha hab]
    have hnn : (0 : ℚ) ≤ ((1 : ℚ) / 2) ^ b * 2 := by positivity
    linarith
  · have hIcc : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty]
    positivity

private lemma mersenne_tail_prod_le {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ isMersenne r ∧ 127 < r) :
    ∏ r ∈ T, ((r + 1 : ℚ) / (r - 1)) ≤ 2048 / 2047 := by
  set f : ℕ → ℕ := fun r => (r + 1).factorization 2
  have hfk : ∀ r ∈ T, r + 1 = 2 ^ f r ∧ 13 ≤ f r := by
    intro r hr
    obtain ⟨hrp, hr2, hrm, hrgt⟩ := hT r hr
    obtain ⟨heqk, _⟩ := mersenne_eq_two_pow_sub_one hrp hr2 hrm
    change r + 1 = 2 ^ f r at heqk
    have hk8 : 8 ≤ f r := by
      by_contra hlt
      have : 2 ^ f r ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hk13 : 13 ≤ f r := by
      by_contra hlt
      have hr_eq : r = 2 ^ f r - 1 := by omega
      exact not_prime_two_pow_sub_one_8_12 hk8 (by omega) (hr_eq ▸ hrp)
    exact ⟨heqk, hk13⟩
  have hinj : Set.InjOn f (T : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq_f
    have e1 := (hfk r₁ hr₁).1
    have e2 := (hfk r₂ hr₂).1
    rw [heq_f] at e1
    omega
  have hterm : ∀ r ∈ T, ((r + 1 : ℚ) / (r - 1)) = (1 - ((1 : ℚ) / 2) ^ (f r - 1))⁻¹ := by
    intro r hr
    obtain ⟨heqk, hk13⟩ := hfk r hr
    have hr_cast : (r : ℚ) + 1 = (2 : ℚ) ^ f r := by exact_mod_cast heqk
    have hr_sub : (r : ℚ) - 1 = (2 : ℚ) ^ f r - 2 := by linarith
    have hk_split : (2 : ℚ) ^ f r = (2 : ℚ) * (2 : ℚ) ^ (f r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ f r)]
    have hden_ne : (2 : ℚ) ^ f r - 2 ≠ 0 := by
      have : (4 : ℚ) ≤ (2 : ℚ) ^ f r := by
        calc (4 : ℚ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ f r := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [hr_cast, hr_sub, one_div, inv_pow, inv_eq_one_div, div_eq_div_iff hden_ne]
    · rw [hk_split]; field_simp
    · intro h0
      have : ((2 : ℚ) ^ (f r - 1))⁻¹ = 1 := by linarith
      have h1 : (2 : ℚ) ^ (f r - 1) = 1 := inv_eq_one.mp this
      have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (f r - 1) := by
        calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (f r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
  set K := T.image f
  have hK_eq : ∏ r ∈ T, (1 - ((1 : ℚ) / 2) ^ (f r - 1)) =
      ∏ k ∈ K, (1 - ((1 : ℚ) / 2) ^ (k - 1)) :=
    (Finset.prod_image (f := fun k => 1 - ((1 : ℚ) / 2) ^ (k - 1))
      (fun r₁ hr₁ r₂ hr₂ h => hinj hr₁ hr₂ h)).symm
  rw [hK_eq]
  have hK_ge13 : ∀ k ∈ K, 13 ≤ k := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    exact (hfk r hr).2
  have hweier : 1 - ∑ k ∈ K, ((1 : ℚ) / 2) ^ (k - 1) ≤
      ∏ k ∈ K, (1 - ((1 : ℚ) / 2) ^ (k - 1)) := by
    apply weierstrass_ineq
    · intro k _; positivity
    · intro k _
      calc ((1 : ℚ) / 2) ^ (k - 1) ≤ 1 ^ (k - 1) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 1 := one_pow _
  have hK_sub : K ⊆ Finset.Icc 13 (K.sup id) := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨hK_ge13 k hk, Finset.le_sup (f := id) hk⟩
  have hsum_le : ∑ k ∈ K, ((1 : ℚ) / 2) ^ (k - 1) ≤ 1 / 2048 := by
    calc ∑ k ∈ K, ((1 : ℚ) / 2) ^ (k - 1)
        ≤ ∑ k ∈ Finset.Icc 13 (K.sup id), ((1 : ℚ) / 2) ^ (k - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hK_sub (fun _ _ _ => by positivity)
      _ ≤ ((1 : ℚ) / 2) ^ (13 - 1) * 2 := geom_half_sum_le 13 (K.sup id) (by norm_num)
      _ = 1 / 2048 := by norm_num
  have hprod_lb : (2047 : ℚ) / 2048 ≤ ∏ k ∈ K, (1 - ((1 : ℚ) / 2) ^ (k - 1)) := by linarith
  have hinv_le : (∏ k ∈ K, (1 - ((1 : ℚ) / 2) ^ (k - 1)))⁻¹ ≤ ((2047 : ℚ) / 2048)⁻¹ :=
    inv_anti₀ (by norm_num) hprod_lb
  linarith [show ((2047 : ℚ) / 2048)⁻¹ = 2048 / 2047 by norm_num]

private lemma prod_mod_three_eq_one {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x % 3 = 1) : (∏ x ∈ s, f x) % 3 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Nat.mul_mod, hf x (Finset.mem_insert_self x s),
      ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))]

private lemma exists_prime_dvd_mod_three_eq_two {n : ℕ} (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  by_contra h
  push_neg at h
  have hn0 : n ≠ 0 := by omega
  have h1 : (∏ q ∈ n.primeFactors, q ^ n.factorization q) % 3 = 1 := by
    apply prod_mod_three_eq_one
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q % 3 ≠ 2 := h q hqp hqd
    have hq_ne0 : q % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have h3n : 3 ∣ n := dvd_trans h3q hqd
      omega
    have hq1 : q % 3 = 1 := by omega
    rw [Nat.pow_mod, hq1, one_pow]
    rfl
  have hprod := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  rw [hprod] at h1
  omega

private lemma fac_eq_of_eq {m : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (heq : (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p))
    {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) :
    (2 ^ m + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = if q ∈ S then 1 else 0 := by
  have hL0 : 2 ^ m + 1 ≠ 0 := by positivity
  have hP1 : ∏ p ∈ S, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have h2m : 2 ^ (m + 1) ≠ 0 := by positivity
  have hP0 : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hfac := congrArg (fun x => x.factorization q) heq
  rw [Nat.factorization_mul hL0 hP1, Nat.factorization_mul h2m hP0,
    Finsupp.add_apply, Finsupp.add_apply] at hfac
  have h2fac : (2 ^ (m + 1)).factorization q = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization Nat.prime_two]
    simp [Finsupp.single_eq_of_ne hq2]
  have hS1 : (∏ p ∈ S, (p + 1)).factorization q = ∑ p ∈ S, (p + 1).factorization q := by
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
  have hS0 : (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ S, p.factorization q = if p = q then 1 else 0 := by
      intro p hp
      rw [(hS p hp).1.factorization]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hpq), hpq]
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [h2fac, zero_add, hS1, hS0] at hfac
  exact hfac

private lemma step_le_ratio {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) :
    (b + 1) / b ≤ (a + 1) / a := by
  rw [div_le_div_iff₀ hb ha]
  nlinarith

private lemma tail_ratio_le {a b : ℚ} (ha : 1 < a) (hb : 1 < b) (h : a ≤ b) :
    (b + 1) / (b - 1) ≤ (a + 1) / (a - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma telescope_ratio {x y : ℚ} (hx : 1 < x) (hy : 2 * x - 1 ≤ y) :
    ((x + 1) / x) * ((y + 1) / (y - 1)) ≤ (x + 1) / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hy1 : 0 < y - 1 := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hx0 hy1) hx1]
  nlinarith

-- Small finite primality/divisibility exclusion lemmas (using norm_num, fast!)
private lemma exclude_14k {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ 15) (hk13 : k ≠ 13)
    (hp : (14 * k - 1).Prime) (h3 : ¬ 3 ∣ 14 * k) (h5 : ¬ 5 ∣ 14 * k) (h49 : ¬ 49 ∣ 14 * k) :
    False := by
  interval_cases k
  all_goals first
    | (exact absurd rfl hk13)
    | (apply h3; norm_num; done)
    | (apply h5; norm_num; done)
    | (apply h49; norm_num; done)
    | (exact absurd hp (by norm_num))

private lemma exclude_26k_3 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) (hp : (26 * k - 1).Prime) :
    False := by
  interval_cases k <;> exact absurd hp (by norm_num)

private lemma exclude_26k_19 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 19) (hk4 : k ≠ 4)
    (hp : (26 * k - 1).Prime) (h3 : ¬ 3 ∣ 26 * k) (h5 : ¬ 5 ∣ 26 * k)
    (h7 : ¬ 7 ∣ 26 * k) (h11 : ¬ 11 ∣ 26 * k) (h169 : ¬ 169 ∣ 26 * k) : False := by
  interval_cases k
  all_goals first
    | (exact absurd rfl hk4)
    | (apply h3; norm_num; done)
    | (apply h5; norm_num; done)
    | (apply h7; norm_num; done)
    | (apply h11; norm_num; done)
    | (apply h169; norm_num; done)
    | (exact absurd hp (by norm_num))

private lemma exclude_62k {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ 5) (hp : (62 * k - 1).Prime) :
    False := by
  interval_cases k <;> exact absurd hp (by norm_num)

private lemma exclude_122k {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) (hp : (122 * k - 1).Prime) :
    False := by
  interval_cases k <;> exact absurd hp (by norm_num)

private lemma exclude_254k {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3)
    (hp : (254 * k - 1).Prime) (h3 : ¬ 3 ∣ 254 * k) : False := by
  interval_cases k
  all_goals first | (apply h3; norm_num; done) | (exact absurd hp (by norm_num))

private lemma exclude_206k {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3)
    (hp : (206 * k - 1).Prime) (h3 : ¬ 3 ∣ 206 * k) : False := by
  interval_cases k
  all_goals first | (apply h3; norm_num; done) | (exact absurd hp (by norm_num))

private theorem no_sqfree_ge_ten (m : ℕ) (S : Finset ℕ) (hm : 10 ≤ m)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (heq : (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p)) : False := by
  -- 1. Multiplicity-1 consequences
  have hfac : ∀ {q : ℕ}, q.Prime → q ≠ 2 →
      (2 ^ m + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = if q ∈ S then 1 else 0 :=
    fun {q} hqp hq2 => fac_eq_of_eq hS heq hqp hq2
  have hdvd_two_mem : ∀ {q}, q.Prime → q ≠ 2 → q ∣ 2 ^ m + 1 →
      q ∈ S ∧ ∀ p ∈ S, ¬ q ∣ p + 1 := by
    intro q hqp hq2 hqd
    have hq_pos : 1 ≤ (2 ^ m + 1).factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqp (by positivity) hqd
    have hsum := hfac hqp hq2
    have hqS : q ∈ S := by
      by_contra hnot
      rw [if_neg hnot] at hsum
      omega
    rw [if_pos hqS] at hsum
    refine ⟨hqS, ?_⟩
    intro p hp hqp_dvd
    have hp_pos : 1 ≤ (p + 1).factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqp (by omega) hqp_dvd
    have hle : (p + 1).factorization q ≤ ∑ x ∈ S, (x + 1).factorization q :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization q) (fun x _ => Nat.zero_le _) hp
    omega
  have hdvd_succ_mem : ∀ {p q}, p ∈ S → q.Prime → q ≠ 2 → q ∣ p + 1 →
      q ∈ S ∧ ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ^ 2 ∣ p + 1 ∧ ∀ p' ∈ S, p' ≠ p → ¬ q ∣ p' + 1 := by
    intro p q hp hqp hq2 hqd
    have hp_pos : 1 ≤ (p + 1).factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqp (by omega) hqd
    have hle : (p + 1).factorization q ≤ ∑ x ∈ S, (x + 1).factorization q :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization q) (fun x _ => Nat.zero_le _) hp
    have hsum := hfac hqp hq2
    have hqS : q ∈ S := by
      by_contra hnot
      rw [if_neg hnot] at hsum
      omega
    rw [if_pos hqS] at hsum
    have h2zero : (2 ^ m + 1).factorization q = 0 := by omega
    have hpf1 : (p + 1).factorization q = 1 := by omega
    refine ⟨hqS, ?_, ?_, ?_⟩
    · intro h2d
      have := Nat.Prime.factorization_pos_of_dvd hqp (by positivity) h2d
      omega
    · intro hq2d
      have hge2 : 2 ≤ (p + 1).factorization q :=
        (hqp.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mp hq2d
      omega
    · intro p' hp' hne hqd'
      have hp'_pos : 1 ≤ (p' + 1).factorization q :=
        Nat.Prime.factorization_pos_of_dvd hqp (by omega) hqd'
      have hsum2 : (p + 1).factorization q + (p' + 1).factorization q ≤
          ∑ x ∈ S, (x + 1).factorization q := by
        have hsub : ({p, p'} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle2 : ∑ x ∈ ({p, p'} : Finset ℕ), (x + 1).factorization q ≤
            ∑ x ∈ S, (x + 1).factorization q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hne)] at hle2
        exact hle2
      omega
  -- 2. Product value in ℚ
  have hprod_eq : ∏ p ∈ S, ((p + 1 : ℚ) / p) = (2 ^ (m + 1) : ℚ) / (2 ^ m + 1) := by
    have hcast : ((2 ^ m + 1 : ℚ)) * (∏ p ∈ S, ((p + 1 : ℚ))) =
        (2 ^ (m + 1) : ℚ) * (∏ p ∈ S, (p : ℚ)) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) heq
      push_cast at h
      exact h
    rw [Finset.prod_div_distrib]
    have hP0 : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact Nat.cast_ne_zero.mpr (hS p hp).1.ne_zero
    have hL0 : (2 ^ m + 1 : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hP0 hL0]
    linarith
  have hprod_ge : (2048 : ℚ) / 1025 ≤ ∏ p ∈ S, ((p + 1 : ℚ) / p) := by
    rw [hprod_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h2m : (1024 : ℚ) ≤ (2 : ℚ) ^ m := by
      have : (1024 : ℕ) ≤ 2 ^ m := by
        calc (1024 : ℕ) = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      exact_mod_cast this
    rw [pow_succ]
    linarith
  have hprod_lt2 : ∏ p ∈ S, ((p + 1 : ℚ) / p) < 2 := by
    rw [hprod_eq, div_lt_iff₀ (by positivity)]
    rw [pow_succ]
    linarith
  have hfactor_ge1 : ∀ p ∈ S, (1 : ℚ) ≤ (p + 1 : ℚ) / p := by
    intro p hp
    have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr (hS p hp).1.pos
    rw [le_div_iff₀ hp0]
    linarith
  have hheadroom : ∀ (T : Finset ℕ), T ⊆ S → ∀ q ∈ S, q ∉ T →
      (∏ p ∈ T, ((p + 1 : ℚ) / p)) * ((q + 1 : ℚ) / q) < 2 := by
    intro T hTS q hqS hqT
    have hsub : insert q T ⊆ S := Finset.insert_subset hqS hTS
    have hle : ∏ p ∈ insert q T, ((p + 1 : ℚ) / p) ≤ ∏ p ∈ S, ((p + 1 : ℚ) / p) := by
      rw [← Finset.prod_sdiff hsub]
      have h1 : (1 : ℚ) ≤ ∏ p ∈ S \ insert q T, ((p + 1 : ℚ) / p) :=
        Finset.one_le_prod (fun p hp => hfactor_ge1 p (Finset.mem_sdiff.mp hp).1)
      have hnn : (0 : ℚ) ≤ ∏ p ∈ insert q T, ((p + 1 : ℚ) / p) :=
        Finset.prod_nonneg (fun p hp => by linarith [hfactor_ge1 p (hsub hp)])
      nlinarith
    rw [Finset.prod_insert hqT, mul_comm] at hle
    linarith
  -- 3. Parent / child / chain machinery
  have hchild_unique : ∀ x y₁ y₂, y₁ ∈ childSet S x → y₂ ∈ childSet S x → y₁ = y₂ := by
    intro x y₁ y₂ hy₁ hy₂
    simp only [childSet, Finset.mem_filter] at hy₁ hy₂
    obtain ⟨hy₁S, hne₁, hpar₁⟩ := hy₁
    obtain ⟨hy₂S, hne₂, hpar₂⟩ := hy₂
    obtain ⟨hxp, hx2, hxd₁, _⟩ := par_spec hne₁
    obtain ⟨_, _, hxd₂, _⟩ := par_spec hne₂
    rw [hpar₁] at hxp hx2 hxd₁
    rw [hpar₂] at hxd₂
    by_contra hne
    exact (hdvd_succ_mem hy₁S hxp hx2 hxd₁).2.2.2 y₂ hy₂S (Ne.symm hne) hxd₂
  have hchild_gt : ∀ x y, y ∈ childSet S x → x < y ∧ 2 * x ≤ y + 1 := by
    intro x y hy
    simp only [childSet, Finset.mem_filter] at hy
    obtain ⟨hyS, hne, hpar⟩ := hy
    rw [← hpar]
    exact ⟨par_lt (hS y hyS).2 (hS y hyS).1 hne,
      two_mul_par_sub_one_le (hS y hyS).2 (hS y hyS).1 hne⟩
  have hchainAux_ge : ∀ n x p, p ∈ chainAux S n x → x ≤ p := by
    intro n
    induction n with
    | zero => intro x p hp; simp only [chainAux, Finset.mem_singleton] at hp; omega
    | succ n ih =>
      intro x p hp
      simp only [chainAux] at hp
      split_ifs at hp with hne
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact le_rfl
        · have hmem : (childSet S x).min' hne ∈ childSet S x := Finset.min'_mem _ hne
          have hgt := (hchild_gt x _ hmem).1
          have := ih _ _ hp'
          omega
      · simp only [Finset.mem_singleton] at hp; omega
  have hchainAux_sub : ∀ n x, x ∈ S → chainAux S n x ⊆ S := by
    intro n
    induction n with
    | zero => intro x hx p hp; simp only [chainAux, Finset.mem_singleton] at hp; rwa [hp]
    | succ n ih =>
      intro x hx p hp
      simp only [chainAux] at hp
      split_ifs at hp with hne
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hx
        · have hmem : (childSet S x).min' hne ∈ childSet S x := Finset.min'_mem _ hne
          have hyS : (childSet S x).min' hne ∈ S := (Finset.mem_filter.mp hmem).1
          exact ih _ hyS hp'
      · simp only [Finset.mem_singleton] at hp; rwa [hp]
  have hchainAux_indep : ∀ n₁ n₂ x, x ∈ S → S.sup id - x ≤ n₁ → S.sup id - x ≤ n₂ →
      chainAux S n₁ x = chainAux S n₂ x := by
    intro n₁
    induction n₁ with
    | zero =>
      intro n₂ x hx h1 h2
      have hno : ¬ (childSet S x).Nonempty := by
        intro ⟨y, hy⟩
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hle : y ≤ S.sup id := Finset.le_sup (f := id) hyS
        have hgt := (hchild_gt x y hy).1
        omega
      cases n₂ with
      | zero => rfl
      | succ n₂ => simp [chainAux, hno]
    | succ n₁ ih =>
      intro n₂ x hx h1 h2
      by_cases hne : (childSet S x).Nonempty
      · have hmem : (childSet S x).min' hne ∈ childSet S x := Finset.min'_mem _ hne
        have hyS : (childSet S x).min' hne ∈ S := (Finset.mem_filter.mp hmem).1
        have hle : (childSet S x).min' hne ≤ S.sup id := Finset.le_sup (f := id) hyS
        have hgt := (hchild_gt x _ hmem).1
        cases n₂ with
        | zero => omega
        | succ n₂ =>
          simp only [chainAux, dif_pos hne]
          congr 1
          exact ih n₂ _ hyS (by omega) (by omega)
      · cases n₂ with
        | zero => simp [chainAux, hne]
        | succ n₂ => simp [chainAux, hne]
  have hchain_unfold_empty : ∀ x, ¬ (childSet S x).Nonempty → chain S x = {x} := by
    intro x hno
    unfold chain
    cases h : S.sup id - x with
    | zero => rfl
    | succ n => simp [chainAux, hno]
  have hchain_unfold_child : ∀ x y, x ∈ S → y ∈ childSet S x →
      chain S x = insert x (chain S y) ∧ x ∉ chain S y := by
    intro x y hx hy
    have hne : (childSet S x).Nonempty := ⟨y, hy⟩
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hle : y ≤ S.sup id := Finset.le_sup (f := id) hyS
    have hgt := (hchild_gt x y hy).1
    have hmin : (childSet S x).min' hne = y :=
      hchild_unique x _ y (Finset.min'_mem _ hne) hy
    obtain ⟨k, hk⟩ : ∃ k, S.sup id - x = k + 1 := ⟨S.sup id - x - 1, by omega⟩
    have hunf : chain S x = insert x (chain S y) := by
      unfold chain
      rw [hk]
      simp only [chainAux, dif_pos hne, hmin]
      congr 1
      exact hchainAux_indep k (S.sup id - y) y hyS (by omega) le_rfl
    refine ⟨hunf, ?_⟩
    intro hxmem
    have := hchainAux_ge _ y x hxmem
    omega
  have hchain_sub : ∀ x ∈ S, chain S x ⊆ S := fun x hx => hchainAux_sub _ x hx
  have hchain_self : ∀ x, x ∈ chain S x := by
    intro x; unfold chain
    cases S.sup id - x with
    | zero => simp [chainAux]
    | succ n =>
      simp only [chainAux]
      split_ifs <;> simp
  have hchain_closed : ∀ x y z, x ∈ S → y ∈ chain S x → z ∈ childSet S y → z ∈ chain S x := by
    intro x y z hx
    have haux : ∀ n u, u ∈ S → S.sup id - u ≤ n → y ∈ chainAux S n u →
        z ∈ childSet S y → z ∈ chainAux S n u := by
      intro n
      induction n with
      | zero =>
        intro u hu hle hy hz
        simp only [chainAux, Finset.mem_singleton] at hy
        subst hy
        have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
        have hzle : z ≤ S.sup id := Finset.le_sup (f := id) hzS
        have hgt := (hchild_gt y z hz).1
        omega
      | succ n ih =>
        intro u hu hle hy hz
        simp only [chainAux] at hy ⊢
        split_ifs at hy ⊢ with hne
        · have hmem : (childSet S u).min' hne ∈ childSet S u := Finset.min'_mem _ hne
          have hvS : (childSet S u).min' hne ∈ S := (Finset.mem_filter.mp hmem).1
          have hgt := (hchild_gt u _ hmem).1
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · apply Finset.mem_insert_of_mem
            have hmin : (childSet S y).min' hne = z := hchild_unique y _ z hmem hz
            rw [hmin]
            cases n with
            | zero => simp [chainAux]
            | succ m => simp only [chainAux]; split_ifs <;> simp
          · exact Finset.mem_insert_of_mem (ih _ hvS (by omega) hy' hz)
        · simp only [Finset.mem_singleton] at hy
          subst hy
          exact absurd ⟨z, hz⟩ hne
    exact haux (S.sup id - x) x hx le_rfl
  -- 4. Telescoping upper bound on chains
  have hchain_prod_le : ∀ n x, x ∈ S → S.sup id - x ≤ n →
      ∏ p ∈ chainAux S n x, ((p + 1 : ℚ) / p) ≤ (x + 1 : ℚ) / (x - 1) := by
    intro n
    induction n with
    | zero =>
      intro x hx _
      simp only [chainAux, Finset.prod_singleton]
      have hx3 : (3 : ℚ) ≤ x := by
        have := (hS x hx).1.two_le; have := (hS x hx).2; exact_mod_cast (by omega : 3 ≤ x)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    | succ n ih =>
      intro x hx hle
      simp only [chainAux]
      split_ifs with hne
      · have hmem : (childSet S x).min' hne ∈ childSet S x := Finset.min'_mem _ hne
        set y := (childSet S x).min' hne
        have hyS : y ∈ S := (Finset.mem_filter.mp hmem).1
        have ⟨hgt, h2x⟩ := hchild_gt x y hmem
        have hxnot : x ∉ chainAux S n y := by
          intro h; have := hchainAux_ge n y x h; omega
        rw [Finset.prod_insert hxnot]
        have hih := ih y hyS (by omega)
        have hx3 : (3 : ℚ) ≤ x := by
          have := (hS x hx).1.two_le; have := (hS x hx).2; exact_mod_cast (by omega : 3 ≤ x)
        have h2xq : 2 * (x : ℚ) - 1 ≤ (y : ℚ) := by
          have hq : (2 : ℚ) * x ≤ y + 1 := by exact_mod_cast h2x
          linarith
        have hmul : ((x + 1 : ℚ) / x) * ∏ p ∈ chainAux S n y, ((p + 1 : ℚ) / p) ≤
            ((x + 1 : ℚ) / x) * ((y + 1 : ℚ) / (y - 1)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        exact le_trans hmul (telescope_ratio (by linarith) h2xq)
      · simp only [Finset.prod_singleton]
        have hx3 : (3 : ℚ) ≤ x := by
          have := (hS x hx).1.two_le; have := (hS x hx).2; exact_mod_cast (by omega : 3 ≤ x)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
  have hchain_le : ∀ x ∈ S,
      ∏ p ∈ chain S x, ((p + 1 : ℚ) / p) ≤ (x + 1 : ℚ) / (x - 1) :=
    fun x hx => hchain_prod_le _ x hx le_rfl
  have hchain_le_of_child_ge : ∀ x ∈ S, ∀ B : ℕ, 2 ≤ B →
      (∀ y ∈ childSet S x, B ≤ y) →
      ∏ p ∈ chain S x, ((p + 1 : ℚ) / p) ≤ ((x + 1 : ℚ) / x) * ((B + 1 : ℚ) / (B - 1)) := by
    intro x hx B hB hge
    by_cases hne : (childSet S x).Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨hunf, hxnot⟩ := hchain_unfold_child x y hx hy
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      rw [hunf, Finset.prod_insert hxnot]
      have hyB : (B : ℚ) ≤ y := by exact_mod_cast hge y hy
      have hB1 : (1 : ℚ) < B := by exact_mod_cast (by omega : 1 < B)
      have h1 := hchain_le y hyS
      have h2 := tail_ratio_le hB1 (by linarith) hyB
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
    · rw [hchain_unfold_empty x hne, Finset.prod_singleton]
      have hB1 : (1 : ℚ) < B := by exact_mod_cast (by omega : 1 < B)
      have hge1 : (1 : ℚ) ≤ (B + 1 : ℚ) / (B - 1) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hnn : (0 : ℚ) ≤ (x + 1 : ℚ) / x := by positivity
      nlinarith
  -- 5. Partition S into Mersenne chains
  set M := S.filter isMersenne
  have hroot_mersenne : ∀ n r, isMersenne r → rootAux n r = r := by
    intro n r hr
    cases n with
    | zero => rfl
    | succ n => simp [rootAux, isMersenne] at hr ⊢; simp [hr]
  have hroot_indep : ∀ n₁ n₂ p, p ∈ S → p ≤ n₁ → p ≤ n₂ → rootAux n₁ p = rootAux n₂ p := by
    intro n₁
    induction n₁ with
    | zero =>
      intro n₂ p hp h1 _
      have := (hS p hp).1.two_le; omega
    | succ n₁ ih =>
      intro n₂ p hp h1 h2
      by_cases hne : ((p + 1).primeFactors.erase 2).Nonempty
      · obtain ⟨hpar_p, hpar_2, hpar_d, _⟩ := par_spec hne
        have hparS : par p ∈ S := (hdvd_succ_mem hp hpar_p hpar_2 hpar_d).1
        have hlt := par_lt (hS p hp).2 (hS p hp).1 hne
        cases n₂ with
        | zero => have := (hS p hp).1.two_le; omega
        | succ n₂ =>
          simp only [rootAux, if_pos hne]
          exact ih n₂ (par p) hparS (by omega) (by omega)
      · have hm' : isMersenne p := hne
        rw [hroot_mersenne _ p hm', hroot_mersenne _ p hm']
  have hroot_chain : ∀ n x p, x ∈ S → p ∈ chainAux S n x →
      rootAux (S.sup id) p = rootAux (S.sup id) x := by
    intro n
    induction n with
    | zero =>
      intro x p _ hp; simp only [chainAux, Finset.mem_singleton] at hp; rw [hp]
    | succ n ih =>
      intro x p hx hp
      simp only [chainAux] at hp
      split_ifs at hp with hne
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · rfl
        · have hmem : (childSet S x).min' hne ∈ childSet S x := Finset.min'_mem _ hne
          set y := (childSet S x).min' hne
          have hyS : y ∈ S := (Finset.mem_filter.mp hmem).1
          have hyne : ((y + 1).primeFactors.erase 2).Nonempty := (Finset.mem_filter.mp hmem).2.1
          have hypar : par y = x := (Finset.mem_filter.mp hmem).2.2
          have hyle : y ≤ S.sup id := Finset.le_sup (f := id) hyS
          have hylt : 1 ≤ S.sup id := by have := (hS y hyS).1.two_le; omega
          have hstep : rootAux (S.sup id) y = rootAux (S.sup id) x := by
            obtain ⟨k, hk⟩ : ∃ k, S.sup id = k + 1 := ⟨S.sup id - 1, by omega⟩
            rw [hk]
            simp only [rootAux, if_pos hyne, hypar]
            have hxlt := par_lt (hS y hyS).2 (hS y hyS).1 hyne
            rw [hypar] at hxlt
            exact hroot_indep k (k + 1) x hx (by omega) (by omega)
          rw [ih y p hyS hp', hstep]
      · simp only [Finset.mem_singleton] at hp; rw [hp]
  have hdisj : Set.PairwiseDisjoint (M : Set ℕ) (chain S) := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hr₁S : r₁ ∈ S := (Finset.mem_filter.mp hr₁).1
    have hr₂S : r₂ ∈ S := (Finset.mem_filter.mp hr₂).1
    have hr₁m : isMersenne r₁ := (Finset.mem_filter.mp hr₁).2
    have hr₂m : isMersenne r₂ := (Finset.mem_filter.mp hr₂).2
    have e1 := hroot_chain _ r₁ p hr₁S hp₁
    have e2 := hroot_chain _ r₂ p hr₂S hp₂
    rw [hroot_mersenne _ r₁ hr₁m] at e1
    rw [hroot_mersenne _ r₂ hr₂m] at e2
    exact hne (e1.symm.trans e2)
  have hcover : S = M.biUnion (chain S) := by
    apply Finset.Subset.antisymm
    · intro p hp
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        by_cases hm' : isMersenne p
        · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hm'⟩, hchain_self p⟩
        · have hne : ((p + 1).primeFactors.erase 2).Nonempty := by
            unfold isMersenne at hm'; push_neg at hm'; exact hm'
          obtain ⟨hpar_p, hpar_2, hpar_d, _⟩ := par_spec hne
          have hparS : par p ∈ S := (hdvd_succ_mem hp hpar_p hpar_2 hpar_d).1
          have hlt := par_lt (hS p hp).2 (hS p hp).1 hne
          obtain ⟨r, hrM, hpar_in⟩ := Finset.mem_biUnion.mp (ih (par p) hlt hparS)
          have hrS : r ∈ S := (Finset.mem_filter.mp hrM).1
          have hpchild : p ∈ childSet S (par p) :=
            Finset.mem_filter.mpr ⟨hp, hne, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨r, hrM, hchain_closed r (par p) p hrS hpar_in hpchild⟩
    · intro p hp
      obtain ⟨r, hrM, hpr⟩ := Finset.mem_biUnion.mp hp
      exact hchain_sub r (Finset.mem_filter.mp hrM).1 hpr
  have hprod_partition : ∏ p ∈ S, ((p + 1 : ℚ) / p) =
      ∏ r ∈ M, ∏ p ∈ chain S r, ((p + 1 : ℚ) / p) := by
    conv_lhs => rw [hcover]
    exact Finset.prod_biUnion hdisj
  -- 6. Split M into small Mersennes {3, 7, 31, 127} and tail M_tail = M.filter (· > 127)
  set M_tail := M.filter (fun r => 127 < r)
  have hM_small : ∀ r ∈ M, r ≤ 127 → r ∈ ({3, 7, 31, 127} : Finset ℕ) := by
    intro r hrM hr127
    have hrS : r ∈ S := (Finset.mem_filter.mp hrM).1
    have hrm : isMersenne r := (Finset.mem_filter.mp hrM).2
    obtain ⟨heqk, hk2⟩ := mersenne_eq_two_pow_sub_one (hS r hrS).1 (hS r hrS).2 hrm
    set k := (r + 1).factorization 2
    have hk7 : k ≤ 7 := by
      by_contra hlt
      have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hrp : r.Prime := (hS r hrS).1
    interval_cases k
    · have : r = 3 := by omega
      subst this; decide
    · have : r = 7 := by omega
      subst this; decide
    · have : r = 15 := by omega
      subst this; norm_num at hrp
    · have : r = 31 := by omega
      subst this; decide
    · have : r = 63 := by omega
      subst this; norm_num at hrp
    · have : r = 127 := by omega
      subst this; decide
  have hM_tail_le : ∏ r ∈ M_tail, ∏ p ∈ chain S r, ((p + 1 : ℚ) / p) ≤ 2048 / 2047 := by
    have hstep1 : ∏ r ∈ M_tail, ∏ p ∈ chain S r, ((p + 1 : ℚ) / p) ≤
        ∏ r ∈ M_tail, ((r + 1 : ℚ) / (r - 1)) := by
      apply Finset.prod_le_prod
      · intro r hr
        exact Finset.prod_nonneg (fun p hp => by
          have hpS := hchain_sub r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1 hp
          linarith [hfactor_ge1 p hpS])
      · intro r hr
        exact hchain_le r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    refine le_trans hstep1 (mersenne_tail_prod_le ?_)
    intro r hr
    have hrM := (Finset.mem_filter.mp hr).1
    have hrS := (Finset.mem_filter.mp hrM).1
    exact ⟨(hS r hrS).1, (hS r hrS).2, (Finset.mem_filter.mp hrM).2, (Finset.mem_filter.mp hr).2⟩
  -- Helper: bound total product by bounds B3, B7, B31, B127 on the 4 small Mersenne chains
  have hprod_split : ∀ (B3 B7 B31 B127 : ℚ),
      0 ≤ B3 → 0 ≤ B7 → 0 ≤ B31 → 0 ≤ B127 →
      (3 ∈ S → ∏ p ∈ chain S 3, ((p + 1 : ℚ) / p) ≤ B3) →
      (3 ∉ S → 1 ≤ B3) →
      (7 ∈ S → ∏ p ∈ chain S 7, ((p + 1 : ℚ) / p) ≤ B7) →
      (7 ∉ S → 1 ≤ B7) →
      (31 ∈ S → ∏ p ∈ chain S 31, ((p + 1 : ℚ) / p) ≤ B31) →
      (31 ∉ S → 1 ≤ B31) →
      (127 ∈ S → ∏ p ∈ chain S 127, ((p + 1 : ℚ) / p) ≤ B127) →
      (127 ∉ S → 1 ≤ B127) →
      ∏ p ∈ S, ((p + 1 : ℚ) / p) ≤ B3 * B7 * B31 * B127 * (2048 / 2047) := by
    intro B3 B7 B31 B127 hB3 hB7 hB31 hB127 h3i h3o h7i h7o h31i h31o h127i h127o
    rw [hprod_partition]
    set M_small := M.filter (fun r => r ≤ 127)
    have hM_union : M = M_small ∪ M_tail := by
      ext r
      simp only [M_small, M_tail, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hr
        by_cases h : r ≤ 127
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr ⟨hr, by omega⟩
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    have hM_disj : Disjoint M_small M_tail := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [M_small, M_tail, Finset.mem_filter] at hr1 hr2; omega
    rw [hM_union, Finset.prod_union hM_disj]
    have hcp_ge1 : ∀ r ∈ M, (1 : ℚ) ≤ ∏ p ∈ chain S r, ((p + 1 : ℚ) / p) := by
      intro r hr
      exact Finset.one_le_prod (fun p hp => hfactor_ge1 p (hchain_sub r (Finset.mem_filter.mp hr).1 hp))
    have hsmall_sub : M_small ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro r hr; exact hM_small r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
    let g : ℕ → ℚ := fun r => if r ∈ M_small then ∏ p ∈ chain S r, ((p + 1 : ℚ) / p) else 1
    have hsmall_eq : ∏ r ∈ M_small, ∏ p ∈ chain S r, ((p + 1 : ℚ) / p) =
        ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), g r := by
      rw [← Finset.prod_subset hsmall_sub]
      · exact Finset.prod_congr rfl (fun r hr => by simp [g, hr])
      · intro r _ hrnot; simp [g, hrnot]
    rw [hsmall_eq]
    have hg3 : g 3 ≤ B3 := by
      simp only [g]; split_ifs with hr
      · exact h3i (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      · apply h3o; intro h3S; apply hr
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨h3S, isMersenne_of_pow_two (k := 2) rfl⟩, by norm_num⟩
    have hg7 : g 7 ≤ B7 := by
      simp only [g]; split_ifs with hr
      · exact h7i (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      · apply h7o; intro h7S; apply hr
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨h7S, isMersenne_of_pow_two (k := 3) rfl⟩, by norm_num⟩
    have hg31 : g 31 ≤ B31 := by
      simp only [g]; split_ifs with hr
      · exact h31i (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      · apply h31o; intro h31S; apply hr
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨h31S, isMersenne_of_pow_two (k := 5) rfl⟩, by norm_num⟩
    have hg127 : g 127 ≤ B127 := by
      simp only [g]; split_ifs with hr
      · exact h127i (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      · apply h127o; intro h127S; apply hr
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨h127S, isMersenne_of_pow_two (k := 7) rfl⟩, by norm_num⟩
    have hg_nn : ∀ r, 0 ≤ g r := by
      intro r; simp only [g]; split_ifs with hr
      · linarith [hcp_ge1 r (Finset.mem_filter.mp hr).1]
      · norm_num
    have h4prod : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), g r = g 3 * g 7 * g 31 * g 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rw [h4prod]
    have hsmall_le : g 3 * g 7 * g 31 * g 127 ≤ B3 * B7 * B31 * B127 := by
      have h12 := mul_le_mul hg3 hg7 (hg_nn 7) hB3
      have h123 := mul_le_mul h12 hg31 (hg_nn 31) (mul_nonneg hB3 hB7)
      exact mul_le_mul h123 hg127 (hg_nn 127) (mul_nonneg (mul_nonneg hB3 hB7) hB31)
    have htail_nn : 0 ≤ ∏ r ∈ M_tail, ∏ p ∈ chain S r, ((p + 1 : ℚ) / p) :=
      Finset.prod_nonneg (fun r hr => by linarith [hcp_ge1 r (Finset.mem_filter.mp hr).1])
    exact mul_le_mul hsmall_le hM_tail_le htail_nn
      (mul_nonneg (mul_nonneg (mul_nonneg hB3 hB7) hB31) hB127)
  -- Default bounds on chains of 7, 31, 127
  have h7_loose : 7 ∈ S → ∏ p ∈ chain S 7, ((p + 1 : ℚ) / p) ≤ 8 / 6 := fun h =>
    le_trans (hchain_le 7 h) (by norm_num)
  have h31_loose : 31 ∈ S → ∏ p ∈ chain S 31, ((p + 1 : ℚ) / p) ≤ 16 / 15 := fun h =>
    le_trans (hchain_le 31 h) (by norm_num)
  have h127_loose : 127 ∈ S → ∏ p ∈ chain S 127, ((p + 1 : ℚ) / p) ≤ 64 / 63 := fun h =>
    le_trans (hchain_le 127 h) (by norm_num)
  -- Tighter bounds for chains of 7, 13, 31, 127
  have h13_child_ge103 : ∀ y ∈ childSet S 13, 103 ≤ y := by
    intro y hy
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hyne := (Finset.mem_filter.mp hy).2.1
    have hypar := (Finset.mem_filter.mp hy).2.2
    have h26 : 26 ∣ y + 1 := by
      have := two_mul_par_dvd (hS y hyS).2 (hS y hyS).1 hyne; rw [hypar] at this; exact this
    obtain ⟨k, hk⟩ := h26
    by_contra hlt
    have hy_eq : y = 26 * k - 1 := by omega
    exact exclude_26k_3 (by omega) (by omega) (hy_eq ▸ (hS y hyS).1)
  have h7_no13_ge223 : 13 ∉ S → ∀ y ∈ childSet S 7, 223 ≤ y := by
    intro h13not y hy
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hyne := (Finset.mem_filter.mp hy).2.1
    have hypar := (Finset.mem_filter.mp hy).2.2
    have h14 : 14 ∣ y + 1 := by
      have := two_mul_par_dvd (hS y hyS).2 (hS y hyS).1 hyne; rw [hypar] at this; exact this
    obtain ⟨k, hk⟩ := h14
    by_contra hlt
    have hk_ne1 : k ≠ 1 := by
      intro h1; have : y = 13 := by omega
      exact h13not (this ▸ hyS)
    have hk_ne13 : k ≠ 13 := by
      intro h13
      have h13d : 13 ∣ y + 1 := ⟨14, by omega⟩
      exact h13not (hdvd_succ_mem hyS (by norm_num) (by norm_num) h13d).1
    have hnot3 : ¬ 3 ∣ y + 1 := by
      intro h3d; have := (par_spec hyne).2.2.2 3 (by norm_num) (by norm_num) h3d; omega
    have hnot5 : ¬ 5 ∣ y + 1 := by
      intro h5d; have := (par_spec hyne).2.2.2 5 (by norm_num) (by norm_num) h5d; omega
    have hnot49 : ¬ 49 ∣ y + 1 := by
      have h7d : 7 ∣ y + 1 := ⟨2 * k, by omega⟩
      have := (hdvd_succ_mem hyS (by norm_num) (by norm_num) h7d).2.2.1
      norm_num at this; exact this
    have hy_eq : y = 14 * k - 1 := by omega
    rw [hk] at hnot3 hnot5 hnot49
    exact exclude_14k (by omega) (by omega) hk_ne13 (hy_eq ▸ (hS y hyS).1) hnot3 hnot5 hnot49
  have h7_tight : 7 ∈ S → ∏ p ∈ chain S 7, ((p + 1 : ℚ) / p) ≤ (8 / 7) * (14 / 13) * (104 / 102) := by
    intro h7S
    by_cases h13S : 13 ∈ S
    · have h13c : 13 ∈ childSet S 7 :=
        mem_childSet_of_eq h13S (by norm_num) (by norm_num) (k := 1) (by norm_num)
      obtain ⟨hunf, h7not⟩ := hchain_unfold_child 7 13 h7S h13c
      rw [hunf, Finset.prod_insert h7not]
      have h13b : ∏ p ∈ chain S 13, ((p + 1 : ℚ) / p) ≤ (14 / 13) * (104 / 102) :=
        le_trans (hchain_le_of_child_ge 13 h13S 103 (by norm_num) h13_child_ge103) (by norm_num)
      push_cast; linarith
    · exact le_trans (hchain_le_of_child_ge 7 h7S 223 (by norm_num) (h7_no13_ge223 h13S))
        (by norm_num)
  have h31_tight : 31 ∈ S → ∏ p ∈ chain S 31, ((p + 1 : ℚ) / p) ≤
      (32 / 31) * (62 / 61) * (488 / 486) := by
    intro h31S
    by_cases h61c : 61 ∈ childSet S 31
    · obtain ⟨hunf, h31not⟩ := hchain_unfold_child 31 61 h31S h61c
      rw [hunf, Finset.prod_insert h31not]
      have h61S : 61 ∈ S := (Finset.mem_filter.mp h61c).1
      have h61_ge : ∀ y ∈ childSet S 61, 487 ≤ y := by
        intro y hy
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hyne := (Finset.mem_filter.mp hy).2.1
        have hypar := (Finset.mem_filter.mp hy).2.2
        have h122 : 122 ∣ y + 1 := by
          have := two_mul_par_dvd (hS y hyS).2 (hS y hyS).1 hyne; rw [hypar] at this; exact this
        obtain ⟨k, hk⟩ := h122
        by_contra hlt
        have hy_eq : y = 122 * k - 1 := by omega
        exact exclude_122k (by omega) (by omega) (hy_eq ▸ (hS y hyS).1)
      have h61b : ∏ p ∈ chain S 61, ((p + 1 : ℚ) / p) ≤ (62 / 61) * (488 / 486) :=
        le_trans (hchain_le_of_child_ge 61 h61S 487 (by norm_num) h61_ge) (by norm_num)
      push_cast; linarith
    · have h31_ge : ∀ y ∈ childSet S 31, 371 ≤ y := by
        intro y hy
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hyne := (Finset.mem_filter.mp hy).2.1
        have hypar := (Finset.mem_filter.mp hy).2.2
        have h62 : 62 ∣ y + 1 := by
          have := two_mul_par_dvd (hS y hyS).2 (hS y hyS).1 hyne; rw [hypar] at this; exact this
        obtain ⟨k, hk⟩ := h62
        by_contra hlt
        have hk_ne1 : k ≠ 1 := by
          intro h1; have hy61 : y = 61 := by omega
          exact h61c (hy61 ▸ hy)
        have hy_eq : y = 62 * k - 1 := by omega
        exact exclude_62k (by omega) (by omega) (hy_eq ▸ (hS y hyS).1)
      exact le_trans (hchain_le_of_child_ge 31 h31S 371 (by norm_num) h31_ge) (by norm_num)
  have h127_tight : 127 ∈ S → ∏ p ∈ chain S 127, ((p + 1 : ℚ) / p) ≤
      (128 / 127) * (1016 / 1014) := by
    intro h127S
    have h127_ge : ∀ y ∈ childSet S 127, 1015 ≤ y := by
      intro y hy
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hyne := (Finset.mem_filter.mp hy).2.1
      have hypar := (Finset.mem_filter.mp hy).2.2
      have h254 : 254 ∣ y + 1 := by
        have := two_mul_par_dvd (hS y hyS).2 (hS y hyS).1 hyne; rw [hypar] at this; exact this
      obtain ⟨k, hk⟩ := h254
      by_contra hlt
      have hnot3 : ¬ 3 ∣ y + 1 := by
        intro h3d; have := (par_spec hyne).2.2.2 3 (by norm_num) (by norm_num) h3d; omega
      have hy_eq : y = 254 * k - 1 := by omega
      rw [hk] at hnot3
      exact exclude_254k (by omega) (by omega) (hy_eq ▸ (hS y hyS).1) hnot3
    exact le_trans (hchain_le_of_child_ge 127 h127S 1015 (by norm_num) h127_ge) (by norm_num)
  -- Step 1: 3 ∈ S
  have h3S : 3 ∈ S := by
    by_contra h3not
    have hub := hprod_split 1 (8 / 6) (16 / 15) (64 / 63)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h => absurd h h3not) (fun _ => le_rfl)
      h7_loose (fun _ => by norm_num)
      h31_loose (fun _ => by norm_num)
      h127_loose (fun _ => by norm_num)
    linarith
  -- Step 2: Even m
  have hm_even : m % 2 = 0 := by
    by_contra hodd
    have h3dvd : 3 ∣ 2 ^ m + 1 := by
      have hpow : 2 ^ m % 3 = 2 := by
        obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      omega
    have h3no : ¬ (childSet S 3).Nonempty := by
      intro ⟨y, hy⟩
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hyne := (Finset.mem_filter.mp hy).2.1
      have hypar := (Finset.mem_filter.mp hy).2.2
      have h3y : 3 ∣ y + 1 := hypar ▸ (par_spec hyne).2.2.1
      exact (hdvd_two_mem (by norm_num) (by norm_num) h3dvd).2 y hyS h3y
    have h3eq : ∏ p ∈ chain S 3, ((p + 1 : ℚ) / p) = 4 / 3 := by
      rw [hchain_unfold_empty 3 h3no, Finset.prod_singleton]; norm_num
    have hub := hprod_split (4 / 3) (8 / 6) (16 / 15) (64 / 63)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => h3eq.le) (fun _ => by norm_num)
      h7_loose (fun _ => by norm_num)
      h31_loose (fun _ => by norm_num)
      h127_loose (fun _ => by norm_num)
    linarith
  -- Step 3: ∃ q ∣ 2^m + 1 with q % 3 = 2, and q MUST be 5!
  have h2m_mod3 : (2 ^ m + 1) % 3 = 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    rw [Nat.add_mod, pow_mul, Nat.pow_mod]
    norm_num
  obtain ⟨q0, hq0p, hq0d, hq0m3⟩ := exists_prime_dvd_mod_three_eq_two h2m_mod3
  have hq0ne2 : q0 ≠ 2 := by
    intro h2; subst h2
    have hodd : (2 ^ m + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.pow_mod]; norm_num [show m ≠ 0 by omega]
    omega
  obtain ⟨hq0S, hq0no_succ⟩ := hdvd_two_mem hq0p hq0ne2 hq0d
  have h3q0 : 3 ∣ q0 + 1 := by omega
  have hq0_child3 : q0 ∈ childSet S 3 := by
    have hne : ((q0 + 1).primeFactors.erase 2).Nonempty :=
      ⟨3, Finset.mem_erase.mpr ⟨by norm_num,
        Nat.mem_primeFactors.mpr ⟨by norm_num, h3q0, by omega⟩⟩⟩
    refine Finset.mem_filter.mpr ⟨hq0S, hne, ?_⟩
    obtain ⟨hp, h2, _, hmin⟩ := par_spec hne
    have hle3 : par q0 ≤ 3 := hmin 3 (by norm_num) (by norm_num) h3q0
    have hge3 : 3 ≤ par q0 := by have := hp.two_le; omega
    omega
  have hq0_no_child : ¬ (childSet S q0).Nonempty := by
    intro ⟨y, hy⟩
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hyne := (Finset.mem_filter.mp hy).2.1
    have hypar := (Finset.mem_filter.mp hy).2.2
    exact hq0no_succ y hyS (hypar ▸ (par_spec hyne).2.2.1)
  have hchain3_eq : ∏ p ∈ chain S 3, ((p + 1 : ℚ) / p) = (4 / 3) * ((q0 + 1 : ℚ) / q0) := by
    obtain ⟨hunf, h3not⟩ := hchain_unfold_child 3 q0 h3S hq0_child3
    rw [hunf, Finset.prod_insert h3not, hchain_unfold_empty q0 hq0_no_child,
      Finset.prod_singleton]
    norm_num
  have hq0_eq5 : q0 = 5 := by
    by_contra hne5
    have hq0_ge11 : 11 ≤ q0 := by
      by_contra hlt
      interval_cases q0
      all_goals first | omega | (norm_num at hq0p)
    have h3b : ∏ p ∈ chain S 3, ((p + 1 : ℚ) / p) ≤ 16 / 11 := by
      rw [hchain3_eq]
      have hq0_pos : (0 : ℚ) < q0 := by exact_mod_cast hq0p.pos
      have hq0_11 : (11 : ℚ) ≤ q0 := by exact_mod_cast hq0_ge11
      have hrat := step_le_ratio (by norm_num : (0 : ℚ) < 11) hq0_pos hq0_11
      linarith
    have hub := hprod_split (16 / 11) ((8 / 7) * (14 / 13) * (104 / 102)) (16 / 15) (64 / 63)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => h3b) (fun _ => by norm_num)
      h7_tight (fun _ => by norm_num)
      h31_loose (fun _ => by norm_num)
      h127_loose (fun _ => by norm_num)
    linarith
  subst hq0_eq5
  have hchain3_val : ∏ p ∈ chain S 3, ((p + 1 : ℚ) / p) = 8 / 5 := by
    rw [hchain3_eq]; norm_num
  -- Step 4: 7 ∈ S
  have h7S : 7 ∈ S := by
    by_contra h7not
    have hub := hprod_split (8 / 5) 1 (16 / 15) (64 / 63)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => hchain3_val.le) (fun _ => by norm_num)
      (fun h => absurd h h7not) (fun _ => le_rfl)
      h31_loose (fun _ => by norm_num)
      h127_loose (fun _ => by norm_num)
    linarith
  -- Step 5: 13 ∈ S
  have h13S : 13 ∈ S := by
    by_contra h13not
    have h7b : ∏ p ∈ chain S 7, ((p + 1 : ℚ) / p) ≤ (8 / 7) * (224 / 222) :=
      le_trans (hchain_le_of_child_ge 7 h7S 223 (by norm_num) (h7_no13_ge223 h13not)) (by norm_num)
    have hub := hprod_split (8 / 5) ((8 / 7) * (224 / 222))
      ((32 / 31) * (62 / 61) * (488 / 486)) (64 / 63)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => hchain3_val.le) (fun _ => by norm_num)
      (fun _ => h7b) (fun _ => by norm_num)
      h31_tight (fun _ => by norm_num)
      h127_loose (fun _ => by norm_num)
    linarith
  -- From {3, 5, 7, 13} ⊆ S, prod = 128/65, so 31 ∉ S!
  have h31not : 31 ∉ S := by
    intro h31S
    have hsub : ({3, 5, 7, 13} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hlt := hheadroom {3, 5, 7, 13} hsub 31 h31S (by decide)
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton] at hlt
    norm_num at hlt
  have h13c : 13 ∈ childSet S 7 :=
    mem_childSet_of_eq h13S (by norm_num) (by norm_num) (k := 1) (by norm_num)
  -- Step 6: 103 ∈ S
  have h103S : 103 ∈ S := by
    by_contra h103not
    have h13_ge500 : ∀ y ∈ childSet S 13, 500 ≤ y := by
      intro y hy
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hyne := (Finset.mem_filter.mp hy).2.1
      have hypar := (Finset.mem_filter.mp hy).2.2
      have h26 : 26 ∣ y + 1 := by
        have := two_mul_par_dvd (hS y hyS).2 (hS y hyS).1 hyne; rw [hypar] at this; exact this
      obtain ⟨k, hk⟩ := h26
      by_contra hlt
      have hk_ne4 : k ≠ 4 := by
        intro h4; have : y = 103 := by omega
        exact h103not (this ▸ hyS)
      have hnot3 : ¬ 3 ∣ y + 1 := by
        intro hd; have := (par_spec hyne).2.2.2 3 (by norm_num) (by norm_num) hd; omega
      have hnot5 : ¬ 5 ∣ y + 1 := by
        intro hd; have := (par_spec hyne).2.2.2 5 (by norm_num) (by norm_num) hd; omega
      have hnot7 : ¬ 7 ∣ y + 1 := by
        intro hd; have := (par_spec hyne).2.2.2 7 (by norm_num) (by norm_num) hd; omega
      have hnot11 : ¬ 11 ∣ y + 1 := by
        intro hd; have := (par_spec hyne).2.2.2 11 (by norm_num) (by norm_num) hd; omega
      have hnot169 : ¬ 169 ∣ y + 1 := by
        have h13d : 13 ∣ y + 1 := ⟨2 * k, by omega⟩
        have := (hdvd_succ_mem hyS (by norm_num) (by norm_num) h13d).2.2.1
        norm_num at this; exact this
      have hy_eq : y = 26 * k - 1 := by omega
      rw [hk] at hnot3 hnot5 hnot7 hnot11 hnot169
      exact exclude_26k_19 (by omega) (by omega) hk_ne4 (hy_eq ▸ (hS y hyS).1)
        hnot3 hnot5 hnot7 hnot11 hnot169
    have h7b : ∏ p ∈ chain S 7, ((p + 1 : ℚ) / p) ≤ (8 / 7) * (14 / 13) * (501 / 499) := by
      obtain ⟨hunf, h7not⟩ := hchain_unfold_child 7 13 h7S h13c
      rw [hunf, Finset.prod_insert h7not]
      have h13b : ∏ p ∈ chain S 13, ((p + 1 : ℚ) / p) ≤ (14 / 13) * (501 / 499) :=
        le_trans (hchain_le_of_child_ge 13 h13S 500 (by norm_num) h13_ge500) (by norm_num)
      push_cast; linarith
    have hub := hprod_split (8 / 5) ((8 / 7) * (14 / 13) * (501 / 499)) 1
      ((128 / 127) * (1016 / 1014))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => hchain3_val.le) (fun _ => by norm_num)
      (fun _ => h7b) (fun _ => by norm_num)
      (fun h => absurd h h31not) (fun _ => le_rfl)
      h127_tight (fun _ => by norm_num)
    linarith
  -- Step 7: From {3, 5, 7, 13, 103} ⊆ S, 127 ∉ S, and child of 103 ≥ 823 -> Contradiction!
  have h127not : 127 ∉ S := by
    intro h127S
    have hsub : ({3, 5, 7, 13, 103} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hlt := hheadroom {3, 5, 7, 13, 103} hsub 127 h127S (by decide)
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton] at hlt
    norm_num at hlt
  have h103c : 103 ∈ childSet S 13 :=
    mem_childSet_of_eq h103S (by norm_num) (by norm_num) (k := 3) (by norm_num)
  have h103_ge823 : ∀ y ∈ childSet S 103, 823 ≤ y := by
    intro y hy
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hyne := (Finset.mem_filter.mp hy).2.1
    have hypar := (Finset.mem_filter.mp hy).2.2
    have h206 : 206 ∣ y + 1 := by
      have := two_mul_par_dvd (hS y hyS).2 (hS y hyS).1 hyne; rw [hypar] at this; exact this
    obtain ⟨k, hk⟩ := h206
    by_contra hlt
    have hnot3 : ¬ 3 ∣ y + 1 := by
      intro hd; have := (par_spec hyne).2.2.2 3 (by norm_num) (by norm_num) hd; omega
    have hy_eq : y = 206 * k - 1 := by omega
    rw [hk] at hnot3
    exact exclude_206k (by omega) (by omega) (hy_eq ▸ (hS y hyS).1) hnot3
  have h7b_final : ∏ p ∈ chain S 7, ((p + 1 : ℚ) / p) ≤
      (8 / 7) * (14 / 13) * (104 / 103) * (824 / 822) := by
    obtain ⟨hunf1, h7not⟩ := hchain_unfold_child 7 13 h7S h13c
    obtain ⟨hunf2, h13not'⟩ := hchain_unfold_child 13 103 h13S h103c
    rw [hunf1, Finset.prod_insert h7not, hunf2, Finset.prod_insert h13not']
    have h103b : ∏ p ∈ chain S 103, ((p + 1 : ℚ) / p) ≤ (104 / 103) * (824 / 822) :=
      le_trans (hchain_le_of_child_ge 103 h103S 823 (by norm_num) h103_ge823) (by norm_num)
    push_cast
    linarith
  have hub_final := hprod_split (8 / 5) ((8 / 7) * (14 / 13) * (104 / 103) * (824 / 822)) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => hchain3_val.le) (fun _ => by norm_num)
    (fun _ => h7b_final) (fun _ => by norm_num)
    (fun h => absurd h h31not) (fun _ => le_rfl)
    (fun h => absurd h h127not) (fun _ => le_rfl)
  linarith

end OMA.P_R4H1R3H2R1H2R2H1R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H1_R1.H2 := by
  intro a S ha hS heq
  have heq' : (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p) := by
    have h1 : 2 * (2 ^ a * S.prod id) = 2 ^ (a + 1) * ∏ p ∈ S, p := by
      rw [pow_succ', mul_assoc]; rfl
    rw [← h1]; exact heq
  exact OMA.P_R4H1R3H2R1H2R2H1R1H2.no_sqfree_ge_ten a S ha hS heq'
