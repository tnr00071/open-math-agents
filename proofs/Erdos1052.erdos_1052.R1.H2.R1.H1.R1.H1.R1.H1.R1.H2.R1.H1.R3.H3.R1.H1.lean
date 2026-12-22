import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R1
import Mathlib

namespace OMA.P_R3H3R1H1

private def par3 (p : ℕ) : ℕ :=
  if h : (((p + 1).primeFactors.erase 2).erase 3).Nonempty then
    (((p + 1).primeFactors.erase 2).erase 3).min' h
  else 0

private def isRoot (p : ℕ) : Prop :=
  ¬ (((p + 1).primeFactors.erase 2).erase 3).Nonempty

private instance (p : ℕ) : Decidable (isRoot p) := by
  unfold isRoot; infer_instance

private def isMersenne (p : ℕ) : Prop :=
  ¬ ((p + 1).primeFactors.erase 2).Nonempty

private def childSet (S : Finset ℕ) (x : ℕ) : Finset ℕ :=
  S.filter (fun p => (((p + 1).primeFactors.erase 2).erase 3).Nonempty ∧ par3 p = x)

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
    if (((p + 1).primeFactors.erase 2).erase 3).Nonempty then
      rootAux n (par3 p)
    else
      p

private lemma par3_spec {p : ℕ} (hp : (((p + 1).primeFactors.erase 2).erase 3).Nonempty) :
    (par3 p).Prime ∧ par3 p ≠ 2 ∧ par3 p ≠ 3 ∧ par3 p ∣ p + 1 := by
  have hmem : par3 p ∈ ((p + 1).primeFactors.erase 2).erase 3 := by
    simp only [par3, dif_pos hp]
    exact Finset.min'_mem _ hp
  obtain ⟨hne3, hmem2⟩ := Finset.mem_erase.mp hmem
  obtain ⟨hne2, hpf⟩ := Finset.mem_erase.mp hmem2
  exact ⟨Nat.prime_of_mem_primeFactors hpf, hne2, hne3, Nat.dvd_of_mem_primeFactors hpf⟩

private lemma two_mul_dvd_succ {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p + 1) : 2 * q ∣ p + 1 := by
  have h2dvd : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · omega
  have hcop : Nat.Coprime 2 q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  exact hcop.mul_dvd_of_dvd_of_dvd h2dvd hd

private lemma two_mul_par3_le {p : ℕ} (hp2 : p ≠ 2) (hp : p.Prime)
    (hne : (((p + 1).primeFactors.erase 2).erase 3).Nonempty) :
    2 * par3 p ≤ p + 1 := by
  obtain ⟨hq, hq2, _, hqd⟩ := par3_spec hne
  exact Nat.le_of_dvd (by omega) (two_mul_dvd_succ hp hp2 hq hq2 hqd)

private lemma par3_lt {p : ℕ} (hp2 : p ≠ 2) (hp : p.Prime)
    (hne : (((p + 1).primeFactors.erase 2).erase 3).Nonempty) :
    par3 p < p := by
  obtain ⟨hq, hq2, _, _⟩ := par3_spec hne
  have hge3 : 3 ≤ par3 p := by have := hq.two_le; omega
  have := two_mul_par3_le hp2 hp hne
  omega

private lemma isMersenne_of_isRoot_mod3 {p : ℕ} (hr : isRoot p) (hmod : p % 3 = 1) :
    isMersenne p := by
  rintro ⟨q, hq⟩
  obtain ⟨hq2, hpf⟩ := Finset.mem_erase.mp hq
  have hq3 : q ≠ 3 := by
    rintro rfl
    have h3d : 3 ∣ p + 1 := Nat.dvd_of_mem_primeFactors hpf
    omega
  exact hr ⟨q, Finset.mem_erase.mpr ⟨hq3, hq⟩⟩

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
    interval_cases h : (p + 1).factorization 2 <;> omega
  exact ⟨hprod.symm, hk2⟩

private lemma not_prime_two_pow_sub_one_8_12 {k : ℕ} (hk1 : 8 ≤ k) (hk2 : k ≤ 12) :
    ¬ (2 ^ k - 1).Prime := by
  interval_cases k <;> norm_num

private lemma mersenne_small_mem {r : ℕ} (hrp : r.Prime) (hr3 : 3 < r) (hr127 : r ≤ 127)
    (hrm : isMersenne r) : r ∈ ({7, 31, 127} : Finset ℕ) := by
  obtain ⟨heq, _⟩ := mersenne_eq_two_pow_sub_one hrp (by omega) hrm
  set k := (r + 1).factorization 2
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hk7 : k ≤ 7 := by
    by_contra hgt
    have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k
  · have : r = 7 := by omega
    subst this; simp
  · have : r = 15 := by omega
    subst this; exact absurd hrp (by norm_num)
  · have : r = 31 := by omega
    subst this; simp
  · have : r = 63 := by omega
    subst this; exact absurd hrp (by norm_num)
  · have : r = 127 := by omega
    subst this; simp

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
    subst ha1; simp
  | succ b ih =>
    by_cases h : a ≤ b + 1
    · have hab' : a - 1 ≤ b := by omega
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Icc a b := by simp
      rw [hIcc, Finset.sum_insert hnot, ih hab']
      simp only [Nat.add_sub_cancel]; ring
    · have ha_eq : a - 1 = b + 1 := by omega
      have hIcc : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty h
      rw [hIcc, Finset.sum_empty, ha_eq]; ring

private lemma geom_half_sum_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, ((1 : ℚ) / 2) ^ (k - 1) ≤ ((1 : ℚ) / 2) ^ (a - 1) * 2 := by
  by_cases hab : a - 1 ≤ b
  · rw [geom_half_sum_eq a b ha hab]
    have hnn : (0 : ℚ) ≤ ((1 : ℚ) / 2) ^ b * 2 := by positivity
    linarith
  · have hIcc : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty]; positivity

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
    rw [heq_f] at e1; omega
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

private lemma fac_eq_of_bal {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (heq : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    (2 ^ a + 1).factorization q + ∑ p ∈ P, (p + 1).factorization q = if q ∈ P then 1 else 0 := by
  have hA : 2 ^ a + 1 ≠ 0 := by positivity
  have hP1 : ∏ p ∈ P, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hB : 2 ^ (a + 1) ≠ 0 := by positivity
  have hP0 : ∏ p ∈ P, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hfac := congrArg (fun x => x.factorization q) heq
  rw [Nat.factorization_mul (by positivity) hP1, Nat.factorization_mul hA (by norm_num),
    Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul hB (by norm_num),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply] at hfac
  have h256 : (256 : ℕ).factorization q = 0 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.prime_two.factorization]
    simp [Finsupp.single_eq_of_ne hq2]
  have h2a : (2 ^ (a + 1)).factorization q = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization]
    simp [Finsupp.single_eq_of_ne hq2]
  have h243 : (243 : ℕ).factorization q = 0 := by
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.prime_three.factorization]
    simp [Finsupp.single_eq_of_ne hq3]
  have hS1 : (∏ p ∈ P, (p + 1)).factorization q = ∑ p ∈ P, (p + 1).factorization q := by
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
  have hS0 : (∏ p ∈ P, p).factorization q = if q ∈ P then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (hP p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ P, p.factorization q = if p = q then 1 else 0 := by
      intro p hp
      rw [(hP p hp).1.factorization]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hpq), hpq]
    rw [Finset.sum_congr rfl hterm]; simp
  rw [h256, add_zero, h2a, h243, zero_add, zero_add, hS1, hS0] at hfac
  exact hfac

private theorem graham_core (a : ℕ) (P : Finset ℕ) (hbig : 2 ^ 80 < a)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (heq : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    (hsum3 : (∑ p ∈ P.filter (fun p => p % 3 = 2), (p + 1).factorization 3) = 4)
    (hcard3 : (P.filter (fun p => p % 3 = 2)).card ≤ 2) : False := by
  have hfac : ∀ {q : ℕ}, q.Prime → q ≠ 2 → q ≠ 3 →
      (2 ^ a + 1).factorization q + ∑ p ∈ P, (p + 1).factorization q = if q ∈ P then 1 else 0 :=
    fun {q} hqp hq2 hq3 => fac_eq_of_bal hP heq hqp hq2 hq3
  have hdvd_succ_mem : ∀ {p q}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 →
      q ∈ P ∧ ∀ p' ∈ P, p' ≠ p → ¬ q ∣ p' + 1 := by
    intro p q hp hqp hq2 hq3 hqd
    have hp_pos : 1 ≤ (p + 1).factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqp (by omega) hqd
    have hle : (p + 1).factorization q ≤ ∑ x ∈ P, (x + 1).factorization q :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization q) (fun x _ => Nat.zero_le _) hp
    have hsum := hfac hqp hq2 hq3
    have hqP : q ∈ P := by
      by_contra hnot
      rw [if_neg hnot] at hsum; omega
    rw [if_pos hqP] at hsum
    refine ⟨hqP, ?_⟩
    intro p' hp' hne hqd'
    have hp'_pos : 1 ≤ (p' + 1).factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqp (by omega) hqd'
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle2 : ∑ x ∈ ({p, p'} : Finset ℕ), (x + 1).factorization q ≤
        ∑ x ∈ P, (x + 1).factorization q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne)] at hle2
    omega
  -- Product lower bound in ℚ
  have hprod_eq : ∏ p ∈ P, ((p + 1 : ℚ) / p) =
      (2 ^ (a + 1) * 243 : ℚ) / ((2 ^ a + 1) * 256) := by
    have hcast : ((2 ^ a + 1 : ℚ) * 256) * (∏ p ∈ P, ((p + 1 : ℚ))) =
        ((2 ^ (a + 1) : ℚ) * 243) * (∏ p ∈ P, (p : ℚ)) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) heq
      push_cast at h; exact h
    rw [Finset.prod_div_distrib]
    have hP0 : (∏ p ∈ P, (p : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp; exact Nat.cast_ne_zero.mpr (hP p hp).1.ne_zero
    have hL0 : ((2 ^ a + 1 : ℚ) * 256) ≠ 0 := by positivity
    rw [div_eq_div_iff hP0 hL0]
    linarith
  have hprod_lb : (243 : ℚ) / 128 * (1024 / 1025) ≤ ∏ p ∈ P, ((p + 1 : ℚ) / p) := by
    rw [hprod_eq]
    have ha10 : 10 ≤ a := by
      have : 10 < 2 ^ 80 := by norm_num
      omega
    have h2a : (1024 : ℚ) ≤ (2 : ℚ) ^ a := by
      have : (1024 : ℕ) ≤ 2 ^ a := by
        calc (1024 : ℕ) = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha10
      exact_mod_cast this
    rw [pow_succ]
    have hd1 : (0 : ℚ) < ((2 : ℚ) ^ a + 1) * 256 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) hd1]
    nlinarith
  -- Chain machinery
  have hchild_unique : ∀ x y₁ y₂, y₁ ∈ childSet P x → y₂ ∈ childSet P x → y₁ = y₂ := by
    intro x y₁ y₂ hy₁ hy₂
    simp only [childSet, Finset.mem_filter] at hy₁ hy₂
    obtain ⟨hy₁P, hne₁, hpar₁⟩ := hy₁
    obtain ⟨hy₂P, hne₂, hpar₂⟩ := hy₂
    obtain ⟨hxp, hx2, hx3, hxd₁⟩ := par3_spec hne₁
    obtain ⟨_, _, _, hxd₂⟩ := par3_spec hne₂
    rw [hpar₁] at hxp hx2 hx3 hxd₁
    rw [hpar₂] at hxd₂
    by_contra hne
    exact (hdvd_succ_mem hy₁P hxp hx2 hx3 hxd₁).2 y₂ hy₂P (Ne.symm hne) hxd₂
  have hchild_gt : ∀ x y, y ∈ childSet P x → x < y ∧ 2 * x ≤ y + 1 := by
    intro x y hy
    simp only [childSet, Finset.mem_filter] at hy
    obtain ⟨hyP, hne, hpar⟩ := hy
    rw [← hpar]
    have hy2 : y ≠ 2 := by have := (hP y hyP).2; omega
    exact ⟨par3_lt hy2 (hP y hyP).1 hne, two_mul_par3_le hy2 (hP y hyP).1 hne⟩
  have hchainAux_ge : ∀ n x p, p ∈ chainAux P n x → x ≤ p := by
    intro n
    induction n with
    | zero => intro x p hp; simp only [chainAux, Finset.mem_singleton] at hp; omega
    | succ n ih =>
      intro x p hp
      simp only [chainAux] at hp
      split_ifs at hp with hne
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact le_rfl
        · have hmem : (childSet P x).min' hne ∈ childSet P x := Finset.min'_mem _ hne
          have hgt := (hchild_gt x _ hmem).1
          have := ih _ _ hp'
          omega
      · simp only [Finset.mem_singleton] at hp; omega
  have hchainAux_indep : ∀ n₁ n₂ x, x ∈ P → P.sup id - x ≤ n₁ → P.sup id - x ≤ n₂ →
      chainAux P n₁ x = chainAux P n₂ x := by
    intro n₁
    induction n₁ with
    | zero =>
      intro n₂ x _ h1 _
      have hno : ¬ (childSet P x).Nonempty := by
        intro ⟨y, hy⟩
        have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
        have hle : y ≤ P.sup id := Finset.le_sup (f := id) hyP
        have hgt := (hchild_gt x y hy).1
        omega
      cases n₂ with
      | zero => rfl
      | succ n₂ => simp [chainAux, hno]
    | succ n₁ ih =>
      intro n₂ x _ h1 h2
      by_cases hne : (childSet P x).Nonempty
      · have hmem : (childSet P x).min' hne ∈ childSet P x := Finset.min'_mem _ hne
        have hyP : (childSet P x).min' hne ∈ P := (Finset.mem_filter.mp hmem).1
        have hle : (childSet P x).min' hne ≤ P.sup id := Finset.le_sup (f := id) hyP
        have hgt := (hchild_gt x _ hmem).1
        cases n₂ with
        | zero => omega
        | succ n₂ =>
          simp only [chainAux, dif_pos hne]
          congr 1
          exact ih n₂ _ hyP (by omega) (by omega)
      · cases n₂ with
        | zero => simp [chainAux, hne]
        | succ n₂ => simp [chainAux, hne]
  have hchain_unfold_empty : ∀ x, ¬ (childSet P x).Nonempty → chain P x = {x} := by
    intro x hno; unfold chain
    cases P.sup id - x with
    | zero => rfl
    | succ n => simp [chainAux, hno]
  have hchain_unfold_child : ∀ x y, x ∈ P → y ∈ childSet P x →
      chain P x = insert x (chain P y) ∧ x ∉ chain P y := by
    intro x y hx hy
    have hne : (childSet P x).Nonempty := ⟨y, hy⟩
    have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
    have hle : y ≤ P.sup id := Finset.le_sup (f := id) hyP
    have hgt := (hchild_gt x y hy).1
    have hmin : (childSet P x).min' hne = y := hchild_unique x _ y (Finset.min'_mem _ hne) hy
    obtain ⟨k, hk⟩ : ∃ k, P.sup id - x = k + 1 := ⟨P.sup id - x - 1, by omega⟩
    have hunf : chain P x = insert x (chain P y) := by
      unfold chain; rw [hk]
      simp only [chainAux, dif_pos hne, hmin]
      congr 1
      exact hchainAux_indep k (P.sup id - y) y hyP (by omega) le_rfl
    refine ⟨hunf, ?_⟩
    intro hxmem
    have := hchainAux_ge _ y x hxmem; omega
  have hchain_sub : ∀ n x, x ∈ P → chainAux P n x ⊆ P := by
    intro n
    induction n with
    | zero => intro x hx p hp; simp only [chainAux, Finset.mem_singleton] at hp; rwa [hp]
    | succ n ih =>
      intro x hx p hp
      simp only [chainAux] at hp
      split_ifs at hp with hne
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hx
        · have hmem : (childSet P x).min' hne ∈ childSet P x := Finset.min'_mem _ hne
          exact ih _ (Finset.mem_filter.mp hmem).1 hp'
      · simp only [Finset.mem_singleton] at hp; rwa [hp]
  have hchain_self : ∀ x, x ∈ chain P x := by
    intro x; unfold chain
    cases P.sup id - x with
    | zero => simp [chainAux]
    | succ n => simp only [chainAux]; split_ifs <;> simp
  have hchain_closed : ∀ x y z, x ∈ P → y ∈ chain P x → z ∈ childSet P y → z ∈ chain P x := by
    intro x y z hx
    have haux : ∀ n u, u ∈ P → P.sup id - u ≤ n → y ∈ chainAux P n u →
        z ∈ childSet P y → z ∈ chainAux P n u := by
      intro n
      induction n with
      | zero =>
        intro u _ hle hy hz
        simp only [chainAux, Finset.mem_singleton] at hy
        subst hy
        have hzP : z ∈ P := (Finset.mem_filter.mp hz).1
        have hzle : z ≤ P.sup id := Finset.le_sup (f := id) hzP
        have hgt := (hchild_gt y z hz).1
        omega
      | succ n ih =>
        intro u _ hle hy hz
        simp only [chainAux] at hy ⊢
        split_ifs at hy ⊢ with hne
        · have hmem : (childSet P u).min' hne ∈ childSet P u := Finset.min'_mem _ hne
          have hvP : (childSet P u).min' hne ∈ P := (Finset.mem_filter.mp hmem).1
          have hgt := (hchild_gt u _ hmem).1
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · apply Finset.mem_insert_of_mem
            have hmin : (childSet P y).min' hne = z := hchild_unique y _ z hmem hz
            rw [hmin]
            cases n with
            | zero => simp [chainAux]
            | succ m => simp only [chainAux]; split_ifs <;> simp
          · exact Finset.mem_insert_of_mem (ih _ hvP (by omega) hy' hz)
        · simp only [Finset.mem_singleton] at hy
          subst hy
          exact absurd ⟨z, hz⟩ hne
    exact haux (P.sup id - x) x hx le_rfl
  -- Telescoping upper bound on chains
  have hchain_prod_le : ∀ n x, x ∈ P → P.sup id - x ≤ n →
      ∏ p ∈ chainAux P n x, ((p + 1 : ℚ) / p) ≤ (x + 1 : ℚ) / (x - 1) := by
    intro n
    induction n with
    | zero =>
      intro x hx _
      simp only [chainAux, Finset.prod_singleton]
      have hx3 : (3 : ℚ) < x := by exact_mod_cast (hP x hx).2
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    | succ n ih =>
      intro x hx hle
      simp only [chainAux]
      split_ifs with hne
      · have hmem : (childSet P x).min' hne ∈ childSet P x := Finset.min'_mem _ hne
        set y := (childSet P x).min' hne
        have hyP : y ∈ P := (Finset.mem_filter.mp hmem).1
        have ⟨hgt, h2x⟩ := hchild_gt x y hmem
        have hxnot : x ∉ chainAux P n y := by
          intro h; have := hchainAux_ge n y x h; omega
        rw [Finset.prod_insert hxnot]
        have hih := ih y hyP (by omega)
        have hx3 : (3 : ℚ) < x := by exact_mod_cast (hP x hx).2
        have h2xq : 2 * (x : ℚ) - 1 ≤ (y : ℚ) := by
          have hq : (2 : ℚ) * x ≤ y + 1 := by exact_mod_cast h2x
          linarith
        have hmul : ((x + 1 : ℚ) / x) * ∏ p ∈ chainAux P n y, ((p + 1 : ℚ) / p) ≤
            ((x + 1 : ℚ) / x) * ((y + 1 : ℚ) / (y - 1)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        exact le_trans hmul (telescope_ratio (by linarith) h2xq)
      · simp only [Finset.prod_singleton]
        have hx3 : (3 : ℚ) < x := by exact_mod_cast (hP x hx).2
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hchain_le : ∀ x ∈ P,
      ∏ p ∈ chain P x, ((p + 1 : ℚ) / p) ≤ (x + 1 : ℚ) / (x - 1) :=
    fun x hx => hchain_prod_le _ x hx le_rfl
  have hchain_le_of_child_ge : ∀ x ∈ P, ∀ B : ℕ, 2 ≤ B →
      (∀ y ∈ childSet P x, B ≤ y) →
      ∏ p ∈ chain P x, ((p + 1 : ℚ) / p) ≤ ((x + 1 : ℚ) / x) * ((B + 1 : ℚ) / (B - 1)) := by
    intro x hx B hB hge
    by_cases hne : (childSet P x).Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨hunf, hxnot⟩ := hchain_unfold_child x y hx hy
      have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
      rw [hunf, Finset.prod_insert hxnot]
      have hyB : (B : ℚ) ≤ y := by exact_mod_cast hge y hy
      have hB1 : (1 : ℚ) < B := by exact_mod_cast (by omega : 1 < B)
      exact mul_le_mul_of_nonneg_left
        (le_trans (hchain_le y hyP) (tail_ratio_le hB1 (by linarith) hyB)) (by positivity)
    · rw [hchain_unfold_empty x hne, Finset.prod_singleton]
      have hB1 : (1 : ℚ) < B := by exact_mod_cast (by omega : 1 < B)
      have hge1 : (1 : ℚ) ≤ (B + 1 : ℚ) / (B - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
      have hnn : (0 : ℚ) ≤ (x + 1 : ℚ) / x := by positivity
      nlinarith
  have hchain_ge1 : ∀ x ∈ P, (1 : ℚ) ≤ ∏ p ∈ chain P x, ((p + 1 : ℚ) / p) := by
    intro x hx
    apply Finset.one_le_prod
    intro p hp
    have hpP : p ∈ P := hchain_sub _ x hx hp
    have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr (hP p hpP).1.pos
    rw [le_div_iff₀ hp0]; linarith
  -- Partition P into chains from roots M
  set M := P.filter isRoot
  have hroot_root : ∀ n r, isRoot r → rootAux n r = r := by
    intro n r hr
    cases n with
    | zero => rfl
    | succ n => simp [rootAux, isRoot] at hr ⊢; simp [hr]
  have hroot_indep : ∀ n₁ n₂ p, p ∈ P → p ≤ n₁ → p ≤ n₂ → rootAux n₁ p = rootAux n₂ p := by
    intro n₁
    induction n₁ with
    | zero =>
      intro n₂ p hp h1 _; have := (hP p hp).2; omega
    | succ n₁ ih =>
      intro n₂ p hp h1 h2
      by_cases hne : (((p + 1).primeFactors.erase 2).erase 3).Nonempty
      · obtain ⟨hq, hq2, hq3, hqd⟩ := par3_spec hne
        have hparP : par3 p ∈ P := (hdvd_succ_mem hp hq hq2 hq3 hqd).1
        have hp2 : p ≠ 2 := by have := (hP p hp).2; omega
        have hlt := par3_lt hp2 (hP p hp).1 hne
        cases n₂ with
        | zero => have := (hP p hp).2; omega
        | succ n₂ =>
          simp only [rootAux, if_pos hne]
          exact ih n₂ (par3 p) hparP (by omega) (by omega)
      · have hr' : isRoot p := hne
        rw [hroot_root _ p hr', hroot_root _ p hr']
  have hroot_chain : ∀ n x p, x ∈ P → p ∈ chainAux P n x →
      rootAux (P.sup id) p = rootAux (P.sup id) x := by
    intro n
    induction n with
    | zero => intro x p _ hp; simp only [chainAux, Finset.mem_singleton] at hp; rw [hp]
    | succ n ih =>
      intro x p hx hp
      simp only [chainAux] at hp
      split_ifs at hp with hne
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · rfl
        · have hmem : (childSet P x).min' hne ∈ childSet P x := Finset.min'_mem _ hne
          set y := (childSet P x).min' hne
          have hyP : y ∈ P := (Finset.mem_filter.mp hmem).1
          have hyne : (((y + 1).primeFactors.erase 2).erase 3).Nonempty := (Finset.mem_filter.mp hmem).2.1
          have hypar : par3 y = x := (Finset.mem_filter.mp hmem).2.2
          have hyle : y ≤ P.sup id := Finset.le_sup (f := id) hyP
          have hylt : 1 ≤ P.sup id := by have := (hP y hyP).2; omega
          have hstep : rootAux (P.sup id) y = rootAux (P.sup id) x := by
            obtain ⟨k, hk⟩ : ∃ k, P.sup id = k + 1 := ⟨P.sup id - 1, by omega⟩
            rw [hk]
            simp only [rootAux, if_pos hyne, hypar]
            have hy2 : y ≠ 2 := by have := (hP y hyP).2; omega
            have hxlt := par3_lt hy2 (hP y hyP).1 hyne
            rw [hypar] at hxlt
            exact hroot_indep k (k + 1) x hx (by omega) (by omega)
          rw [ih y p hyP hp', hstep]
      · simp only [Finset.mem_singleton] at hp; rw [hp]
  have hdisj : Set.PairwiseDisjoint (M : Set ℕ) (chain P) := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hr₁P : r₁ ∈ P := (Finset.mem_filter.mp hr₁).1
    have hr₂P : r₂ ∈ P := (Finset.mem_filter.mp hr₂).1
    have hr₁r : isRoot r₁ := (Finset.mem_filter.mp hr₁).2
    have hr₂r : isRoot r₂ := (Finset.mem_filter.mp hr₂).2
    have e1 := hroot_chain _ r₁ p hr₁P hp₁
    have e2 := hroot_chain _ r₂ p hr₂P hp₂
    rw [hroot_root _ r₁ hr₁r] at e1
    rw [hroot_root _ r₂ hr₂r] at e2
    exact hne (e1.symm.trans e2)
  have hcover : P = M.biUnion (chain P) := by
    apply Finset.Subset.antisymm
    · intro p hp
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        by_cases hr' : isRoot p
        · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hr'⟩, hchain_self p⟩
        · have hne : (((p + 1).primeFactors.erase 2).erase 3).Nonempty := by
            unfold isRoot at hr'; push_neg at hr'; exact hr'
          obtain ⟨hq, hq2, hq3, hqd⟩ := par3_spec hne
          have hparP : par3 p ∈ P := (hdvd_succ_mem hp hq hq2 hq3 hqd).1
          have hp2 : p ≠ 2 := by have := (hP p hp).2; omega
          have hlt := par3_lt hp2 (hP p hp).1 hne
          obtain ⟨r, hrM, hpar_in⟩ := Finset.mem_biUnion.mp (ih (par3 p) hlt hparP)
          have hrP : r ∈ P := (Finset.mem_filter.mp hrM).1
          have hpchild : p ∈ childSet P (par3 p) := Finset.mem_filter.mpr ⟨hp, hne, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨r, hrM, hchain_closed r (par3 p) p hrP hpar_in hpchild⟩
    · intro p hp
      obtain ⟨r, hrM, hp_in⟩ := Finset.mem_biUnion.mp hp
      exact hchain_sub _ r (Finset.mem_filter.mp hrM).1 hp_in
  have hprod_roots : ∏ p ∈ P, ((p + 1 : ℚ) / p) =
      ∏ r ∈ M, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p)) := by
    conv_lhs => rw [hcover]
    exact Finset.prod_biUnion hdisj
  -- Specific tight bounds on chain 5 and chain 7
  have hchain5 : 5 ∈ P → ∏ p ∈ chain P 5, ((p + 1 : ℚ) / p) ≤ 4 / 3 := by
    intro h5P
    have hge19 : ∀ y ∈ childSet P 5, 19 ≤ y := by
      intro y hy
      simp only [childSet, Finset.mem_filter] at hy
      obtain ⟨hyP, hne, hpar⟩ := hy
      obtain ⟨_, _, _, hd⟩ := par3_spec hne
      rw [hpar] at hd
      have hy2 : y ≠ 2 := by have := (hP y hyP).2; omega
      have h10 : 10 ∣ y + 1 := two_mul_dvd_succ (hP y hyP).1 hy2 (by norm_num) (by norm_num) hd
      obtain ⟨k, hk⟩ := h10
      have hk_ne0 : k ≠ 0 := by omega
      have hk_ne1 : k ≠ 1 := by
        rintro rfl
        have : y = 9 := by omega
        exact absurd (this ▸ (hP y hyP).1) (by norm_num)
      omega
    calc ∏ p ∈ chain P 5, ((p + 1 : ℚ) / p)
        ≤ ((5 + 1 : ℚ) / 5) * ((19 + 1 : ℚ) / (19 - 1)) :=
          hchain_le_of_child_ge 5 h5P 19 (by norm_num) hge19
      _ = 4 / 3 := by norm_num
  have hchain7 : 7 ∈ P → ∏ p ∈ chain P 7, ((p + 1 : ℚ) / p) ≤ 64 / 51 := by
    intro h7P
    by_cases hne : (childSet P 7).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
      obtain ⟨hunf, h7not⟩ := hchain_unfold_child 7 y h7P hy
      rw [hunf, Finset.prod_insert h7not]
      by_cases hy13 : y = 13
      · subst hy13
        have hge103 : ∀ z ∈ childSet P 13, 103 ≤ z := by
          intro z hz
          simp only [childSet, Finset.mem_filter] at hz
          obtain ⟨hzP, hzne, hzpar⟩ := hz
          obtain ⟨_, _, _, hd⟩ := par3_spec hzne
          rw [hzpar] at hd
          have hz2 : z ≠ 2 := by have := (hP z hzP).2; omega
          have h26 : 26 ∣ z + 1 := two_mul_dvd_succ (hP z hzP).1 hz2 (by norm_num) (by norm_num) hd
          obtain ⟨k, hk⟩ := h26
          have hk0 : k ≠ 0 := by omega
          have hk4 : 4 ≤ k := by
            by_contra hlt
            interval_cases k
            · omega
            · exact absurd ((by omega : z = 25) ▸ (hP z hzP).1) (by norm_num)
            · exact absurd ((by omega : z = 51) ▸ (hP z hzP).1) (by norm_num)
            · exact absurd ((by omega : z = 77) ▸ (hP z hzP).1) (by norm_num)
          omega
        have hc13 := hchain_le_of_child_ge 13 hyP 103 (by norm_num) hge103
        calc ((7 + 1 : ℚ) / 7) * ∏ p ∈ chain P 13, ((p + 1 : ℚ) / p)
            ≤ ((7 + 1 : ℚ) / 7) * (((13 + 1 : ℚ) / 13) * ((103 + 1 : ℚ) / (103 - 1))) :=
              mul_le_mul_of_nonneg_left hc13 (by positivity)
          _ = 64 / 51 := by norm_num
      · have hy41 : 41 ≤ y := by
          simp only [childSet, Finset.mem_filter] at hy
          obtain ⟨_, hyne, hypar⟩ := hy
          obtain ⟨_, _, _, hd⟩ := par3_spec hyne
          rw [hypar] at hd
          have hy2 : y ≠ 2 := by have := (hP y hyP).2; omega
          have h14 : 14 ∣ y + 1 := two_mul_dvd_succ (hP y hyP).1 hy2 (by norm_num) (by norm_num) hd
          obtain ⟨k, hk⟩ := h14
          have hk3 : 3 ≤ k := by
            by_contra hlt
            interval_cases k
            · omega
            · omega
            · exact absurd ((by omega : y = 27) ▸ (hP y hyP).1) (by norm_num)
          omega
        have hcy := le_trans (hchain_le y hyP)
          (tail_ratio_le (by norm_num : (1 : ℚ) < 41) (by exact_mod_cast (by omega : 1 < y))
            (by exact_mod_cast hy41))
        calc ((7 + 1 : ℚ) / 7) * ∏ p ∈ chain P y, ((p + 1 : ℚ) / p)
            ≤ ((7 + 1 : ℚ) / 7) * ((41 + 1 : ℚ) / (41 - 1)) :=
              mul_le_mul_of_nonneg_left hcy (by positivity)
          _ ≤ 64 / 51 := by norm_num
    · rw [hchain_unfold_empty 7 hne, Finset.prod_singleton]
      norm_num
  -- Split M into M1 (mod 3 = 1) and M2 (mod 3 = 2)
  set M1 := M.filter (fun r => r % 3 = 1)
  set M2 := M.filter (fun r => r % 3 = 2)
  have hM_split : M = M1 ∪ M2 := by
    ext r
    simp only [M1, M2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hrM
      have hrP : r ∈ P := (Finset.mem_filter.mp hrM).1
      have hne0 : r % 3 ≠ 0 := by
        intro h0
        have h3d : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP r hrP).1).mp h3d
        have := (hP r hrP).2; omega
      have : r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases this with h1 | h2
      · exact Or.inl ⟨hrM, h1⟩
      · exact Or.inr ⟨hrM, h2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hM_disj : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  -- Bound M1 (Mersenne roots)
  set M1s := M1.filter (fun r => r ≤ 127)
  set M1t := M1.filter (fun r => 127 < r)
  have hM1_split : M1 = M1s ∪ M1t := by
    ext r; simp only [M1s, M1t, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; by_cases hle : r ≤ 127
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hM1_disj : Disjoint M1s M1t := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hM1s_sub : M1s ⊆ ({7, 31, 127} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrM1, hr127⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrM, hrMod⟩ := Finset.mem_filter.mp hrM1
    obtain ⟨hrP, hrRoot⟩ := Finset.mem_filter.mp hrM
    exact mersenne_small_mem (hP r hrP).1 (hP r hrP).2 hr127
      (isMersenne_of_isRoot_mod3 hrRoot hrMod)
  let boundSmall : ℕ → ℚ := fun r =>
    if r = 7 then 64 / 51 else if r = 31 then 16 / 15 else 64 / 63
  have hM1s_bound : ∏ r ∈ M1s, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p)) ≤
      (64 / 51 : ℚ) * (16 / 15) * (64 / 63) := by
    have h1 : ∏ r ∈ M1s, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p)) ≤ ∏ r ∈ M1s, boundSmall r := by
      apply Finset.prod_le_prod
      · intro r hr
        have hrP : r ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        linarith [hchain_ge1 r hrP]
      · intro r hr
        have hrP : r ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        have hmem := hM1s_sub hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · simp only [boundSmall, ite_true]; exact hchain7 hrP
        · simp only [boundSmall, show (31 : ℕ) ≠ 7 by norm_num, ite_false, ite_true]
          exact le_trans (hchain_le 31 hrP) (by norm_num)
        · simp only [boundSmall, show (127 : ℕ) ≠ 7 by norm_num,
            show (127 : ℕ) ≠ 31 by norm_num, ite_false]
          exact le_trans (hchain_le 127 hrP) (by norm_num)
    have h2 : ∏ r ∈ M1s, boundSmall r ≤ ∏ r ∈ ({7, 31, 127} : Finset ℕ), boundSmall r := by
      apply Finset.prod_le_prod_of_subset_of_one_le hM1s_sub
      · intro r _; simp only [boundSmall]; split_ifs <;> norm_num
      · intro r _ _; simp only [boundSmall]; split_ifs <;> norm_num
    have h3 : ∏ r ∈ ({7, 31, 127} : Finset ℕ), boundSmall r =
        (64 / 51 : ℚ) * (16 / 15) * (64 / 63) := by
      simp only [Finset.prod_insert (by norm_num : (7 : ℕ) ∉ ({31, 127} : Finset ℕ)),
        Finset.prod_insert (by norm_num : (31 : ℕ) ∉ ({127} : Finset ℕ)),
        Finset.prod_singleton, boundSmall]
      norm_num
    linarith
  have hM1t_bound : ∏ r ∈ M1t, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p)) ≤ 2048 / 2047 := by
    calc ∏ r ∈ M1t, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p))
        ≤ ∏ r ∈ M1t, ((r + 1 : ℚ) / (r - 1)) := by
          apply Finset.prod_le_prod
          · intro r hr
            have hrP : r ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
            linarith [hchain_ge1 r hrP]
          · intro r hr
            have hrP : r ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
            exact hchain_le r hrP
      _ ≤ 2048 / 2047 := by
          apply mersenne_tail_prod_le
          intro r hr
          obtain ⟨hrM1, hrgt⟩ := Finset.mem_filter.mp hr
          obtain ⟨hrM, hrMod⟩ := Finset.mem_filter.mp hrM1
          obtain ⟨hrP, hrRoot⟩ := Finset.mem_filter.mp hrM
          exact ⟨(hP r hrP).1, by have := (hP r hrP).2; omega,
            isMersenne_of_isRoot_mod3 hrRoot hrMod, hrgt⟩
  have hM1_bound : ∏ r ∈ M1, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p)) ≤
      (64 / 51 : ℚ) * (16 / 15) * (64 / 63) * (2048 / 2047) := by
    rw [hM1_split, Finset.prod_union hM1_disj]
    have hnn : (0 : ℚ) ≤ ∏ r ∈ M1t, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p)) := by
      apply Finset.prod_nonneg
      intro r hr
      have hrP : r ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
      linarith [hchain_ge1 r hrP]
    exact mul_le_mul hM1s_bound hM1t_bound hnn (by norm_num)
  -- Bound M2 (mod 3 = 2 roots)
  set P2 := P.filter (fun p => p % 3 = 2)
  have hM2_sub : M2 ⊆ P2 := by
    intro r hr
    obtain ⟨hrM, hrMod⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hrM).1, hrMod⟩
  have hM2_card : M2.card ≤ 2 := le_trans (Finset.card_le_card hM2_sub) hcard3
  have hM2_bound : ∏ r ∈ M2, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p)) ≤ (4 / 3 : ℚ) * (54 / 52) := by
    by_cases h5 : 5 ∈ M2
    · have h5P : 5 ∈ P := (Finset.mem_filter.mp (hM2_sub h5)).1
      rw [← Finset.mul_prod_erase M2 _ h5]
      have her_card : (M2.erase 5).card ≤ 1 := by
        have := Finset.card_erase_of_mem h5; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp her_card with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty, mul_one]
        exact le_trans (hchain5 h5P) (by norm_num)
      · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
        have hq_mem : q ∈ M2.erase 5 := by rw [hq_eq]; simp
        obtain ⟨hq5, hqM2⟩ := Finset.mem_erase.mp hq_mem
        have hM2_pair : M2 = {5, q} := by
          rw [← Finset.insert_erase h5, hq_eq]
        have hM2_eq_P2 : M2 = P2 := by
          apply Finset.eq_of_subset_of_card_le hM2_sub
          rw [hM2_pair, Finset.card_pair (Ne.symm hq5)]; exact hcard3
        have hsum_pair : (5 + 1).factorization 3 + (q + 1).factorization 3 = 4 := by
          have hs := hsum3
          rw [← hM2_eq_P2, hM2_pair, Finset.sum_pair (Ne.symm hq5)] at hs
          exact hs
        have hv5 : (5 + 1).factorization 3 = 1 := by
          change (6 : ℕ).factorization 3 = 1
          have h1 : 3 ^ 1 ∣ 6 := by norm_num
          have h2 : ¬ 3 ^ 2 ∣ 6 := by norm_num
          rw [Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)] at h1 h2
          omega
        have hvq : 3 ≤ (q + 1).factorization 3 := by omega
        have hqP : q ∈ P := (Finset.mem_filter.mp (hM2_sub hqM2)).1
        have h27 : 27 ∣ q + 1 := by
          have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : q + 1 ≠ 0)).mpr hvq
          norm_num at this; exact this
        have h2q : 2 ∣ q + 1 := by
          have hq2 : q ≠ 2 := by have := (hP q hqP).2; omega
          rcases (hP q hqP).1.eq_two_or_odd with rfl | h
          · exact absurd rfl hq2
          · omega
        have h54 : 54 ∣ q + 1 :=
          (show Nat.Coprime 2 27 by norm_num).mul_dvd_of_dvd_of_dvd h2q h27
        have hq53 : 53 ≤ q := by
          have := Nat.le_of_dvd (by omega) h54; omega
        rw [hq_eq, Finset.prod_singleton]
        have hcq : ∏ p ∈ chain P q, ((p + 1 : ℚ) / p) ≤ 54 / 52 :=
          le_trans (hchain_le q hqP)
            (le_trans (tail_ratio_le (by norm_num : (1 : ℚ) < 53)
              (by exact_mod_cast (by omega : 1 < q)) (by exact_mod_cast hq53)) (by norm_num))
        have hnn : (0 : ℚ) ≤ ∏ p ∈ chain P q, ((p + 1 : ℚ) / p) := by linarith [hchain_ge1 q hqP]
        exact mul_le_mul (hchain5 h5P) hcq hnn (by norm_num)
    · have hall11 : ∀ r ∈ M2, 11 ≤ r := by
        intro r hr
        have hrP : r ∈ P := (Finset.mem_filter.mp (hM2_sub hr)).1
        have hrMod : r % 3 = 2 := (Finset.mem_filter.mp hr).2
        have hr3 := (hP r hrP).2
        have hr5 : r ≠ 5 := fun h => h5 (h ▸ hr)
        by_contra hlt
        interval_cases r <;> first
          | omega
          | (exact absurd (hP _ hrP).1 (by norm_num))
      have hcases : M2.card = 0 ∨ M2.card = 1 ∨ M2.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]; norm_num
      · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
        have hqM2 : q ∈ M2 := by rw [hq_eq]; simp
        have hqP : q ∈ P := (Finset.mem_filter.mp (hM2_sub hqM2)).1
        have hq11 := hall11 q hqM2
        rw [hq_eq, Finset.prod_singleton]
        exact le_trans (hchain_le q hqP)
          (le_trans (tail_ratio_le (by norm_num : (1 : ℚ) < 11)
            (by exact_mod_cast (by omega : 1 < q)) (by exact_mod_cast hq11)) (by norm_num))
      · obtain ⟨q₁, q₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
        have hM2_eq_P2 : M2 = P2 := Finset.eq_of_subset_of_card_le hM2_sub (by omega)
        have hq1M2 : q₁ ∈ M2 := by rw [hpair]; simp
        have hq2M2 : q₂ ∈ M2 := by rw [hpair]; simp
        have hq1P : q₁ ∈ P := (Finset.mem_filter.mp (hM2_sub hq1M2)).1
        have hq2P : q₂ ∈ P := (Finset.mem_filter.mp (hM2_sub hq2M2)).1
        have hq1_11 := hall11 q₁ hq1M2
        have hq2_11 := hall11 q₂ hq2M2
        have hsum_pair : (q₁ + 1).factorization 3 + (q₂ + 1).factorization 3 = 4 := by
          have hs := hsum3
          rw [← hM2_eq_P2, hpair, Finset.sum_pair hne] at hs
          exact hs
        have hge17_of_v2 : ∀ q ∈ P, 2 ≤ (q + 1).factorization 3 → 17 ≤ q := by
          intro q hqP hv2
          have h9 : 9 ∣ q + 1 := by
            have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : q + 1 ≠ 0)).mpr hv2
            norm_num at this; exact this
          have h2q : 2 ∣ q + 1 := by
            have hq2 : q ≠ 2 := by have := (hP q hqP).2; omega
            rcases (hP q hqP).1.eq_two_or_odd with rfl | h
            · exact absurd rfl hq2
            · omega
          have h18 : 18 ∣ q + 1 :=
            (show Nat.Coprime 2 9 by norm_num).mul_dvd_of_dvd_of_dvd h2q h9
          have := Nat.le_of_dvd (by omega) h18; omega
        rw [hpair, Finset.prod_pair hne]
        have hnn1 : (0 : ℚ) ≤ ∏ p ∈ chain P q₁, ((p + 1 : ℚ) / p) := by linarith [hchain_ge1 q₁ hq1P]
        have hnn2 : (0 : ℚ) ≤ ∏ p ∈ chain P q₂, ((p + 1 : ℚ) / p) := by linarith [hchain_ge1 q₂ hq2P]
        have hc1_11 : ∏ p ∈ chain P q₁, ((p + 1 : ℚ) / p) ≤ 12 / 10 :=
          le_trans (hchain_le q₁ hq1P)
            (le_trans (tail_ratio_le (by norm_num : (1 : ℚ) < 11)
              (by exact_mod_cast (by omega : 1 < q₁)) (by exact_mod_cast hq1_11)) (by norm_num))
        have hc2_11 : ∏ p ∈ chain P q₂, ((p + 1 : ℚ) / p) ≤ 12 / 10 :=
          le_trans (hchain_le q₂ hq2P)
            (le_trans (tail_ratio_le (by norm_num : (1 : ℚ) < 11)
              (by exact_mod_cast (by omega : 1 < q₂)) (by exact_mod_cast hq2_11)) (by norm_num))
        have hor : 2 ≤ (q₁ + 1).factorization 3 ∨ 2 ≤ (q₂ + 1).factorization 3 := by omega
        rcases hor with hv1 | hv2
        · have hq1_17 := hge17_of_v2 q₁ hq1P hv1
          have hc1_17 : ∏ p ∈ chain P q₁, ((p + 1 : ℚ) / p) ≤ 18 / 16 :=
            le_trans (hchain_le q₁ hq1P)
              (le_trans (tail_ratio_le (by norm_num : (1 : ℚ) < 17)
                (by exact_mod_cast (by omega : 1 < q₁)) (by exact_mod_cast hq1_17)) (by norm_num))
          exact le_trans (mul_le_mul hc1_17 hc2_11 hnn2 (by norm_num)) (by norm_num)
        · have hq2_17 := hge17_of_v2 q₂ hq2P hv2
          have hc2_17 : ∏ p ∈ chain P q₂, ((p + 1 : ℚ) / p) ≤ 18 / 16 :=
            le_trans (hchain_le q₂ hq2P)
              (le_trans (tail_ratio_le (by norm_num : (1 : ℚ) < 17)
                (by exact_mod_cast (by omega : 1 < q₂)) (by exact_mod_cast hq2_17)) (by norm_num))
          exact le_trans (mul_le_mul hc1_11 hc2_17 hnn2 (by norm_num)) (by norm_num)
  -- Final contradiction
  have hprod_ub : ∏ p ∈ P, ((p + 1 : ℚ) / p) ≤
      ((64 / 51 : ℚ) * (16 / 15) * (64 / 63) * (2048 / 2047)) * ((4 / 3) * (54 / 52)) := by
    rw [hprod_roots, hM_split, Finset.prod_union hM_disj]
    have hnn2 : (0 : ℚ) ≤ ∏ r ∈ M2, (∏ p ∈ chain P r, ((p + 1 : ℚ) / p)) := by
      apply Finset.prod_nonneg
      intro r hr
      have hrP : r ∈ P := (Finset.mem_filter.mp (hM2_sub hr)).1
      linarith [hchain_ge1 r hrP]
    exact mul_le_mul hM1_bound hM2_bound hnn2 (by norm_num)
  linarith [hprod_lb, hprod_ub,
    show ((64 / 51 : ℚ) * (16 / 15) * (64 / 63) * (2048 / 2047)) * ((4 / 3) * (54 / 52)) <
      (243 : ℚ) / 128 * (1024 / 1025) by norm_num]

end OMA.P_R3H3R1H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R1.H1 := by
  intro a P _ hbig hP heq _ _ _ hsum3 hcard3
  exact OMA.P_R3H3R1H1.graham_core a P hbig (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) heq hsum3 hcard3
