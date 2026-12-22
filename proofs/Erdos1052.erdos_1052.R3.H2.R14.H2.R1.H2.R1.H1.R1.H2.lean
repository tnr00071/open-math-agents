import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1_H1_R1
import Mathlib

/-! If every prime factor of `Φ_n(x)` divides `n` (with `x ≥ 2`, `n ≥ 3`), then `|Φ_n(x)| ∣ maxPrimeFactor(n)`. -/

-- Step Erdos1052.erdos_1052.R3.H2.R14.H2.R1.H2.R1.H1.R1.H2
-- Credit: @tnr00071

namespace OMA.P_R3H2R14H2R1H2R1H1R1H2

open Polynomial

private lemma eval_cyclotomic_mul_prime_pow_int {p r e : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) (he : 1 ≤ e)
    (x : ℤ) :
    (cyclotomic (r * p ^ e) ℤ).eval x * (cyclotomic r ℤ).eval (x ^ (p ^ (e - 1))) =
      (cyclotomic r ℤ).eval (x ^ (p ^ e)) := by
  induction e generalizing x with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, pow_one, Nat.sub_self, pow_zero]
      have h := congrArg (eval x) (cyclotomic_expand_eq_cyclotomic_mul hp hr ℤ)
      simpa [expand_eval] using h.symm
    | succ j =>
      have hdiv : p ∣ r * p ^ (j + 1) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) r
      have hexp := congrArg (eval x) (cyclotomic_expand_eq_cyclotomic hp hdiv ℤ)
      rw [expand_eval] at hexp
      have hmul : r * p ^ (j + 2) = (r * p ^ (j + 1)) * p := by ring
      rw [hmul, ← hexp]
      have hih := ih (by omega) (x ^ p)
      have hp1 : (x ^ p) ^ p ^ j = x ^ p ^ (j + 1) := by rw [← pow_mul, ← pow_succ']
      have hp2 : (x ^ p) ^ p ^ (j + 1) = x ^ p ^ (j + 2) := by rw [← pow_mul, ← pow_succ']
      simpa [hp1, hp2] using hih

private lemma cyclotomic_eval_dvd_geom_sum {p r e : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) (hrpos : 0 < r)
    (he : 1 ≤ e) (x : ℤ) :
    (cyclotomic (r * p ^ e) ℤ).eval x ∣
      ∑ j ∈ Finset.range p, (x ^ (r * p ^ (e - 1))) ^ j := by
  set y : ℤ := x ^ (p ^ (e - 1))
  -- cyclotomic (r * p) ℤ divides (X^(r*p) - 1) / (X^r - 1) = ∑_{j < p} (X^r)^j!
  have hpoly_dvd : cyclotomic (r * p) ℤ ∣ ∑ j ∈ Finset.range p, (X ^ r : ℤ[X]) ^ j := by
    have hprod1 : ∏ d ∈ (r * p).divisors, cyclotomic d ℤ = X ^ (r * p) - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one (Nat.mul_pos hrpos hp.pos) ℤ
    have hprod2 : ∏ d ∈ r.divisors, cyclotomic d ℤ = X ^ r - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one hrpos ℤ
    have hsub : r.divisors ⊆ (r * p).divisors :=
      Nat.divisors_subset_of_dvd (Nat.mul_pos hrpos hp.pos).ne' (dvd_mul_right r p)
    have hmem : r * p ∈ (r * p).divisors \ r.divisors := by
      rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨dvd_rfl, (Nat.mul_pos hrpos hp.pos).ne'⟩, ?_⟩
      rintro ⟨hd, _⟩
      have hle := Nat.le_of_dvd hrpos hd
      have := hp.two_le
      nlinarith
    have hmul_geom : (X ^ r - 1 : ℤ[X]) * (∑ j ∈ Finset.range p, (X ^ r : ℤ[X]) ^ j) = X ^ (r * p) - 1 := by
      rw [mul_comm, geom_sum_mul, ← pow_mul]
    have hsplit : (X ^ r - 1 : ℤ[X]) * (∏ d ∈ (r * p).divisors \ r.divisors, cyclotomic d ℤ) = X ^ (r * p) - 1 := by
      rw [← hprod2, mul_comm, Finset.prod_sdiff hsub, hprod1]
    have hne : (X ^ r - 1 : ℤ[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval (2 : ℤ)) h0
      simp at this
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ r := pow_le_pow_right₀ (by norm_num) hrpos
      omega
    have heq : ∏ d ∈ (r * p).divisors \ r.divisors, cyclotomic d ℤ = ∑ j ∈ Finset.range p, (X ^ r : ℤ[X]) ^ j :=
      mul_left_cancel₀ hne (hsplit.trans hmul_geom.symm)
    rw [← heq]
    exact Finset.dvd_prod_of_mem _ hmem
  -- Evaluate at y = x ^ (p ^ (e - 1)), noting (cyclotomic (r * p ^ e) ℤ).eval x = (cyclotomic (r * p) ℤ).eval y
  have heval_eq : (cyclotomic (r * p ^ e) ℤ).eval x = (cyclotomic (r * p) ℤ).eval y := by
    induction e generalizing x with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [y]
      | succ j =>
        have hdiv : p ∣ r * p ^ (j + 1) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) r
        have hexp := congrArg (eval x) (cyclotomic_expand_eq_cyclotomic hp hdiv ℤ)
        rw [expand_eval] at hexp
        have hmul : r * p ^ (j + 2) = (r * p ^ (j + 1)) * p := by ring
        rw [hmul, ← hexp]
        have hih := ih (by omega) (x ^ p)
        have hpow : (x ^ p) ^ p ^ j = x ^ p ^ (j + 1) := by rw [← pow_mul, ← pow_succ']
        simpa [y, hpow] using hih
  rw [heval_eq]
  obtain ⟨q, hq⟩ := hpoly_dvd
  refine ⟨q.eval y, ?_⟩
  have h := congrArg (eval y) hq
  simp only [eval_mul, eval_finset_sum, eval_pow, eval_X] at h
  have hyr : y ^ r = x ^ (r * p ^ (e - 1)) := by dsimp only [y]; rw [← pow_mul, mul_comm]
  simpa [hyr] using h

private lemma not_sq_dvd_geom_sum_odd {p u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hu : 1 ≤ u)
    (hdiv : p ∣ u - 1) : ¬ (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, (u : ℤ) ^ j := by
  set t : ℕ := u - 1
  have hu_eq : (u : ℤ) = (t : ℤ) + 1 := by dsimp only [t]; zify [hu]; ring
  have hpt : (p : ℤ) ∣ (t : ℤ) := Int.ofNat_dvd.mpr hdiv
  by_cases ht0 : t = 0
  · have hu1 : u = 1 := by omega
    rw [hu1]
    simp only [Nat.cast_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    intro hd
    have hnat : p ^ 2 ∣ p := by exact_mod_cast hd
    have := Nat.le_of_dvd hp.pos hnat
    have := hp.two_le
    nlinarith
  · have ht_ne : (t : ℤ) ≠ 0 := by exact_mod_cast ht0
    have hgeom : (t : ℤ) * (∑ j ∈ Finset.range p, (u : ℤ) ^ j) = (u : ℤ) ^ p - 1 := by
      rw [mul_comm, show (t : ℤ) = (u : ℤ) - 1 by linarith, geom_sum_mul]
    have hbinom : (u : ℤ) ^ p - 1 = ∑ j ∈ Finset.Ico 1 (p + 1),
        (t : ℤ) ^ j * (Nat.choose p j : ℤ) := by
      rw [hu_eq, add_pow, Finset.sum_range_eq_add_Ico _ (by have := hp.two_le; omega)]
      simp only [Finset.sum_range_one, pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      ring
    have hsplit : ∑ j ∈ Finset.Ico 1 (p + 1), (t : ℤ) ^ j * (Nat.choose p j : ℤ) =
        (t : ℤ) * (p : ℤ) + (t : ℤ) * ∑ j ∈ Finset.Ico 2 (p + 1),
          (t : ℤ) ^ (j - 1) * (Nat.choose p j : ℤ) := by
      have h12 : Finset.Ico 1 (p + 1) = insert 1 (Finset.Ico 2 (p + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hp.two_le; omega
      rw [h12, Finset.sum_insert (by simp), Finset.mul_sum]
      simp only [pow_one, Nat.choose_one_right]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hpow : (t : ℤ) ^ j = (t : ℤ) * (t : ℤ) ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow]; ring
    have hsum_eq : ∑ j ∈ Finset.range p, (u : ℤ) ^ j =
        (p : ℤ) + ∑ j ∈ Finset.Ico 2 (p + 1), (t : ℤ) ^ (j - 1) * (Nat.choose p j : ℤ) := by
      apply mul_left_cancel₀ ht_ne
      rw [hgeom, hbinom, hsplit]
      ring
    have htail_dvd : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.Ico 2 (p + 1),
        (t : ℤ) ^ (j - 1) * (Nat.choose p j : ℤ) := by
      apply Finset.dvd_sum
      intro j hj
      obtain ⟨hj2, hjle⟩ := Finset.mem_Ico.mp hj
      by_cases hj_eq2 : j = 2
      · subst hj_eq2
        have hpc2 : p ∣ Nat.choose p 2 := hp.dvd_choose_self (by norm_num) (by have := hp.two_le; omega)
        rw [pow_two, show 2 - 1 = 1 by rfl, pow_one]
        exact mul_dvd_mul hpt (Int.ofNat_dvd.mpr hpc2)
      · have hj3 : 2 ≤ j - 1 := by omega
        exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd hpt 2).trans (pow_dvd_pow (t : ℤ) hj3)) _
    intro hsq
    rw [hsum_eq] at hsq
    have hp_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := (dvd_add_left htail_dvd).mp hsq
    have hnat : p ^ 2 ∣ p := by exact_mod_cast hp_dvd
    have := Nat.le_of_dvd hp.pos hnat
    have := hp.two_le
    nlinarith

end OMA.P_R3H2R14H2R1H2R1H1R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1_H1_R1.H2 := by
  intro x n hx hn hall
  set N := ((Polynomial.cyclotomic n ℤ).eval (x : ℤ)).natAbs
  set P := n.primeFactors.sup id
  have hN_pos : 0 < N := by
    have hlt := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := x) (by omega) (by omega)
    omega
  have hne_pf : n.primeFactors.Nonempty := by
    obtain ⟨q, hqp, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqn, by omega⟩⟩
  have hPmem : P ∈ n.primeFactors := by
    have hmax := Finset.max'_mem n.primeFactors hne_pf
    have hsup : n.primeFactors.sup id = n.primeFactors.max' hne_pf := by
      apply le_antisymm
      · exact Finset.sup_le (fun q hq => Finset.le_max' n.primeFactors q hq)
      · exact Finset.le_sup (f := id) hmax
    rwa [show P = n.primeFactors.max' hne_pf from hsup]
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hPmem
  -- Step 1: Every prime dividing N equals P
  have hall_eq_P : ∀ p : ℕ, p.Prime → p ∣ N → p = P := by
    intro p hp hpN
    have hpn : p ∣ n := hall p hp hpN
    have hple : p ≤ P := Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
    set a := n.factorization p
    have ha1 : 1 ≤ a := hp.factorization_pos_of_dvd (by omega) hpn
    have hpa_dvd : p ^ a ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    set m := n / p ^ a
    have hm_eq : p ^ a * m = n := Nat.mul_div_cancel' hpa_dvd
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm_eq.symm ▸ (by omega : 0 < n))
    have hp_nd_m : ¬ p ∣ m := by
      intro hpm
      have hpow : p ^ (a + 1) ∣ n := by rw [← hm_eq, pow_succ]; exact mul_dvd_mul_left (p ^ a) hpm
      have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
      omega
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero (m : ZMod p) := NeZero.of_not_dvd (ZMod p) hp_nd_m
    have hroot_n : Polynomial.IsRoot (Polynomial.cyclotomic n (ZMod p)) (x : ZMod p) := by
      rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int n (ZMod p), Polynomial.eval_map,
        ← map_natCast (Int.castRingHom (ZMod p)) x, Polynomial.eval₂_hom, Int.coe_castRingHom,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_natAbs.mp (by exact_mod_cast hpN)
    rw [← hm_eq, Polynomial.cyclotomic_mul_prime_pow_eq (ZMod p) hp_nd_m ha1] at hroot_n
    rw [Polynomial.IsRoot.def, Polynomial.eval_pow] at hroot_n
    have hroot_m : Polynomial.IsRoot (Polynomial.cyclotomic m (ZMod p)) (x : ZMod p) := by
      rw [Polynomial.IsRoot.def]
      exact eq_zero_of_pow_eq_zero hroot_n
    have hprim := Polynomial.isRoot_cyclotomic_iff.mp hroot_m
    have hx0 := hprim.ne_zero hm_pos.ne'
    have hm_dvd_p1 : m ∣ p - 1 := by
      rw [hprim.eq_orderOf]
      exact ZMod.orderOf_dvd_card_sub_one hx0
    have hm_lt_p : m < p := by
      have := Nat.le_of_dvd (by have := hp.two_le; omega) hm_dvd_p1
      have := hp.two_le; omega
    have hPle : P ≤ p := by
      apply Finset.sup_le
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqn : q ∣ p ^ a * m := hm_eq.symm ▸ Nat.dvd_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp hqn with h1 | h2
      · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow h1)
        simp [hqeq]
      · have := Nat.le_of_dvd hm_pos h2
        simp; omega
    omega
  -- Step 2: ¬ P ^ 2 ∣ N
  have hnsq : ¬ P ^ 2 ∣ N := by
    intro hP2N
    have hPN : P ∣ N := (dvd_pow_self P (by norm_num : 2 ≠ 0)).trans hP2N
    have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hPmem
    set a := n.factorization P
    have ha1 : 1 ≤ a := hPp.factorization_pos_of_dvd (by omega) hPn
    have hPa_dvd : P ^ a ∣ n := (hPp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    set m := n / P ^ a
    have hm_eq : m * P ^ a = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hPa_dvd
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_right (hm_eq.symm ▸ (by omega : 0 < n))
    have hP_nd_m : ¬ P ∣ m := by
      intro hPm
      have hpow : P ^ (a + 1) ∣ n := by
        rw [← hm_eq, pow_succ]
        obtain ⟨t, ht⟩ := hPm; exact ⟨t, by rw [ht]; ring⟩
      have := (hPp.pow_dvd_iff_le_factorization (by omega)).mp hpow
      omega
    by_cases hP2 : P = 2
    · -- Then every prime factor of n is 2, so n = 2^a with a >= 2, and Φ_{2^a}(x) = x^(2^(a-1)) + 1
      have hm1 : m = 1 := by
        by_contra hmne1
        obtain ⟨q, hqp, hqm⟩ := Nat.exists_prime_and_dvd hmne1
        have hqn : q ∣ n := hqm.trans (hm_eq ▸ dvd_mul_right m (P ^ a))
        have hqle : q ≤ P := Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hqp, hqn, by omega⟩)
        have hq2 : q = 2 := by have := hqp.two_le; omega
        exact hP_nd_m (by rw [hP2, ← hq2]; exact hqm)
      have hn_eq : n = 2 ^ a := by rw [← hm_eq, hm1, one_mul, hP2]
      have ha2 : 2 ≤ a := by
        by_contra hlt; have : a ≤ 1 := by omega
        interval_cases a <;> rw [hn_eq] at hn <;> omega
      have hcyc : (Polynomial.cyclotomic n ℤ).eval (x : ℤ) = (x : ℤ) ^ (2 ^ (a - 1)) + 1 := by
        rw [hn_eq, show a = (a - 1) + 1 by omega, Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two,
          Polynomial.eval_finset_sum]
        simp [Finset.sum_range_succ, add_comm]
      have h4dvd : (4 : ℤ) ∣ (x : ℤ) ^ (2 ^ (a - 1)) + 1 := by
        rw [← hcyc]
        have h4N : 4 ∣ N := by rw [hP2] at hP2N; norm_num at hP2N; exact hP2N
        exact Int.dvd_natAbs.mp (by exact_mod_cast h4N)
      have hev : Even (2 ^ (a - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by omega⟩
        rw [hk, pow_succ]; exact ⟨2 ^ k, by ring⟩
      obtain ⟨k, hk⟩ := hev
      have hsq : (x : ℤ) ^ (2 ^ (a - 1)) = ((x : ℤ) ^ k) ^ 2 := by rw [hk, ← two_mul, mul_comm, pow_mul]
      rw [hsq] at h4dvd
      set z : ℤ := (x : ℤ) ^ k
      have hmod : (z ^ 2 + 1) % 4 = 0 := Int.emod_eq_zero_of_dvd h4dvd
      have hcases : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
      rcases hcases with h | h | h | h
      all_goals
        have hz : z = 4 * (z / 4) + z % 4 := by omega
        rw [h] at hz; rw [hz] at hmod; ring_nf at hmod; omega
    · -- P is odd: use cyclotomic_eval_dvd_geom_sum and not_sq_dvd_geom_sum_odd!
      haveI : Fact P.Prime := ⟨hPp⟩
      haveI : NeZero (m : ZMod P) := NeZero.of_not_dvd (ZMod P) hP_nd_m
      have hroot_n : Polynomial.IsRoot (Polynomial.cyclotomic n (ZMod P)) (x : ZMod P) := by
        rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int n (ZMod P), Polynomial.eval_map,
          ← map_natCast (Int.castRingHom (ZMod P)) x, Polynomial.eval₂_hom, Int.coe_castRingHom,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_natAbs.mp (by exact_mod_cast hPN)
      rw [← hm_eq, mul_comm m (P ^ a), Polynomial.cyclotomic_mul_prime_pow_eq (ZMod P) hP_nd_m ha1] at hroot_n
      rw [Polynomial.IsRoot.def, Polynomial.eval_pow] at hroot_n
      have hroot_m : Polynomial.IsRoot (Polynomial.cyclotomic m (ZMod P)) (x : ZMod P) := by
        rw [Polynomial.IsRoot.def]; exact eq_zero_of_pow_eq_zero hroot_n
      have hprim := Polynomial.isRoot_cyclotomic_iff.mp hroot_m
      have hxm1 : (x : ZMod P) ^ m = 1 := hprim.pow_eq_one
      set u : ℕ := x ^ (m * P ^ (a - 1))
      have hu1 : 1 ≤ u := Nat.one_le_pow _ _ (by omega)
      have hPu1 : P ∣ u - 1 := by
        have huZ : (u : ZMod P) = 1 := by
          dsimp only [u]; push_cast; rw [pow_mul, hxm1, one_pow]
        have h0 : ((u - 1 : ℕ) : ZMod P) = 0 := by
          rw [Nat.cast_sub hu1, huZ, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hdvd_geom := OMA.P_R3H2R14H2R1H2R1H1R1H2.cyclotomic_eval_dvd_geom_sum hPp hP_nd_m hm_pos ha1 (x : ℤ)
      rw [hm_eq] at hdvd_geom
      have hP2_z : (P : ℤ) ^ 2 ∣ (Polynomial.cyclotomic n ℤ).eval (x : ℤ) :=
        Int.dvd_natAbs.mp (by exact_mod_cast hP2N)
      have hP2_geom : (P : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range P, (u : ℤ) ^ j := by
        have hu_cast : ∀ j ∈ Finset.range P, ((x : ℤ) ^ (m * P ^ (a - 1))) ^ j = (u : ℤ) ^ j := by
          intro j _; dsimp only [u]; push_cast; rfl
        rw [← Finset.sum_congr rfl hu_cast]
        exact hP2_z.trans hdvd_geom
      exact OMA.P_R3H2R14H2R1H2R1H1R1H2.not_sq_dvd_geom_sum_odd hPp hP2 hu1 hPu1 hP2_geom
  -- Step 3: Since every prime factor of N is P and ¬ P^2 ∣ N, N ∣ P!
  have hfac_le : N.factorization ≤ P.factorization := by
    intro q
    by_cases hqP : q = P
    · subst hqP
      rw [hPp.factorization, Finsupp.single_eq_same]
      by_contra hgt
      have h2 : 2 ≤ N.factorization P := by omega
      exact hnsq ((hPp.pow_dvd_iff_le_factorization hN_pos.ne').mpr h2)
    · by_cases hqp : q.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hqP (hall_eq_P q hqp hd))]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime N hqp]
        exact Nat.zero_le _
  exact (Nat.factorization_le_iff_dvd hN_pos.ne' hPp.ne_zero).mp hfac_le
