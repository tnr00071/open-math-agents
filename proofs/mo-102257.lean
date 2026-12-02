import OMAStatements.S_mo_102257

namespace OMA_mo_102257

private lemma poly_mod_prime (f : Polynomial ℚ) (q : ℕ) (hq : q.Prime)
    (hf : ∀ x : ℤ, ∃ y : ℤ, f.eval (x : ℚ) = (y : ℚ)) :
    ∃ e : ℕ, ∀ x₁ x₂ y₁ y₂ : ℤ,
      f.eval (x₁ : ℚ) = (y₁ : ℚ) → f.eval (x₂ : ℚ) = (y₂ : ℚ) →
      x₁ ≡ x₂ [ZMOD ((q ^ (e + 1) : ℕ) : ℤ)] →
      y₁ ≡ y₂ [ZMOD (q : ℤ)] := by
  classical
  let D : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (f.coeff i).pos
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let g : Polynomial ℤ := ∑ i ∈ f.support, Polynomial.C ((f.coeff i).num * (D / (f.coeff i).den : ℕ)) * Polynomial.X ^ i
  have hg_eval : ∀ x : ℤ, ((g.eval x : ℤ) : ℚ) = (D : ℚ) * f.eval (x : ℚ) := by
    intro x
    have hg : g.eval x = ∑ i ∈ f.support, (f.coeff i).num * ((D / (f.coeff i).den : ℕ) : ℤ) * x ^ i := by
      simp [g, Polynomial.eval_finsetSum]
    rw [hg, Polynomial.eval_eq_sum, Polynomial.sum_def]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hdvd : (f.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
    have hmul : ((D / (f.coeff i).den : ℕ) : ℚ) * ((f.coeff i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((f.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff i).pos.ne'
    have hdiv : ((D / (f.coeff i).den : ℕ) : ℚ) = (D : ℚ) / ((f.coeff i).den : ℚ) :=
      (eq_div_iff hden_ne).mpr hmul
    have hqeq : f.coeff i = ((f.coeff i).num : ℚ) / ((f.coeff i).den : ℚ) := (Rat.num_div_den (f.coeff i)).symm
    calc ((f.coeff i).num : ℚ) * ((D / (f.coeff i).den : ℕ) : ℚ) * (x : ℚ) ^ i
        = ((f.coeff i).num : ℚ) * ((D : ℚ) / ((f.coeff i).den : ℚ)) * (x : ℚ) ^ i := by rw [hdiv]
      _ = (D : ℚ) * (((f.coeff i).num : ℚ) / ((f.coeff i).den : ℚ) * (x : ℚ) ^ i) := by ring
      _ = (D : ℚ) * (f.coeff i * (x : ℚ) ^ i) := by rw [← hqeq]
  let e : ℕ := D.factorization q
  refine ⟨e, fun x₁ x₂ y₁ y₂ hy₁ hy₂ hmod => ?_⟩
  have h1 : ((g.eval x₁ : ℤ) : ℚ) = (((D : ℤ) * y₁ : ℤ) : ℚ) := by
    rw [hg_eval x₁, hy₁]; push_cast; rfl
  have h2 : ((g.eval x₂ : ℤ) : ℚ) = (((D : ℤ) * y₂ : ℤ) : ℚ) := by
    rw [hg_eval x₂, hy₂]; push_cast; rfl
  have hz1 : g.eval x₁ = (D : ℤ) * y₁ := Int.cast_injective (α := ℚ) h1
  have hz2 : g.eval x₂ = (D : ℤ) * y₂ := Int.cast_injective (α := ℚ) h2
  have hsub_dvd : (((q ^ (e + 1) : ℕ) : ℤ)) ∣ (x₁ - x₂) :=
    (Int.modEq_iff_dvd.mp hmod.symm)
  have hpoly_dvd : (x₁ - x₂) ∣ (g.eval x₁ - g.eval x₂) := Polynomial.sub_dvd_eval_sub x₁ x₂ g
  have hq_dvd : (((q ^ (e + 1) : ℕ) : ℤ)) ∣ (D : ℤ) * (y₁ - y₂) := by
    have := dvd_trans hsub_dvd hpoly_dvd
    rwa [hz1, hz2, ← mul_sub] at this
  have hqe_dvd : q ^ e ∣ D := Nat.ordProj_dvd D q
  let D' : ℕ := D / q ^ e
  have hD_eq : D = q ^ e * D' := (Nat.mul_div_cancel' hqe_dvd).symm
  have hq_ndvd : ¬ q ∣ D' := by
    intro h
    have h1' : q ^ (e + 1) ∣ D := by
      rw [hD_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ e) h
    have hle : e + 1 ≤ e := (hq.pow_dvd_iff_le_factorization hD_ne).mp h1'
    omega
  have hq_dvd' : (q : ℤ) ∣ (D' : ℤ) * (y₁ - y₂) := by
    rw [hD_eq, pow_succ] at hq_dvd
    push_cast at hq_dvd
    have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
    have hqe_pos : (0 : ℤ) < (q : ℤ) ^ e := pow_pos hq_pos e
    have hmul_dvd : ((q : ℤ) ^ e * (q : ℤ)) ∣ ((q : ℤ) ^ e * ((D' : ℤ) * (y₁ - y₂))) := by
      simpa [mul_assoc] using hq_dvd
    exact (mul_dvd_mul_iff_left hqe_pos.ne').mp hmul_dvd
  have hq_prime_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases hq_prime_int.dvd_or_dvd hq_dvd' with h | h
  · exfalso
    exact hq_ndvd (Int.ofNat_dvd.mp h)
  · exact (Int.modEq_iff_dvd.mpr h).symm

end OMA_mo_102257

theorem OMA.solution : type_of% @OMA.S_mo_102257.main := by
  intro n m hn hm hrep
  have hall : ∀ q : ℕ, q.Prime → q ∣ m → ∃ e : ℕ, n ∣ q ^ (e + 1) := by
    intro q hq hqm
    let a : ℕ → ℤ := fun i => if i = 1 then 1 else 0
    obtain ⟨f, hf⟩ := hrep a
    obtain ⟨e, he⟩ := OMA_mo_102257.poly_mod_prime f q hq (fun x => let ⟨y, hy, _⟩ := hf x; ⟨y, hy⟩)
    refine ⟨e, ?_⟩
    by_contra hndvd
    obtain ⟨y₁, hy₁_eval, hy₁_mod⟩ := hf 1
    let x₂ : ℤ := 1 + ((q ^ (e + 1) : ℕ) : ℤ)
    obtain ⟨y₂, hy₂_eval, hy₂_mod⟩ := hf x₂
    have hmod12 : (1 : ℤ) ≡ x₂ [ZMOD ((q ^ (e + 1) : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      simp [x₂]
    have hy12 : y₁ ≡ y₂ [ZMOD (q : ℤ)] := he 1 x₂ y₁ y₂ hy₁_eval hy₂_eval hmod12
    have hy1_val : y₁ ≡ 1 [ZMOD (m : ℤ)] := by
      have := hy₁_mod 1 le_rfl (by omega) Int.ModEq.rfl
      simpa [a] using this
    let r : ℕ := (1 + q ^ (e + 1)) % n
    let i : ℕ := if r = 0 then n else r
    have hi_lo : 1 ≤ i := by
      dsimp [i]; split_ifs with hr <;> omega
    have hi_hi : i ≤ n := by
      dsimp [i]; split_ifs with hr
      · exact le_rfl
      · exact le_of_lt (Nat.mod_lt _ (by omega))
    have hx₂_mod : x₂ ≡ (i : ℤ) [ZMOD (n : ℤ)] := by
      have hx₂_nat : x₂ = ((1 + q ^ (e + 1) : ℕ) : ℤ) := by push_cast [x₂]; ring
      rw [hx₂_nat]
      dsimp [i]
      split_ifs with hr
      · have hd : n ∣ (1 + q ^ (e + 1)) := Nat.dvd_of_mod_eq_zero hr
        rw [Int.modEq_iff_dvd]
        obtain ⟨t, ht⟩ := hd
        refine ⟨1 - (t : ℤ), ?_⟩
        have : ((1 + q ^ (e + 1) : ℕ) : ℤ) = (n : ℤ) * (t : ℤ) := by exact_mod_cast ht
        linarith
      · exact_mod_cast (Nat.mod_modEq (1 + q ^ (e + 1)) n).symm
    have hi_ne_one : i ≠ 1 := by
      intro hi1
      have h1 : x₂ ≡ 1 [ZMOD (n : ℤ)] := by simpa [hi1] using hx₂_mod
      have hd : (n : ℤ) ∣ (x₂ - 1) := (Int.modEq_iff_dvd.mp h1.symm)
      have hsub : x₂ - 1 = ((q ^ (e + 1) : ℕ) : ℤ) := by dsimp [x₂]; ring
      rw [hsub] at hd
      exact hndvd (Int.ofNat_dvd.mp hd)
    have hy2_val : y₂ ≡ 0 [ZMOD (m : ℤ)] := by
      have := hy₂_mod i hi_lo hi_hi hx₂_mod
      simpa [a, hi_ne_one] using this
    have hqm_int : (q : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hqm
    have hy1_q : y₁ ≡ 1 [ZMOD (q : ℤ)] := hy1_val.of_dvd hqm_int
    have hy2_q : y₂ ≡ 0 [ZMOD (q : ℤ)] := hy2_val.of_dvd hqm_int
    have h10 : (1 : ℤ) ≡ 0 [ZMOD (q : ℤ)] := (hy1_q.symm.trans hy12).trans hy2_q
    have hq_dvd_1 : (q : ℤ) ∣ 1 := by
      have := Int.modEq_iff_dvd.mp h10.symm
      simpa using this
    have hq_nat : q ∣ 1 := Int.ofNat_dvd.mp hq_dvd_1
    exact hq.not_dvd_one hq_nat
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨e, hne⟩ := hall p hp hpm
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hne
  have hm_pow : ∀ q : ℕ, q.Prime → q ∣ m → q = p := by
    intro q hq hqm
    obtain ⟨eq', hnq⟩ := hall q hq hqm
    have hp_dvd_n : p ∣ n := by
      rw [hk]
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hk
        omega
      exact dvd_pow_self p (by omega)
    have hp_dvd_qpow : p ∣ q ^ (eq' + 1) := dvd_trans hp_dvd_n hnq
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_dvd_qpow)).symm
  have hm_eq : m = p ^ (m.factorization p) := by
    have hne0 : m ≠ 0 := by omega
    have hprod := Nat.prod_factorization_pow_eq_self hne0
    rw [Finsupp.prod] at hprod
    have hsupp : m.factorization.support = {p} := by
      ext q
      simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
      constructor
      · intro hq_ne
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hq_ne)
        have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hq_ne)
        exact hm_pow q hq_prime hq_dvd
      · rintro rfl
        exact Nat.one_le_iff_ne_zero.mp ((hp.dvd_iff_one_le_factorization hne0).mp hpm)
    rw [hsupp, Finset.prod_singleton] at hprod
    exact hprod.symm
  exact ⟨p, k, m.factorization p, hp, hk, hm_eq⟩
