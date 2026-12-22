import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R5.H2.R2.H1.R1.H3.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R5H2R2H1R1H3R1H1

private lemma odd_pow_add_one_dvd {x m : ℕ} (hm : Odd m) : 1 + x ∣ 1 + x ^ m := by
  simpa only [Nat.add_comm 1, one_pow] using hm.nat_add_dvd_pow_add_pow x 1

private lemma factorization_odd_coprime {q y r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hr : Odd r) (hqr : ¬ q ∣ r) (hy : q ∣ 1 + y) :
    (1 + y ^ r).factorization q = (1 + y).factorization q := by
  have hne1 : 1 + y ≠ 0 := by omega
  have hne2 : 1 + y ^ r ≠ 0 := by positivity
  obtain ⟨Q, hQ⟩ := odd_pow_add_one_dvd (x := y) hr
  have hQne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hne2 hQ
  -- Show ¬ q ∣ Q via ZMod q: in ZMod q, y = -1, so ∑_{i < r} (-1)^i * y^i = r ≠ 0!
  -- Actually use geometric sum in ℤ: (1 + y) * ∑_{i < r} (-1)^(r-1-i) * y^i = 1 + y^r!
  have hQ_z : (Q : ℤ) = ∑ i ∈ Finset.range r, (-1 : ℤ) ^ i * (y : ℤ) ^ i := by
    have hsum : ((1 : ℤ) + (y : ℤ)) * ∑ i ∈ Finset.range r, (-1 : ℤ) ^ i * (y : ℤ) ^ i = 1 + (y : ℤ) ^ r := by
      have hg := geom_sum_mul (-(y : ℤ)) r
      have h1 : (-(y : ℤ)) ^ r = -(y : ℤ) ^ r := hr.neg_pow (y : ℤ)
      have h2 : ∑ i ∈ Finset.range r, (-(y : ℤ)) ^ i = ∑ i ∈ Finset.range r, (-1 : ℤ) ^ i * (y : ℤ) ^ i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [h2, h1] at hg
      linarith
    have hQ' : ((1 : ℤ) + (y : ℤ)) * (Q : ℤ) = 1 + (y : ℤ) ^ r := by exact_mod_cast hQ.symm
    have h1ne : (1 : ℤ) + (y : ℤ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h1ne (hQ'.trans hsum.symm)
  have hndQ : ¬ q ∣ Q := by
    intro hqQ
    haveI : Fact q.Prime := ⟨hq⟩
    have hyZ : (y : ZMod q) = -1 := by
      have h0 : ((1 + y : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hy
      push_cast at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hQZ : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    have hcast : ((Q : ℤ) : ZMod q) = ∑ i ∈ Finset.range r, (-1 : ZMod q) ^ i * (y : ZMod q) ^ i := by
      rw [hQ_z]; push_cast; rfl
    rw [Int.cast_natCast, hQZ, hyZ] at hcast
    have hsum1 : ∑ i ∈ Finset.range r, (-1 : ZMod q) ^ i * (-1 : ZMod q) ^ i = (r : ZMod q) := by
      calc ∑ i ∈ Finset.range r, (-1 : ZMod q) ^ i * (-1 : ZMod q) ^ i
          = ∑ i ∈ Finset.range r, ((-1 : ZMod q) * (-1 : ZMod q)) ^ i := by
              refine Finset.sum_congr rfl (fun i _ => (mul_pow _ _ _).symm)
        _ = ∑ _i ∈ Finset.range r, (1 : ZMod q) := by simp
        _ = (r : ZMod q) := by simp
    rw [hsum1] at hcast
    exact hqr ((ZMod.natCast_eq_zero_iff r q).mp hcast.symm)
  rw [hQ, Nat.factorization_mul hne1 hQne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hndQ, add_zero]

private lemma factorization_pow_q {q y : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hy : q ∣ 1 + y) :
    (1 + y ^ q).factorization q = (1 + y).factorization q + 1 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hne1 : 1 + y ≠ 0 := by omega
  have hne2 : 1 + y ^ q ≠ 0 := by positivity
  obtain ⟨Q, hQ⟩ := odd_pow_add_one_dvd (x := y) hqodd
  have hQne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hne2 hQ
  -- Express 1 + y^q = 1 + ((1 + y) - 1)^q via add_pow in ℤ!
  -- Let s = 1 + y (so q | s). Then y = s - 1, and in ℤ:
  -- 1 + (s - 1)^q = 1 + ∑_{j=0}^q s^j * (-1)^(q-j) * C(q, j)
  -- j=0 cancels 1 (since (-1)^q = -1).
  -- j=1 gives s * q * (-1)^(q-1) = q * s.
  -- j=2 gives s^2 * C(q, 2) * (-1)^(q-2): q | C(q, 2) and q | s so q^2 * s | this term!
  -- j>=3 gives s^j * ... = s * s^(j-1) * ... and q^2 | s^(j-1) so q^2 * s | this term!
  -- Hence (Q : ℤ) ≡ q (mod q^2), so q | Q and ¬ q^2 | Q!
  set s : ℕ := 1 + y
  have hqs : q ∣ s := hy
  have hbinom : (1 : ℤ) + (y : ℤ) ^ q = ∑ j ∈ Finset.Ico 1 (q + 1),
      (s : ℤ) ^ j * (-1 : ℤ) ^ (q - j) * (Nat.choose q j : ℤ) := by
    have hys : (y : ℤ) = (s : ℤ) + (-1 : ℤ) := by dsimp [s]; push_cast; ring
    rw [hys, add_pow, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ q + 1)]
    simp only [Finset.sum_range_one, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      one_mul, mul_one, hqodd.neg_one_pow]
    ring
  have hsplit : ∑ j ∈ Finset.Ico 1 (q + 1), (s : ℤ) ^ j * (-1 : ℤ) ^ (q - j) * (Nat.choose q j : ℤ) =
      (s : ℤ) * (q : ℤ) + ∑ j ∈ Finset.Ico 2 (q + 1),
        (s : ℤ) ^ j * (-1 : ℤ) ^ (q - j) * (Nat.choose q j : ℤ) := by
    have h12 : Finset.Ico 1 (q + 1) = insert 1 (Finset.Ico 2 (q + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hq.two_le; omega
    rw [h12, Finset.sum_insert (by simp)]
    have hneg : (-1 : ℤ) ^ (q - 1) = 1 := by
      have hqe : Even (q - 1) := by obtain ⟨k, rfl⟩ := hqodd; exact ⟨k, by omega⟩
      exact hqe.neg_one_pow
    simp [hneg]
  have hQ_eq : (Q : ℤ) = (q : ℤ) + ∑ j ∈ Finset.Ico 2 (q + 1),
      (s : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (q - j) * (Nat.choose q j : ℤ) := by
    have hmul : (s : ℤ) * (Q : ℤ) = (s : ℤ) * ((q : ℤ) + ∑ j ∈ Finset.Ico 2 (q + 1),
        (s : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (q - j) * (Nat.choose q j : ℤ)) := by
      calc (s : ℤ) * (Q : ℤ)
          = (1 : ℤ) + (y : ℤ) ^ q := by exact_mod_cast hQ.symm
        _ = (s : ℤ) * (q : ℤ) + ∑ j ∈ Finset.Ico 2 (q + 1),
              (s : ℤ) ^ j * (-1 : ℤ) ^ (q - j) * (Nat.choose q j : ℤ) := hbinom.trans hsplit
        _ = (s : ℤ) * (q : ℤ) + (s : ℤ) * ∑ j ∈ Finset.Ico 2 (q + 1),
              (s : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (q - j) * (Nat.choose q j : ℤ) := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
            have hpow : (s : ℤ) ^ j = (s : ℤ) * (s : ℤ) ^ (j - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            rw [hpow]; ring
        _ = _ := by ring
    exact mul_left_cancel₀ (by positivity : (s : ℤ) ≠ 0) hmul
  -- Each term in the sum over j ∈ [2, q] is divisible by q^2 in ℤ!
  have hsum_dvd : ((q : ℤ) ^ 2) ∣ ∑ j ∈ Finset.Ico 2 (q + 1),
      (s : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (q - j) * (Nat.choose q j : ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hj2, hjle⟩ := Finset.mem_Ico.mp hj
    have hqs_z : (q : ℤ) ∣ (s : ℤ) := Int.ofNat_dvd.mpr hqs
    by_cases hj_eq2 : j = 2
    · subst hj_eq2
      have hq_c2 : q ∣ Nat.choose q 2 := hq.dvd_choose_self (by norm_num) (by have := hq.two_le; omega)
      have hq_c2z : (q : ℤ) ∣ (Nat.choose q 2 : ℤ) := Int.ofNat_dvd.mpr hq_c2
      have h1 : (q : ℤ) ^ 2 ∣ (s : ℤ) ^ 1 * (Nat.choose q 2 : ℤ) := by
        rw [pow_two, pow_one]; exact mul_dvd_mul hqs_z hq_c2z
      calc (q : ℤ) ^ 2 ∣ (s : ℤ) ^ 1 * (Nat.choose q 2 : ℤ) := h1
        _ ∣ (s : ℤ) ^ 1 * (-1 : ℤ) ^ (q - 2) * (Nat.choose q 2 : ℤ) := ⟨(-1 : ℤ) ^ (q - 2), by ring⟩
    · have hj3 : 2 ≤ j - 1 := by omega
      have h1 : (q : ℤ) ^ 2 ∣ (s : ℤ) ^ (j - 1) :=
        (pow_dvd_pow_of_dvd hqs_z 2).trans (pow_dvd_pow (s : ℤ) hj3)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
  have hq_dvd_Q : q ∣ Q := by
    rw [← Int.ofNat_dvd, hQ_eq]
    exact dvd_add dvd_rfl ((dvd_pow_self (q : ℤ) (by norm_num : 2 ≠ 0)).trans hsum_dvd)
  have hq2_nd_Q : ¬ q ^ 2 ∣ Q := by
    intro hd
    have hdz : ((q : ℤ) ^ 2) ∣ (Q : ℤ) := by exact_mod_cast hd
    rw [hQ_eq] at hdz
    have hq_dvd_self : (q : ℤ) ^ 2 ∣ (q : ℤ) := (dvd_add_left hsum_dvd).mp hdz
    have hnat : q ^ 2 ∣ q := by exact_mod_cast hq_dvd_self
    have hle := Nat.le_of_dvd hq.pos hnat
    have := hq.two_le
    nlinarith
  have hQfac : Q.factorization q = 1 := by
    have hge : 1 ≤ Q.factorization q := hq.factorization_pos_of_dvd hQne hq_dvd_Q
    have hlt : ¬ 2 ≤ Q.factorization q := fun h => hq2_nd_Q ((hq.pow_dvd_iff_le_factorization hQne).mpr h)
    omega
  rw [hQ, Nat.factorization_mul hne1 hQne, Finsupp.add_apply, hQfac]

private lemma lte_odd_prime {q x m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : Odd m) (hx : q ∣ 1 + x) :
    (1 + x ^ m).factorization q = (1 + x).factorization q + m.factorization q := by
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
  generalize hk : m.factorization q = k
  induction k generalizing m with
  | zero =>
    have hnd : ¬ q ∣ m := by
      intro hd; have := hq.factorization_pos_of_dvd hm_pos.ne' hd; omega
    rw [factorization_odd_coprime hq hq2 hm hnd hx, add_zero]
  | succ k ih =>
    have hqm : q ∣ m := (hq.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)
    obtain ⟨m', rfl⟩ := hqm
    have hm'pos : 0 < m' := Nat.pos_of_mul_pos_left hm_pos
    have hm'odd : Odd m' := by
      rcases Nat.even_or_odd m' with he | ho
      · exact absurd (he.mul_left q) (Nat.not_even_iff_odd.mpr hm)
      · exact ho
    have hkm' : m'.factorization q = k := by
      rw [Nat.factorization_mul hq.ne_zero hm'pos.ne', Finsupp.add_apply,
        hq.factorization, Finsupp.single_eq_same] at hk
      omega
    have hxq : q ∣ 1 + x ^ m' := hx.trans (odd_pow_add_one_dvd hm'odd)
    calc (1 + x ^ (q * m')).factorization q
        = (1 + (x ^ m') ^ q).factorization q := by rw [mul_comm, pow_mul]
      _ = (1 + x ^ m').factorization q + 1 := factorization_pow_q hq hq2 hxq
      _ = (1 + x).factorization q + k + 1 := by rw [ih hm'odd hm'pos hkm']
      _ = (1 + x).factorization q + (k + 1) := by ring

private lemma dvd_iff_gcd {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (he : Odd e) :
    q ∣ 1 + p ^ e ↔ q ∣ 1 + p ^ Nat.gcd e (q - 1) := by
  set g := Nat.gcd e (q - 1)
  have hge : g ∣ e := Nat.gcd_dvd_left e (q - 1)
  obtain ⟨m, hm_eq⟩ := hge
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with h | h
    · exact absurd (hm_eq ▸ h.mul_left g) (Nat.not_even_iff_odd.mpr he)
    · exact h
  constructor
  · intro hd
    haveI : Fact q.Prime := ⟨hq⟩
    have hpZ_ne : (p : ZMod q) ≠ 0 := by
      intro h0
      have hqp : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
      have h1 : q ∣ p ^ e := hqp.trans (dvd_pow_self p (by obtain ⟨k, rfl⟩ := he; omega))
      have h2 : q ∣ 1 := (Nat.dvd_add_left h1).mp hd
      exact hq.not_dvd_one h2
    have hpe : (p : ZMod q) ^ e = -1 := by
      have h0 : ((1 + p ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
      intro h
      have h20 : (2 : ZMod q) = 0 := by
        calc (2 : ZMod q) = (1 : ZMod q) - (-1 : ZMod q) := by ring
          _ = 1 - 1 := by rw [h]
          _ = 0 := sub_self 1
      have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
    have hp2e : (p : ZMod q) ^ (2 * e) = 1 := by
      rw [mul_comm, pow_mul, hpe]; ring
    have hpq1 : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hpZ_ne
    set d := orderOf (p : ZMod q)
    have hd_2e : d ∣ 2 * e := orderOf_dvd_of_pow_eq_one hp2e
    have hd_q1 : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hpq1
    have hd_ne : ¬ d ∣ e := fun h => hneg1_ne1 (hpe ▸ orderOf_dvd_iff_pow_eq_one.mp h)
    have hd_even : 2 ∣ d := by
      by_contra hodd
      have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
      exact hd_ne (hcop.dvd_of_dvd_mul_left hd_2e)
    obtain ⟨d', hd'⟩ := hd_even
    have hd'_e : d' ∣ e := by
      rw [hd'] at hd_2e
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) hd_2e
    have hd'_q1 : d' ∣ q - 1 := dvd_trans (dvd_mul_left d' 2) (hd' ▸ hd_q1)
    have hd'_g : d' ∣ g := Nat.dvd_gcd hd'_e hd'_q1
    have hd_2g : d ∣ 2 * g := by rw [hd']; exact mul_dvd_mul_left 2 hd'_g
    have hd_ng : ¬ d ∣ g := fun h => hd_ne (h.trans (Nat.gcd_dvd_left e (q - 1)))
    have hpg2 : ((p : ZMod q) ^ g) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact orderOf_dvd_iff_pow_eq_one.mp hd_2g
    have hpg_ne1 : (p : ZMod q) ^ g ≠ 1 := fun h => hd_ng (orderOf_dvd_of_pow_eq_one h)
    have hpg : (p : ZMod q) ^ g = -1 := by
      have hmul : ((p : ZMod q) ^ g - 1) * ((p : ZMod q) ^ g + 1) = 0 := by
        calc ((p : ZMod q) ^ g - 1) * ((p : ZMod q) ^ g + 1)
            = ((p : ZMod q) ^ g) ^ 2 - 1 := by ring
          _ = 0 := by rw [hpg2, sub_self]
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hpg_ne1
      · exact eq_neg_of_add_eq_zero_left h2
    have h0 : ((1 + p ^ g : ℕ) : ZMod q) = 0 := by push_cast; rw [hpg]; ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  · intro hd
    rw [hm_eq, pow_mul]
    exact hd.trans (odd_pow_add_one_dvd hm_odd)

end OMA.P_R5H2R2H1R1H3R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1.H1 := by
  intro p q e hp hp2 hq hq2 hpq he
  have hdvd_p1 : p + 1 ∣ 1 + p ^ e := by
    rw [Nat.add_comm p 1]
    exact OMA.P_R5H2R2H1R1H3R1H1.odd_pow_add_one_dvd he
  have hnd_p1 : ¬ q ∣ p + 1 := by
    intro hd
    have h2p : 2 ∣ p + 1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_one)
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
    have h2q : 2 * q ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2p hd
    have hle := Nat.le_of_dvd (by omega) h2q
    have := hq.two_le
    omega
  have hdiv_fac : ((1 + p ^ e) / (p + 1)).factorization q = (1 + p ^ e).factorization q := by
    rw [Nat.factorization_div hdvd_p1, Finsupp.tsub_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd_p1, Nat.sub_zero]
  rw [hdiv_fac]
  set g := Nat.gcd e (q - 1)
  have hiff := OMA.P_R5H2R2H1R1H3R1H1.dvd_iff_gcd hp hq hq2 he
  by_cases hqg : q ∣ 1 + p ^ g
  · rw [if_pos hqg]
    obtain ⟨m, hm_eq⟩ := Nat.gcd_dvd_left e (q - 1)
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with h | h
      · exact absurd (hm_eq ▸ h.mul_left g) (Nat.not_even_iff_odd.mpr he)
      · exact h
    have he_pos : 0 < e := by obtain ⟨k, rfl⟩ := he; omega
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (q - 1) he_pos
    have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm_odd; omega
    have hg_lt_q : g < q := by
      have h1 : g ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) (Nat.gcd_dvd_right e (q - 1))
      have := hq.two_le; omega
    have hq_nd_g : ¬ q ∣ g := Nat.not_dvd_of_pos_of_lt hg_pos hg_lt_q
    have hm_fac : m.factorization q = e.factorization q := by
      rw [hm_eq, Nat.factorization_mul hg_pos.ne' hm_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hq_nd_g, zero_add]
    rw [← hm_fac, hm_eq, pow_mul]
    exact OMA.P_R5H2R2H1R1H3R1H1.lte_odd_prime hq hq2 hm_odd hqg
  · rw [if_neg hqg, add_zero]
    have hqe : ¬ q ∣ 1 + p ^ e := fun h => hqg (hiff.mp h)
    rw [Nat.factorization_eq_zero_of_not_dvd hqe, Nat.factorization_eq_zero_of_not_dvd hqg]
