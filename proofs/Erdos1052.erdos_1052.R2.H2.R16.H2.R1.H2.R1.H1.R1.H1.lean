import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1_H1_R1
import Mathlib

open Finset

namespace OMA.Proof_R2_H2_R16_H2_R1_H2_R1_H1_R1_H1

private def modPow (p a n : ℕ) : ℕ :=
  n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1

private lemma modPow_cast (p a n : ℕ) : ((modPow p a n : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  unfold modPow
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma prime_of_lucas (p a : ℕ) (factors : List ℕ) (hp_lt : 1 < p)
    (hf : factors.prod = p - 1) (hp : ∀ q ∈ factors, q.Prime)
    (h1 : modPow p a (p - 1) = 1)
    (h2 : factors.all (fun q => decide (modPow p a ((p - 1) / q) ≠ 1 ∧ modPow p a ((p - 1) / q) < p)) = true) :
    p.Prime := by
  have : Fact (1 < p) := ⟨hp_lt⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← modPow_cast, h1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hqprop := of_decide_eq_true (List.all_eq_true.mp h2 q hmem)
    intro heq
    rw [← modPow_cast] at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hqprop.2, ZMod.val_one] at hval
    exact hqprop.1 hval

private lemma modPow_dvd_two_pow_add_one {p m : ℕ} (hp : 1 < p) (hm : modPow p 2 m = p - 1) :
    p ∣ 2 ^ m + 1 := by
  have hcast : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := by
    have h2 := modPow_cast p 2 m
    rw [hm] at h2
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    rw [Nat.cast_add, Nat.cast_pow, ← h2, ← Nat.cast_add, h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ p).mp hcast

private lemma p_2 : Nat.Prime 2 := by norm_num
private lemma p_3 : Nat.Prime 3 := by norm_num
private lemma p_5 : Nat.Prime 5 := by norm_num
private lemma p_7 : Nat.Prime 7 := by norm_num
private lemma p_13 : Nat.Prime 13 := by norm_num
private lemma p_17 : Nat.Prime 17 := by norm_num
private lemma p_29 : Nat.Prime 29 := by norm_num
private lemma p_31 : Nat.Prime 31 := by norm_num
private lemma p_37 : Nat.Prime 37 := by norm_num
private lemma p_47 : Nat.Prime 47 := by norm_num
private lemma p_73 : Nat.Prime 73 := by norm_num
private lemma p_83 : Nat.Prime 83 := by norm_num
private lemma p_89 : Nat.Prime 89 := by norm_num
private lemma p_239 : Nat.Prime 239 := by norm_num
private lemma p_311 : Nat.Prime 311 := by norm_num
private lemma p_353 : Nat.Prime 353 := by norm_num
private lemma p_367 : Nat.Prime 367 := by norm_num
private lemma p_443 : Nat.Prime 443 := by norm_num
private lemma p_503 : Nat.Prime 503 := by norm_num
private lemma p_557 : Nat.Prime 557 := by norm_num
private lemma p_743 : Nat.Prime 743 := by norm_num
private lemma p_757 : Nat.Prime 757 := by norm_num
private lemma p_937 : Nat.Prime 937 := by norm_num
private lemma p_1429 : Nat.Prime 1429 := by norm_num
private lemma p_1567 : Nat.Prime 1567 := by norm_num
private lemma p_2063 : Nat.Prime 2063 := by norm_num
private lemma p_2753 : Nat.Prime 2753 := by norm_num
private lemma p_3691 : Nat.Prime 3691 := by norm_num
private lemma p_9283 : Nat.Prime 9283 := by norm_num

set_option maxRecDepth 100000 in
private lemma p_15671 : Nat.Prime 15671 :=
  prime_of_lucas 15671 13 [2, 5, 1567] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_1567, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_55061 : Nat.Prime 55061 :=
  prime_of_lucas 55061 2 [2, 2, 5, 2753] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_5, p_2753, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_1001977 : Nat.Prime 1001977 :=
  prime_of_lucas 1001977 5 [2, 2, 2, 3, 83, 503] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_83, p_503, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_16031633 : Nat.Prime 16031633 :=
  prime_of_lucas 16031633 3 [2, 2, 2, 2, 1001977] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_1001977, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_108077329 : Nat.Prime 108077329 :=
  prime_of_lucas 108077329 7 [2, 2, 2, 2, 3, 3, 3, 3, 89, 937] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_3, p_89, p_937, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_108688241 : Nat.Prime 108688241 :=
  prime_of_lucas 108688241 3 [2, 2, 2, 2, 5, 37, 73, 503] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_5, p_37, p_73, p_503, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_260683037 : Nat.Prime 260683037 :=
  prime_of_lucas 260683037 3 [2, 2, 239, 367, 743] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_239, p_367, p_743, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_21472983061 : Nat.Prime 21472983061 :=
  prime_of_lucas 21472983061 10 [2, 2, 3, 5, 47, 2063, 3691] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_5, p_47, p_2063, p_3691, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_22696239091 : Nat.Prime 22696239091 :=
  prime_of_lucas 22696239091 10 [2, 3, 5, 7, 108077329] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_7, p_108077329, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_220637129231 : Nat.Prime 220637129231 :=
  prime_of_lucas 220637129231 14 [2, 5, 7, 29, 108688241] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_7, p_29, p_108688241, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_257675796733 : Nat.Prime 257675796733 :=
  prime_of_lucas 257675796733 6 [2, 2, 3, 21472983061] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_21472983061, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_454432648909 : Nat.Prime 454432648909 :=
  prime_of_lucas 454432648909 6 [2, 2, 3, 7, 7, 37, 47, 311, 1429] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_7, p_7, p_37, p_47, p_311, p_1429, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_773339215189 : Nat.Prime 773339215189 :=
  prime_of_lucas 773339215189 6 [2, 2, 3, 443, 9283, 15671] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_443, p_9283, p_15671, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_27503548942141 : Nat.Prime 27503548942141 :=
  prime_of_lucas 27503548942141 6 [2, 2, 3, 3, 3, 3, 3, 5, 353, 16031633] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_3, p_3, p_3, p_5, p_353, p_16031633, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_12782703425963929 : Nat.Prime 12782703425963929 :=
  prime_of_lucas 12782703425963929 7 [2, 2, 2, 3, 31, 757, 22696239091] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_31, p_757, p_22696239091, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_142066482414807053 : Nat.Prime 142066482414807053 :=
  prime_of_lucas 142066482414807053 3 [2, 2, 17, 17, 557, 220637129231] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_17, p_17, p_557, p_220637129231, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
private lemma p_374900727248428800313 : Nat.Prime 374900727248428800313 :=
  prime_of_lucas 374900727248428800313 13 [2, 2, 2, 3, 3, 367, 55061, 257675796733] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_367, p_55061, p_257675796733, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)

private structure Ctx (a : ℕ) (P : Finset ℕ) : Prop where
  ha : a % 4 = 2
  h3 : 3 ∣ a / 2
  h65 : 65 ∣ 2 ^ a + 1
  hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 13 ∧
    q ∉ ({23, 137, 547} : Finset ℕ)
  hbal : ((2 ^ a + 1) / 65) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P, q)
  hseed : (2 ^ a + 1) / 65 ∣ ∏ q ∈ P, q

private lemma mem_of_dvd_prod {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {r : ℕ} (hr : r.Prime)
    (h : r ∣ ∏ q ∈ P, q) : r ∈ P := by
  obtain ⟨x, hx, hrx⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp h
  have := (Nat.prime_dvd_prime_iff_eq hr (c.hP x hx).1).mp hrx
  exact this ▸ hx

private lemma fermat_dvd {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a / 2) :
    2 ^ (2 * d) + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hodd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  rw [hk] at hodd
  have hkodd : Odd k := (Nat.odd_mul.mp hodd).2
  have ha' : a = 2 * d * k := by
    have : a = 2 * (d * k) := by omega
    rw [this, mul_assoc]
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 hkodd
  rw [one_pow, ← pow_mul] at h
  rw [ha']
  exact h

private lemma memP_of_fermat {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {d q : ℕ} (hd : d ∣ a / 2)
    (hq : q.Prime) (hq5 : q ≠ 5) (hq13 : q ≠ 13) (hqd : q ∣ 2 ^ (2 * d) + 1) : q ∈ P := by
  have hqa : q ∣ 2 ^ a + 1 := hqd.trans (fermat_dvd c.ha hd)
  have h5N : 65 * ((2 ^ a + 1) / 65) = 2 ^ a + 1 := Nat.mul_div_cancel' c.h65
  rw [← h5N] at hqa
  have hcop : Nat.Coprime q 65 := by
    have e : (65 : ℕ) = 5 * 13 := by norm_num
    rw [e]
    exact Nat.Coprime.mul_right ((Nat.coprime_primes hq (by norm_num)).mpr hq5)
      ((Nat.coprime_primes hq (by norm_num)).mpr hq13)
  exact mem_of_dvd_prod c hq ((hcop.dvd_of_dvd_mul_left hqa).trans c.hseed)

private lemma three_mul_dvd {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {d : ℕ} (hd3 : Nat.Coprime 3 d)
    (hd : d ∣ a / 2) : 3 * d ∣ a / 2 :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hd3 c.h3 hd

private lemma dvd_oc {n m : ℕ} (hm : Nat.Coprime m 2) (h : m ∣ n) : m ∣ ordCompl[2] n := by
  have hsp := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [← hsp] at h
  exact (Nat.Coprime.pow_right _ hm).dvd_of_dvd_mul_left h

private lemma dvd_rhs {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {m : ℕ}
    (h : m ∣ ∏ q ∈ P, ordCompl[2] (q + 1)) : m ∣ 81 * ∏ q ∈ P, q := by
  rw [← c.hbal]
  exact dvd_mul_of_dvd_right h _

private lemma memP_of_succ {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q r : ℕ} (hq : q ∈ P)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ q + 1) : r ∈ P := by
  have h1 : r ∣ ordCompl[2] (q + 1) := dvd_oc ((Nat.coprime_primes hr Nat.prime_two).mpr hr2) hd
  have h2 := dvd_rhs c (h1.trans (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (x + 1)) hq))
  have hcop : Nat.Coprime r 81 := by
    have : Nat.Coprime r 3 := (Nat.coprime_primes hr Nat.prime_three).mpr hr3
    simpa using this.pow_right 4
  exact mem_of_dvd_prod c hr (hcop.dvd_of_dvd_mul_left h2)

private lemma kill_forb {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {r : ℕ} (hr : r ∈ P)
    (h : r = 5 ∨ r = 7 ∨ r = 13) : False := by
  obtain ⟨_, _, _, h5, h7, h13, _⟩ := c.hP r hr
  rcases h with rfl | rfl | rfl
  · exact h5 rfl
  · exact h7 rfl
  · exact h13 rfl

set_option maxRecDepth 100000 in
private lemma kill_353 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 353 ∣ a / 2) : False := by
  have hq : 27503548942141 ∈ P := memP_of_fermat c (three_mul_dvd c (by decide) hd) p_27503548942141 (by decide) (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 7 ∈ P := memP_of_succ c hq p_7 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inl rfl))

set_option maxRecDepth 100000 in
private lemma kill_367 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 367 ∣ a / 2) : False := by
  have hq : 374900727248428800313 ∈ P := memP_of_fermat c (three_mul_dvd c (by decide) hd) p_374900727248428800313 (by decide) (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 7 ∈ P := memP_of_succ c hq p_7 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inl rfl))

set_option maxRecDepth 100000 in
private lemma kill_443 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 443 ∣ a / 2) : False := by
  have hq : 773339215189 ∈ P := memP_of_fermat c hd p_773339215189 (by decide) (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 100000 in
private lemma kill_557 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 557 ∣ a / 2) : False := by
  have hq : 142066482414807053 ∈ P := memP_of_fermat c hd p_142066482414807053 (by decide) (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 13 ∈ P := memP_of_succ c hq p_13 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inr rfl))

set_option maxRecDepth 100000 in
private lemma kill_743 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 743 ∣ a / 2) : False := by
  have hq : 260683037 ∈ P := memP_of_fermat c hd p_260683037 (by decide) (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 7 ∈ P := memP_of_succ c hq p_7 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inl rfl))

set_option maxRecDepth 100000 in
private lemma kill_757 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 757 ∣ a / 2) : False := by
  have hq : 12782703425963929 ∈ P := memP_of_fermat c hd p_12782703425963929 (by decide) (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 100000 in
private lemma kill_1429 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1429 ∣ a / 2) : False := by
  have hq : 454432648909 ∈ P := memP_of_fermat c (three_mul_dvd c (by decide) hd) p_454432648909 (by decide) (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

end OMA.Proof_R2_H2_R16_H2_R1_H2_R1_H1_R1_H1

open OMA.Proof_R2_H2_R16_H2_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1_H1_R1.H1 := by
  refine Set.Subsingleton.finite fun a ha => ?_
  exfalso
  rcases ha with ⟨_, ha12, h65, _, _, ⟨p, hp_mem, hpdvd⟩, P, _, _, hP, hbal, _, hseed, _, _, _⟩
  have ctx : Ctx a P := ⟨by omega, by omega, h65, hP, hbal, hseed⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill_353 ctx hpdvd
  · exact kill_367 ctx hpdvd
  · exact kill_443 ctx hpdvd
  · exact kill_557 ctx hpdvd
  · exact kill_743 ctx hpdvd
  · exact kill_757 ctx hpdvd
  · exact kill_1429 ctx hpdvd
