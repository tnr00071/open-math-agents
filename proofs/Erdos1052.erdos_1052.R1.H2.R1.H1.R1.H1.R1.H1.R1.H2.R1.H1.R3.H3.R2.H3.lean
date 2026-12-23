import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H3`:
No residual prime support `P` with `{5, 7, 13} ⊆ P`, `11 ∉ P`, `23, 137, 547 ∉ P`, and `a % 6 = 1`
satisfies `(2^a + 1) * 256 * ∏ (p + 1) = 2^(a + 1) * 243 * ∏ p` for prime `a > 2^80`.

Proved via a kernel-verified Graham prime-chain search with a 20-line inductive envelope bound
and Fermat-witness compositeness rejection.
-/

namespace OMA.P_R3H3R2H3

open Finset

private def loNum : ℕ := 267181325549568
private def loDen : ℕ := 140737488355456
private def tgtNum : ℕ := 243
private def tgtDen : ℕ := 128
private def lim38 : ℕ := 274877906944

private lemma blt_false_of_le {a b : ℕ} (h : a ≤ b) : Nat.blt b a = false :=
  Bool.eq_false_iff.mpr (fun hm => Nat.not_lt.mpr h (Nat.blt_eq.mp hm))

private lemma ble_false_of_lt {a b : ℕ} (h : a < b) : Nat.ble b a = false :=
  Bool.eq_false_iff.mpr (fun hm => Nat.not_le.mpr h (Nat.ble_eq.mp hm))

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
      have hlt : e / 16 < 16 ^ f := by
        rw [pow_succ] at h; omega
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
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 223, 233]

private def hasSmallDiv : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: ds, p =>
    if p == d then false
    else if p % d == 0 then true
    else hasSmallDiv ds p

private def notPrimeFast (p : ℕ) : Bool :=
  if Nat.blt p 2 then true
  else if hasSmallDiv smallPrimes p then true
  else if powMod16 p 10 2 (p - 1) != 1 then true
  else false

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

private lemma fermat_powMod16_eq_one {p a : ℕ} (hp : p.Prime) (hp_lt : p - 1 < 16 ^ 10) (ha : ¬ p ∣ a) :
    powMod16 p 10 a (p - 1) = 1 := by
  rw [powMod16_eq p 10 a (p - 1) hp_lt]
  haveI : Fact p.Prime := ⟨hp⟩
  have hne : (a : ZMod p) ≠ 0 := by
    intro h0
    exact ha ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have hferm : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa using hferm
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod

private lemma notPrimeFast_false_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hplt : p < lim38) :
    notPrimeFast p = false := by
  unfold notPrimeFast
  have hge2 : Nat.blt p 2 = false := blt_false_of_le (by omega)
  have hsd : hasSmallDiv smallPrimes p = false :=
    hasSmallDiv_false_of_prime hp smallPrimes (by decide)
  have hnd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp16 : p - 1 < 16 ^ 10 := by
    have : lim38 ≤ 16 ^ 10 := by decide
    omega
  have hf2 : powMod16 p 10 2 (p - 1) = 1 := fermat_powMod16_eq_one hp hp16 hnd2
  simp [hge2, hsd, hf2]

private def isBanned (p : ℕ) : Bool :=
  p == 23 || p == 137 || p == 547

private def checkPow2 (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3Next H hMax1 : ℕ) (kept : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | kf + 1, val2 =>
    if Nat.blt hMax1 val2 then true
    else
      let p := val2 - 1
      let okThis :=
        if Nat.blt p H || isBanned p || notPrimeFast p then true
        else step (n * (p + 1)) (d * p) v3Next (p :: kept) (p + 1)
      if okThis then checkPow2 step n d v3Next H hMax1 kept kf (val2 * 2)
      else false

private def checkPow3 (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) (kept : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, j, val3 =>
    if Nat.blt hMax1 val3 then true
    else checkPow2 step n d (v3 - j) H hMax1 kept kFuel (val3 * 2)
  | rem + 1, j, val3 =>
    if Nat.blt hMax1 val3 then true
    else if checkPow2 step n d (v3 - j) H hMax1 kept kFuel (val3 * 2) then
      checkPow3 step n d v3 H hMax1 kFuel kept rem (j + 1) (val3 * 3)
    else false

private def checkSubs (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], prodVal, kept =>
    if Nat.blt hMax1 prodVal then true
    else checkPow3 step n d v3 H hMax1 kFuel kept v3 0 prodVal
  | q :: qs, prodVal, kept =>
    if Nat.blt hMax1 prodVal then true
    else if checkSubs step n d v3 H hMax1 kFuel qs prodVal (q :: kept) then
      checkSubs step n d v3 H hMax1 kFuel qs (prodVal * q) kept
    else false

/-- Executable Graham DFS checker (100% pure Bool + structural recursion for fast kernel reduction). -/
private def checkGraham : ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, num, den, v3, tops, H =>
    let g := fastGcd 60 num den
    let n := num / g
    let d := den / g
    if Nat.ble (tgtNum * d) (tgtDen * n) then true
    else if Nat.ble (loNum * d) (loDen * n) then false
    else
      let m := tops.length + v3 + 2
      if Nat.blt (n * (H + 1) ^ m * loDen) (loNum * d * (H - 1) ^ m) then true
      else
        let diff := loNum * d - n * loDen
        let hRaw := (2 * m * loNum * d) / diff + 2
        let hMin := 2 * m + 2
        let hMax := if Nat.ble hRaw hMin then hMin else hRaw
        let hMax1 := hMax + 1
        if Nat.ble lim38 hMax1 then false
        else checkSubs (checkGraham fuel) n d v3 H hMax1 38 tops 1 []

private theorem kernel_check_ok :
    checkGraham 40 96 65 3 [5, 13] 17 = true := by
  decide +kernel

/-! ### Mathematical Soundness of the Envelope and Search -/

private def isMersenne (p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ p + 1 → q = 2

private lemma mersenne_pow2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : isMersenne p) :
    ∃ k : ℕ, 2 ≤ k ∧ p + 1 = 2 ^ k := by
  have hpos : p + 1 ≠ 0 := by omega
  have h2dvd : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  have hsupp : (p + 1).factorization.support = {2} := by
    apply Finset.Subset.antisymm
    · intro q hq
      rw [Nat.support_factorization] at hq
      rw [Finset.mem_singleton]
      exact hm q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    · rw [Finset.singleton_subset_iff, Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos⟩
  have hrec := Nat.factorization_prod_pow_eq_self hpos
  rw [Finsupp.prod, hsupp, Finset.prod_singleton] at hrec
  refine ⟨(p + 1).factorization 2, ?_, hrec.symm⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_contra hlt
  have hle1 : (p + 1).factorization 2 ≤ 1 := by omega
  have hpow : 2 ^ (p + 1).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
  omega

private lemma ratio_nonneg {a : ℕ} (ha : 2 ≤ a) :
    (0 : ℚ) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have haQ : (2 : ℚ) ≤ a := by exact_mod_cast ha
  exact div_nonneg (by linarith) (by linarith)

private lemma mersenne_ratio_nonneg {a : ℕ} (ha : 4 ≤ a) :
    (0 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 2) := by
  have haQ : (4 : ℚ) ≤ a := by exact_mod_cast ha
  exact div_nonneg (by linarith) (by linarith)

private lemma ratio_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have haQ : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma mersenne_ratio_anti {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    (b : ℚ) / ((b : ℚ) - 2) ≤ (a : ℚ) / ((a : ℚ) - 2) := by
  have haQ : (4 : ℚ) ≤ a := by exact_mod_cast ha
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

/-- Core 25-line inductive Graham envelope bound. -/
private theorem rem_prod_le :
    ∀ n : ℕ, ∀ (rem tops : Finset ℕ) (H M v3 : ℕ),
      rem.card = n →
      5 ≤ H → 4 ≤ M →
      (∀ p ∈ rem, p.Prime ∧ H ≤ p) →
      (∀ q ∈ tops, 2 ≤ q) →
      Disjoint tops rem →
      (∀ p ∈ rem, isMersenne p → M ≤ p + 1) →
      (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 →
      (∀ p ∈ rem, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p + 1 → q ∈ tops ∨ q ∈ rem) →
      (∀ q : ℕ, q.Prime → 3 < q → (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
      (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
        ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 *
        (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 *
        (∏ q ∈ tops, (((max H (2 * q - 1) : ℕ) : ℚ) + 1) / (((max H (2 * q - 1) : ℕ) : ℚ) - 1)) := by
  intro n
  induction n with
  | zero =>
    intro rem tops H M v3 hcard hH hM _ _ _ _ _ _ _
    have hrem : rem = ∅ := Finset.card_eq_zero.mp hcard
    subst hrem
    rw [Finset.prod_empty]
    have h1 : (1 : ℚ) ≤ ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 := by
      have hMQ : (4 : ℚ) ≤ M := by exact_mod_cast hM
      have : (1 : ℚ) ≤ (M : ℚ) / ((M : ℚ) - 2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      exact one_le_pow₀ this
    have h2 : (1 : ℚ) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 := by
      have hHQ : (5 : ℚ) ≤ H := by exact_mod_cast hH
      have : (1 : ℚ) ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      exact one_le_pow₀ this
    have h3 : (1 : ℚ) ≤ ∏ q ∈ tops, (((max H (2 * q - 1) : ℕ) : ℚ) + 1) / (((max H (2 * q - 1) : ℕ) : ℚ) - 1) := by
      apply Finset.one_le_prod
      intro q _
      have hu : (5 : ℚ) ≤ (max H (2 * q - 1) : ℕ) := by exact_mod_cast le_trans hH (le_max_left _ _)
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  | succ n ih =>
    intro rem tops H M v3 hcard hH hM hrem htops hdisj hMers hv3 hclosed huniq
    have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
    set p := rem.min' hne
    have hp_mem : p ∈ rem := Finset.min'_mem rem hne
    have hpp : p.Prime := (hrem p hp_mem).1
    have hpH : H ≤ p := (hrem p hp_mem).2
    have hp5 : 5 ≤ p := le_trans hH hpH
    set rem' := rem.erase p
    have hcard' : rem'.card = n := by
      rw [Finset.card_erase_of_mem hp_mem, hcard]; rfl
    have hrem' : ∀ r ∈ rem', r.Prime ∧ p ≤ r := by
      intro r hr
      have hr_mem := Finset.mem_of_mem_erase hr
      exact ⟨(hrem r hr_mem).1, Finset.min'_le rem r hr_mem⟩
    have hp_lt_rem' : ∀ r ∈ rem', p < r := by
      intro r hr
      have hne_rp : r ≠ p := (Finset.mem_erase.mp hr).1
      have hle := Finset.min'_le rem r (Finset.mem_of_mem_erase hr)
      omega
    have huniq' : ∀ q : ℕ, q.Prime → 3 < q → (∑ r ∈ rem', (r + 1).factorization q) ≤ 1 := by
      intro q hq hq3
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p rem)
        (fun _ _ _ => Nat.zero_le _)) (huniq q hq hq3)
    have hp_dvd_tops : ∀ q : ℕ, q.Prime → 3 < q → q ∣ p + 1 → q ∈ tops := by
      intro q hq hq3 hqp
      rcases hclosed p hp_mem q hq hq3 hqp with hqt | hqr
      · exact hqt
      · have hle := Finset.min'_le rem q hqr
        have h2q : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega) (two_mul_dvd_succ hpp (by omega) hq (by omega) hqp)
        omega
    -- Split by whether p + 1 has a prime factor > 3, or 3 | p + 1, or p is Mersenne
    have hprod_split :
        (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) =
          (((p : ℚ) + 1) / (p : ℚ)) * (∏ r ∈ rem', (((r : ℚ) + 1) / (r : ℚ))) :=
      (Finset.mul_prod_erase rem (fun r => ((r : ℚ) + 1) / (r : ℚ)) hp_mem).symm
    have hchain_cancel :
        (((p : ℚ) + 1) / (p : ℚ)) *
          ((((max p (2 * p - 1) : ℕ) : ℚ) + 1) / (((max p (2 * p - 1) : ℕ) : ℚ) - 1)) =
        ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      have hmax : max p (2 * p - 1) = 2 * p - 1 := max_eq_right (by omega)
      rw [hmax]
      have hpQ : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      have hsub : ((2 * p - 1 : ℕ) : ℚ) = 2 * (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have h4 : (2 * (p : ℚ) - 1) + 1 = 2 * (p : ℚ) := by ring
      have h5 : (2 * (p : ℚ) - 1) - 1 = 2 * ((p : ℚ) - 1) := by ring
      rw [hsub, h4, h5]
      have h1 : (p : ℚ) ≠ 0 := by linarith
      have h2 : (p : ℚ) - 1 ≠ 0 := by linarith
      field_simp
    have htop_mono : ∀ S : Finset ℕ,
        (∏ q ∈ S, (((max p (2 * q - 1) : ℕ) : ℚ) + 1) / (((max p (2 * q - 1) : ℕ) : ℚ) - 1)) ≤
        (∏ q ∈ S, (((max H (2 * q - 1) : ℕ) : ℚ) + 1) / (((max H (2 * q - 1) : ℕ) : ℚ) - 1)) := by
      intro S
      apply Finset.prod_le_prod
      · intro q _
        exact ratio_nonneg (le_trans (by omega) (le_max_left p _))
      · intro q _
        exact ratio_anti (by omega) (max_le_max_right _ hpH)
    by_cases hgt3 : ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ p + 1
    · -- Case A: p + 1 has a prime factor q > 3, so q ∈ tops!
      obtain ⟨q, hq, hq3, hqp⟩ := hgt3
      have hqt : q ∈ tops := hp_dvd_tops q hq hq3 hqp
      set tops' := insert p (tops.erase q)
      have hp_not_tops' : p ∉ tops.erase q := fun h =>
        (Finset.disjoint_left.mp hdisj) (Finset.mem_of_mem_erase h) hp_mem
      have hdisj' : Disjoint tops' rem' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact (Finset.mem_erase.mp hx2).1 rfl
        · exact (Finset.disjoint_left.mp hdisj) (Finset.mem_of_mem_erase hx1') (Finset.mem_of_mem_erase hx2)
      have hclosed' : ∀ r ∈ rem', ∀ l : ℕ, l.Prime → 3 < l → l ∣ r + 1 → l ∈ tops' ∨ l ∈ rem' := by
        intro r hr l hl hl3 hlr
        have hl_ne_q : l ≠ q := by
          rintro rfl
          have hpair : ({p, r} : Finset ℕ) ⊆ rem := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hp_mem
            · exact Finset.mem_of_mem_erase hr
          have hne_pr : p ≠ r := (Finset.mem_erase.mp hr).1.symm
          have hsum := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _))
            (huniq l hl hl3)
          rw [Finset.sum_pair hne_pr] at hsum
          have hp1 := hl.factorization_pos_of_dvd (by omega) hqp
          have hr1 := hl.factorization_pos_of_dvd (by omega) hlr
          omega
        rcases hclosed r (Finset.mem_of_mem_erase hr) l hl hl3 hlr with hlt | hlr'
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hl_ne_q, hlt⟩))
        · by_cases hlp : l = p
          · subst hlp; exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_erase.mpr ⟨hlp, hlr'⟩)
      have hv3' : (∑ r ∈ rem', (r + 1).factorization 3) ≤ v3 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p rem)
          (fun _ _ _ => Nat.zero_le _)) hv3
      have hih := ih rem' tops' p M v3 hcard' hp5 hM hrem'
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · exact htops x (Finset.mem_of_mem_erase hx'))
        hdisj' (fun r hr hm => hMers r (Finset.mem_of_mem_erase hr) hm) hv3' hclosed' huniq'
      rw [hprod_split]
      rw [Finset.prod_insert hp_not_tops'] at hih
      have hq_split :
          (∏ x ∈ tops, (((max H (2 * x - 1) : ℕ) : ℚ) + 1) / (((max H (2 * x - 1) : ℕ) : ℚ) - 1)) =
            ((((max H (2 * q - 1) : ℕ) : ℚ) + 1) / (((max H (2 * q - 1) : ℕ) : ℚ) - 1)) *
            (∏ x ∈ tops.erase q, (((max H (2 * x - 1) : ℕ) : ℚ) + 1) / (((max H (2 * x - 1) : ℕ) : ℚ) - 1)) :=
        (Finset.mul_prod_erase tops _ hqt).symm
      rw [hq_split]
      have h2q : 2 * q - 1 ≤ p := by
        have := Nat.le_of_dvd (by omega) (two_mul_dvd_succ hpp (by omega) hq (by omega) hqp)
        omega
      have hle_pq : max H (2 * q - 1) ≤ p := max_le hpH h2q
      have hrat_p : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤
          (((max H (2 * q - 1) : ℕ) : ℚ) + 1) / (((max H (2 * q - 1) : ℕ) : ℚ) - 1) :=
        ratio_anti (by omega) hle_pq
      have hv3_mono : (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 :=
        pow_le_pow_left₀ (ratio_nonneg (by omega)) (ratio_anti (by omega) hpH) v3
      have hrest_mono := htop_mono (tops.erase q)
      have hp_pos : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ) := by positivity
      have hM_nn : (0 : ℚ) ≤ ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 := pow_nonneg (mersenne_ratio_nonneg hM) 2
      have hH_nn : (0 : ℚ) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 := pow_nonneg (ratio_nonneg (by omega)) v3
      have hrest_nn : (0 : ℚ) ≤ ∏ x ∈ tops.erase q,
          (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1) :=
        Finset.prod_nonneg (fun x _ => ratio_nonneg (le_trans (by omega) (le_max_left p _)))
      have hmul1 := mul_le_mul_of_nonneg_left hih hp_pos
      have hrearr : (((p : ℚ) + 1) / (p : ℚ)) *
          (((M : ℚ) / ((M : ℚ) - 2)) ^ 2 * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 *
            (((((max p (2 * p - 1) : ℕ) : ℚ) + 1) / (((max p (2 * p - 1) : ℕ) : ℚ) - 1)) *
              ∏ x ∈ tops.erase q, (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1))) =
          ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 *
            ((((p : ℚ) + 1) / ((p : ℚ) - 1)) *
              ∏ x ∈ tops.erase q, (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1)) := by
        rw [← hchain_cancel]; ring
      rw [hrearr] at hmul1
      refine hmul1.trans ?_
      have hprod_le : (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
          (∏ x ∈ tops.erase q, (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1)) ≤
          ((((max H (2 * q - 1) : ℕ) : ℚ) + 1) / (((max H (2 * q - 1) : ℕ) : ℚ) - 1)) *
          (∏ x ∈ tops.erase q, (((max H (2 * x - 1) : ℕ) : ℚ) + 1) / (((max H (2 * x - 1) : ℕ) : ℚ) - 1)) :=
        mul_le_mul hrat_p hrest_mono hrest_nn (ratio_nonneg (le_trans (by omega) (le_max_left H _)))
      have hpref_le : ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 ≤
          ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 * (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 :=
        mul_le_mul_of_nonneg_left hv3_mono hM_nn
      have hA_nn : (0 : ℚ) ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
          (∏ x ∈ tops.erase q, (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1)) :=
        mul_nonneg (ratio_nonneg (by omega)) hrest_nn
      exact mul_le_mul hpref_le hprod_le hA_nn (mul_nonneg hM_nn hH_nn)
    · -- No prime factor > 3 divides p + 1! Split by 3 | p + 1 vs Mersenne!
      set tops' := insert p tops
      have hp_not_tops : p ∉ tops := fun h => (Finset.disjoint_left.mp hdisj) h hp_mem
      have hdisj' : Disjoint tops' rem' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact (Finset.mem_erase.mp hx2).1 rfl
        · exact (Finset.disjoint_left.mp hdisj) hx1' (Finset.mem_of_mem_erase hx2)
      have hclosed' : ∀ r ∈ rem', ∀ l : ℕ, l.Prime → 3 < l → l ∣ r + 1 → l ∈ tops' ∨ l ∈ rem' := by
        intro r hr l hl hl3 hlr
        rcases hclosed r (Finset.mem_of_mem_erase hr) l hl hl3 hlr with hlt | hlr'
        · exact Or.inl (Finset.mem_insert_of_mem hlt)
        · by_cases hlp : l = p
          · subst hlp; exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_erase.mpr ⟨hlp, hlr'⟩)
      have htops' : ∀ x ∈ tops', 2 ≤ x := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · omega
        · exact htops x hx'
      by_cases h3p : 3 ∣ p + 1
      · -- Case B: 3 | p + 1, decrement v3!
        have hv3_pos : 1 ≤ v3 := by
          have hp3 := Nat.prime_three.factorization_pos_of_dvd (by omega) h3p
          have hle := Finset.single_le_sum (f := fun r => (r + 1).factorization 3)
            (fun _ _ => Nat.zero_le _) hp_mem
          omega
        have hv3' : (∑ r ∈ rem', (r + 1).factorization 3) ≤ v3 - 1 := by
          have hsum_eq : (∑ r ∈ rem, (r + 1).factorization 3) =
              (p + 1).factorization 3 + ∑ r ∈ rem', (r + 1).factorization 3 :=
            (Finset.add_sum_erase rem _ hp_mem).symm
          have hp3 := Nat.prime_three.factorization_pos_of_dvd (by omega) h3p
          omega
        have hih := ih rem' tops' p M (v3 - 1) hcard' hp5 hM hrem' htops' hdisj'
          (fun r hr hm => hMers r (Finset.mem_of_mem_erase hr) hm) hv3' hclosed' huniq'
        rw [hprod_split]
        rw [Finset.prod_insert hp_not_tops] at hih
        have hmul1 := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ))
        have hrearr : (((p : ℚ) + 1) / (p : ℚ)) *
            (((M : ℚ) / ((M : ℚ) - 2)) ^ 2 * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ (v3 - 1) *
              (((((max p (2 * p - 1) : ℕ) : ℚ) + 1) / (((max p (2 * p - 1) : ℕ) : ℚ) - 1)) *
                ∏ x ∈ tops, (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1))) =
            ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 *
              (∏ x ∈ tops, (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1)) := by
          have hv3_eq : v3 = (v3 - 1) + 1 := by omega
          conv_rhs => rw [hv3_eq, pow_succ]
          rw [← hchain_cancel]; ring
        rw [hrearr] at hmul1
        refine hmul1.trans ?_
        have hM_nn : (0 : ℚ) ≤ ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 := pow_nonneg (mersenne_ratio_nonneg hM) 2
        have hH_nn : (0 : ℚ) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 := pow_nonneg (ratio_nonneg (by omega)) v3
        have hv3_mono : (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 :=
          pow_le_pow_left₀ (ratio_nonneg (by omega)) (ratio_anti (by omega) hpH) v3
        have hrest_nn : (0 : ℚ) ≤ ∏ x ∈ tops,
            (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1) :=
          Finset.prod_nonneg (fun x _ => ratio_nonneg (le_trans (by omega) (le_max_left p _)))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv3_mono hM_nn) (htop_mono tops) hrest_nn
          (mul_nonneg hM_nn hH_nn)
      · -- Case C: p is Mersenne! p + 1 = 2^k, and every Mersenne r ∈ rem' has r + 1 ≥ 2 * (p + 1)!
        have hp_mers : isMersenne p := by
          intro q hq hqp
          by_contra hq2
          have hq3 : q ≠ 3 := fun h => h3p (h ▸ hqp)
          have hqgt3 : 3 < q := by have := hq.two_le; omega
          exact hgt3 ⟨q, hq, hqgt3, hqp⟩
        obtain ⟨k, hk2, hpk⟩ := mersenne_pow2 hpp (by omega) hp_mers
        have hM_le : M ≤ p + 1 := hMers p hp_mem hp_mers
        set M' := 2 * (p + 1)
        have hM'_ge : 4 ≤ M' := by omega
        have hMers' : ∀ r ∈ rem', isMersenne r → M' ≤ r + 1 := by
          intro r hr hrm
          obtain ⟨j, _, hrj⟩ := mersenne_pow2 (hrem' r hr).1 (by have := (hrem' r hr).2; omega) hrm
          have hlt := hp_lt_rem' r hr
          have hkj : k < j := by
            by_contra hle
            have : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ'] at hpow
          omega
        have hv3' : (∑ r ∈ rem', (r + 1).factorization 3) ≤ v3 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p rem)
            (fun _ _ _ => Nat.zero_le _)) hv3
        have hih := ih rem' tops' p M' v3 hcard' hp5 hM'_ge hrem' htops' hdisj' hMers' hv3' hclosed' huniq'
        rw [hprod_split]
        rw [Finset.prod_insert hp_not_tops] at hih
        have hmul1 := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ))
        have hrearr : (((p : ℚ) + 1) / (p : ℚ)) *
            (((M' : ℚ) / ((M' : ℚ) - 2)) ^ 2 * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 *
              (((((max p (2 * p - 1) : ℕ) : ℚ) + 1) / (((max p (2 * p - 1) : ℕ) : ℚ) - 1)) *
                ∏ x ∈ tops, (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1))) =
            ((((p : ℚ) + 1) / ((p : ℚ) - 1)) * ((M' : ℚ) / ((M' : ℚ) - 2)) ^ 2) *
              (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 *
              (∏ x ∈ tops, (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1)) := by
          rw [← hchain_cancel]; ring
        rw [hrearr] at hmul1
        refine hmul1.trans ?_
        have hmers_step :
            (((p : ℚ) + 1) / ((p : ℚ) - 1)) * ((M' : ℚ) / ((M' : ℚ) - 2)) ^ 2 ≤
              ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 := by
          have hpQ : (5 : ℚ) ≤ p := by exact_mod_cast hp5
          have hM'Q : (M' : ℚ) = 2 * ((p : ℚ) + 1) := by
            simp only [M', Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
          have hM'_simp : (M' : ℚ) / ((M' : ℚ) - 2) = ((p : ℚ) + 1) / (p : ℚ) := by
            rw [hM'Q]
            have h3 : 2 * ((p : ℚ) + 1) - 2 = 2 * (p : ℚ) := by ring
            rw [h3]
            have h2 : (p : ℚ) ≠ 0 := by linarith
            field_simp
          have hsq : (((p : ℚ) + 1) / ((p : ℚ) - 1)) * (((p : ℚ) + 1) / (p : ℚ)) ^ 2 ≤
              (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ 2 := by
            rw [sq, sq]
            have h1 : (((p : ℚ) + 1) / (p : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) ≤
                ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by linarith)]
              nlinarith
            exact mul_le_mul_of_nonneg_left h1 (ratio_nonneg (by omega))
          have hmono : (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ 2 ≤ ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 := by
            have heq : ((p : ℚ) + 1) / ((p : ℚ) - 1) = ((p + 1 : ℕ) : ℚ) / (((p + 1 : ℕ) : ℚ) - 2) := by
              push_cast; ring_nf
            rw [heq]
            exact pow_le_pow_left₀ (mersenne_ratio_nonneg (by omega)) (mersenne_ratio_anti hM hM_le) 2
          rw [hM'_simp]
          exact hsq.trans hmono
        have hM_nn : (0 : ℚ) ≤ ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 := pow_nonneg (mersenne_ratio_nonneg hM) 2
        have hH_nn : (0 : ℚ) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 := pow_nonneg (ratio_nonneg (by omega)) v3
        have hv3_mono : (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 :=
          pow_le_pow_left₀ (ratio_nonneg (by omega)) (ratio_anti (by omega) hpH) v3
        have hpref_le :
            ((((p : ℚ) + 1) / ((p : ℚ) - 1)) * ((M' : ℚ) / ((M' : ℚ) - 2)) ^ 2) *
              (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ v3 ≤
            ((M : ℚ) / ((M : ℚ) - 2)) ^ 2 * (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 :=
          mul_le_mul hmers_step hv3_mono (pow_nonneg (ratio_nonneg (by omega)) v3) hM_nn
        have hrest_nn : (0 : ℚ) ≤ ∏ x ∈ tops,
            (((max p (2 * x - 1) : ℕ) : ℚ) + 1) / (((max p (2 * x - 1) : ℕ) : ℚ) - 1) :=
          Finset.prod_nonneg (fun x _ => ratio_nonneg (le_trans (by omega) (le_max_left p _)))
        exact mul_le_mul hpref_le (htop_mono tops) hrest_nn (mul_nonneg hM_nn hH_nn)

/-- Uniform corollary: `∏_{p ∈ rem} (p+1)/p ≤ ((H+1)/(H-1))^(tops.card + v3 + 2)`. -/
private theorem rem_prod_le_uniform {rem tops : Finset ℕ} {H v3 : ℕ}
    (hH : 5 ≤ H)
    (hrem : ∀ p ∈ rem, p.Prime ∧ H ≤ p)
    (htops : ∀ q ∈ tops, 2 ≤ q)
    (hdisj : Disjoint tops rem)
    (hv3 : (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3)
    (hclosed : ∀ p ∈ rem, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p + 1 → q ∈ tops ∨ q ∈ rem)
    (huniq : ∀ q : ℕ, q.Prime → 3 < q → (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ (tops.card + v3 + 2) := by
  have h1 := rem_prod_le rem.card rem tops H (H + 1) v3 rfl hH (by omega) hrem htops hdisj
    (fun p hp _ => by have := (hrem p hp).2; omega) hv3 hclosed huniq
  have hM : (((H + 1 : ℕ) : ℚ) / (((H + 1 : ℕ) : ℚ) - 2)) = ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
    push_cast; ring_nf
  have htops_le :
      (∏ q ∈ tops, (((max H (2 * q - 1) : ℕ) : ℚ) + 1) / (((max H (2 * q - 1) : ℕ) : ℚ) - 1)) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.card := by
    calc (∏ q ∈ tops, (((max H (2 * q - 1) : ℕ) : ℚ) + 1) / (((max H (2 * q - 1) : ℕ) : ℚ) - 1))
        ≤ ∏ _q ∈ tops, (((H : ℚ) + 1) / ((H : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro q _
            exact ratio_nonneg (le_trans (by omega) (le_max_left H _))
          · intro q _
            exact ratio_anti (by omega) (le_max_left _ _)
      _ = (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.card := Finset.prod_const _
  rw [hM] at h1
  have hnn : (0 : ℚ) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 * (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 :=
    mul_nonneg (pow_nonneg (ratio_nonneg (by omega)) 2) (pow_nonneg (ratio_nonneg (by omega)) v3)
  calc (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)))
      ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 * (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 *
          (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.card :=
        h1.trans (mul_le_mul_of_nonneg_left htops_le hnn)
    _ = (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ (tops.card + v3 + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega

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
      have hk' : 2 * k ≤ u := by omega
      have hih := ih hk'
      have h1 : 0 ≤ 1 - 2 / (u : ℚ) := by
        have : (2 : ℚ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
        rw [sub_nonneg, div_le_one hu0]; exact this
      have h2 : (1 - 2 / (u : ℚ)) * (1 - 2 * (k : ℚ) / (u : ℚ)) ≤ (1 - 2 / (u : ℚ)) ^ (k + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left hih h1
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

private lemma checkPow2_sound {step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool} {n d v3Next H hMax1 : ℕ} {kept : List ℕ} :
    ∀ kf val2 : ℕ,
      checkPow2 step n d v3Next H hMax1 kept kf val2 = true →
      ∀ k : ℕ, k < kf → val2 * 2 ^ k ≤ hMax1 →
        let p := val2 * 2 ^ k - 1
        H ≤ p → isBanned p = false → notPrimeFast p = false →
        step (n * (p + 1)) (d * p) v3Next (p :: kept) (p + 1) = true := by
  intro kf
  induction kf with
  | zero => intro _ _ k hk; omega
  | succ kf ih =>
    intro val2 hchk k hk hle p hpH hban hpr
    unfold checkPow2 at hchk
    have hng : Nat.blt hMax1 val2 = false :=
      blt_false_of_le (le_trans (Nat.le_mul_of_pos_right val2 (pow_pos (by decide) k)) hle)
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hchk
    cases k with
    | zero =>
      dsimp only [p] at hpH hban hpr ⊢
      simp only [pow_zero, mul_one] at hle hpH hban hpr ⊢
      have hlt : Nat.blt (val2 - 1) H = false := blt_false_of_le hpH
      have hcond : (Nat.blt (val2 - 1) H || isBanned (val2 - 1) || notPrimeFast (val2 - 1)) = false := by
        simp [hlt, hban, hpr]
      rw [hcond] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hsub : step (n * (val2 - 1 + 1)) (d * (val2 - 1)) v3Next ((val2 - 1) :: kept) (val2 - 1 + 1) = true
      · exact hsub
      · simp [hsub] at hchk
    | succ k' =>
      have hrest : checkPow2 step n d v3Next H hMax1 kept kf (val2 * 2) = true := by
        split_ifs at hchk <;> first | exact hchk | exact absurd hchk Bool.false_ne_true
      have heq : val2 * 2 * 2 ^ k' = val2 * 2 ^ (k' + 1) := by rw [pow_succ']; ring
      have hle' : val2 * 2 * 2 ^ k' ≤ hMax1 := by rwa [heq]
      have hres := ih (val2 * 2) hrest k' (by omega) hle'
      dsimp only at hres
      rw [heq] at hres
      exact hres hpH hban hpr

private lemma checkPow3_sound {step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool} {n d v3 H hMax1 kFuel : ℕ} {kept : List ℕ} :
    ∀ rem j val3 : ℕ,
      checkPow3 step n d v3 H hMax1 kFuel kept rem j val3 = true →
      ∀ t : ℕ, t ≤ rem → val3 * 3 ^ t ≤ hMax1 →
        checkPow2 step n d (v3 - (j + t)) H hMax1 kept kFuel (val3 * 3 ^ t * 2) = true := by
  intro rem
  induction rem with
  | zero =>
    intro j val3 hchk t ht hle
    have ht0 : t = 0 := by omega
    subst ht0
    unfold checkPow3 at hchk
    have hng : Nat.blt hMax1 val3 = false := blt_false_of_le (by simpa using hle)
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hchk
    simpa using hchk
  | succ rem ih =>
    intro j val3 hchk t ht hle
    unfold checkPow3 at hchk
    have hng : Nat.blt hMax1 val3 = false :=
      blt_false_of_le (le_trans (Nat.le_mul_of_pos_right val3 (pow_pos (by decide) t)) hle)
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hchk
    cases t with
    | zero =>
      simp only [pow_zero, mul_one, add_zero]
      split_ifs at hchk with h2
      · exact h2
    | succ t' =>
      have hrec : checkPow3 step n d v3 H hMax1 kFuel kept rem (j + 1) (val3 * 3) = true := by
        split_ifs at hchk
        · exact hchk
      have heq : val3 * 3 * 3 ^ t' = val3 * 3 ^ (t' + 1) := by rw [pow_succ']; ring
      have hj : j + 1 + t' = j + (t' + 1) := by omega
      have hres := ih (j + 1) (val3 * 3) hrec t' (by omega) (by rwa [heq])
      rwa [heq, hj] at hres

private lemma list_prod_pos {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) : 1 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))

private lemma checkSubs_sound {step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool} {n d v3 H hMax1 kFuel : ℕ} :
    ∀ (qs : List ℕ) (prodVal : ℕ) (kept : List ℕ),
      (∀ x ∈ qs, 1 ≤ x) →
      qs.Nodup → kept.Nodup → (∀ x ∈ qs, x ∉ kept) →
      checkSubs step n d v3 H hMax1 kFuel qs prodVal kept = true →
      ∀ (sub : List ℕ), sub.Sublist qs → prodVal * sub.prod ≤ hMax1 →
        ∃ kept' : List ℕ,
          kept'.Nodup ∧
          (∀ x, x ∈ kept' ↔ x ∈ kept ∨ (x ∈ qs ∧ x ∉ sub)) ∧
          checkPow3 step n d v3 H hMax1 kFuel kept' v3 0 (prodVal * sub.prod) = true := by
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
    have hleft : checkSubs step n d v3 H hMax1 kFuel qs prodVal (q :: kept) = true := by
      split_ifs at hchk with h1
      · exact h1
    have hright : checkSubs step n d v3 H hMax1 kFuel qs (prodVal * q) kept = true := by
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
private lemma checkGraham_sound :
    ∀ fuel : ℕ, ∀ (num den v3 H : ℕ) (tops : List ℕ) (rem : Finset ℕ),
      0 < num → 0 < den → 5 ≤ H →
      tops.Nodup → (∀ q ∈ tops, q.Prime ∧ 3 < q) →
      (∀ q ∈ tops, q ∉ rem) →
      (∀ p ∈ rem, p.Prime ∧ H ≤ p ∧ isBanned p = false) →
      (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 →
      (∀ p ∈ rem, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p + 1 → q ∈ tops ∨ q ∈ rem) →
      (∀ q : ℕ, q.Prime → 3 < q → (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
      (loNum : ℚ) / (loDen : ℚ) ≤ ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) →
      ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) < (tgtNum : ℚ) / (tgtDen : ℚ) →
      checkGraham fuel num den v3 tops H = true →
      False := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchk
    simp [checkGraham] at hchk
  | succ fuel ih =>
    intro num den v3 H tops rem hnum hden hH htopnd htop2 htopdisj hrem hv3 hclosed huniq hlo hhi hchk
    unfold checkGraham at hchk
    set g := fastGcd 60 num den
    set n := num / g
    set d := den / g
    set m := tops.length + v3 + 2
    set diff := loNum * d - n * loDen
    set hRaw := (2 * m * loNum * d) / diff + 2
    set hMin := 2 * m + 2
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
    change (if Nat.ble (tgtNum * d) (tgtDen * n) then true
      else if Nat.ble (loNum * d) (loDen * n) then false
      else if Nat.blt (n * (H + 1) ^ m * loDen) (loNum * d * (H - 1) ^ m) then true
      else if Nat.ble lim38 (hMax + 1) then false
      else checkSubs (checkGraham fuel) n d v3 H (hMax + 1) 38 tops 1 []) = true at hchk
    obtain ⟨hgpos, hgn, hgd⟩ := fastGcd_spec 60 num den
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
    -- Branch 1: cur >= target contradicts hhi!
    have hnot_hi : ¬ tgtDen * n ≥ tgtNum * d := by
      intro hge
      have hgeQ : (tgtNum : ℚ) / (tgtDen : ℚ) ≤ (n : ℚ) / (d : ℚ) := by
        rw [div_le_div_iff₀ (by decide : (0 : ℚ) < tgtDen) (by exact_mod_cast hd_pos)]
        have : ((tgtNum * d : ℕ) : ℚ) ≤ ((tgtDen * n : ℕ) : ℚ) := by exact_mod_cast hge
        simp only [Nat.cast_mul] at this
        linarith
      have hcur_le : (n : ℚ) / (d : ℚ) ≤ ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) :=
        le_mul_of_one_le_right (by positivity) hrem_prod_ge1
      linarith
    have hble_hi : Nat.ble (tgtNum * d) (tgtDen * n) = false :=
      ble_false_of_lt (Nat.lt_of_not_ge hnot_hi)
    -- Branch 2: cur >= lo returns false in checkGraham!
    have hnot_lo : ¬ loDen * n ≥ loNum * d := by
      intro hge
      have hble_lo : Nat.ble (loNum * d) (loDen * n) = true := Nat.ble_eq.mpr hge
      simp only [hble_hi, hble_lo, Bool.false_eq_true, ↓reduceIte] at hchk
    have hble_lo : Nat.ble (loNum * d) (loDen * n) = false :=
      ble_false_of_lt (Nat.lt_of_not_ge hnot_lo)
    simp only [hble_hi, hble_lo, Bool.false_eq_true, ↓reduceIte] at hchk
    have htops_fin_card : tops.toFinset.card = tops.length := List.toFinset_card_of_nodup htopnd
    have hdisj_fin : Disjoint tops.toFinset rem := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact htopdisj q (List.mem_toFinset.mp hq1) hq2
    have henv : (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ m := by
      have h1 := rem_prod_le_uniform hH
        (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1⟩)
        (fun q hq => by have := (htop2 q (List.mem_toFinset.mp hq)).2; omega)
        hdisj_fin hv3
        (fun p hp q hq hq3 hd => by
          rcases hclosed p hp q hq hq3 hd with ht | hr
          · exact Or.inl (List.mem_toFinset.mpr ht)
          · exact Or.inr hr)
        huniq
      simpa only [htops_fin_card, m] using h1
    -- Branch 3: envelope prunes!
    have hnot_prune : ¬ n * (H + 1) ^ m * loDen < loNum * d * (H - 1) ^ m := by
      intro hlt
      have hltQ : ((n : ℚ) / (d : ℚ)) * (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ m < (loNum : ℚ) / (loDen : ℚ) := by
        have hHQ : (5 : ℚ) ≤ H := by exact_mod_cast hH
        have hsub : ((H - 1 : ℕ) : ℚ) = (H : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [div_pow, div_mul_div_comm,
          div_lt_div_iff₀ (mul_pos (by exact_mod_cast hd_pos) (pow_pos (by linarith) m))
            (by decide : (0 : ℚ) < loDen)]
        have hltR : ((n * (H + 1) ^ m * loDen : ℕ) : ℚ) < ((loNum * d * (H - 1) ^ m : ℕ) : ℚ) := by
          exact_mod_cast hlt
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, hsub] at hltR
        linarith
      have hmul := mul_le_mul_of_nonneg_left henv (by positivity : (0 : ℚ) ≤ (n : ℚ) / (d : ℚ))
      linarith
    have hblt_prune : Nat.blt (n * (H + 1) ^ m * loDen) (loNum * d * (H - 1) ^ m) = false :=
      Bool.eq_false_iff.mpr (fun h => hnot_prune (Nat.blt_eq.mp h))
    simp only [hblt_prune, Bool.false_eq_true, ↓reduceIte] at hchk
    have hhMax_lt : ¬ lim38 ≤ hMax + 1 := by
      intro hge
      have hble_lim : Nat.ble lim38 (hMax + 1) = true := Nat.ble_eq.mpr hge
      simp only [hble_lim, ↓reduceIte] at hchk
      exact Bool.false_ne_true hchk
    have hble_lim : Nat.ble lim38 (hMax + 1) = false :=
      Bool.eq_false_iff.mpr (fun h => hhMax_lt (Nat.ble_eq.mp h))
    simp only [hble_lim, Bool.false_eq_true, ↓reduceIte] at hchk
    -- Now rem MUST be nonempty (otherwise cur >= lo, contradicting hnot_lo)!
    have hrem_ne : rem.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      rw [Finset.prod_empty, mul_one, div_le_div_iff₀ (by decide : (0 : ℚ) < loDen) (by exact_mod_cast hd_pos)] at hlo
      have : loNum * d ≤ loDen * n := by
        have h1 : (loNum : ℚ) * (d : ℚ) ≤ (n : ℚ) * (loDen : ℚ) := hlo
        have h2 : ((loNum * d : ℕ) : ℚ) ≤ ((loDen * n : ℕ) : ℚ) := by
          simp only [Nat.cast_mul]; linarith
        exact_mod_cast h2
      exact hnot_lo this
    set p := rem.min' hrem_ne
    have hp_mem : p ∈ rem := Finset.min'_mem rem hrem_ne
    have hpp : p.Prime := (hrem p hp_mem).1
    have hpH : H ≤ p := (hrem p hp_mem).2.1
    have hpBan : isBanned p = false := (hrem p hp_mem).2.2
    have hp5 : 5 ≤ p := le_trans hH hpH
    -- Bound p ≤ hMax!
    have hdiff_pos : 0 < diff := by
      have : n * loDen < loNum * d := by rw [mul_comm]; exact Nat.lt_of_not_ge hnot_lo
      exact Nat.sub_pos_of_lt this
    have hp_le_hMax : p ≤ hMax := by
      by_contra hgt_p
      have hp_ge : hMax + 1 ≤ p := by omega
      have hHmax_ge5 : 5 ≤ hMax := by omega
      have henv_hmax : (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) ≤
          (((hMax : ℚ) + 1) / ((hMax : ℚ) - 1)) ^ m := by
        have h1 := rem_prod_le_uniform hHmax_ge5
          (fun r hr => ⟨(hrem r hr).1, le_trans (by omega : hMax ≤ p) (Finset.min'_le rem r hr)⟩)
          (fun q hq => by have := (htop2 q (List.mem_toFinset.mp hq)).2; omega)
          hdisj_fin hv3
          (fun r hr q hq hq3 hd => by
            rcases hclosed r hr q hq hq3 hd with ht | hrr
            · exact Or.inl (List.mem_toFinset.mpr ht)
            · exact Or.inr hrr)
          huniq
        simpa only [htops_fin_card, m] using h1
      set u := hMax - 1
      have hu_gt : 2 * m < u := by omega
      have hpow_lin := pow_ratio_le_linear hu_gt
      have hu_eq : (((hMax : ℚ) + 1) / ((hMax : ℚ) - 1)) = (((u : ℚ) + 2) / (u : ℚ)) := by
        have : (u : ℚ) = (hMax : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [this]; ring_nf
      rw [hu_eq] at henv_hmax
      have hbound_u : (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) ≤ (u : ℚ) / ((u : ℚ) - 2 * m) :=
        henv_hmax.trans hpow_lin
      have hdiv_gt : 2 * m * loNum * d < diff * u := by
        have h1 : (2 * m * loNum * d) / diff + 1 ≤ u := by omega
        have h2 : (2 * m * loNum * d) < diff * ((2 * m * loNum * d) / diff + 1) := by
          rw [Nat.mul_comm diff, Nat.add_mul, Nat.one_mul]
          exact Nat.lt_div_mul_add hdiff_pos
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left diff h1)
      have hstrict : ((n : ℚ) / (d : ℚ)) * ((u : ℚ) / ((u : ℚ) - 2 * m)) < (loNum : ℚ) / (loDen : ℚ) := by
        have hu_den : (0 : ℚ) < (u : ℚ) - 2 * m :=
          sub_pos.mpr (by exact_mod_cast hu_gt)
        rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by decide : (0 : ℚ) < loDen)]
        have hdivQ : ((2 * m * loNum * d : ℕ) : ℚ) < ((diff * u : ℕ) : ℚ) := by exact_mod_cast hdiv_gt
        have hdiffQ : (diff : ℚ) = (loNum : ℚ) * (d : ℚ) - (n : ℚ) * (loDen : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul]
        simp only [Nat.cast_mul, Nat.cast_ofNat, hdiffQ] at hdivQ
        have hid : ((loNum : ℚ) * (d : ℚ) - (n : ℚ) * (loDen : ℚ)) * (u : ℚ) -
            2 * (m : ℚ) * (loNum : ℚ) * (d : ℚ) =
            (loNum : ℚ) * ((d : ℚ) * ((u : ℚ) - 2 * (m : ℚ))) - (n : ℚ) * (u : ℚ) * (loDen : ℚ) := by ring
        linarith only [hdivQ, hid]
      have hmul := mul_le_mul_of_nonneg_left hbound_u (by positivity : (0 : ℚ) ≤ (n : ℚ) / (d : ℚ))
      linarith
    -- Factor p + 1 = 2^k * 3^j * prod(sub) where sub is a sublist of tops!
    set sub := tops.filter (fun q => decide (q ∣ p + 1))
    have hsub_sublist : sub.Sublist tops := List.filter_sublist
    have hsub_nd : sub.Nodup := htopnd.filter _
    set j := (p + 1).factorization 3
    set k := (p + 1).factorization 2
    have hk_pos : 1 ≤ k := by
      have h2p : 2 ∣ p + 1 := by
        rcases hpp.eq_two_or_odd with hp2 | hodd
        · omega
        · omega
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2p
    have hj_le : j ≤ v3 := by
      have h1 := Finset.single_le_sum (f := fun r => (r + 1).factorization 3)
        (fun _ _ => Nat.zero_le _) hp_mem
      omega
    -- Every prime factor q > 3 of p + 1 lies in tops (hence in sub), with factorization = 1!
    have hp_factor_eq : p + 1 = sub.prod * 3 ^ j * 2 ^ k := by
      have hrec := Nat.prod_factorization_pow_eq_self (show p + 1 ≠ 0 by omega)
      rw [Finsupp.prod, Nat.support_factorization] at hrec
      have hpf_eq : (p + 1).primeFactors \ ({2, 3} : Finset ℕ) = sub.toFinset := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset, sub, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hqpf, hqne⟩
          have hqp := Nat.prime_of_mem_primeFactors hqpf
          have hqd := Nat.dvd_of_mem_primeFactors hqpf
          have hq3 : 3 < q := by have := hqp.two_le; omega
          have hqt : q ∈ tops := by
            rcases hclosed p hp_mem q hqp hq3 hqd with ht | hr
            · exact ht
            · have hle := Finset.min'_le rem q hr
              have h2q := Nat.le_of_dvd (by omega) (two_mul_dvd_succ hpp (by omega) hqp (by omega) hqd)
              omega
          exact ⟨hqt, hqd⟩
        · rintro ⟨hqt, hqd⟩
          have hqp := (htop2 q hqt).1
          have hq3 := (htop2 q hqt).2
          exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩, by omega⟩
      have hdisj23 : Disjoint (({2, 3} : Finset ℕ) ∩ (p + 1).primeFactors) ((p + 1).primeFactors \ ({2, 3} : Finset ℕ)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
      have hunion : (p + 1).primeFactors =
          (({2, 3} : Finset ℕ) ∩ (p + 1).primeFactors) ∪ ((p + 1).primeFactors \ ({2, 3} : Finset ℕ)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [hunion, Finset.prod_union hdisj23, hpf_eq] at hrec
      have h23_prod :
          (∏ q ∈ ({2, 3} : Finset ℕ) ∩ (p + 1).primeFactors, q ^ (p + 1).factorization q) =
            2 ^ k * 3 ^ j := by
        have hsub23 : ({2, 3} : Finset ℕ) ∩ (p + 1).primeFactors ⊆ {2, 3} := Finset.inter_subset_left
        rw [Finset.prod_subset hsub23]
        · rw [Finset.prod_pair (by decide)]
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
          have hqp := (htop2 q hqt).1
          have hq3 := (htop2 q hqt).2
          have hpos := hqp.factorization_pos_of_dvd (by omega) hqd
          have hle1 : (p + 1).factorization q ≤ 1 :=
            le_trans (Finset.single_le_sum (f := fun r => (r + 1).factorization q)
              (fun _ _ => Nat.zero_le _) hp_mem) (huniq q hqp hq3)
          have h1 : (p + 1).factorization q = 1 := by omega
          rw [h1, pow_one]
        rw [heq1, List.prod_toFinset _ hsub_nd]
        simp
      rw [h23_prod, hsub_prod] at hrec
      linarith [hrec]
    -- Apply checkSubs_sound -> checkPow3_sound -> checkPow2_sound!
    have hsub_le : 1 * sub.prod ≤ hMax + 1 := by
      have h1 : sub.prod ≤ p + 1 := by
        rw [hp_factor_eq, mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by decide) j) (pow_pos (by decide) k))
      simp only [one_mul]; omega
    obtain ⟨kept', hkept_nd, hkept_mem, hpow3⟩ := checkSubs_sound tops 1 []
      (fun q hq => by have := (htop2 q hq).2; omega) htopnd List.nodup_nil (by simp)
      hchk sub hsub_sublist hsub_le
    have hval3_le : 1 * sub.prod * 3 ^ j ≤ hMax + 1 := by
      have h1 : sub.prod * 3 ^ j ≤ p + 1 := by
        rw [hp_factor_eq]
        exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) k)
      simp only [one_mul]; omega
    have hpow2 := checkPow3_sound v3 0 (1 * sub.prod) hpow3 j hj_le hval3_le
    simp only [zero_add, one_mul] at hpow2
    have hk_lt_fuel : k - 1 < 38 := by
      have h2k_le : 2 ^ k ≤ hMax + 1 := by
        have hsp : 0 < sub.prod := list_prod_pos (fun x hx => by
          have := (htop2 x (hsub_sublist.subset hx)).2; omega)
        have h3j : 0 < 3 ^ j := pow_pos (by decide) j
        have hle : 2 ^ k ≤ sub.prod * 3 ^ j * 2 ^ k :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hsp h3j)
        omega
      by_contra hge
      have hpow : 2 ^ 38 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hlim : lim38 = 2 ^ 38 := by decide
      omega
    have hval2_eq : sub.prod * 3 ^ j * 2 * 2 ^ (k - 1) = p + 1 := by
      rw [hp_factor_eq, mul_assoc (sub.prod * 3 ^ j) 2 (2 ^ (k - 1)), ← pow_succ']
      congr 2; omega
    have hnext_chk :
        checkGraham fuel (n * (p + 1)) (d * p) (v3 - j) (p :: kept') (p + 1) = true := by
      have hres := checkPow2_sound 38 (sub.prod * 3 ^ j * 2) hpow2
        (k - 1) hk_lt_fuel (by rw [hval2_eq]; omega)
      simp only [hval2_eq, Nat.add_sub_cancel] at hres
      exact hres hpH hpBan (notPrimeFast_false_of_prime hpp (by omega) (by omega))
    -- Apply IH to rem.erase p with tops = p :: kept'!
    set rem' := rem.erase p
    have hp_not_kept' : p ∉ kept' := by
      intro hm
      rcases (hkept_mem p).mp hm with hnil | ⟨hpt, _⟩
      · simp at hnil
      · exact htopdisj p hpt hp_mem
    have hnd_next : (p :: kept').Nodup := List.nodup_cons.mpr ⟨hp_not_kept', hkept_nd⟩
    have htop2_next : ∀ q ∈ p :: kept', q.Prime ∧ 3 < q := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqk
      · exact ⟨hpp, by omega⟩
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
    have hrem_next : ∀ r ∈ rem', r.Prime ∧ p + 1 ≤ r ∧ isBanned r = false := by
      intro r hr
      have hne_rp : r ≠ p := (Finset.mem_erase.mp hr).1
      have hr_mem := Finset.mem_of_mem_erase hr
      have hle := Finset.min'_le rem r hr_mem
      exact ⟨(hrem r hr_mem).1, by omega, (hrem r hr_mem).2.2⟩
    have hv3_next : (∑ r ∈ rem', (r + 1).factorization 3) ≤ v3 - j := by
      have hsum_eq : (∑ r ∈ rem, (r + 1).factorization 3) =
          j + ∑ r ∈ rem', (r + 1).factorization 3 := (Finset.add_sum_erase rem _ hp_mem).symm
      omega
    have hclosed_next : ∀ r ∈ rem', ∀ q : ℕ, q.Prime → 3 < q → q ∣ r + 1 → q ∈ p :: kept' ∨ q ∈ rem' := by
      intro r hr q hq hq3 hqr
      rcases hclosed r (Finset.mem_of_mem_erase hr) q hq hq3 hqr with hqt | hqrem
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
          (huniq q hq hq3)
        rw [Finset.sum_pair hne_pr] at hsum
        have hp1 : 1 ≤ (p + 1).factorization q := hq.factorization_pos_of_dvd (Nat.succ_ne_zero p) hqp
        have hr1 : 1 ≤ (r + 1).factorization q := hq.factorization_pos_of_dvd (Nat.succ_ne_zero r) hqr
        exact absurd (Nat.add_le_add hp1 hr1) (Nat.not_le.mpr (Nat.lt_succ_of_le hsum))
      · by_cases hqp : q = p
        · subst hqp; exact Or.inl (by simp)
        · exact Or.inr (Finset.mem_erase.mpr ⟨hqp, hqrem⟩)
    have huniq_next : ∀ q : ℕ, q.Prime → 3 < q → (∑ r ∈ rem', (r + 1).factorization q) ≤ 1 := by
      intro q hq hq3
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p rem)
        (fun _ _ _ => Nat.zero_le _)) (huniq q hq hq3)
    have hprod_step :
        ((n : ℚ) / (d : ℚ)) * (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) =
          (((n * (p + 1) : ℕ) : ℚ) / ((d * p : ℕ) : ℚ)) * (∏ r ∈ rem', (((r : ℚ) + 1) / (r : ℚ))) := by
      rw [← Finset.mul_prod_erase rem _ hp_mem]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hprod_step] at hlo hhi
    exact ih (n * (p + 1)) (d * p) (v3 - j) (p + 1) (p :: kept') rem'
      (Nat.mul_pos hn_pos (Nat.succ_pos p)) (Nat.mul_pos hd_pos hpp.pos) (Nat.le_succ_of_le hp5)
      hnd_next htop2_next hdisj_next hrem_next hv3_next hclosed_next huniq_next hlo hhi hnext_chk

end OMA.P_R3H3R2H3

open Finset OMA.P_R3H3R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2.H3 := by
  intro a P ha habig hP hE _ ha1 hcore hbelow
  set core : Finset ℕ := insert 13 ({5, 7} : Finset ℕ)
  set rem : Finset ℕ := P \ core
  have h5P : 5 ∈ P := hcore (by decide)
  have h7P : 7 ∈ P := hcore (by decide)
  have h13P : 13 ∈ P := hcore (by decide)
  -- Prime factorization valuation bounds on P from hE
  have hE_ne0 : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) ≠ 0 := by
    have h1 : ∏ p ∈ P, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
    positivity
  have hP_prod_ne0 : ∏ p ∈ P, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hval_q : ∀ q : ℕ, q.Prime → 3 < q →
      (∑ p ∈ P, (p + 1).factorization q) ≤ if q ∈ P then 1 else 0 := by
    intro q hq hq3
    have hv := congrArg (fun x : ℕ => x.factorization q) hE
    rw [Nat.factorization_mul (by positivity : (2 ^ a + 1) * 256 ≠ 0)
      (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)),
      Nat.factorization_mul (by positivity : 2 ^ a + 1 ≠ 0) (by decide : 256 ≠ 0),
      Nat.factorization_mul (by positivity : 2 ^ (a + 1) * 243 ≠ 0) hP_prod_ne0,
      Nat.factorization_mul (by positivity : 2 ^ (a + 1) ≠ 0) (by decide : 243 ≠ 0)] at hv
    simp only [Finsupp.add_apply] at hv
    rw [Nat.factorization_prod (g := fun p => p + 1) (fun p _ => by omega),
      Nat.factorization_prod (g := fun p => p) (fun p hp => (hP p hp).1.ne_zero),
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hv
    have hv2 : (2 ^ (a + 1)).factorization q = 0 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by omega)]
    have hv243 : (243 : ℕ).factorization q = 0 := by
      rw [show (243 : ℕ) = 3 ^ 5 by decide, Nat.prime_three.factorization_pow,
        Finsupp.single_eq_of_ne (by omega)]
    have hvP : (∑ p ∈ P, p.factorization q) = if q ∈ P then 1 else 0 := by
      have hterm : ∀ p ∈ P, p.factorization q = if p = q then 1 else 0 := by
        intro p hp
        by_cases hpq : p = q
        · subst hpq; simp [hq.factorization_self]
        · simp [hpq, (hP p hp).1.factorization, Finsupp.single_eq_of_ne (Ne.symm hpq)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [hv2, hv243, hvP] at hv
    omega
  -- v_3 budget: ∑_{p ∈ P} v_3(p+1) ≤ 4, and 5+1 uses one 3, so ∑_{p ∈ rem} v_3(p+1) ≤ 3!
  have hv3_rem : (∑ p ∈ rem, (p + 1).factorization 3) ≤ 3 := by
    have hv := congrArg (fun x : ℕ => x.factorization 3) hE
    rw [Nat.factorization_mul (by positivity : (2 ^ a + 1) * 256 ≠ 0)
      (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)),
      Nat.factorization_mul (by positivity : 2 ^ a + 1 ≠ 0) (by decide : 256 ≠ 0),
      Nat.factorization_mul (by positivity : 2 ^ (a + 1) * 243 ≠ 0) hP_prod_ne0,
      Nat.factorization_mul (by positivity : 2 ^ (a + 1) ≠ 0) (by decide : 243 ≠ 0)] at hv
    simp only [Finsupp.add_apply] at hv
    rw [Nat.factorization_prod (g := fun p => p + 1) (fun p _ => by omega),
      Nat.factorization_prod (g := fun p => p) (fun p hp => (hP p hp).1.ne_zero),
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hv
    have hv2 : (2 ^ (a + 1)).factorization 3 = 0 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by decide)]
    have hv243 : (243 : ℕ).factorization 3 = 5 := by
      rw [show (243 : ℕ) = 3 ^ 5 by decide, Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
    have hvP3 : (∑ p ∈ P, p.factorization 3) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp3 : p ≠ 3 := by have := (hP p hp).2.1; omega
      rw [(hP p hp).1.factorization, Finsupp.single_eq_of_ne (Ne.symm hp3)]
    have h3_dvd_pow : 3 ∣ 2 ^ a + 1 := by
      have ha_odd : a % 2 = 1 := by omega
      have hmod : (2 ^ a) % 3 = 2 := by
        have ha_eq : a = 2 * (a / 2) + 1 := by omega
        rw [ha_eq, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
        norm_num
      omega
    have hv3_pow : 1 ≤ (2 ^ a + 1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by positivity) h3_dvd_pow
    have h5_val : (5 + 1).factorization 3 = 1 := by
      change (6 : ℕ).factorization 3 = 1
      rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_self,
        Finsupp.single_eq_of_ne (by decide), zero_add]
    have hsplit_sum : (∑ p ∈ P, (p + 1).factorization 3) =
        (∑ p ∈ core, (p + 1).factorization 3) + ∑ p ∈ rem, (p + 1).factorization 3 := by
      rw [← Finset.sum_sdiff hcore, add_comm]
    have h5_le_core : 1 ≤ ∑ p ∈ core, (p + 1).factorization 3 := by
      have := Finset.single_le_sum (f := fun p => (p + 1).factorization 3)
        (fun _ _ => Nat.zero_le _) (show 5 ∈ core by decide)
      omega
    rw [hv2, hv243, hvP3, hsplit_sum] at hv
    omega
  -- Closure into [5, 13] ∪ rem (7 is already used by 13 + 1 = 14!)
  have hclosed_rem : ∀ p ∈ rem, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p + 1 → q ∈ ([5, 13] : List ℕ) ∨ q ∈ rem := by
    intro p hp q hq hq3 hqp
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have hqP : q ∈ P := by
      by_contra hnq
      have hle := hval_q q hq hq3
      rw [if_neg hnq] at hle
      have hpos := hq.factorization_pos_of_dvd (by omega) hqp
      have hs := Finset.single_le_sum (f := fun r => (r + 1).factorization q)
        (fun _ _ => Nat.zero_le _) hpP
      omega
    by_cases hqc : q ∈ core
    · left
      have hq_ne7 : q ≠ 7 := by
        rintro rfl
        have hne_p13 : p ≠ 13 := fun h => (Finset.mem_sdiff.mp hp).2 (by subst h; decide)
        have hpair : ({p, 13} : Finset ℕ) ⊆ P := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := hval_q 7 (by decide) (by decide)
        rw [if_pos h7P] at hle
        have hsum := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _)) hle
        rw [Finset.sum_pair hne_p13] at hsum
        have hp1 := (show Nat.Prime 7 by decide).factorization_pos_of_dvd (by omega) hqp
        have h13_1 := (show Nat.Prime 7 by decide).factorization_pos_of_dvd (by decide) (by decide : 7 ∣ 13 + 1)
        omega
      have : q = 5 ∨ q = 7 ∨ q = 13 := by
        simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqc; tauto
      rcases this with rfl | rfl | rfl
      · simp
      · exact absurd rfl hq_ne7
      · simp
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hqP, hqc⟩)
  have huniq_rem : ∀ q : ℕ, q.Prime → 3 < q → (∑ p ∈ rem, (p + 1).factorization q) ≤ 1 := by
    intro q hq hq3
    have h1 : (∑ p ∈ rem, (p + 1).factorization q) ≤ ∑ p ∈ P, (p + 1).factorization q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := P) (t := core)) (fun _ _ _ => Nat.zero_le _)
    have h2 := hval_q q hq hq3
    split_ifs at h2 <;> omega
  have hrem_spec : ∀ p ∈ rem, p.Prime ∧ 17 ≤ p ∧ isBanned p = false := by
    intro p hp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpnc := (Finset.mem_sdiff.mp hp).2
    have hpp := (hP p hpP).1
    have hpge14 : 14 ≤ p := by
      by_contra hlt
      exact hpnc (hbelow p hpP (by omega))
    have hpge17 : 17 ≤ p := by
      by_contra hlt
      have : p = 14 ∨ p = 15 ∨ p = 16 := by omega
      rcases this with rfl | rfl | rfl <;> exact absurd hpp (by norm_num)
    have hban : isBanned p = false := by
      have hnb := (hP p hpP).2.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnb
      unfold isBanned
      have h23 : (p == 23) = false := beq_false_of_ne hnb.1
      have h137 : (p == 137) = false := beq_false_of_ne hnb.2.1
      have h547 : (p == 547) = false := beq_false_of_ne hnb.2.2
      simp [h23, h137, h547]
    exact ⟨hpp, hpge17, hban⟩
  -- Product bounds on P = core ∪ rem!
  have hprod_eq_Q :
      (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) =
        (243 : ℚ) / 128 * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) := by
    have hEQ : (((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) : ℕ) : ℚ) =
        ((2 ^ (a + 1) * 243 * (∏ p ∈ P, p) : ℕ) : ℚ) := by exact_mod_cast hE
    rw [Finset.prod_div_distrib]
    have hden_pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    have hnum_cast : ∏ p ∈ P, ((p : ℚ) + 1) = ((∏ p ∈ P, (p + 1) : ℕ) : ℚ) := by push_cast; rfl
    have hden_cast : ∏ p ∈ P, (p : ℚ) = ((∏ p ∈ P, p : ℕ) : ℚ) := by push_cast; rfl
    rw [hnum_cast, hden_cast]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hEQ
    rw [pow_succ] at hEQ
    have h2a1 : (0 : ℚ) < (2 : ℚ) ^ a + 1 := by positivity
    field_simp
    linarith
  have hcore_prod : (∏ p ∈ core, (((p : ℚ) + 1) / (p : ℚ))) = (96 : ℚ) / 65 := by
    norm_num [core]
  have hsplit_prod :
      (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) =
        ((96 : ℚ) / 65) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
    rw [← Finset.prod_sdiff hcore, mul_comm, hcore_prod]
  have hhi_Q : ((96 : ℚ) / 65) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) < (tgtNum : ℚ) / (tgtDen : ℚ) := by
    rw [← hsplit_prod, hprod_eq_Q]
    have hlt1 : (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have : (243 : ℚ) / 128 * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) < (243 : ℚ) / 128 := by nlinarith
    simpa [tgtNum, tgtDen] using this
  have hlo_Q : (loNum : ℚ) / (loDen : ℚ) ≤ ((96 : ℚ) / 65) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
    rw [← hsplit_prod, hprod_eq_Q]
    have ha40 : 40 ≤ a := by
      have : 40 < 2 ^ 80 := by norm_num
      omega
    have h2pow : (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha40
    have hfrac : (2 : ℚ) ^ 40 / ((2 : ℚ) ^ 40 + 1) ≤ (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmul : (243 : ℚ) / 128 * ((2 : ℚ) ^ 40 / ((2 : ℚ) ^ 40 + 1)) ≤
        (243 : ℚ) / 128 * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) :=
      mul_le_mul_of_nonneg_left hfrac (by norm_num)
    have hlo_le : (loNum : ℚ) / (loDen : ℚ) ≤ (243 : ℚ) / 128 * ((2 : ℚ) ^ 40 / ((2 : ℚ) ^ 40 + 1)) := by
      norm_num [loNum, loDen]
    linarith
  exact checkGraham_sound 40 96 65 3 17 [5, 13] rem
    (by decide) (by decide) (by decide) (by decide)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
    (fun q hq hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact (Finset.mem_sdiff.mp hr).2 (by decide))
    hrem_spec hv3_rem hclosed_rem huniq_rem (by simpa using hlo_Q) (by simpa using hhi_Q) kernel_check_ok


