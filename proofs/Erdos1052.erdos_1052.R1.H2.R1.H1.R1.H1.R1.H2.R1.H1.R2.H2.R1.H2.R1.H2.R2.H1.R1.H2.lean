import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R2.H1.R1.H2`:
Since `r % 304 = 113` forces `19 ∣ r + 1`, and `a % 16 = 8` forces `257 ∣ 2^a + 1`,
the largest prime `r` consumes the unique factor of `19` .
Peeling `31 ∈ T` (the minimum element of `Q = T ∪ {r}`), universal forest-peeling closes
the remaining set in 151 nodes with zero composite witnesses.
-/

namespace OMA.P_58

open Finset

private def forceNat {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

private lemma forceNat_eq {α : Type} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

private lemma blt_false_of_le {a b : ℕ} (h : a ≤ b) : Nat.blt b a = false :=
  Bool.eq_false_iff.mpr (fun hm => Nat.not_lt.mpr h (Nat.blt_eq.mp hm))

private lemma ble_false_of_lt {a b : ℕ} (h : a < b) : Nat.ble b a = false :=
  Bool.eq_false_iff.mpr (fun hm => Nat.not_le.mpr h (Nat.ble_eq.mp hm))

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private inductive DivTree where
  | tip : DivTree
  | node (k d : ℕ) (l r : DivTree) : DivTree

private def DivTree.lookup : DivTree → ℕ → ℕ
  | .tip, _ => 0
  | .node k d l r, x =>
    match Nat.beq x k with
    | true => d
    | false =>
      match Nat.blt x k with
      | true => l.lookup x
      | false => r.lookup x

private abbrev N := DivTree.node
private abbrev E := DivTree.tip

private def compTree : DivTree := E

private def isForb (p : ℕ) : Bool :=
  match Nat.beq p 43 with | true => true | false => match Nat.beq p 67 with | true => true | false => match Nat.beq p 83 with | true => true | false => match Nat.beq p 257 with | true => true | false => match Nat.beq p 331 with | true => true | false => match Nat.beq p 661 with | true => true | false => false

private def notPrimeFast (ct : DivTree) (p : ℕ) : Bool :=
  match Nat.blt p 2 with
  | true => true
  | false =>
    match Nat.beq (Nat.mod p 3) 0 with
    | true => match Nat.beq p 3 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 5) 0 with
    | true => match Nat.beq p 5 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 7) 0 with
    | true => match Nat.beq p 7 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 11) 0 with
    | true => match Nat.beq p 11 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 13) 0 with
    | true => match Nat.beq p 13 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 17) 0 with
    | true => match Nat.beq p 17 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 19) 0 with
    | true => match Nat.beq p 19 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 23) 0 with
    | true => match Nat.beq p 23 with | true => false | false => true
    | false =>
      forceNat (ct.lookup p) fun d =>
      match Nat.blt 1 d with
      | false => false
      | true =>
        match Nat.blt d p with
        | false => false
        | true => Nat.beq (Nat.mod p d) 0

private lemma mod_step_eq_false {p d : ℕ} (hp : p.Prime) (hd : 1 < d) {rest : Bool}
    (hrest : rest = false) :
    (match Nat.beq (Nat.mod p d) 0 with
     | true => match Nat.beq p d with | true => false | false => true
     | false => rest) = false := by
  cases hm : Nat.beq (Nat.mod p d) 0
  · exact hrest
  · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm)
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · simp [hself]

private lemma notPrimeFast_false_of_prime (ct : DivTree) {p : ℕ} (hp : p.Prime) :
    notPrimeFast ct p = false := by
  unfold notPrimeFast
  rw [blt_false_of_le hp.two_le]
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  rw [forceNat_eq]
  set d := ct.lookup p
  cases h1 : Nat.blt 1 d
  · rfl
  · cases h2 : Nat.blt d p
    · rfl
    · cases hm : Nat.beq (Nat.mod p d) 0
      · rfl
      · exfalso
        have hd1 : 1 < d := Nat.blt_eq.mp h1
        have hdp : d < p := Nat.blt_eq.mp h2
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm)
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1' | hself <;> omega

private def jumpToH (H : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | Nat.succ f, v =>
    forceNat (Nat.mul v 256) fun v256 =>
    match Nat.ble v256 H with
    | true => jumpToH H f v256
    | false =>
      forceNat (Nat.mul v 16) fun v16 =>
      match Nat.ble v16 H with
      | true => jumpToH H f v16
      | false =>
        forceNat (Nat.mul v 2) fun v2 =>
        match Nat.ble v2 H with
        | true => jumpToH H f v2
        | false => v

private lemma jumpToH_spec (H : ℕ) : ∀ f v : ℕ, 0 < v →
    (∃ k : ℕ, jumpToH H f v = v * 2 ^ k) ∧
    (∀ j : ℕ, v * 2 ^ j < jumpToH H f v → v * 2 ^ j ≤ H)
  | 0, v, _ => ⟨⟨0, by simp [jumpToH]⟩, fun j hj => by
      simp only [jumpToH] at hj
      have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
      nlinarith⟩
  | f + 1, v, hv => by
    unfold jumpToH
    simp only [forceNat_eq, nat_mul_eq]
    by_cases h256 : v * 256 ≤ H
    · have hb : Nat.ble (v * 256) H = true := Nat.ble_eq.mpr h256
      rw [hb]
      obtain ⟨⟨k, hk⟩, hlt⟩ := jumpToH_spec H f (v * 256) (by omega)
      refine ⟨⟨8 + k, by rw [hk, pow_add]; ring⟩, fun j hj => ?_⟩
      by_cases hj8 : j < 8
      · have hp : 2 ^ j ≤ 256 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ 8)
          simpa using this
        nlinarith
      · have heq : v * 2 ^ j = (v * 256) * 2 ^ (j - 8) := by
          have : j = 8 + (j - 8) := by omega
          conv_lhs => rw [this, pow_add]
          ring
        rw [heq] at hj ⊢
        exact hlt (j - 8) hj
    · have hb256 : Nat.ble (v * 256) H = false := ble_false_of_lt (by omega)
      rw [hb256]
      by_cases h16 : v * 16 ≤ H
      · have hb : Nat.ble (v * 16) H = true := Nat.ble_eq.mpr h16
        rw [hb]
        obtain ⟨⟨k, hk⟩, hlt⟩ := jumpToH_spec H f (v * 16) (by omega)
        refine ⟨⟨4 + k, by rw [hk, pow_add]; ring⟩, fun j hj => ?_⟩
        by_cases hj4 : j < 4
        · have hp : 2 ^ j ≤ 16 := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ 4)
            simpa using this
          nlinarith
        · have heq : v * 2 ^ j = (v * 16) * 2 ^ (j - 4) := by
            have : j = 4 + (j - 4) := by omega
            conv_lhs => rw [this, pow_add]
            ring
          rw [heq] at hj ⊢
          exact hlt (j - 4) hj
      · have hb16 : Nat.ble (v * 16) H = false := ble_false_of_lt (by omega)
        rw [hb16]
        by_cases h2 : v * 2 ≤ H
        · have hb : Nat.ble (v * 2) H = true := Nat.ble_eq.mpr h2
          rw [hb]
          obtain ⟨⟨k, hk⟩, hlt⟩ := jumpToH_spec H f (v * 2) (by omega)
          refine ⟨⟨1 + k, by rw [hk, pow_add]; ring⟩, fun j hj => ?_⟩
          by_cases hj1 : j < 1
          · have : j = 0 := by omega
            subst this; simp; omega
          · have heq : v * 2 ^ j = (v * 2) * 2 ^ (j - 1) := by
              have : j = 1 + (j - 1) := by omega
              conv_lhs => rw [this, pow_add]
              ring
            rw [heq] at hj ⊢
            exact hlt (j - 1) hj
        · have hb2 : Nat.ble (v * 2) H = false := ble_false_of_lt (by omega)
          rw [hb2]
          refine ⟨⟨0, by simp⟩, fun j hj => ?_⟩
          have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
          nlinarith

private def checkPow2 (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3Next H hMax1 : ℕ) (kept : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | Nat.succ kf, val2 =>
    match Nat.blt hMax1 val2 with
    | true => true
    | false =>
      forceNat (Nat.sub val2 1) fun p =>
      let okThis :=
        match Nat.blt p H with
        | true => true
        | false =>
          match isForb p with
          | true => true
          | false =>
          match notPrimeFast ct p with
          | true => true
          | false =>
            forceNat (Nat.mul n val2) fun nn =>
            forceNat (Nat.mul d p) fun dd =>
            step nn dd v3Next (p :: kept) val2
      match okThis with
      | false => false
      | true =>
        forceNat (Nat.mul val2 2) fun v2 =>
        checkPow2 ct step n d v3Next H hMax1 kept kf v2

private def checkPow3 (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) (kept : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, j, val3 =>
    match Nat.blt hMax1 val3 with
    | true => true
    | false =>
      forceNat (jumpToH H 12 (Nat.mul val3 2)) fun v0 =>
      checkPow2 ct step n d (Nat.sub v3 j) H hMax1 kept kFuel v0
  | Nat.succ rem, j, val3 =>
    match Nat.blt hMax1 val3 with
    | true => true
    | false =>
      match (forceNat (jumpToH H 12 (Nat.mul val3 2)) fun v0 =>
          checkPow2 ct step n d (Nat.sub v3 j) H hMax1 kept kFuel v0) with
      | false => false
      | true =>
        forceNat (Nat.mul val3 3) fun v3n =>
        checkPow3 ct step n d v3 H hMax1 kFuel kept rem (Nat.add j 1) v3n

private def checkSubs (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], prodVal, kept =>
    match Nat.blt hMax1 prodVal with
    | true => true
    | false => checkPow3 ct step n d v3 H hMax1 kFuel kept v3 0 prodVal
  | q :: qs, prodVal, kept =>
    match Nat.blt hMax1 prodVal with
    | true => true
    | false =>
      match checkSubs ct step n d v3 H hMax1 kFuel qs prodVal (q :: kept) with
      | false => false
      | true =>
        forceNat (Nat.mul prodVal q) fun pvn =>
        checkSubs ct step n d v3 H hMax1 kFuel qs pvn kept

private def nextMers (H : ℕ) : ℕ :=
  match Nat.ble H 7 with
  | true => 7
  | false =>
    match Nat.ble H 31 with
    | true => 31
    | false =>
      match Nat.ble H 127 with
      | true => 127
      | false =>
        match Nat.ble H 8191 with
        | true => 8191
        | false =>
          match Nat.ble H 131071 with
          | true => 131071
          | false =>
            match Nat.ble H 524287 with
            | true => 524287
            | false =>
              match Nat.ble H 2147483647 with
              | true => 2147483647
              | false => H

private def listEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    match Nat.beq a b with
    | true => listEq as bs
    | false => false
  | _, _ => false

private lemma listEq_eq : ∀ {l1 l2 : List ℕ}, listEq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      unfold listEq at h
      cases hab : Nat.beq a b
      · rw [hab] at h; exact Bool.noConfusion h
      · rw [hab] at h; rw [Nat.eq_of_beq_eq_true hab, listEq_eq h]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

private def matchState (n0 d0 v30 : ℕ) (tops0 : List ℕ) (H0 : ℕ)
    (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match Nat.beq H H0 with
  | false => false
  | true =>
    match Nat.beq n n0 with
    | false => false
    | true =>
      match Nat.beq d d0 with
      | false => false
      | true =>
        match Nat.beq v3 v30 with
        | false => false
        | true => listEq tops tops0

private lemma matchState_eq {n0 d0 v30 : ℕ} {tops0 : List ℕ} {H0 n d v3 : ℕ} {tops : List ℕ} {H : ℕ}
    (h : matchState n0 d0 v30 tops0 H0 n d v3 tops H = true) :
    n = n0 ∧ d = d0 ∧ v3 = v30 ∧ tops = tops0 ∧ H = H0 := by
  unfold matchState at h
  cases hH : Nat.beq H H0
  · rw [hH] at h; exact Bool.noConfusion h
  · rw [hH] at h
    cases hn : Nat.beq n n0
    · rw [hn] at h; exact Bool.noConfusion h
    · rw [hn] at h
      cases hd : Nat.beq d d0
      · rw [hd] at h; exact Bool.noConfusion h
      · rw [hd] at h
        cases hv : Nat.beq v3 v30
        · rw [hv] at h; exact Bool.noConfusion h
        · rw [hv] at h
          exact ⟨Nat.eq_of_beq_eq_true hn, Nat.eq_of_beq_eq_true hd,
            Nat.eq_of_beq_eq_true hv, listEq_eq h, Nat.eq_of_beq_eq_true hH⟩

private def checkGrahamMersCut (ct : DivTree)
    (skip : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (tgtNum tgtDen loNum loDen limVal kFuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | Nat.succ fuel, n, d, v3, tops, H =>
    match skip n d v3 tops H with
    | true => true
    | false =>
      match Nat.ble (Nat.mul tgtNum d) (Nat.mul tgtDen n) with
      | true => true
      | false =>
        match Nat.ble (Nat.mul loNum d) (Nat.mul loDen n) with
        | true => false
        | false =>
          forceNat (Nat.sub (Nat.mul tgtNum d) (Nat.mul tgtDen n)) fun gapTgt =>
          forceNat (Nat.add (Nat.div (Nat.mul n tgtDen) gapTgt) 1) fun hTgt =>
          forceNat (match Nat.blt H hTgt with | true => hTgt | false => H) fun Heff =>
          match Nat.blt (Nat.mul (Nat.mul n (Nat.add Heff 1)) loDen) (Nat.mul (Nat.mul loNum d) Heff) with
        | false => false
        | true =>
        forceNat (Nat.add (Nat.add tops.length v3) 1) fun m =>
          forceNat (nextMers Heff) fun M =>
          forceNat (Nat.mul n (Nat.sub M 1)) fun nM =>
          forceNat (Nat.mul d (Nat.sub M 5)) fun dM =>
          let pruned :=
            match Nat.beq m 0 with
            | true => Nat.blt (Nat.mul nM loDen) (Nat.mul loNum dM)
            | false =>
              match Nat.blt (Nat.add (Nat.mul 2 m) 1) Heff with
              | false => false
              | true => Nat.blt (Nat.mul (Nat.mul nM (Nat.sub Heff 1)) loDen)
                  (Nat.mul (Nat.mul loNum dM) (Nat.sub (Nat.sub Heff (Nat.mul 2 m)) 1))
          match pruned with
          | true => true
          | false =>
            let useTight :=
              match Nat.blt 0 m with
              | false => false
              | true => Nat.blt (Nat.mul nM loDen) (Nat.mul loNum dM)
            forceNat (match useTight with
              | true =>
                forceNat (Nat.sub (Nat.mul loNum dM) (Nat.mul nM loDen)) fun diff =>
                forceNat (Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul 2 m) loNum) dM) diff) 2) fun hRaw =>
                forceNat (Nat.add (Nat.mul 2 m) 2) fun hMin =>
                Nat.add (match Nat.ble hRaw hMin with | true => hMin | false => hRaw) 1
              | false =>
                forceNat (Nat.add m 2) fun m2 =>
                forceNat (Nat.sub (Nat.mul loNum d) (Nat.mul n loDen)) fun diff =>
                forceNat (Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul 2 m2) loNum) d) diff) 2) fun hRaw =>
                forceNat (Nat.add (Nat.mul 2 m2) 2) fun hMin =>
                Nat.add (match Nat.ble hRaw hMin with | true => hMin | false => hRaw) 1) fun hMax1 =>
            match Nat.ble limVal hMax1 with
            | true => false
            | false => checkSubs ct (checkGrahamMersCut ct skip tgtNum tgtDen loNum loDen limVal kFuel fuel) n d v3 Heff hMax1 kFuel tops 1 []




private def sk0 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

private abbrev tN : ℕ := 1186569
private abbrev tD : ℕ := 1048576
private abbrev loN : ℕ := 1434473900854310925201932550144
private abbrev loD : ℕ := 1267650600228229401496704253952
private abbrev limV : ℕ := 1237940039285380274899124224
private abbrev kF : ℕ := 92

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem k_root :
    checkGrahamMersCut compTree sk0 tN tD loN loD limV kF 12 32 31 5 [31] 32 = true := by
  decide +kernel

/- ### Universal Forest-Peeling and Bernoulli Envelope Soundness -/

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

private lemma forest_peel_aux :
    ∀ n : ℕ, ∀ (rem S : Finset ℕ),
      rem.card = n →
      (∀ p ∈ rem, p.Prime ∧ 5 ≤ p) →
      (∀ q ∈ S, q.Prime ∧ 5 ≤ q) →
      Disjoint S rem →
      (∀ q ∈ S ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
      (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
        (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
        (∏ p ∈ rem.filter (fun p => ∀ q ∈ S ∪ rem, ¬ q ∣ p + 1), (((p : ℚ) + 1) / ((p : ℚ) - 1)))
  | 0, rem, S, hcard, _, hS, _, _ => by
    have hrem : rem = ∅ := Finset.card_eq_zero.mp hcard
    subst hrem
    simp only [Finset.prod_empty, Finset.filter_empty, mul_one]
    apply Finset.one_le_prod
    intro q hq
    have hq5 : (5 : ℚ) ≤ q := by exact_mod_cast (hS q hq).2
    rw [one_le_div (by linarith)]
    linarith
  | n + 1, rem, S, hcard, hrem, hS, hdisj, huniq => by
    classical
    have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
    let p := rem.min' hne
    have hp_mem : p ∈ rem := rem.min'_mem hne
    have hp_pr := (hrem p hp_mem).1
    have hp5 := (hrem p hp_mem).2
    have hrem'_card : (rem.erase p).card = n := by
      rw [Finset.card_erase_of_mem hp_mem]; omega
    have hdisj' : Disjoint (insert p S) (rem.erase p) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase p rem, Disjoint.mono_right (Finset.erase_subset p rem) hdisj⟩
    have hunion_eq : insert p S ∪ rem.erase p = S ∪ rem := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = p
      · subst hx; simp [hp_mem]
      · simp [hx]
    have hih := forest_peel_aux n (rem.erase p) (insert p S) hrem'_card
      (fun x hx => hrem x (Finset.mem_of_mem_erase hx))
      (fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact ⟨hp_pr, hp5⟩
        · exact hS q hqS)
      hdisj'
      (fun q hq => by
        rw [hunion_eq] at hq
        exact (Finset.sum_le_sum_of_subset (Finset.erase_subset p rem)).trans (huniq q hq))
    rw [hunion_eq] at hih
    have hp_notS : p ∉ S := fun hm => Finset.disjoint_left.mp hdisj hm hp_mem
    have hprod_S : ∏ q ∈ insert p S, ((q : ℚ) / ((q : ℚ) - 1)) =
        ((p : ℚ) / ((p : ℚ) - 1)) * ∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1)) :=
      Finset.prod_insert hp_notS
    rw [hprod_S] at hih
    have hprod_rem : ∏ x ∈ rem, (((x : ℚ) + 1) / (x : ℚ)) =
        (((p : ℚ) + 1) / (p : ℚ)) * ∏ x ∈ rem.erase p, (((x : ℚ) + 1) / (x : ℚ)) :=
      (Finset.mul_prod_erase rem _ hp_mem).symm
    have hpQ : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    have hmul_p : (((p : ℚ) + 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) =
        ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      field_simp [(by linarith : (p : ℚ) ≠ 0), (by linarith : (p : ℚ) - 1 ≠ 0)]
    have hstep1 : ∏ x ∈ rem, (((x : ℚ) + 1) / (x : ℚ)) ≤
        (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
        (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
        (∏ x ∈ (rem.erase p).filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1),
          (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
      rw [hprod_rem]
      have h1 := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ))
      calc _ ≤ (((p : ℚ) + 1) / (p : ℚ)) *
            (((p : ℚ) / ((p : ℚ) - 1)) * (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
             ∏ x ∈ (rem.erase p).filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1),
               (((x : ℚ) + 1) / ((x : ℚ) - 1))) := h1
        _ = ((((p : ℚ) + 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1))) *
            (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
            ∏ x ∈ (rem.erase p).filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1),
              (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by ring
        _ = _ := by rw [hmul_p]
    let roots := rem.filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1)
    let roots' := (rem.erase p).filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1)
    by_cases hp_root : ∀ q ∈ S ∪ rem, ¬ q ∣ p + 1
    · have hp_in_roots : p ∈ roots := Finset.mem_filter.mpr ⟨hp_mem, hp_root⟩
      have hroots_eq : roots.erase p = roots' := by
        ext x; simp only [roots, roots', Finset.mem_erase, Finset.mem_filter]; tauto
      have hpr : ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1)) =
          (((p : ℚ) + 1) / ((p : ℚ) - 1)) * ∏ x ∈ roots', (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
        rw [← hroots_eq]
        exact (Finset.mul_prod_erase roots (fun x => (((x : ℚ) + 1) / ((x : ℚ) - 1))) hp_in_roots).symm
      calc ∏ x ∈ rem, (((x : ℚ) + 1) / (x : ℚ))
          ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) * (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
              ∏ x ∈ roots', (((x : ℚ) + 1) / ((x : ℚ) - 1)) := hstep1
        _ = (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) * ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
            rw [hpr]; ring
    · push Not at hp_root
      obtain ⟨q0, hq0_mem, hq0_dvd⟩ := hp_root
      have hq0_in_S : q0 ∈ S := by
        rcases Finset.mem_union.mp hq0_mem with hqS | hqR
        · exact hqS
        · exfalso
          have hq_le : p ≤ q0 := rem.min'_le q0 hqR
          have hq_pr := (hrem q0 hqR).1
          have hq5 := (hrem q0 hqR).2
          have h2q : 2 * q0 ∣ p + 1 := two_mul_dvd_succ hp_pr (by omega) hq_pr (by omega) hq0_dvd
          have := Nat.le_of_dvd (by omega) h2q
          omega
      have hq0_pr := (hS q0 hq0_in_S).1
      have hq05 := (hS q0 hq0_in_S).2
      have h2q0 : 2 * q0 ∣ p + 1 := two_mul_dvd_succ hp_pr (by omega) hq0_pr (by omega) hq0_dvd
      have h2q0_le : 2 * q0 ≤ p + 1 := Nat.le_of_dvd (by omega) h2q0
      have hq0_ndvd_rem' : ∀ x ∈ rem.erase p, ¬ q0 ∣ x + 1 := by
        intro x hx hxd
        have hsum_le := huniq q0 (Finset.mem_union_left rem hq0_in_S)
        have hv_p : 1 ≤ (p + 1).factorization q0 :=
          hq0_pr.factorization_pos_of_dvd (by omega) hq0_dvd
        have hv_x : 1 ≤ (x + 1).factorization q0 :=
          hq0_pr.factorization_pos_of_dvd (by omega) hxd
        have hx_ne : x ≠ p := Finset.ne_of_mem_erase hx
        have hsub : ({p, x} : Finset ℕ) ⊆ rem := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hp_mem
          · exact Finset.mem_of_mem_erase hx
        have h2le : (p + 1).factorization q0 + (x + 1).factorization q0 ≤
            ∑ y ∈ rem, (y + 1).factorization q0 := by
          have := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization q0) hsub
          rwa [Finset.sum_pair hx_ne.symm] at this
        omega
      let S' := insert p (S.erase q0)
      have hdisj_S' : Disjoint S' (rem.erase p) := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase p rem,
          Disjoint.mono (Finset.erase_subset q0 S) (Finset.erase_subset p rem) hdisj⟩
      have hih2 := forest_peel_aux n (rem.erase p) S' hrem'_card
        (fun x hx => hrem x (Finset.mem_of_mem_erase hx))
        (fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · exact ⟨hp_pr, hp5⟩
          · exact hS q (Finset.mem_of_mem_erase hqS))
        hdisj_S'
        (fun q hq => by
          have hqU : q ∈ S ∪ rem := by
            rcases Finset.mem_union.mp hq with hq1 | hq2
            · rcases Finset.mem_insert.mp hq1 with rfl | hq3
              · exact Finset.mem_union_right S hp_mem
              · exact Finset.mem_union_left rem (Finset.mem_of_mem_erase hq3)
            · exact Finset.mem_union_right S (Finset.mem_of_mem_erase hq2)
          exact (Finset.sum_le_sum_of_subset (Finset.erase_subset p rem)).trans (huniq q hqU))
      have hroots_eq2 : (rem.erase p).filter (fun x => ∀ q ∈ S' ∪ rem.erase p, ¬ q ∣ x + 1) = roots := by
        ext x
        simp only [roots, Finset.mem_filter, Finset.mem_erase, S', Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hxp, hxR⟩, hnd⟩
          refine ⟨hxR, fun q hq => ?_⟩
          rcases hq with hqS | hqR
          · by_cases hqq0 : q = q0
            · subst hqq0; exact hq0_ndvd_rem' x (Finset.mem_erase.mpr ⟨hxp, hxR⟩)
            · exact hnd q (Or.inl (Or.inr ⟨hqq0, hqS⟩))
          · by_cases hqp : q = p
            · subst hqp; exact hnd p (Or.inl (Or.inl rfl))
            · exact hnd q (Or.inr ⟨hqp, hqR⟩)
        · rintro ⟨hxR, hnd⟩
          have hxp : x ≠ p := fun h => by
            subst h; exact hnd q0 (Or.inl hq0_in_S) hq0_dvd
          refine ⟨⟨hxp, hxR⟩, fun q hq => ?_⟩
          rcases hq with (rfl | ⟨_, hqS⟩) | ⟨_, hqR⟩
          · exact hnd p (Or.inr hp_mem)
          · exact hnd q (Or.inl hqS)
          · exact hnd q (Or.inr hqR)
      rw [hroots_eq2] at hih2
      have hp_notS' : p ∉ S.erase q0 := fun hm => hp_notS (Finset.mem_of_mem_erase hm)
      have hprod_S' : ∏ q ∈ S', ((q : ℚ) / ((q : ℚ) - 1)) =
          ((p : ℚ) / ((p : ℚ) - 1)) * ∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1)) :=
        Finset.prod_insert hp_notS'
      rw [hprod_S'] at hih2
      have hq0Q : (5 : ℚ) ≤ q0 := by exact_mod_cast hq05
      have h2q0Q : 2 * (q0 : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast h2q0_le
      have hkey : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (q0 : ℚ) / ((q0 : ℚ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hprod_S_q0 : ∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1)) =
          ((q0 : ℚ) / ((q0 : ℚ) - 1)) * ∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1)) :=
        (Finset.mul_prod_erase S _ hq0_in_S).symm
      have hnn1 : 0 ≤ ∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1)) :=
        Finset.prod_nonneg fun q hq => by
          have : (5 : ℚ) ≤ q := by exact_mod_cast (hS q (Finset.mem_of_mem_erase hq)).2
          exact div_nonneg (by linarith) (by linarith)
      have hnn2 : 0 ≤ ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.prod_nonneg fun x hx =>
          ratio_nonneg (by have := (hrem x (Finset.mem_filter.mp hx).1).2; omega)
      rw [hprod_rem, hprod_S_q0]
      have h1 := mul_le_mul_of_nonneg_left hih2 (by positivity : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ))
      calc _ ≤ (((p : ℚ) + 1) / (p : ℚ)) *
            (((p : ℚ) / ((p : ℚ) - 1)) * (∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1))) *
             ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := h1
        _ = (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
            ((∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1))) *
             ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
            calc _ = ((((p : ℚ) + 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1))) *
                    ((∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1))) *
                     ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by ring
              _ = _ := by rw [hmul_p]
        _ ≤ ((q0 : ℚ) / ((q0 : ℚ) - 1)) *
            ((∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1))) *
             ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1))) :=
            mul_le_mul_of_nonneg_right hkey (mul_nonneg hnn1 hnn2)
        _ = _ := by ring

private lemma forest_peel {rem : Finset ℕ}
    (hrem : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p)
    (huniq : ∀ q ∈ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      ∏ p ∈ rem.filter (fun p => ∀ q ∈ rem, ¬ q ∣ p + 1), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
  have h := forest_peel_aux rem.card rem ∅ rfl hrem (by simp) (Finset.disjoint_empty_left rem)
    (by simpa using huniq)
  simpa using h

private lemma prod_mersenne_le {S : Finset ℕ} {H : ℕ} (hH : 5 ≤ H)
    (hS : ∀ p ∈ S, H ≤ p ∧ ∃ k : ℕ, 2 ≤ k ∧ p + 1 = 2 ^ k) :
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 := by
  classical
  have hstep : ∀ n : ℕ, ∀ (T : Finset ℕ) (U : ℕ), T.card = n → 5 ≤ U →
      (∀ p ∈ T, U ≤ p + 1 ∧ ∃ k : ℕ, p + 1 = 2 ^ k) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ ((U : ℚ) / ((U : ℚ) - 2)) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro T U hcard hU _
      rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty]
      have hUQ : (5 : ℚ) ≤ U := by exact_mod_cast hU
      have h1 : (1 : ℚ) ≤ (U : ℚ) / ((U : ℚ) - 2) := by rw [one_le_div (by linarith)]; linarith
      nlinarith
    | succ n ih =>
      intro T U hcard hU hT
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let p := T.min' hne
      have hp : p ∈ T := T.min'_mem hne
      obtain ⟨hUp, k, hk⟩ := hT p hp
      have hT'_card : (T.erase p).card = n := by rw [Finset.card_erase_of_mem hp]; omega
      have hih := ih (T.erase p) (2 * (p + 1)) hT'_card (by omega) (fun q hq => by
        obtain ⟨hUq, kq, hkq⟩ := hT q (Finset.mem_of_mem_erase hq)
        have hlt : p < q := lt_of_le_of_ne (T.min'_le q (Finset.mem_of_mem_erase hq))
          (Finset.ne_of_mem_erase hq).symm
        have hklt : k < kq := by
          by_contra hle; push Not at hle
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
          omega
        refine ⟨?_, kq, hkq⟩
        have hpow : 2 ^ (k + 1) ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide) hklt
        rw [pow_succ'] at hpow; omega)
      rw [← Finset.mul_prod_erase T _ hp]
      have hUQ : (5 : ℚ) ≤ U := by exact_mod_cast hU
      have hUpQ : (U : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hUp
      have hpQ : (5 : ℚ) ≤ (p : ℚ) + 1 := hUQ.trans hUpQ
      have h2 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
          ((((2 * (p + 1) : ℕ) : ℚ) / (((2 * (p + 1) : ℕ) : ℚ) - 2)) ^ 2) ≤
          ((U : ℚ) / ((U : ℚ) - 2)) ^ 2 := by
        push_cast
        have hsq : (((2 * ((p : ℚ) + 1)) / (2 * ((p : ℚ) + 1) - 2)) ^ 2) ≤
            ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
          nlinarith
        have h3 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
            (((2 * ((p : ℚ) + 1)) / (2 * ((p : ℚ) + 1) - 2)) ^ 2) ≤
            (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ 2 := by
          conv_rhs => rw [sq]
          exact mul_le_mul_of_nonneg_left hsq (div_nonneg (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) - 1))
        have h4 : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (U : ℚ) / ((U : ℚ) - 2) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        have h5 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ 2 ≤ ((U : ℚ) / ((U : ℚ) - 2)) ^ 2 := by
          have hnn : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
          nlinarith
        exact h3.trans h5
      exact (mul_le_mul_of_nonneg_left hih (div_nonneg (by linarith) (by linarith))).trans h2
  have hbound := hstep S.card S (H + 1) rfl (by omega) (fun p hp => by
    obtain ⟨hHp, k, _, hk⟩ := hS p hp
    exact ⟨by omega, k, hk⟩)
  have heq : (((H + 1 : ℕ) : ℚ) / (((H + 1 : ℕ) : ℚ) - 2)) ^ 2 =
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 := by
    push_cast; ring_nf
  rwa [heq] at hbound

private lemma bernoulli_sub (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℚ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_sub x hx0 hx1 m
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℚ) ≤ 1 - x)
    rw [← pow_succ] at hmul
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (sq_nonneg x)]

private lemma pow_ratio_le_bernoulli {H m : ℕ} (hH : 2 * m + 1 < H) :
    (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ m ≤ ((H : ℚ) - 1) / ((H : ℚ) - 2 * (m : ℚ) - 1) := by
  cases m with
  | zero =>
    have hHQ : (1 : ℚ) < (H : ℚ) := by exact_mod_cast hH
    have hH1 : (H : ℚ) - 1 ≠ 0 := by linarith
    simp [div_self hH1]
  | succ m' =>
    have hHQ : 2 * ((m' + 1 : ℕ) : ℚ) + 1 < (H : ℚ) := by exact_mod_cast hH
    have hm1 : (1 : ℚ) ≤ ((m' + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos m'
    have hH1 : (0 : ℚ) < (H : ℚ) - 1 := by linarith
    have hden : (0 : ℚ) < (H : ℚ) - 2 * ((m' + 1 : ℕ) : ℚ) - 1 := by linarith
    set x : ℚ := 2 / ((H : ℚ) - 1)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      dsimp [x]; rw [div_le_one hH1]; linarith
    have h1x : 1 + x = ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
      dsimp [x]; field_simp [hH1.ne']; ring
    have hmx : 1 - ((m' + 1 : ℕ) : ℚ) * x = ((H : ℚ) - 2 * ((m' + 1 : ℕ) : ℚ) - 1) / ((H : ℚ) - 1) := by
      dsimp [x]; field_simp [hH1.ne']; ring
    have hprod1 : (1 + x) ^ (m' + 1) * (1 - x) ^ (m' + 1) ≤ 1 := by
      rw [← mul_pow]
      have hsq : (1 + x) * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x]
      have hnn : 0 ≤ (1 + x) * (1 - x) := by nlinarith
      exact pow_le_one₀ hnn hsq
    have hbern := bernoulli_sub x hx0 hx1 (m' + 1)
    have hprod2 : (1 + x) ^ (m' + 1) * (1 - ((m' + 1 : ℕ) : ℚ) * x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) (m' + 1))).trans hprod1
    rw [← h1x, le_div_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_right hprod2 hH1.le
    rw [mul_assoc, hmx, div_mul_cancel₀ _ hH1.ne', one_mul] at hmul
    exact hmul

private lemma nextMers_eq (H : ℕ) : nextMers H =
    if H ≤ 7 then 7 else if H ≤ 31 then 31 else if H ≤ 127 then 127
    else if H ≤ 8191 then 8191 else if H ≤ 131071 then 131071
    else if H ≤ 524287 then 524287 else if H ≤ 2147483647 then 2147483647 else H := by
  have hb : ∀ (a b : ℕ), Nat.ble a b = decide (a ≤ b) := fun a b => by
    cases h : Nat.ble a b
    · have : ¬ a ≤ b := fun hm => by rw [Nat.ble_eq.mpr hm] at h; exact Bool.noConfusion h
      simp [this]
    · simp [Nat.ble_eq.mp h]
  unfold nextMers
  simp only [hb]
  by_cases h1 : H ≤ 7; · simp [h1]
  simp only [h1, decide_false, ite_false]
  by_cases h2 : H ≤ 31; · simp [h2]
  simp only [h2, decide_false, ite_false]
  by_cases h3 : H ≤ 127; · simp [h3]
  simp only [h3, decide_false, ite_false]
  by_cases h4 : H ≤ 8191; · simp [h4]
  simp only [h4, decide_false, ite_false]
  by_cases h5 : H ≤ 131071; · simp [h5]
  simp only [h5, decide_false, ite_false]
  by_cases h6 : H ≤ 524287; · simp [h6]
  simp only [h6, decide_false, ite_false]
  by_cases h7 : H ≤ 2147483647 <;> simp [h7]

private lemma nextMers_ge7 (H : ℕ) : 7 ≤ nextMers H := by
  rw [nextMers_eq]; split_ifs <;> omega

private lemma nextMers_geH (H : ℕ) : H ≤ nextMers H := by
  rw [nextMers_eq]; split_ifs <;> omega

private lemma nextMers_mono {A B : ℕ} (h : A ≤ B) : nextMers A ≤ nextMers B := by
  rw [nextMers_eq, nextMers_eq]; split_ifs <;> omega

private lemma not_prime_mersenne_exp {k : ℕ} (hk : k ≤ 30)
    (hne : k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 5 ∧ k ≠ 7 ∧ k ≠ 13 ∧ k ≠ 17 ∧ k ≠ 19) (hge : 2 ≤ k) :
    ¬ (2 ^ k - 1).Prime := by
  have hcomp : ∀ e ∈ ([4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ),
      ∃ d ∈ ([3, 7, 23, 31, 47, 233] : List ℕ), d ∣ 2 ^ e - 1 ∧ 1 < d ∧ d < 2 ^ e - 1 := by
    decide
  have hmem : k ∈ ([4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ) := by
    interval_cases k <;> first | omega | decide
  obtain ⟨d, _, hdvd, hd1, hdlt⟩ := hcomp k hmem
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma nextMers_le_of_mersenne {H p k : ℕ} (hH : 5 ≤ H) (hHp : H ≤ p)
    (hp : p.Prime) (hk : p + 1 = 2 ^ k) : nextMers H ≤ p := by
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt; push Not at hlt
    have : 2 ^ k ≤ 4 := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 2)
    omega
  by_cases hk31 : 31 ≤ k
  · have hp_big : 2147483647 ≤ p := by
      have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk31
      norm_num at this; omega
    rw [nextMers_eq]; split_ifs <;> omega
  · have hpeq : p = 2 ^ k - 1 := by omega
    have hprime_k : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 13 ∨ k = 17 ∨ k = 19 := by
      by_contra hnot
      push Not at hnot
      exact not_prime_mersenne_exp (by omega) ⟨by omega, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2⟩ (by omega) (hpeq ▸ hp)
    rcases hprime_k with rfl | rfl | rfl | rfl | rfl | rfl
    · have : p = 7 := by norm_num at hpeq; exact hpeq
      subst this; have : H ≤ 7 := hHp; unfold nextMers; rw [Nat.ble_eq.mpr this]
    · have : p = 31 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)
    · have : p = 127 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)
    · have : p = 8191 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)
    · have : p = 131071 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)
    · have : p = 524287 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)

/-- Tight envelope bound using `nextMers H` for the Mersenne tail. -/
private lemma rem_envelope_bound_mers {rem : Finset ℕ} {tops : List ℕ} {v3 H : ℕ}
    (hH : 5 ≤ H)
    (htops_nd : tops.Nodup)
    (hrem : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p)
    (htops : ∀ t ∈ tops, t.Prime ∧ 5 ≤ t)
    (huniq : ∀ q ∈ tops.toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1)
    (hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ rem)
    (hv3 : (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      ((((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5))) *
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ (tops.length + v3) := by
  classical
  have hpeel := forest_peel (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1⟩)
    (fun q hq => huniq q (Finset.mem_union_right _ hq))
  let roots := rem.filter (fun p => ∀ q ∈ rem, ¬ q ∣ p + 1)
  let R_mers := roots.filter (fun p => ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2)
  let R_top := roots.filter (fun p => ∃ t ∈ tops.toFinset, t ∣ p + 1)
  let R_3 := roots.filter (fun p => 3 ∣ p + 1)
  have hcover : roots ⊆ R_mers ∪ (R_top ∪ R_3) := by
    intro p hp
    by_cases hm : ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hm⟩)
    · apply Finset.mem_union_right
      push Not at hm
      obtain ⟨l, hlpr, hld, hl2⟩ := hm
      by_cases hl3 : l = 3
      · subst hl3
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hld⟩)
      · have hlgt3 : 3 < l := by have := hlpr.two_le; omega
        have hpR := (Finset.mem_filter.mp hp).1
        have hlU := hclosed p hpR l hlpr hlgt3 hld
        rcases Finset.mem_union.mp hlU with hlt | hlR
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, l, hlt, hld⟩)
        · exfalso; exact (Finset.mem_filter.mp hp).2 l hlR hld
  have hge1 : ∀ p ∈ R_mers ∪ (R_top ∪ R_3), (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp_roots : p ∈ roots := by
      rcases Finset.mem_union.mp hp with h3 | h4
      · exact (Finset.mem_filter.mp h3).1
      · rcases Finset.mem_union.mp h4 with h5 | h6
        · exact (Finset.mem_filter.mp h5).1
        · exact (Finset.mem_filter.mp h6).1
    have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast (hrem p (Finset.mem_filter.mp hp_roots).1).2.1
    rw [one_le_div (by linarith)]; linarith
  have hsub_prod : ∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) := by
    have h1 := Finset.prod_le_prod_of_subset_of_one_le hcover
      (fun p hp => zero_le_one.trans (hge1 p (hcover hp)))
      (fun p hp _ => hge1 p hp)
    have hprod_union_le : ∀ A B : Finset ℕ,
        (∀ x ∈ A ∪ B, (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) →
        (∏ x ∈ A ∪ B, (((x : ℚ) + 1) / ((x : ℚ) - 1))) ≤
          (∏ x ∈ A, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * (∏ x ∈ B, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
      intro A B hAB
      have hui := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := fun x => (((x : ℚ) + 1) / ((x : ℚ) - 1)))
      have hI : 1 ≤ ∏ x ∈ A ∩ B, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.one_le_prod fun x hx => hAB x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
      have hU : 0 ≤ ∏ x ∈ A ∪ B, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.prod_nonneg fun x hx => zero_le_one.trans (hAB x hx)
      nlinarith
    have hb := hprod_union_le R_mers (R_top ∪ R_3) hge1
    have hc := hprod_union_le R_top R_3 (fun x hx => hge1 x (Finset.mem_union_right _ hx))
    have hnn_m : 0 ≤ ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_left _ hx))
    calc _ ≤ _ := h1
      _ ≤ _ := hb
      _ ≤ (∏ p ∈ R_mers, _) * ((∏ p ∈ R_top, _) * (∏ p ∈ R_3, _)) :=
          mul_le_mul_of_nonneg_left hc hnn_m
      _ = _ := by ring
  have hM7 : 7 ≤ nextMers H := nextMers_ge7 H
  have hmers : ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5) := by
    have hm1 : ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        (((nextMers H : ℚ) + 1) / ((nextMers H : ℚ) - 1)) ^ 2 := by
      apply prod_mersenne_le (by omega)
      intro p hp
      have hpR := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hpr := (hrem p hpR).1
      have hp5 := (hrem p hpR).2.1
      have hHp := (hrem p hpR).2.2
      have hm := (Finset.mem_filter.mp hp).2
      have h2d : 2 ∣ p + 1 := by rcases hpr.eq_two_or_odd with rfl | _ <;> omega
      have hpos : p + 1 ≠ 0 := by omega
      have hsupp : (p + 1).factorization.support = {2} := by
        apply Finset.Subset.antisymm
        · intro q hq
          rw [Nat.support_factorization] at hq
          rw [Finset.mem_singleton]
          exact hm q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
        · rw [Finset.singleton_subset_iff, Nat.support_factorization]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hpos⟩
      have hrec := Nat.prod_factorization_pow_eq_self hpos
      rw [Finsupp.prod, hsupp, Finset.prod_singleton] at hrec
      have hk2 : 2 ≤ (p + 1).factorization 2 := by
        by_contra hlt
        have hle1 : (p + 1).factorization 2 ≤ 1 := by omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hle1
        omega
      exact ⟨nextMers_le_of_mersenne hH hHp hpr hrec.symm, (p + 1).factorization 2, hk2, hrec.symm⟩
    have hm2 := pow_ratio_le_bernoulli (H := nextMers H) (m := 2) (by omega)
    have hsimp : ((nextMers H : ℚ) - 2 * ((2 : ℕ) : ℚ) - 1) = (nextMers H : ℚ) - 5 := by ring
    rw [hsimp] at hm2
    exact hm1.trans hm2
  have htop_card : R_top.card ≤ tops.length := by
    have hchoose : ∀ p ∈ R_top, ∃ t ∈ tops.toFinset, t ∣ p + 1 := fun p hp => (Finset.mem_filter.mp hp).2
    choose f hf using hchoose
    have hinj : Set.InjOn (fun p : ℕ => if hp : p ∈ R_top then f p hp else 0) (R_top : Set ℕ) := by
      intro p1 hp1 p2 hp2 heq
      have hp1' : p1 ∈ R_top := hp1
      have hp2' : p2 ∈ R_top := hp2
      simp only [dif_pos hp1', dif_pos hp2'] at heq
      set t := f p1 hp1'
      have ht_mem : t ∈ tops.toFinset := (hf p1 hp1').1
      have ht_pr := (htops t (List.mem_toFinset.mp ht_mem)).1
      have hd1 : t ∣ p1 + 1 := (hf p1 hp1').2
      have hd2 : t ∣ p2 + 1 := heq ▸ (hf p2 hp2').2
      by_contra hne
      have hp1R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1').1).1
      have hp2R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2').1).1
      have hv1 : 1 ≤ (p1 + 1).factorization t := ht_pr.factorization_pos_of_dvd (by omega) hd1
      have hv2 : 1 ≤ (p2 + 1).factorization t := ht_pr.factorization_pos_of_dvd (by omega) hd2
      have hsub : ({p1, p2} : Finset ℕ) ⊆ rem := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl; exact hp1R; exact hp2R
      have hsum := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization t) hsub
      rw [Finset.sum_pair hne] at hsum
      have hu := huniq t (Finset.mem_union_left rem ht_mem)
      omega
    have hmap : (R_top.image (fun p => if hp : p ∈ R_top then f p hp else 0)) ⊆ tops.toFinset := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [dif_pos hp]
      exact (hf p hp).1
    calc R_top.card = (R_top.image (fun p => if hp : p ∈ R_top then f p hp else 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ tops.toFinset.card := Finset.card_le_card hmap
      _ = tops.length := List.toFinset_card_of_nodup htops_nd
  have htop_prod : ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.length := by
    have h1 : ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ R_top.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun p hp => ratio_nonneg (by
        have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.1; omega))
      intro p hp
      exact ratio_anti (by omega) (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.2
    have hge : (1 : ℚ) ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
      have : (5 : ℚ) ≤ H := by exact_mod_cast hH
      rw [one_le_div (by linarith)]; linarith
    exact h1.trans (pow_le_pow_right₀ hge htop_card)
  have h3_card : R_3.card ≤ v3 := by
    have hsub : R_3 ⊆ rem := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have h1 : R_3.card ≤ ∑ p ∈ R_3, (p + 1).factorization 3 := by
      calc R_3.card = ∑ _p ∈ R_3, (1 : ℕ) := by simp
        _ ≤ ∑ p ∈ R_3, (p + 1).factorization 3 :=
          Finset.sum_le_sum fun p hp =>
            Nat.prime_three.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
    exact (h1.trans (Finset.sum_le_sum_of_subset hsub)).trans hv3
  have h3_prod : ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 := by
    have h1 : ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ R_3.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun p hp => ratio_nonneg (by
        have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.1; omega))
      intro p hp
      exact ratio_anti (by omega) (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.2
    have hge : (1 : ℚ) ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
      have : (5 : ℚ) ≤ H := by exact_mod_cast hH
      rw [one_le_div (by linarith)]; linarith
    exact h1.trans (pow_le_pow_right₀ hge h3_card)
  have hMnn : (0 : ℚ) ≤ ((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5) := by
    have : (7 : ℚ) ≤ nextMers H := by exact_mod_cast hM7
    exact div_nonneg (by linarith) (by linarith)
  have hnn_t : 0 ≤ ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
  have hnn_3 : 0 ≤ ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
  have hHnn : 0 ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := ratio_nonneg (by omega)
  have hcomb : (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5)) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.length) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3) := by
    have h1 := mul_le_mul hmers htop_prod hnn_t hMnn
    exact mul_le_mul h1 h3_prod hnn_3 (mul_nonneg hMnn (pow_nonneg hHnn tops.length))
  calc ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))
      ≤ ∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := hpeel
    _ ≤ _ := hsub_prod.trans hcomb
    _ = _ := by rw [mul_assoc, ← pow_add]

private lemma mers_ratio_anti {A B : ℕ} (hA : 7 ≤ A) (hAB : A ≤ B) :
    ((B : ℚ) - 1) / ((B : ℚ) - 5) ≤ ((A : ℚ) - 1) / ((A : ℚ) - 5) := by
  have hAQ : (7 : ℚ) ≤ A := by exact_mod_cast hA
  have hABQ : (A : ℚ) ≤ B := by exact_mod_cast hAB
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/- ### Search Engine Soundness -/

private lemma checkPow2_sound (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3Next H hMax1 : ℕ) (kept : List ℕ) :
    ∀ (kf val2 : ℕ),
      checkPow2 ct step n d v3Next H hMax1 kept kf val2 = true →
      ∀ (k p : ℕ), k < kf → p + 1 = val2 * 2 ^ k →
        H ≤ p → p + 1 ≤ hMax1 → p.Prime → isForb p = false →
        step (n * (p + 1)) (d * p) v3Next (p :: kept) (p + 1) = true
  | 0, _, _, _, _, hk, _, _, _, _, _ => by omega
  | kf + 1, val2, hchk, k, p, hk, hp1, hHp, hple, hppr, hpf => by
    unfold checkPow2 at hchk
    have hval_le : val2 ≤ hMax1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      nlinarith
    rw [blt_false_of_le hval_le] at hchk
    simp only [forceNat_eq, nat_sub_eq, nat_mul_eq] at hchk
    cases k with
    | zero =>
      simp only [pow_zero, mul_one] at hp1
      have hpeq : val2 - 1 = p := by omega
      have hveq : val2 = p + 1 := hp1.symm
      rw [hpeq, hveq, blt_false_of_le hHp, hpf, notPrimeFast_false_of_prime ct hppr] at hchk
      cases hs : step (n * (p + 1)) (d * p) v3Next (p :: kept) (p + 1)
      · rw [hs] at hchk; exact Bool.noConfusion hchk
      · rfl
    | succ k' =>
      have hnext : checkPow2 ct step n d v3Next H hMax1 kept kf (val2 * 2) = true := by
        cases hok : (match Nat.blt (val2 - 1) H with
          | true => true
          | false =>
            match isForb (val2 - 1) with
            | true => true
            | false =>
              match notPrimeFast ct (val2 - 1) with
              | true => true
              | false => step (n * val2) (d * (val2 - 1)) v3Next ((val2 - 1) :: kept) val2)
        · rw [hok] at hchk; exact Bool.noConfusion hchk
        · rw [hok] at hchk; exact hchk
      have hp1' : p + 1 = (val2 * 2) * 2 ^ k' := by
        rw [hp1, pow_succ']; ring
      exact checkPow2_sound ct step n d v3Next H hMax1 kept kf (val2 * 2) hnext
        k' p (by omega) hp1' hHp hple hppr hpf

private lemma checkPow3_sound (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) (kept : List ℕ) :
    ∀ (rem j val3 : ℕ),
      checkPow3 ct step n d v3 H hMax1 kFuel kept rem j val3 = true →
      ∀ (jOff k p : ℕ), jOff ≤ rem → 1 ≤ k → k < kFuel → 0 < val3 →
        p + 1 = val3 * 3 ^ jOff * 2 ^ k →
        H ≤ p → p + 1 ≤ hMax1 → p.Prime → isForb p = false →
        step (n * (p + 1)) (d * p) (v3 - (j + jOff)) (p :: kept) (p + 1) = true
  | 0, j, val3, hchk, jOff, k, p, hjOff, hk1, hkf, hval3, hp1, hHp, hple, hppr, hpf => by
    have hj0 : jOff = 0 := by omega
    subst hj0
    simp only [pow_zero, mul_one, Nat.add_zero] at hp1 ⊢
    unfold checkPow3 at hchk
    have hvle : val3 ≤ hMax1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      nlinarith
    rw [blt_false_of_le hvle] at hchk
    simp only [forceNat_eq, nat_sub_eq, nat_mul_eq] at hchk
    obtain ⟨⟨kj, hkj⟩, hskip⟩ := jumpToH_spec H 12 (val3 * 2) (by omega)
    have hp1' : p + 1 = (val3 * 2) * 2 ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hp1]; conv_lhs => rw [hk_eq, pow_succ]
      ring
    have hge_jump : jumpToH H 12 (val3 * 2) ≤ p + 1 := by
      by_contra hlt; push Not at hlt
      rw [hp1'] at hlt
      have := hskip (k - 1) hlt
      omega
    have hkj_le : kj ≤ k - 1 := by
      by_contra hlt; push Not at hlt
      have : (val3 * 2) * 2 ^ (k - 1) < (val3 * 2) * 2 ^ kj := by
        apply Nat.mul_lt_mul_of_pos_left _ (by omega)
        exact Nat.pow_lt_pow_right (by decide) hlt
      rw [← hkj, ← hp1'] at this; omega
    have hp1'' : p + 1 = jumpToH H 12 (val3 * 2) * 2 ^ (k - 1 - kj) := by
      rw [hkj, hp1', mul_assoc (val3 * 2), ← pow_add, Nat.add_sub_of_le hkj_le]
    exact checkPow2_sound ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2)) hchk
      (k - 1 - kj) p (by omega) hp1'' hHp hple hppr hpf
  | rem + 1, j, val3, hchk, jOff, k, p, hjOff, hk1, hkf, hval3, hp1, hHp, hple, hppr, hpf => by
    unfold checkPow3 at hchk
    have hvle : val3 ≤ hMax1 := by
      have h1 : 1 ≤ 3 ^ jOff := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ 3 ^ jOff * 2 ^ k := Nat.mul_pos h1 h2
      nlinarith
    rw [blt_false_of_le hvle] at hchk
    simp only [forceNat_eq, nat_sub_eq, nat_mul_eq, nat_add_eq] at hchk
    cases jOff with
    | zero =>
      simp only [pow_zero, mul_one, Nat.add_zero] at hp1 ⊢
      have h0 : checkPow2 ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2)) = true := by
        cases h : checkPow2 ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2))
        · rw [h] at hchk; exact Bool.noConfusion hchk
        · rfl
      obtain ⟨⟨kj, hkj⟩, hskip⟩ := jumpToH_spec H 12 (val3 * 2) (by omega)
      have hp1' : p + 1 = (val3 * 2) * 2 ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [hp1]; conv_lhs => rw [hk_eq, pow_succ]
        ring
      have hge_jump : jumpToH H 12 (val3 * 2) ≤ p + 1 := by
        by_contra hlt; push Not at hlt
        rw [hp1'] at hlt
        have := hskip (k - 1) hlt
        omega
      have hkj_le : kj ≤ k - 1 := by
        by_contra hlt; push Not at hlt
        have : (val3 * 2) * 2 ^ (k - 1) < (val3 * 2) * 2 ^ kj := by
          apply Nat.mul_lt_mul_of_pos_left _ (by omega)
          exact Nat.pow_lt_pow_right (by decide) hlt
        rw [← hkj, ← hp1'] at this; omega
      have hp1'' : p + 1 = jumpToH H 12 (val3 * 2) * 2 ^ (k - 1 - kj) := by
        rw [hkj, hp1', mul_assoc (val3 * 2), ← pow_add, Nat.add_sub_of_le hkj_le]
      exact checkPow2_sound ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2)) h0
        (k - 1 - kj) p (by omega) hp1'' hHp hple hppr hpf
    | succ jOff' =>
      have hnext : checkPow3 ct step n d v3 H hMax1 kFuel kept rem (j + 1) (val3 * 3) = true := by
        cases h : checkPow2 ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2))
        · rw [h] at hchk; exact Bool.noConfusion hchk
        · rw [h] at hchk; exact hchk
      have hp1' : p + 1 = (val3 * 3) * 3 ^ jOff' * 2 ^ k := by
        rw [hp1, pow_succ']; ring
      have heq : j + (jOff' + 1) = (j + 1) + jOff' := by omega
      rw [heq]
      exact checkPow3_sound ct step n d v3 H hMax1 kFuel kept rem (j + 1) (val3 * 3) hnext
        jOff' k p (by omega) hk1 hkf (by omega) hp1' hHp hple hppr hpf

private lemma checkSubs_sound (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) :
    ∀ (qs : List ℕ) (prodVal : ℕ) (kept : List ℕ),
      checkSubs ct step n d v3 H hMax1 kFuel qs prodVal kept = true →
      qs.Nodup → kept.Nodup → Disjoint qs.toFinset kept.toFinset →
      (∀ x ∈ qs, 0 < x) → 0 < prodVal →
      ∀ (U : Finset ℕ) (j k p : ℕ),
        U ⊆ qs.toFinset → j ≤ v3 → 1 ≤ k → k < kFuel →
        p + 1 = prodVal * (∏ x ∈ U, x) * 3 ^ j * 2 ^ k →
        H ≤ p → p + 1 ≤ hMax1 → p.Prime → isForb p = false →
        ∃ kept' : List ℕ,
          kept'.Nodup ∧ kept'.toFinset = (qs.toFinset \ U) ∪ kept.toFinset ∧
          step (n * (p + 1)) (d * p) (v3 - j) (p :: kept') (p + 1) = true
  | [], prodVal, kept, hchk, _, hkept_nd, _, _, hprod, U, j, k, p, hUsub, hj, hk1, hkf, hp1, hHp, hple, hppr, hpf => by
    have hU0 : U = ∅ := Finset.subset_empty.mp (by simpa using hUsub)
    subst hU0
    simp only [Finset.prod_empty, mul_one] at hp1
    unfold checkSubs at hchk
    have hvle : prodVal ≤ hMax1 := by
      have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ 3 ^ j * 2 ^ k := Nat.mul_pos h1 h2
      nlinarith
    rw [blt_false_of_le hvle] at hchk
    refine ⟨kept, hkept_nd, by simp, ?_⟩
    simpa using checkPow3_sound ct step n d v3 H hMax1 kFuel kept v3 0 prodVal hchk
      j k p hj hk1 hkf hprod hp1 hHp hple hppr hpf
  | q :: qs, prodVal, kept, hchk, hqs_nd, hkept_nd, hdisj, hpos, hprod, U, j, k, p, hUsub, hj, hk1, hkf, hp1, hHp, hple, hppr, hpf => by
    unfold checkSubs at hchk
    have hUpos : 1 ≤ ∏ x ∈ U, x := Finset.one_le_prod' fun x hx =>
      hpos x (List.mem_toFinset.mp (hUsub hx))
    have hvle : prodVal ≤ hMax1 := by
      have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ (∏ x ∈ U, x) * 3 ^ j * 2 ^ k := Nat.mul_pos (Nat.mul_pos hUpos h1) h2
      nlinarith
    rw [blt_false_of_le hvle] at hchk
    simp only [forceNat_eq, nat_mul_eq] at hchk
    have hbranch1 : checkSubs ct step n d v3 H hMax1 kFuel qs prodVal (q :: kept) = true := by
      cases h1 : checkSubs ct step n d v3 H hMax1 kFuel qs prodVal (q :: kept)
      · rw [h1] at hchk; exact Bool.noConfusion hchk
      · rfl
    have hbranch2 : checkSubs ct step n d v3 H hMax1 kFuel qs (prodVal * q) kept = true := by
      rw [hbranch1] at hchk; exact hchk
    obtain ⟨hq_not_qs, hqs_nd'⟩ := List.nodup_cons.mp hqs_nd
    have hq_not_kept : q ∉ kept := fun hm =>
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.mem_cons_self ..)) (List.mem_toFinset.mpr hm)
    have hpos' : ∀ x ∈ qs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hqpos : 0 < q := hpos q (List.mem_cons_self ..)
    by_cases hqU : q ∈ U
    · have hUsub' : U.erase q ⊆ qs.toFinset := by
        intro x hx
        have hxm := hUsub (Finset.mem_of_mem_erase hx)
        rw [List.toFinset_cons] at hxm
        exact (Finset.mem_insert.mp hxm).resolve_left (Finset.ne_of_mem_erase hx)
      have hp1' : p + 1 = (prodVal * q) * (∏ x ∈ U.erase q, x) * 3 ^ j * 2 ^ k := by
        rw [hp1, ← Finset.mul_prod_erase U _ hqU]; ring
      have hdisj' : Disjoint qs.toFinset kept.toFinset :=
        Disjoint.mono_left (by rw [List.toFinset_cons]; exact Finset.subset_insert _ _) hdisj
      obtain ⟨kept', hnd', hfin', hstep'⟩ :=
        checkSubs_sound ct step n d v3 H hMax1 kFuel qs (prodVal * q) kept hbranch2
          hqs_nd' hkept_nd hdisj' hpos' (Nat.mul_pos hprod hqpos) (U.erase q) j k p
          hUsub' hj hk1 hkf hp1' hHp hple hppr hpf
      refine ⟨kept', hnd', ?_, hstep'⟩
      rw [hfin']
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, Finset.mem_erase]
      by_cases hxq : x = q
      · subst hxq; simp [hqU, hq_not_kept, hq_not_qs]
      · simp [hxq]
    · have hUsub' : U ⊆ qs.toFinset := by
        intro x hx
        have hxm := hUsub hx
        rw [List.toFinset_cons] at hxm
        exact (Finset.mem_insert.mp hxm).resolve_left (fun h => hqU (h ▸ hx))
      have hkept_nd' : (q :: kept).Nodup := List.nodup_cons.mpr ⟨hq_not_kept, hkept_nd⟩
      have hdisj' : Disjoint qs.toFinset (q :: kept).toFinset := by
        rw [List.toFinset_cons, Finset.disjoint_insert_right]
        exact ⟨by simpa [List.mem_toFinset] using hq_not_qs,
          Disjoint.mono_left (by rw [List.toFinset_cons]; exact Finset.subset_insert _ _) hdisj⟩
      obtain ⟨kept', hnd', hfin', hstep'⟩ :=
        checkSubs_sound ct step n d v3 H hMax1 kFuel qs prodVal (q :: kept) hbranch1
          hqs_nd' hkept_nd' hdisj' hpos' hprod U j k p
          hUsub' hj hk1 hkf hp1 hHp hple hppr hpf
      refine ⟨kept', hnd', ?_, hstep'⟩
      rw [hfin']
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
      by_cases hxq : x = q
      · subst hxq; simp [hqU]
      · simp [hxq]

set_option maxHeartbeats 1200000 in
private def StateValid (r tgtNum tgtDen loNum loDen n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Prop :=
  ∀ (rem : Finset ℕ),
    r ∈ rem → (∀ p ∈ rem, p ≤ r) → 19 ∉ tops → (∀ p ∈ rem, p ≠ r → ¬ 19 ∣ p + 1) →
    0 < n → 0 < d → 20 ≤ H →
    tops.Nodup → Disjoint (19 :: tops).toFinset rem →
    (∀ t ∈ tops, t.Prime ∧ 5 ≤ t) →
    (∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p) →
    (∀ p ∈ rem, isForb p = false) →
    (∀ q ∈ (19 :: tops).toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
    (∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ (19 :: tops).toFinset ∪ rem) →
    (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 →
    ((loNum : ℚ) / (loDen : ℚ)) ≤
      ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) →
    ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) <
      (tgtNum : ℚ) / (tgtDen : ℚ) →
    False

set_option maxHeartbeats 1200000 in
private lemma checkGrahamMersCut_sound (ct : DivTree) (r : ℕ)
    (skip : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (tgtNum tgtDen loNum loDen limVal kFuel : ℕ)
    (htgtN : 0 < tgtNum) (htgtD : 0 < tgtDen) (hloN : 0 < loNum) (hloD : 0 < loDen)
    (hlim_pow : limVal ≤ 2 ^ (kFuel - 1)) (hkf1 : 1 ≤ kFuel)
    (hskip : ∀ n d v3 tops H, skip n d v3 tops H = true → StateValid r tgtNum tgtDen loNum loDen n d v3 tops H) :
    ∀ (fuel num den v3 : ℕ) (tops : List ℕ) (H : ℕ),
      checkGrahamMersCut ct skip tgtNum tgtDen loNum loDen limVal kFuel fuel num den v3 tops H = true →
      ∀ (rem : Finset ℕ),
        r ∈ rem → (∀ p ∈ rem, p ≤ r) → 19 ∉ tops → (∀ p ∈ rem, p ≠ r → ¬ 19 ∣ p + 1) →
            0 < num → 0 < den → 20 ≤ H →
        tops.Nodup → Disjoint (19 :: tops).toFinset rem →
        (∀ t ∈ tops, t.Prime ∧ 5 ≤ t) →
        (∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p) →
        (∀ p ∈ rem, isForb p = false) →
        (∀ q ∈ (19 :: tops).toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
        (∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ (19 :: tops).toFinset ∪ rem) →
        (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 →
        ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) →
        ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) <
          (tgtNum : ℚ) / (tgtDen : ℚ) →
        False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [checkGrahamMersCut] at hchk
  | fuel + 1, n, d, v3, tops, H, hchk, rem, hr_mem, hr_max, h19_not, h19_on_r,
      hn_pos, hd_pos, hH20, htops_nd, hdisj, htops, hrem, hforb, huniq, hclosed, hv3, hlow, hhigh => by
    classical
    have hH5 : 5 ≤ H := by omega
    have htopsA_nd : (19 :: tops).Nodup := List.nodup_cons.mpr ⟨h19_not, htops_nd⟩
    have htopsA : ∀ t ∈ 19 :: tops, t.Prime ∧ 5 ≤ t := fun t ht => by
      rcases List.mem_cons.mp ht with rfl | hts; norm_num; exact htops t hts
    unfold checkGrahamMersCut at hchk
    cases hsk : skip n d v3 tops H
    swap
    · exact hskip n d v3 tops H hsk rem hr_mem hr_max h19_not h19_on_r hn_pos hd_pos hH20 htops_nd hdisj htops hrem hforb huniq hclosed hv3 hlow hhigh
    rw [hsk] at hchk
    simp only [forceNat_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
    have hprod_ge1 : (1 : ℚ) ≤ ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := by
      apply Finset.one_le_prod
      intro p hp
      have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast (hrem p hp).2.1
      rw [one_le_div (by linarith)]; linarith
    have hnd_lt_tgt : (n : ℚ) / (d : ℚ) < (tgtNum : ℚ) / (tgtDen : ℚ) := by
      have : (n : ℚ) / (d : ℚ) ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := by
        have hpos : (0 : ℚ) ≤ (n : ℚ) / (d : ℚ) := by positivity
        nlinarith
      linarith
    have htgt_gt : tgtDen * n < tgtNum * d := by
      have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
      have htDQ : (0 : ℚ) < tgtDen := Nat.cast_pos.mpr htgtD
      have hq : (n : ℚ) * (tgtDen : ℚ) < (tgtNum : ℚ) * (d : ℚ) := by
        rwa [div_lt_div_iff₀ hdQ htDQ] at hnd_lt_tgt
      exact_mod_cast (show (tgtDen : ℚ) * (n : ℚ) < (tgtNum : ℚ) * (d : ℚ) by linarith)
    have hble1 : Nat.ble (tgtNum * d) (tgtDen * n) = false := ble_false_of_lt htgt_gt
    rw [hble1] at hchk
    have hlo_gt : loDen * n < loNum * d := by
      by_contra hle; push Not at hle
      have hble2 : Nat.ble (loNum * d) (loDen * n) = true := Nat.ble_eq.mpr hle
      rw [hble2] at hchk
      exact Bool.noConfusion hchk
    have hble2 : Nat.ble (loNum * d) (loDen * n) = false := ble_false_of_lt hlo_gt
    rw [hble2] at hchk
    have hrem_ne : rem.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.prod_empty, mul_one] at hlow
      have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
      have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
      have hq : (loNum : ℚ) * (d : ℚ) ≤ (n : ℚ) * (loDen : ℚ) := by
        rwa [div_le_div_iff₀ hloDQ hdQ] at hlow
      have hnat : loNum * d ≤ loDen * n := by
        exact_mod_cast (show (loNum : ℚ) * (d : ℚ) ≤ (loDen : ℚ) * (n : ℚ) by linarith)
      omega
    set gapTgt := tgtNum * d - tgtDen * n
    set hTgt := (n * tgtDen) / gapTgt + 1
    set Heff := match Nat.blt H hTgt with | true => hTgt | false => H
    have hsing : n * (Heff + 1) * loDen < loNum * d * Heff := by
      cases hs : Nat.blt (n * (Heff + 1) * loDen) (loNum * d * Heff)
      · rw [hs] at hchk; exact Bool.noConfusion hchk
      · exact Nat.blt_eq.mp hs
    rw [Nat.blt_eq.mpr hsing] at hchk
    set m := tops.length + v3 + 1
    have hm_eq : (19 :: tops).length + v3 = m := by simp [m]; omega
    set M := nextMers Heff
    set nM := n * (M - 1)
    set dM := d * (M - 5)
    have hM7 : 7 ≤ M := nextMers_ge7 Heff
    have hHeff_geH : H ≤ Heff := by
      dsimp [Heff]; cases h : Nat.blt H hTgt
      · exact le_rfl
      · exact le_of_lt (Nat.blt_eq.mp h)
    have hHeff_ge5 : 5 ≤ Heff := hH5.trans hHeff_geH
    have hrem_Heff : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ Heff ≤ p := by
      intro p hp
      refine ⟨(hrem p hp).1, (hrem p hp).2.1, ?_⟩
      dsimp [Heff]; cases h : Nat.blt H hTgt
      · exact (hrem p hp).2.2
      · have hpe := Finset.mul_prod_erase rem (fun x => (((x : ℚ) + 1) / (x : ℚ))) hp
        have her_ge1 : (1 : ℚ) ≤ ∏ x ∈ rem.erase p, (((x : ℚ) + 1) / (x : ℚ)) := by
          apply Finset.one_le_prod
          intro x hx
          have hx5 : (5 : ℚ) ≤ x := by exact_mod_cast (hrem x (Finset.mem_of_mem_erase hx)).2.1
          rw [one_le_div (by linarith)]; linarith
        have hfac_lt : ((n : ℚ) / (d : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) < (tgtNum : ℚ) / (tgtDen : ℚ) := by
          have h1 : ((n : ℚ) / (d : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) ≤
              ((n : ℚ) / (d : ℚ)) * ∏ x ∈ rem, (((x : ℚ) + 1) / (x : ℚ)) := by
            rw [← hpe]
            have hpos : (0 : ℚ) ≤ ((n : ℚ) / (d : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) := by positivity
            nlinarith
          exact h1.trans_lt hhigh
        have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (by have := (hrem p hp).2.1; omega)
        have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
        have htDQ : (0 : ℚ) < tgtDen := Nat.cast_pos.mpr htgtD
        have hcross : (n : ℚ) * ((p : ℚ) + 1) * (tgtDen : ℚ) < (tgtNum : ℚ) * ((d : ℚ) * (p : ℚ)) := by
          rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hdQ hp_pos) htDQ] at hfac_lt
          linarith
        have hnat : n * (p + 1) * tgtDen < tgtNum * d * p := by
          have : ((n * (p + 1) * tgtDen : ℕ) : ℚ) < ((tgtNum * d * p : ℕ) : ℚ) := by
            push_cast; linarith
          exact_mod_cast this
        have hmul_lt : n * tgtDen < gapTgt * p := by
          have hgap_eq : gapTgt + tgtDen * n = tgtNum * d := Nat.sub_add_cancel (le_of_lt htgt_gt)
          have : n * (p + 1) * tgtDen = n * tgtDen + tgtDen * n * p := by ring
          have : tgtNum * d * p = gapTgt * p + tgtDen * n * p := by rw [← hgap_eq]; ring
          omega
        have hdiv_lt : (n * tgtDen) / gapTgt < p := Nat.div_lt_of_lt_mul (by linarith)
        change hTgt ≤ p
        dsimp [hTgt]; omega
    -- Tight Mersenne contradiction helper: for any B ≥ Heff, if nM/dM * ((B-1)/(B-2m-1)) < loNum/loDen
    have hcontra_mers : ∀ B : ℕ, Heff ≤ B → 2 * m + 1 < B →
        (∀ p ∈ rem, B ≤ p) →
        nM * (B - 1) * loDen < loNum * dM * (B - 2 * m - 1) → False := by
      intro B hBeff hBm hBrem hBineq
      have hB5 : 5 ≤ B := hHeff_ge5.trans hBeff
      have henv := rem_envelope_bound_mers hB5 htopsA_nd
        (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1, hBrem p hp⟩)
        htopsA huniq hclosed hv3
      rw [hm_eq] at henv
      have hMle : M ≤ nextMers B := nextMers_mono hBeff
      have hManti := mers_ratio_anti hM7 hMle
      have hbern := pow_ratio_le_bernoulli hBm
      have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
      have hM_eq : ((nM : ℚ) / (dM : ℚ)) = ((n : ℚ) / (d : ℚ)) * (((M : ℚ) - 1) / ((M : ℚ) - 5)) := by
        dsimp [nM, dM]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 5 ≤ M)]
        push_cast; rw [div_mul_div_comm]
      have hstep1 : ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((nM : ℚ) / (dM : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1)) := by
        have hMnn : (0 : ℚ) ≤ ((M : ℚ) - 1) / ((M : ℚ) - 5) := by
          have : (7 : ℚ) ≤ M := by exact_mod_cast hM7
          exact div_nonneg (by linarith) (by linarith)
        have hpow_nn : (0 : ℚ) ≤ (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m :=
          pow_nonneg (ratio_nonneg (by omega)) m
        rw [hM_eq, mul_assoc]
        calc _ ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := hlow
          _ ≤ ((n : ℚ) / (d : ℚ)) *
              ((((nextMers B : ℚ) - 1) / ((nextMers B : ℚ) - 5)) * (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m) :=
              mul_le_mul_of_nonneg_left henv hnd_pos.le
          _ ≤ ((n : ℚ) / (d : ℚ)) *
              ((((M : ℚ) - 1) / ((M : ℚ) - 5)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hManti hbern hpow_nn hMnn) hnd_pos.le
      have hB1Q : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hB2Q : ((B - 2 * m - 1 : ℕ) : ℚ) = (B : ℚ) - 2 * (m : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hden_pos : (0 : ℚ) < (B : ℚ) - 2 * (m : ℚ) - 1 := by
        have : 2 * (m : ℚ) + 1 < B := by exact_mod_cast hBm
        linarith
      have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
      have hdMQ : (0 : ℚ) < dM := Nat.cast_pos.mpr (Nat.mul_pos hd_pos (by omega))
      have hcross_le : (loNum : ℚ) * ((dM : ℚ) * ((B : ℚ) - 2 * (m : ℚ) - 1)) ≤
          ((nM : ℚ) * ((B : ℚ) - 1)) * (loDen : ℚ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hloDQ (mul_pos hdMQ hden_pos)] at hstep1
        exact hstep1
      have hstrictQ : ((nM * (B - 1) * loDen : ℕ) : ℚ) < ((loNum * dM * (B - 2 * m - 1) : ℕ) : ℚ) := by
        exact_mod_cast hBineq
      push_cast at hstrictQ
      rw [hB1Q, hB2Q] at hstrictQ
      linarith
    -- Fallback coarse contradiction helper (using m + 2)
    have hcontra_coarse : ∀ B : ℕ, 7 ≤ B → 2 * (m + 2) + 1 < B →
        (∀ p ∈ rem, B ≤ p) →
        n * (B - 1) * loDen < loNum * d * (B - 2 * (m + 2) - 1) → False := by
      intro B hB7 hBm hBrem hBineq
      have hB5 : 5 ≤ B := by omega
      have henv := rem_envelope_bound_mers hB5 htopsA_nd
        (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1, hBrem p hp⟩)
        htopsA huniq hclosed hv3
      rw [hm_eq] at henv
      have hMleB : B ≤ nextMers B := nextMers_geH B
      have hMantiB := mers_ratio_anti hB7 hMleB
      have hbern := pow_ratio_le_bernoulli (H := B) (m := m) (by omega)
      have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
      have hBnn : (0 : ℚ) ≤ ((B : ℚ) - 1) / ((B : ℚ) - 5) := by
        have : (7 : ℚ) ≤ B := by exact_mod_cast hB7
        exact div_nonneg (by linarith) (by linarith)
      have hpow_nn : (0 : ℚ) ≤ (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m :=
        pow_nonneg (ratio_nonneg (by omega)) m
      -- Key algebra: ((B-1)/(B-5)) * ((B-1)/(B-2m-1)) ≤ (B-1)/(B-2m-5) when 2m+5 < B!
      have hprod_le : (((B : ℚ) - 1) / ((B : ℚ) - 5)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1)) ≤
          ((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1) := by
        have hBQ : 2 * ((m + 2 : ℕ) : ℚ) + 1 < B := by exact_mod_cast hBm
        push_cast at hBQ ⊢
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hstep1 : ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1)) := by
        calc _ ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := hlow
          _ ≤ ((n : ℚ) / (d : ℚ)) *
              ((((nextMers B : ℚ) - 1) / ((nextMers B : ℚ) - 5)) * (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m) :=
              mul_le_mul_of_nonneg_left henv hnd_pos.le
          _ ≤ ((n : ℚ) / (d : ℚ)) *
              ((((B : ℚ) - 1) / ((B : ℚ) - 5)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hMantiB hbern hpow_nn hBnn) hnd_pos.le
          _ ≤ ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1)) :=
              mul_le_mul_of_nonneg_left hprod_le hnd_pos.le
      have hB1Q : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hB2Q : ((B - 2 * (m + 2) - 1 : ℕ) : ℚ) = (B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hden_pos : (0 : ℚ) < (B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1 := by
        have : 2 * ((m + 2 : ℕ) : ℚ) + 1 < B := by exact_mod_cast hBm
        linarith
      have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
      have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
      have hcross_le : (loNum : ℚ) * ((d : ℚ) * ((B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1)) ≤
          ((n : ℚ) * ((B : ℚ) - 1)) * (loDen : ℚ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hloDQ (mul_pos hdQ hden_pos)] at hstep1
        exact hstep1
      have hstrictQ : ((n * (B - 1) * loDen : ℕ) : ℚ) < ((loNum * d * (B - 2 * (m + 2) - 1) : ℕ) : ℚ) := by
        exact_mod_cast hBineq
      push_cast at hstrictQ hcross_le
      rw [hB1Q, hB2Q] at hstrictQ
      push_cast at hstrictQ
      linarith
    -- Check the early pruned branch
    cases hpr : (match Nat.beq m 0 with
      | true => Nat.blt (nM * loDen) (loNum * dM)
      | false =>
        match Nat.blt (2 * m + 1) Heff with
        | false => false
        | true => Nat.blt (nM * (Heff - 1) * loDen) (loNum * dM * (Heff - 2 * m - 1)))
    · rw [hpr] at hchk
      set useTight := match Nat.blt 0 m with | false => false | true => Nat.blt (nM * loDen) (loNum * dM)
      set hMax1 := match useTight with
        | true => (match Nat.ble ((2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) (2 * m + 2) with
            | true => 2 * m + 2 | false => (2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) + 1
        | false => (match Nat.ble ((2 * (m + 2) * loNum * d) / (loNum * d - n * loDen) + 2) (2 * (m + 2) + 2) with
            | true => 2 * (m + 2) + 2 | false => (2 * (m + 2) * loNum * d) / (loNum * d - n * loDen) + 2) + 1
      have hlim_gt : hMax1 < limVal := by
        by_contra hle; push Not at hle
        have hb : Nat.ble limVal hMax1 = true := Nat.ble_eq.mpr hle
        rw [hb] at hchk
        exact Bool.noConfusion hchk
      have hble3 : Nat.ble limVal hMax1 = false := ble_false_of_lt hlim_gt
      rw [hble3] at hchk
      let p0 := rem.min' hrem_ne
      have hp0_mem : p0 ∈ rem := rem.min'_mem hrem_ne
      have hp0_pr := (hrem p0 hp0_mem).1
      have hp0_5 := (hrem p0 hp0_mem).2.1
      have hp0_Heff := (hrem_Heff p0 hp0_mem).2.2
      have hp0_le_hMax : p0 + 1 ≤ hMax1 := by
        by_contra hgt; push Not at hgt
        have hall_ge : ∀ p ∈ rem, hMax1 ≤ p := fun p hp => by
          have := rem.min'_le p hp; omega
        -- Split on useTight!
        cases hut : useTight
        · -- Coarse branch (m2 = m + 2)
          have hMax1_eq : hMax1 = (match Nat.ble ((2 * (m + 2) * loNum * d) / (loNum * d - n * loDen) + 2) (2 * (m + 2) + 2) with
              | true => 2 * (m + 2) + 2 | false => (2 * (m + 2) * loNum * d) / (loNum * d - n * loDen) + 2) + 1 := by
            dsimp [hMax1]; rw [hut]
          set m2 := m + 2
          set diff := loNum * d - n * loDen
          set hRaw := (2 * m2 * loNum * d) / diff + 2
          set hMin := 2 * m2 + 2
          set hMax := match Nat.ble hRaw hMin with | true => hMin | false => hRaw
          have hMax_ge_min : hMin ≤ hMax := by
            dsimp [hMax]; cases h : Nat.ble hRaw hMin
            · change hMin ≤ hRaw
              have : ¬ hRaw ≤ hMin := fun hm => by rw [Nat.ble_eq.mpr hm] at h; exact Bool.noConfusion h
              omega
            · exact le_rfl
          have hMax_ge_raw : hRaw ≤ hMax := by
            dsimp [hMax]; cases h : Nat.ble hRaw hMin
            · exact le_rfl
            · exact Nat.ble_eq.mp h
          have hnlo_lt : n * loDen < loNum * d := by linarith
          have hdiff_pos : 0 < diff := by dsimp [diff]; omega
          have hdiff_mul : 2 * m2 * loNum * d < diff * hMax := by
            have hstep : (2 * m2 * loNum * d) / diff + 1 ≤ hMax := by dsimp [hRaw] at hMax_ge_raw; omega
            have hle : ((2 * m2 * loNum * d) / diff + 1) * diff ≤ hMax * diff := Nat.mul_le_mul_right diff hstep
            have hlt2 : 2 * m2 * loNum * d < ((2 * m2 * loNum * d) / diff + 1) * diff := by
              have : ((2 * m2 * loNum * d) / diff + 1) * diff = diff * ((2 * m2 * loNum * d) / diff) + diff := by ring
              rw [this]; have := Nat.div_add_mod (2 * m2 * loNum * d) diff; have := Nat.mod_lt (2 * m2 * loNum * d) hdiff_pos; omega
            nlinarith
          have hineq : n * (hMax1 - 1) * loDen < loNum * d * (hMax1 - 2 * m2 - 1) := by
            have hs1 : hMax1 - 1 = hMax := by rw [hMax1_eq]; exact Nat.add_sub_cancel hMax 1
            have hs2 : hMax1 - 2 * m2 - 1 = hMax - 2 * m2 := by rw [hMax1_eq]; omega
            rw [hs1, hs2]
            have hdiff_eq : diff + n * loDen = loNum * d := by dsimp [diff]; omega
            have h2m_le : 2 * m2 ≤ hMax := by dsimp [hMin] at hMax_ge_min; omega
            have hmul_sub : loNum * d * (hMax - 2 * m2) + loNum * d * (2 * m2) = loNum * d * hMax := by
              rw [← Nat.mul_add, Nat.sub_add_cancel h2m_le]
            have hmul_diff : diff * hMax + n * loDen * hMax = loNum * d * hMax := by
              rw [← Nat.add_mul, hdiff_eq]
            have : n * hMax * loDen = n * loDen * hMax := by ring
            have : loNum * d * (2 * m2) = 2 * m2 * loNum * d := by ring
            omega
          exact hcontra_coarse hMax1 (by rw [hMax1_eq]; dsimp [hMin] at hMax_ge_min; omega)
            (by rw [hMax1_eq]; dsimp [hMin] at hMax_ge_min; omega) hall_ge hineq
        · -- Tight branch (using M, nM, dM, m)
          have hMax1_eq : hMax1 = (match Nat.ble ((2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) (2 * m + 2) with
              | true => 2 * m + 2 | false => (2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) + 1 := by
            dsimp [hMax1]; rw [hut]
          have hnM_lt : nM * loDen < loNum * dM := by
            dsimp [useTight] at hut
            cases hm0 : Nat.blt 0 m
            · rw [hm0] at hut; exact Bool.noConfusion hut
            · rw [hm0] at hut; exact Nat.blt_eq.mp hut
          set diff := loNum * dM - nM * loDen
          set hRaw := (2 * m * loNum * dM) / diff + 2
          set hMin := 2 * m + 2
          set hMax := match Nat.ble hRaw hMin with | true => hMin | false => hRaw
          have hMax_ge_min : hMin ≤ hMax := by
            dsimp [hMax]; cases h : Nat.ble hRaw hMin
            · change hMin ≤ hRaw
              have : ¬ hRaw ≤ hMin := fun hm => by rw [Nat.ble_eq.mpr hm] at h; exact Bool.noConfusion h
              omega
            · exact le_rfl
          have hMax_ge_raw : hRaw ≤ hMax := by
            dsimp [hMax]; cases h : Nat.ble hRaw hMin
            · exact le_rfl
            · exact Nat.ble_eq.mp h
          have hdiff_pos : 0 < diff := by dsimp [diff]; omega
          have hdiff_mul : 2 * m * loNum * dM < diff * hMax := by
            have hstep : (2 * m * loNum * dM) / diff + 1 ≤ hMax := by dsimp [hRaw] at hMax_ge_raw; omega
            have hle : ((2 * m * loNum * dM) / diff + 1) * diff ≤ hMax * diff := Nat.mul_le_mul_right diff hstep
            have hlt2 : 2 * m * loNum * dM < ((2 * m * loNum * dM) / diff + 1) * diff := by
              have : ((2 * m * loNum * dM) / diff + 1) * diff = diff * ((2 * m * loNum * dM) / diff) + diff := by ring
              rw [this]; have := Nat.div_add_mod (2 * m * loNum * dM) diff; have := Nat.mod_lt (2 * m * loNum * dM) hdiff_pos; omega
            nlinarith
          have hineq : nM * (hMax1 - 1) * loDen < loNum * dM * (hMax1 - 2 * m - 1) := by
            have hs1 : hMax1 - 1 = hMax := by rw [hMax1_eq]; exact Nat.add_sub_cancel hMax 1
            have hs2 : hMax1 - 2 * m - 1 = hMax - 2 * m := by rw [hMax1_eq]; omega
            rw [hs1, hs2]
            have hdiff_eq : diff + nM * loDen = loNum * dM := by dsimp [diff]; omega
            have h2m_le : 2 * m ≤ hMax := by dsimp [hMin] at hMax_ge_min; omega
            have hmul_sub : loNum * dM * (hMax - 2 * m) + loNum * dM * (2 * m) = loNum * dM * hMax := by
              rw [← Nat.mul_add, Nat.sub_add_cancel h2m_le]
            have hmul_diff : diff * hMax + nM * loDen * hMax = loNum * dM * hMax := by
              rw [← Nat.add_mul, hdiff_eq]
            have : nM * hMax * loDen = nM * loDen * hMax := by ring
            have : loNum * dM * (2 * m) = 2 * m * loNum * dM := by ring
            omega
          have hMax1_gt_2m : 2 * m + 1 < hMax1 := by
            rw [hMax1_eq]; dsimp [hMin] at hMax_ge_min; omega
          by_cases hle : Heff ≤ hMax1
          · exact hcontra_mers hMax1 hle hMax1_gt_2m hall_ge hineq
          · have hlt : hMax1 < Heff := by omega
            have hineq_eff : nM * (Heff - 1) * loDen < loNum * dM * (Heff - 2 * m - 1) := by
              have h1 : nM * (Heff - 1) * loDen = nM * (hMax1 - 1) * loDen + (Heff - hMax1) * (nM * loDen) := by
                zify [show 1 ≤ hMax1 by omega, show 1 ≤ Heff by omega, show hMax1 ≤ Heff by omega]; ring
              have h2 : loNum * dM * (Heff - 2 * m - 1) = loNum * dM * (hMax1 - 2 * m - 1) + (Heff - hMax1) * (loNum * dM) := by
                have hsub : (Heff - 2 * m - 1) = (hMax1 - 2 * m - 1) + (Heff - hMax1) := by omega
                rw [hsub, Nat.mul_add, Nat.mul_comm (Heff - hMax1)]
              have h3 : (Heff - hMax1) * (nM * loDen) < (Heff - hMax1) * (loNum * dM) :=
                Nat.mul_lt_mul_of_pos_left hnM_lt (by omega)
              omega
            exact hcontra_mers Heff le_rfl (by omega) (fun p hp => (hrem_Heff p hp).2.2) hineq_eff
      -- Exact same branching step as checkGraham_sound_noq!
      have hp0_ne_r : p0 ≠ r := by
        intro heq
        have hrem_eq : rem = {r} := by
          ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx
            have h1 : p0 ≤ x := rem.min'_le x hx
            have h2 : x ≤ r := hr_max x hx
            omega
          · rintro rfl; exact hr_mem
        have hprod1 : ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) = ((r : ℚ) + 1) / (r : ℚ) := by
          rw [hrem_eq, Finset.prod_singleton]
        rw [hprod1] at hlow
        have hr_ge : Heff ≤ r := (hrem_Heff r hr_mem).2.2
        have hmono : ((r : ℚ) + 1) / (r : ℚ) ≤ ((Heff : ℚ) + 1) / (Heff : ℚ) := by
          have hr_pos : (0 : ℚ) < r := Nat.cast_pos.mpr (by omega)
          have hHeff_pos : (0 : ℚ) < Heff := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hr_pos hHeff_pos]
          have : (Heff : ℚ) ≤ r := by exact_mod_cast hr_ge
          nlinarith
        have hle1 : ((loNum : ℚ) / (loDen : ℚ)) ≤ ((n : ℚ) / (d : ℚ)) * (((Heff : ℚ) + 1) / (Heff : ℚ)) :=
          hlow.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
        have hHeff_pos : (0 : ℚ) < Heff := Nat.cast_pos.mpr (by omega)
        have hd_posQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
        rw [div_mul_div_comm, div_le_div_iff₀ (Nat.cast_pos.mpr hloD) (mul_pos hd_posQ hHeff_pos)] at hle1
        have hstrict : ((n * (Heff + 1) * loDen : ℕ) : ℚ) < ((loNum * d * Heff : ℕ) : ℚ) := by exact_mod_cast hsing
        push_cast at hstrict
        linarith
      let U := (p0 + 1).primeFactors.filter (fun l => 3 < l)
      have hU_sub : U ⊆ tops.toFinset := by
        intro l hl
        obtain ⟨hlpf, hl3⟩ := Finset.mem_filter.mp hl
        have hlpr := Nat.prime_of_mem_primeFactors hlpf
        have hld := Nat.dvd_of_mem_primeFactors hlpf
        have hlU := hclosed p0 hp0_mem l hlpr hl3 hld
        rcases Finset.mem_union.mp hlU with hlt | hlR
        · rw [List.toFinset_cons] at hlt
          rcases Finset.mem_insert.mp hlt with rfl | hlt'
          · exact absurd hld (h19_on_r p0 hp0_mem hp0_ne_r)
          · exact hlt'
        · exfalso
          have h2l : 2 * l ∣ p0 + 1 := two_mul_dvd_succ hp0_pr (by omega) hlpr (by omega) hld
          have hle1 : 2 * l ≤ p0 + 1 := Nat.le_of_dvd (by omega) h2l
          have hle2 : p0 ≤ l := rem.min'_le l hlR
          omega
      have hU_fac1 : ∀ x ∈ U, (p0 + 1).factorization x = 1 := by
        intro x hx
        have hxpf := (Finset.mem_filter.mp hx).1
        have hxpr := Nat.prime_of_mem_primeFactors hxpf
        have hxd := Nat.dvd_of_mem_primeFactors hxpf
        have hge1 : 1 ≤ (p0 + 1).factorization x := hxpr.factorization_pos_of_dvd (by omega) hxd
        have hle1 : (p0 + 1).factorization x ≤ 1 := by
          have hs := Finset.single_le_sum (f := fun y => (y + 1).factorization x)
            (fun _ _ => Nat.zero_le _) hp0_mem
          have hxA : x ∈ (19 :: tops).toFinset := by
            rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem (hU_sub hx)
          exact hs.trans (huniq x (Finset.mem_union_left rem hxA))
        omega
      let j := (p0 + 1).factorization 3
      let k := (p0 + 1).factorization 2
      have hj_le : j ≤ v3 := by
        have hs := Finset.single_le_sum (f := fun y => (y + 1).factorization 3) (fun _ _ => Nat.zero_le _) hp0_mem
        dsimp [j]; omega
      have hk_ge1 : 1 ≤ k := by
        have h2d : 2 ∣ p0 + 1 := by rcases hp0_pr.eq_two_or_odd with h2 | _ <;> omega
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2d
      have hk_lt : k < kFuel := by
        have h2k_dvd : 2 ^ k ∣ p0 + 1 := Nat.ordProj_dvd (p0 + 1) 2
        have h2k_le : 2 ^ k ≤ p0 + 1 := Nat.le_of_dvd (by omega) h2k_dvd
        have h2k_lt : 2 ^ k < 2 ^ (kFuel - 1) := by omega
        have hklt' : k < kFuel - 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2k_lt
        omega
      have hp0_fac : p0 + 1 = 1 * (∏ x ∈ U, x) * 3 ^ j * 2 ^ k := by
        have hrec := Nat.prod_factorization_pow_eq_self (by omega : p0 + 1 ≠ 0)
        rw [Finsupp.prod] at hrec
        have hsupp_eq : (p0 + 1).factorization.support = (p0 + 1).primeFactors :=
          Nat.support_factorization (p0 + 1)
        rw [hsupp_eq] at hrec
        have hpart : (p0 + 1).primeFactors = U ∪ ((p0 + 1).primeFactors.filter (fun l => l ≤ 3)) := by
          ext l; simp only [U, Finset.mem_union, Finset.mem_filter]
          have htri : 3 < l ∨ l ≤ 3 := by omega
          tauto
        have hdisjU : Disjoint U ((p0 + 1).primeFactors.filter (fun l => l ≤ 3)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hx2).2; omega
        rw [hpart, Finset.prod_union hdisjU] at hrec
        have hprodU : ∏ x ∈ U, x ^ (p0 + 1).factorization x = ∏ x ∈ U, x :=
          Finset.prod_congr rfl fun x hx => by rw [hU_fac1 x hx, pow_one]
        have hle3_sub : (p0 + 1).primeFactors.filter (fun l => l ≤ 3) ⊆ {2, 3} := by
          intro l hl
          have hlpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hl).1
          have hll3 := (Finset.mem_filter.mp hl).2
          have := hlpr.two_le
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hprod23 : ∏ l ∈ (p0 + 1).primeFactors.filter (fun l => l ≤ 3), l ^ (p0 + 1).factorization l =
            2 ^ k * 3 ^ j := by
          have h := Finset.prod_subset hle3_sub (f := fun l => l ^ (p0 + 1).factorization l) (by
            intro l hl hnot
            have : (p0 + 1).factorization l = 0 := by
              by_contra hne
              have hlpf : l ∈ (p0 + 1).primeFactors := by
                rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
              have hll3 : l ≤ 3 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hl; omega
              exact hnot (Finset.mem_filter.mpr ⟨hlpf, hll3⟩)
            rw [this, pow_zero])
          rw [h, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
        rw [hprodU, hprod23] at hrec
        rw [← hrec]; ring
      obtain ⟨kept', hkept'_nd, hkept'_fin, hstep_ok⟩ :=
        checkSubs_sound ct (checkGrahamMersCut ct skip tgtNum tgtDen loNum loDen limVal kFuel fuel)
          n d v3 Heff hMax1 kFuel tops 1 [] hchk htops_nd List.nodup_nil
          (Finset.disjoint_empty_right _) (fun t ht => by have := (htops t ht).2; omega)
          Nat.zero_lt_one U j k p0 hU_sub hj_le hk_ge1 hk_lt hp0_fac hp0_Heff hp0_le_hMax hp0_pr (hforb p0 hp0_mem)
      have hkept'_fin' : kept'.toFinset = tops.toFinset \ U := by simpa using hkept'_fin
      have hp0_not_kept' : p0 ∉ kept' := by
        intro hm
        have h1 : p0 ∈ tops.toFinset := (Finset.mem_sdiff.mp (hkept'_fin' ▸ List.mem_toFinset.mpr hm)).1
        exact Finset.disjoint_left.mp hdisj (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem h1) hp0_mem
      have htops'_nd : (p0 :: kept').Nodup := List.nodup_cons.mpr ⟨hp0_not_kept', hkept'_nd⟩
      have h19_not' : 19 ∉ p0 :: kept' := by
        intro hm
        rcases List.mem_cons.mp hm with h19p0 | h19k
        · have : 20 ≤ p0 := hH20.trans (hrem p0 hp0_mem).2.2; omega
        · exact h19_not (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hkept'_fin' ▸ List.mem_toFinset.mpr h19k)).1)
      have hdisj' : Disjoint (19 :: p0 :: kept').toFinset (rem.erase p0) := by
        rw [List.toFinset_cons, List.toFinset_cons, Finset.disjoint_insert_left, Finset.disjoint_insert_left]
        refine ⟨fun h19r => Finset.disjoint_left.mp hdisj (by rw [List.toFinset_cons]; exact Finset.mem_insert_self ..) (Finset.mem_of_mem_erase h19r),
                Finset.notMem_erase p0 rem, ?_⟩
        rw [hkept'_fin']
        exact Disjoint.mono (Finset.sdiff_subset.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert _ _)) (Finset.erase_subset p0 rem) hdisj
      have htops' : ∀ t ∈ p0 :: kept', t.Prime ∧ 5 ≤ t := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | htk
        · exact ⟨hp0_pr, hp0_5⟩
        · have htT : t ∈ tops := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hkept'_fin' ▸ List.mem_toFinset.mpr htk)).1
          exact htops t htT
      have hrem' : ∀ p ∈ rem.erase p0, p.Prime ∧ 5 ≤ p ∧ p0 + 1 ≤ p := by
        intro p hp
        have hpm := Finset.mem_of_mem_erase hp
        have hne := Finset.ne_of_mem_erase hp
        have hle := rem.min'_le p hpm
        exact ⟨(hrem p hpm).1, (hrem p hpm).2.1, by omega⟩
      have hunion_sub : (19 :: p0 :: kept').toFinset ∪ rem.erase p0 ⊆ (19 :: tops).toFinset ∪ rem := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rw [List.toFinset_cons, List.toFinset_cons] at hx1
          rcases Finset.mem_insert.mp hx1 with rfl | hx1'
          · exact Finset.mem_union_left _ (by rw [List.toFinset_cons]; exact Finset.mem_insert_self ..)
          · rcases Finset.mem_insert.mp hx1' with rfl | hxk
            · exact Finset.mem_union_right _ hp0_mem
            · exact Finset.mem_union_left _ (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp (hkept'_fin' ▸ hxk)).1)
        · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hx2)
      have huniq' : ∀ q ∈ (19 :: p0 :: kept').toFinset ∪ rem.erase p0,
          (∑ p ∈ rem.erase p0, (p + 1).factorization q) ≤ 1 := fun q hq =>
        (Finset.sum_le_sum_of_subset (Finset.erase_subset p0 rem)).trans (huniq q (hunion_sub hq))
      have hclosed' : ∀ p ∈ rem.erase p0, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
          l ∈ (19 :: p0 :: kept').toFinset ∪ rem.erase p0 := by
        intro p hp l hlpr hl3 hld
        have hpm := Finset.mem_of_mem_erase hp
        have hlU := hclosed p hpm l hlpr hl3 hld
        have hl_not_U : l ∉ U := by
          intro hlInU
          have hld0 : l ∣ p0 + 1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hlInU).1
          have hv0 : 1 ≤ (p0 + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hld0
          have hv1 : 1 ≤ (p + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hld
          have hsub : ({p0, p} : Finset ℕ) ⊆ rem := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl; exact hp0_mem; exact hpm
          have hs := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization l) hsub
          rw [Finset.sum_pair (Finset.ne_of_mem_erase hp).symm] at hs
          have hu := huniq l hlU
          omega
        rcases Finset.mem_union.mp hlU with hlt | hlR
        · rw [List.toFinset_cons] at hlt
          rcases Finset.mem_insert.mp hlt with rfl | hlt'
          · exact Finset.mem_union_left _ (by rw [List.toFinset_cons]; exact Finset.mem_insert_self ..)
          · apply Finset.mem_union_left
            rw [List.toFinset_cons, List.toFinset_cons]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hkept'_fin' ▸ Finset.mem_sdiff.mpr ⟨hlt', hl_not_U⟩))
        · by_cases hlp0 : l = p0
          · subst hlp0
            apply Finset.mem_union_left
            rw [List.toFinset_cons, List.toFinset_cons]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlp0, hlR⟩)
      have hv3' : (∑ p ∈ rem.erase p0, (p + 1).factorization 3) ≤ v3 - j := by
        have hs := Finset.sum_erase_add rem (fun y => (y + 1).factorization 3) hp0_mem
        change (∑ p ∈ rem.erase p0, (p + 1).factorization 3) + j = _ at hs
        omega
      have hprod_eq : (((n * (p0 + 1) : ℕ) : ℚ) / ((d * p0 : ℕ) : ℚ)) *
          (∏ p ∈ rem.erase p0, (((p : ℚ) + 1) / (p : ℚ))) =
          ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
        rw [← Finset.mul_prod_erase rem (fun p => (((p : ℚ) + 1) / (p : ℚ))) hp0_mem]
        push_cast
        have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hpQ : (p0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hdQ, hpQ]
      exact checkGrahamMersCut_sound ct r skip tgtNum tgtDen loNum loDen limVal kFuel htgtN htgtD hloN hloD
        hlim_pow hkf1 hskip fuel (n * (p0 + 1)) (d * p0) (v3 - j) (p0 :: kept') (p0 + 1)
        hstep_ok (rem.erase p0) (Finset.mem_erase.mpr ⟨hp0_ne_r.symm, hr_mem⟩)
        (fun p hp => hr_max p (Finset.mem_of_mem_erase hp)) h19_not'
        (fun p hp hne => h19_on_r p (Finset.mem_of_mem_erase hp) hne)
        (Nat.mul_pos hn_pos (by omega)) (Nat.mul_pos hd_pos (by omega))
        (by omega) htops'_nd hdisj' htops' hrem' (fun p hp => hforb p (Finset.mem_of_mem_erase hp))
        huniq' hclosed' hv3'
        (hprod_eq ▸ hlow) (hprod_eq ▸ hhigh)
    · -- Pruned branch!
      cases hm0 : Nat.beq m 0
      · rw [hm0] at hpr
        cases h1 : Nat.blt (2 * m + 1) Heff
        · rw [h1] at hpr; exact Bool.noConfusion hpr
        · rw [h1] at hpr
          exact hcontra_mers Heff le_rfl (Nat.blt_eq.mp h1) (fun p hp => (hrem_Heff p hp).2.2) (Nat.blt_eq.mp hpr)
      · rw [hm0] at hpr
        have hm_eq0 : m = 0 := Nat.eq_of_beq_eq_true hm0
        have hlt := Nat.blt_eq.mp hpr
        have h1 : nM * (Heff - 1) * loDen < loNum * dM * (Heff - 2 * m - 1) := by
          rw [hm_eq0]; simp only [mul_zero, Nat.sub_zero]
          have hH1 : 0 < Heff - 1 := by omega
          calc nM * (Heff - 1) * loDen = (nM * loDen) * (Heff - 1) := by ring
            _ < (loNum * dM) * (Heff - 1) := Nat.mul_lt_mul_of_pos_right hlt hH1
            _ = loNum * dM * (Heff - 1) := by ring
        exact hcontra_mers Heff le_rfl (by omega) (fun p hp => (hrem_Heff p hp).2.2) h1







private lemma beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma hconst :
    0 < tN ∧ 0 < tD ∧ 0 < loN ∧ 0 < loD ∧ limV ≤ 2 ^ (kF - 1) ∧ 1 ≤ kF := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma c1186569_dvd {l : ℕ} (hl : l.Prime) (h : l ∣ 1186569) :
    l = 3 ∨ l = 19 ∨ l = 257 := by
  have hfac : (1186569 : ℕ) = 3 ^ 5 * 19 * 257 := by decide
  rw [hfac] at h
  rcases hl.dvd_mul.mp h with h1 | h257
  · rcases hl.dvd_mul.mp h1 with h3 | h19
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow h3))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h19))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h257))

private lemma c1186569_fac_le_one {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    (1186569 : ℕ).factorization q ≤ 1 := by
  by_cases hd : q ∣ 1186569
  · rcases c1186569_dvd hq hd with rfl | rfl | rfl
    · omega
    all_goals
      by_contra hgt; push Not at hgt
      have hd2 := (hq.pow_dvd_iff_le_factorization (by decide)).mpr hgt
      revert hd2; decide
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le 1

private lemma dvd_two_pow_add_one_257 {a : ℕ} (ha : a % 16 = 8) : 257 ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 16 * k + 8 := ⟨a / 16, by omega⟩
  rw [hk]; clear hk ha
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 ^ (16 * (k + 1) + 8) + 1 = 2 ^ 16 * (2 ^ (16 * k + 8) + 1) - (2 ^ 16 - 1) := by
      have : 16 * (k + 1) + 8 = 16 + (16 * k + 8) := by omega
      rw [this, pow_add]
      have h1 : 1 ≤ 2 ^ 16 := by decide
      omega
    have h257 : 257 ∣ 2 ^ 16 - 1 := by decide
    rw [hstep]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right ih (2 ^ 16)) h257

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem solve : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro T P U V D r a hDpos hDdvd ha128 ha16 hT hrpr hrnot hr16 hrdvd _ hr304 h23not h31in
  have hTpos : ∀ q ∈ T, 0 < q := fun q hq => (hT q hq).1.pos
  have hPpos : 0 < P := Finset.prod_pos hTpos
  have hUpos : 0 < U := Finset.prod_pos fun q _ => Nat.succ_pos q
  have hVpos : 0 < V := Nat.ordCompl_pos 2 hUpos.ne'
  have hU_eq : 2 ^ U.factorization 2 * V = U := Nat.ordProj_mul_ordCompl_eq_self U 2
  have hsum_eq_pow : 2 * 1048576 * U + V = (2 ^ a + 1) * V := by
    have h21 : 2 ^ a = 2 * 1048576 * 2 ^ U.factorization 2 := by
      show 2 ^ (21 + U.factorization 2) = 2 * 1048576 * 2 ^ U.factorization 2
      rw [pow_add]; norm_num
    calc 2 * 1048576 * U + V
        = 2 * 1048576 * (2 ^ U.factorization 2 * V) + V := by rw [hU_eq]
      _ = (2 * 1048576 * 2 ^ U.factorization 2 + 1) * V := by ring
      _ = (2 ^ a + 1) * V := by rw [h21]
  have hD_le : 2 * 1048576 * U + V < 2 * 1186569 * P := by omega
  have hDr1 : D * (r + 1) = 2 * 1186569 * P := by
    have hq_pos : 1 ≤ (2 * 1186569 * P) / D := Nat.div_pos (Nat.le_of_dvd (by positivity) hDdvd) hDpos
    have hr1 : r + 1 = (2 * 1186569 * P) / D := by omega
    rw [hr1, Nat.mul_div_cancel' hDdvd]
  have hbal_V : (2 ^ a + 1) * V * (r + 1) = 2 * 1186569 * P * r := by
    have h1 : D + (2 ^ a + 1) * V = 2 * 1186569 * P := by
      rw [← hsum_eq_pow]; omega
    have h2 : (D + (2 ^ a + 1) * V) * (r + 1) = 2 * 1186569 * P * (r + 1) := congrArg (· * (r + 1)) h1
    rw [add_mul, hDr1] at h2
    linarith
  have hbal_Q : (2 ^ a + 1) * 1048576 * (U * (r + 1)) = 2 ^ a * 1186569 * (P * r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    have h2a : 2 ^ a = 2097152 * 2 ^ U.factorization 2 := by
      show 2 ^ (21 + U.factorization 2) = 2097152 * 2 ^ U.factorization 2
      rw [pow_add]; norm_num
    calc 2 * ((2 ^ a + 1) * 1048576 * (U * (r + 1)))
        = 2097152 * ((2 ^ a + 1) * (2 ^ U.factorization 2 * V) * (r + 1)) := by rw [hU_eq]; ring
      _ = 2097152 * 2 ^ U.factorization 2 * ((2 ^ a + 1) * V * (r + 1)) := by ring
      _ = 2 ^ a * (2 * 1186569 * P * r) := by rw [← h2a, hbal_V]
      _ = 2 * (2 ^ a * 1186569 * (P * r)) := by ring
  have hr_not_T : r ∉ T := fun hrT => lt_irrefl r (hT r hrT).2.2.2.2
  set Q := insert r T
  have hQ_prod : ∏ q ∈ Q, q = P * r := by rw [Finset.prod_insert hr_not_T, mul_comm]
  have hQ_succ : ∏ q ∈ Q, (q + 1) = U * (r + 1) := by rw [Finset.prod_insert hr_not_T, mul_comm]
  have hQ_spec : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ) ∧ q ≤ r := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · refine ⟨hrpr, ?_, ?_, ?_, le_rfl⟩
      · intro h; rw [h] at hrnot; exact hrnot (by decide)
      · intro h; rw [h] at hrnot; exact hrnot (by decide)
      · intro h; exact hrnot (by simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
    · have ht := hT q hqT
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.le⟩
  have h31_Q : 31 ∈ Q := Finset.mem_insert_of_mem h31in
  have hr_gt31 : 31 < r := (hT 31 h31in).2.2.2.2
  have hQpos : ∀ q ∈ Q, 0 < q := fun q hq => (hQ_spec q hq).1.pos
  have hQLpos : 0 < ∏ q ∈ Q, (q + 1) := Finset.prod_pos fun q _ => Nat.succ_pos q
  have hQPpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos hQpos
  have h257_dvd : 257 ∣ 2 ^ a + 1 := dvd_two_pow_add_one_257 ha16
  have hdvd_Q : 257 * (∏ q ∈ Q, (q + 1)) ∣ 2 ^ a * 1186569 * (∏ q ∈ Q, q) := by
    obtain ⟨m, hm⟩ := h257_dvd
    refine ⟨m * 1048576, ?_⟩
    calc 2 ^ a * 1186569 * (∏ q ∈ Q, q)
        = (2 ^ a + 1) * 1048576 * (U * (r + 1)) := by rw [hQ_prod]; exact hbal_Q.symm
      _ = (257 * m) * 1048576 * (U * (r + 1)) := by rw [hm]
      _ = 257 * (∏ q ∈ Q, (q + 1)) * (m * 1048576) := by rw [hQ_succ]; ring
  have hsumQ : ∀ l : ℕ, (∏ q ∈ Q, (q + 1)).factorization l = ∑ q ∈ Q, (q + 1).factorization l := fun l => by
    rw [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply]
  have hPQ_fac : ∀ l : ℕ, l.Prime → (∏ q ∈ Q, q).factorization l = if l ∈ Q then 1 else 0 := fun l hl => by
    rw [Nat.factorization_prod (fun q hq => (hQpos q hq).ne'), Finsupp.finsetSum_apply]
    have hpt : ∀ q ∈ Q, q.factorization l = if q = l then 1 else 0 := fun q hq => by
      rw [(hQ_spec q hq).1.factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hpt]; simp [eq_comm]
  have hRQ_fac : ∀ l : ℕ, l.Prime → 3 < l →
      (2 ^ a * 1186569 * (∏ q ∈ Q, q)).factorization l =
      (1186569 : ℕ).factorization l + (if l ∈ Q then 1 else 0) := fun l hl hl3 => by
    rw [Nat.factorization_mul (by positivity) hQPpos.ne',
        Nat.factorization_mul (by positivity) (by decide),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_pow, Nat.prime_two.factorization,
        Finsupp.smul_apply, Finsupp.single_apply,
        if_neg (by omega : 2 ≠ l), smul_zero, zero_add, hPQ_fac l hl]
  have hno257_Q : ∀ q ∈ Q, ¬ 257 ∣ q + 1 := by
    intro q hq h257q
    have hle := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hdvd_Q 257
    rw [Nat.factorization_mul (by decide) hQLpos.ne', Finsupp.add_apply,
        (by norm_num : Nat.Prime 257).factorization, Finsupp.single_eq_same, hsumQ 257,
        hRQ_fac 257 (by norm_num) (by decide)] at hle
    have h257_notQ : 257 ∉ Q := fun h => (hQ_spec 257 h).2.2.2.1 (by decide)
    rw [if_neg h257_notQ, add_zero] at hle
    have h1 : (1186569 : ℕ).factorization 257 ≤ 1 := c1186569_fac_le_one (q := 257) (by norm_num) (by decide)
    have hpos : 1 ≤ (q + 1).factorization 257 := (by norm_num : Nat.Prime 257).factorization_pos_of_dvd (Nat.succ_ne_zero q) h257q
    have hs := Finset.single_le_sum (f := fun x => (x + 1).factorization 257) (fun _ _ => Nat.zero_le _) hq
    omega
  have hclosedQ : ∀ q ∈ Q, ∀ l : ℕ, l.Prime → 3 < l → l ∣ q + 1 → l = 19 ∨ l ∈ Q := by
    intro q hq l hl hl3 hld
    have hd1 : l ∣ 2 ^ a * 1186569 * (∏ x ∈ Q, x) :=
      (hld.trans ((Finset.dvd_prod_of_mem (fun x => x + 1) hq).trans (dvd_mul_left _ _))).trans hdvd_Q
    rcases hl.dvd_mul.mp hd1 with h1 | hP
    · rcases hl.dvd_mul.mp h1 with h2 | hC
      · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h2); omega
      · rcases c1186569_dvd hl hC with rfl | rfl | rfl
        · omega
        · exact Or.inl rfl
        · exact absurd hld (hno257_Q q hq)
    · obtain ⟨y, hyQ, hly⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hl) _).mp hP
      have heq := (Nat.prime_dvd_prime_iff_eq hl (hQ_spec y hyQ).1).mp hly
      exact Or.inr (heq ▸ hyQ)
  have hno13 : 13 ∉ Q := fun h13 => by
    rcases hclosedQ 13 h13 7 (by norm_num) (by decide) (by decide) with h19 | h7Q
    · omega
    · exact (hQ_spec 7 h7Q).2.2.2.1 (by decide)
  have hno29 : 29 ∉ Q := fun h29 => by
    rcases hclosedQ 29 h29 5 (by norm_num) (by decide) (by decide) with h19 | h5Q
    · omega
    · exact (hQ_spec 5 h5Q).2.2.2.1 (by decide)
  have hno23Q : 23 ∉ Q := fun h23 => by
    rcases Finset.mem_insert.mp h23 with heq | h23T
    · omega
    · exact h23not h23T
  set rem := Q.erase 31
  have hrem_sub : rem ⊆ Q := Finset.erase_subset 31 Q
  have hr_rem : r ∈ rem := Finset.mem_erase.mpr ⟨by omega, Finset.mem_insert_self r T⟩
  have hrem_spec : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ 32 ≤ p := fun p hp => by
    have hpQ := hrem_sub hp
    have hpr := (hQ_spec p hpQ).1
    have hne2 := (hQ_spec p hpQ).2.1
    have hne3 := (hQ_spec p hpQ).2.2.1
    have hnot := (hQ_spec p hpQ).2.2.2.1
    have hne31 : p ≠ 31 := Finset.ne_of_mem_erase hp
    have h32 : 32 ≤ p := by
      by_contra hlt; push Not at hlt
      interval_cases p
      all_goals first | exact absurd hpr (by decide) | exact hne2 rfl | exact hne3 rfl | exact hnot (by decide) | exact hno13 hpQ | exact hno23Q hpQ | exact hno29 hpQ | exact hne31 rfl
    exact ⟨hpr, by omega, h32⟩
  have hforb_rem : ∀ p ∈ rem, isForb p = false := fun p hp => by
    have hpQ := hrem_sub hp
    have hnot := (hQ_spec p hpQ).2.2.2.1
    have hne43 : p ≠ 43 := fun h => by subst h; exact hnot (by decide)
    have hne67 : p ≠ 67 := fun h => by subst h; exact hnot (by decide)
    have hne83 : p ≠ 83 := fun h => by subst h; exact hnot (by decide)
    have hne257 : p ≠ 257 := fun h => by subst h; exact hnot (by decide)
    have hne331 : p ≠ 331 := fun h => by subst h; exact hnot (by decide)
    have hne661 : p ≠ 661 := fun h => by subst h; exact hnot (by decide)
    unfold isForb
    simp only [beq_false_of_ne hne43, beq_false_of_ne hne67, beq_false_of_ne hne83,
      beq_false_of_ne hne257, beq_false_of_ne hne331, beq_false_of_ne hne661]
  have hdisj : Disjoint ([19, 31] : List ℕ).toFinset rem := by
    rw [Finset.disjoint_left]; intro x hx hxr
    have h32 := (hrem_spec x hxr).2.2
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have huniq : ∀ q ∈ ([19, 31] : List ℕ).toFinset ∪ rem,
      (∑ p ∈ rem, (p + 1).factorization q) ≤ 1 := by
    intro q hq
    have hle := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hdvd_Q q
    rw [Nat.factorization_mul (by decide) hQLpos.ne', Finsupp.add_apply, hsumQ q] at hle
    have hsub_sum : ∑ p ∈ rem, (p + 1).factorization q ≤ ∑ p ∈ Q, (p + 1).factorization q :=
      Finset.sum_le_sum_of_subset hrem_sub
    rcases Finset.mem_union.mp hq with hqt | hqr
    · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hqt
      rcases hqt with rfl | rfl
      · rw [hRQ_fac 19 (by norm_num) (by decide)] at hle
        have h19nQ : 19 ∉ Q := fun h => (hQ_spec 19 h).2.2.2.1 (by decide)
        rw [if_neg h19nQ, add_zero] at hle
        have h1 := c1186569_fac_le_one (q := 19) (by norm_num) (by decide)
        omega
      · rw [hRQ_fac 31 (by norm_num) (by decide), if_pos h31_Q] at hle
        have hnd : ¬ 31 ∣ 1186569 := by decide
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hle
        omega
    · have hqpr := (hrem_spec q hqr).1
      have hq32 := (hrem_spec q hqr).2.2
      rw [hRQ_fac q hqpr (by omega), if_pos (hrem_sub hqr)] at hle
      have hnd : ¬ q ∣ 1186569 := fun hd => by
        rcases c1186569_dvd hqpr hd with rfl | rfl | rfl
        · omega
        · omega
        · exact (hQ_spec 257 (hrem_sub hqr)).2.2.2.1 (by decide)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hle
      omega
  have h19_r : 19 ∣ r + 1 := by omega
  have h19_on_r : ∀ p ∈ rem, p ≠ r → ¬ 19 ∣ p + 1 := by
    intro p hp hne h19p
    have hv1 : 1 ≤ (p + 1).factorization 19 := (by norm_num : Nat.Prime 19).factorization_pos_of_dvd (Nat.succ_ne_zero p) h19p
    have hv2 : 1 ≤ (r + 1).factorization 19 := (by norm_num : Nat.Prime 19).factorization_pos_of_dvd (Nat.succ_ne_zero r) h19_r
    have hsub : ({p, r} : Finset ℕ) ⊆ rem := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl; exact hp; exact hr_rem
    have hs := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization 19) hsub
    rw [Finset.sum_pair hne] at hs
    have hu := huniq 19 (Finset.mem_union_left rem (by decide))
    omega
  have hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
      l ∈ ([19, 31] : List ℕ).toFinset ∪ rem := by
    intro p hp l hl hl3 hld
    rcases hclosedQ p (hrem_sub hp) l hl hl3 hld with rfl | hlQ
    · exact Finset.mem_union_left _ (by decide)
    · by_cases hl31 : l = 31
      · subst hl31; exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hl31, hlQ⟩)
  have hv3_rem : (∑ p ∈ rem, (p + 1).factorization 3) ≤ 5 := by
    have hle := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hdvd_Q 3
    rw [Nat.factorization_mul (by decide) hQLpos.ne', Finsupp.add_apply, hsumQ 3] at hle
    have hR3 : (2 ^ a * 1186569 * (∏ q ∈ Q, q)).factorization 3 = 5 := by
      rw [Nat.factorization_mul (by positivity) hQPpos.ne',
          Nat.factorization_mul (by positivity) (by decide),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_pow, Nat.prime_two.factorization, Finsupp.smul_apply,
          Finsupp.single_apply, if_neg (by decide : 2 ≠ 3), smul_zero, zero_add,
          hPQ_fac 3 Nat.prime_three]
      have h3nQ : 3 ∉ Q := fun h => (hQ_spec 3 h).2.2.1 rfl
      rw [if_neg h3nQ, add_zero]
      have hf : (1186569 : ℕ) = 3 ^ 5 * 4883 := by decide
      rw [hf, Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
          Nat.factorization_pow, Nat.prime_three.factorization, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4883), add_zero]
    rw [hR3] at hle
    have hsub := Finset.sum_le_sum_of_subset (f := fun p => (p + 1).factorization 3) hrem_sub
    omega
  have hprod_Q : ∏ q ∈ Q, (((q : ℚ) + 1) / (q : ℚ)) =
      ((tN : ℚ) / (tD : ℚ)) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) := by
    rw [Finset.prod_div_distrib]
    have hPQ : (0 : ℚ) < ∏ q ∈ Q, (q : ℚ) := Finset.prod_pos fun q hq => Nat.cast_pos.mpr (hQpos q hq)
    have hbal_Q' : (2 ^ a + 1) * tD * (∏ q ∈ Q, (q + 1)) = 2 ^ a * tN * (∏ q ∈ Q, q) := by
      rw [hQ_prod, hQ_succ]; exact hbal_Q
    have hQ : (((2 ^ a + 1) * tD * (∏ q ∈ Q, (q + 1)) : ℕ) : ℚ) =
        ((2 ^ a * tN * (∏ q ∈ Q, q) : ℕ) : ℚ) := by exact_mod_cast hbal_Q'
    push_cast at hQ
    rw [div_mul_div_comm, div_eq_div_iff hPQ.ne' (by positivity)]
    dsimp only [tN, tD]; push_cast; linear_combination hQ
  have hpeq : ((32 : ℚ) / (31 : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) =
      ∏ q ∈ Q, (((q : ℚ) + 1) / (q : ℚ)) := by
    rw [← Finset.mul_prod_erase Q (fun q => (((q : ℚ) + 1) / (q : ℚ))) h31_Q]; congr 1; norm_num
  have hlow : (loN : ℚ) / (loD : ℚ) ≤ ((32 : ℚ) / (31 : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [hpeq, hprod_Q]
    have hpow_le : (2 : ℚ) ^ 80 ≤ (2 : ℚ) ^ a := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 80 ≤ a)
    have hfrac : (2 : ℚ) ^ 80 / ((2 : ℚ) ^ 80 + 1) ≤ (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hlo_eq : (loN : ℚ) / (loD : ℚ) = ((tN : ℚ) / (tD : ℚ)) * ((2 : ℚ) ^ 80 / ((2 : ℚ) ^ 80 + 1)) := by norm_num
    rw [hlo_eq]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hhigh : ((32 : ℚ) / (31 : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) < (tN : ℚ) / (tD : ℚ) := by
    rw [hpeq, hprod_Q]
    have hlt1 : (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have htpos : (0 : ℚ) < (tN : ℚ) / (tD : ℚ) := by positivity
    exact (mul_lt_iff_lt_one_right htpos).mpr hlt1
  exact checkGrahamMersCut_sound compTree r sk0 tN tD loN loD limV kF
    hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h)
    12 32 31 5 [31] 32 k_root rem hr_rem (fun p hp => (hQ_spec p (hrem_sub hp)).2.2.2.2)
    (by decide) h19_on_r (by decide) (by decide) (by decide) (by decide) hdisj
    (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; norm_num)
    hrem_spec hforb_rem huniq hclosed hv3_rem hlow hhigh

end OMA.P_58

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1.H2 :=
  OMA.P_58.solve
