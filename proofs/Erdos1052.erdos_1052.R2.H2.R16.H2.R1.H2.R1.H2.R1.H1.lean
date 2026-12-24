import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H2.R1.H2.R1.H1`:
Eliminates all 42 remaining prime divisors below 1500 of `a / 2` via Lucas primality
certificates and forced-prime closure contradictions (forbidden primes, squares,
shared divisors, and `v_3` budget overflow > 4).
-/

open Finset

namespace OMA.Proof_R2_H2_R16_H2_R1_H2_R1_H2_R1_H1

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
private lemma p_11 : Nat.Prime 11 := by norm_num
private lemma p_13 : Nat.Prime 13 := by norm_num
private lemma p_17 : Nat.Prime 17 := by norm_num
private lemma p_19 : Nat.Prime 19 := by norm_num
private lemma p_23 : Nat.Prime 23 := by norm_num
private lemma p_29 : Nat.Prime 29 := by norm_num
private lemma p_31 : Nat.Prime 31 := by norm_num
private lemma p_37 : Nat.Prime 37 := by norm_num
private lemma p_41 : Nat.Prime 41 := by norm_num
private lemma p_43 : Nat.Prime 43 := by norm_num
private lemma p_47 : Nat.Prime 47 := by norm_num
private lemma p_53 : Nat.Prime 53 := by norm_num
private lemma p_59 : Nat.Prime 59 := by norm_num
private lemma p_61 : Nat.Prime 61 := by norm_num
private lemma p_67 : Nat.Prime 67 := by norm_num
private lemma p_71 : Nat.Prime 71 := by norm_num
private lemma p_73 : Nat.Prime 73 := by norm_num
private lemma p_79 : Nat.Prime 79 := by norm_num
private lemma p_83 : Nat.Prime 83 := by norm_num
private lemma p_89 : Nat.Prime 89 := by norm_num
private lemma p_101 : Nat.Prime 101 := by norm_num
private lemma p_103 : Nat.Prime 103 := by norm_num
private lemma p_107 : Nat.Prime 107 := by norm_num
private lemma p_109 : Nat.Prime 109 := by norm_num
private lemma p_113 : Nat.Prime 113 := by norm_num
private lemma p_127 : Nat.Prime 127 := by norm_num
private lemma p_131 : Nat.Prime 131 := by norm_num
private lemma p_137 : Nat.Prime 137 := by norm_num
private lemma p_139 : Nat.Prime 139 := by norm_num
private lemma p_149 : Nat.Prime 149 := by norm_num
private lemma p_151 : Nat.Prime 151 := by norm_num
private lemma p_157 : Nat.Prime 157 := by norm_num
private lemma p_163 : Nat.Prime 163 := by norm_num
private lemma p_173 : Nat.Prime 173 := by norm_num
private lemma p_181 : Nat.Prime 181 := by norm_num
private lemma p_191 : Nat.Prime 191 := by norm_num
private lemma p_193 : Nat.Prime 193 := by norm_num
private lemma p_197 : Nat.Prime 197 := by norm_num
private lemma p_211 : Nat.Prime 211 := by norm_num
private lemma p_229 : Nat.Prime 229 := by norm_num
private lemma p_233 : Nat.Prime 233 := by norm_num
private lemma p_239 : Nat.Prime 239 := by norm_num
private lemma p_251 : Nat.Prime 251 := by norm_num
private lemma p_269 : Nat.Prime 269 := by norm_num
private lemma p_277 : Nat.Prime 277 := by norm_num
private lemma p_281 : Nat.Prime 281 := by norm_num
private lemma p_283 : Nat.Prime 283 := by norm_num
private lemma p_293 : Nat.Prime 293 := by norm_num
private lemma p_307 : Nat.Prime 307 := by norm_num
private lemma p_313 : Nat.Prime 313 := by norm_num
private lemma p_317 : Nat.Prime 317 := by norm_num
private lemma p_331 : Nat.Prime 331 := by norm_num
private lemma p_337 : Nat.Prime 337 := by norm_num
private lemma p_353 : Nat.Prime 353 := by norm_num
private lemma p_359 : Nat.Prime 359 := by norm_num
private lemma p_367 : Nat.Prime 367 := by norm_num
private lemma p_373 : Nat.Prime 373 := by norm_num
private lemma p_409 : Nat.Prime 409 := by norm_num
private lemma p_433 : Nat.Prime 433 := by norm_num
private lemma p_439 : Nat.Prime 439 := by norm_num
private lemma p_443 : Nat.Prime 443 := by norm_num
private lemma p_449 : Nat.Prime 449 := by norm_num
private lemma p_457 : Nat.Prime 457 := by norm_num
private lemma p_463 : Nat.Prime 463 := by norm_num
private lemma p_499 : Nat.Prime 499 := by norm_num
private lemma p_503 : Nat.Prime 503 := by norm_num
private lemma p_509 : Nat.Prime 509 := by norm_num
private lemma p_523 : Nat.Prime 523 := by norm_num
private lemma p_547 : Nat.Prime 547 := by norm_num
private lemma p_557 : Nat.Prime 557 := by norm_num
private lemma p_593 : Nat.Prime 593 := by norm_num
private lemma p_601 : Nat.Prime 601 := by norm_num
private lemma p_607 : Nat.Prime 607 := by norm_num
private lemma p_631 : Nat.Prime 631 := by norm_num
private lemma p_643 : Nat.Prime 643 := by norm_num
private lemma p_653 : Nat.Prime 653 := by norm_num
private lemma p_661 : Nat.Prime 661 := by norm_num
private lemma p_673 : Nat.Prime 673 := by norm_num
private lemma p_677 : Nat.Prime 677 := by norm_num
private lemma p_683 : Nat.Prime 683 := by norm_num
private lemma p_701 : Nat.Prime 701 := by norm_num
private lemma p_727 : Nat.Prime 727 := by norm_num
private lemma p_757 : Nat.Prime 757 := by norm_num
private lemma p_769 : Nat.Prime 769 := by norm_num
private lemma p_787 : Nat.Prime 787 := by norm_num
private lemma p_797 : Nat.Prime 797 := by norm_num
private lemma p_821 : Nat.Prime 821 := by norm_num
private lemma p_829 : Nat.Prime 829 := by norm_num
private lemma p_839 : Nat.Prime 839 := by norm_num
private lemma p_857 : Nat.Prime 857 := by norm_num
private lemma p_863 : Nat.Prime 863 := by norm_num
private lemma p_877 : Nat.Prime 877 := by norm_num
private lemma p_887 : Nat.Prime 887 := by norm_num
private lemma p_907 : Nat.Prime 907 := by norm_num
private lemma p_911 : Nat.Prime 911 := by norm_num
private lemma p_937 : Nat.Prime 937 := by norm_num
private lemma p_953 : Nat.Prime 953 := by norm_num
private lemma p_967 : Nat.Prime 967 := by norm_num
private lemma p_977 : Nat.Prime 977 := by norm_num
private lemma p_983 : Nat.Prime 983 := by norm_num
private lemma p_1009 : Nat.Prime 1009 := by norm_num
private lemma p_1019 : Nat.Prime 1019 := by norm_num
private lemma p_1031 : Nat.Prime 1031 := by norm_num
private lemma p_1033 : Nat.Prime 1033 := by norm_num
private lemma p_1039 : Nat.Prime 1039 := by norm_num
private lemma p_1051 : Nat.Prime 1051 := by norm_num
private lemma p_1097 : Nat.Prime 1097 := by norm_num
private lemma p_1103 : Nat.Prime 1103 := by norm_num
private lemma p_1151 : Nat.Prime 1151 := by norm_num
private lemma p_1153 : Nat.Prime 1153 := by norm_num
private lemma p_1193 : Nat.Prime 1193 := by norm_num
private lemma p_1213 : Nat.Prime 1213 := by norm_num
private lemma p_1231 : Nat.Prime 1231 := by norm_num
private lemma p_1279 : Nat.Prime 1279 := by norm_num
private lemma p_1291 : Nat.Prime 1291 := by norm_num
private lemma p_1297 : Nat.Prime 1297 := by norm_num
private lemma p_1373 : Nat.Prime 1373 := by norm_num
private lemma p_1423 : Nat.Prime 1423 := by norm_num
private lemma p_1429 : Nat.Prime 1429 := by norm_num
private lemma p_1433 : Nat.Prime 1433 := by norm_num
private lemma p_1447 : Nat.Prime 1447 := by norm_num
private lemma p_1451 : Nat.Prime 1451 := by norm_num
private lemma p_1459 : Nat.Prime 1459 := by norm_num
private lemma p_1499 : Nat.Prime 1499 := by norm_num
private lemma p_1523 : Nat.Prime 1523 := by norm_num
private lemma p_1553 : Nat.Prime 1553 := by norm_num
private lemma p_1567 : Nat.Prime 1567 := by norm_num
private lemma p_1873 : Nat.Prime 1873 := by norm_num
private lemma p_1987 : Nat.Prime 1987 := by norm_num
private lemma p_2287 : Nat.Prime 2287 := by norm_num
private lemma p_2309 : Nat.Prime 2309 := by norm_num
private lemma p_2333 : Nat.Prime 2333 := by norm_num
private lemma p_2617 : Nat.Prime 2617 := by norm_num
private lemma p_2659 : Nat.Prime 2659 := by norm_num
private lemma p_2887 : Nat.Prime 2887 := by norm_num
private lemma p_2927 : Nat.Prime 2927 := by norm_num
private lemma p_3347 : Nat.Prime 3347 := by norm_num
private lemma p_4391 : Nat.Prime 4391 := by norm_num
private lemma p_4657 : Nat.Prime 4657 := by norm_num
private lemma p_4793 : Nat.Prime 4793 := by norm_num
private lemma p_4889 : Nat.Prime 4889 := by norm_num
private lemma p_4993 : Nat.Prime 4993 := by norm_num
private lemma p_5387 : Nat.Prime 5387 := by norm_num
private lemma p_5417 : Nat.Prime 5417 := by norm_num
private lemma p_5519 : Nat.Prime 5519 := by norm_num
private lemma p_5879 : Nat.Prime 5879 := by norm_num
private lemma p_5981 : Nat.Prime 5981 := by norm_num
private lemma p_6101 : Nat.Prime 6101 := by norm_num
private lemma p_6397 : Nat.Prime 6397 := by norm_num
private lemma p_6491 : Nat.Prime 6491 := by norm_num
private lemma p_7393 : Nat.Prime 7393 := by norm_num
private lemma p_7487 : Nat.Prime 7487 := by norm_num
private lemma p_7927 : Nat.Prime 7927 := by norm_num
private lemma p_8293 : Nat.Prime 8293 := by norm_num
private lemma p_8693 : Nat.Prime 8693 := by norm_num
private lemma p_9283 : Nat.Prime 9283 := by norm_num
private lemma p_9397 : Nat.Prime 9397 := by norm_num

set_option maxRecDepth 200000 in
private lemma p_11161 : Nat.Prime 11161 :=
  prime_of_lucas 11161 7 [2, 2, 2, 3, 3, 5, 31] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_5, p_31, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_11827 : Nat.Prime 11827 :=
  prime_of_lucas 11827 2 [2, 3, 3, 3, 3, 73] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_3, p_3, p_73, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_11887 : Nat.Prime 11887 :=
  prime_of_lucas 11887 3 [2, 3, 7, 283] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_7, p_283, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_12203 : Nat.Prime 12203 :=
  prime_of_lucas 12203 2 [2, 6101] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_6101, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_13003 : Nat.Prime 13003 :=
  prime_of_lucas 13003 5 [2, 3, 11, 197] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_11, p_197, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_15091 : Nat.Prime 15091 :=
  prime_of_lucas 15091 2 [2, 3, 5, 503] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_503, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_15271 : Nat.Prime 15271 :=
  prime_of_lucas 15271 11 [2, 3, 5, 509] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_509, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_15671 : Nat.Prime 15671 :=
  prime_of_lucas 15671 13 [2, 5, 1567] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_1567, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_16529 : Nat.Prime 16529 :=
  prime_of_lucas 16529 3 [2, 2, 2, 2, 1033] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_1033, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_21601 : Nat.Prime 21601 :=
  prime_of_lucas 21601 7 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_5, p_5, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_22717 : Nat.Prime 22717 :=
  prime_of_lucas 22717 2 [2, 2, 3, 3, 631] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_631, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_26119 : Nat.Prime 26119 :=
  prime_of_lucas 26119 3 [2, 3, 3, 1451] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_1451, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_27017 : Nat.Prime 27017 :=
  prime_of_lucas 27017 5 [2, 2, 2, 11, 307] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_11, p_307, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_27211 : Nat.Prime 27211 :=
  prime_of_lucas 27211 10 [2, 3, 5, 907] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_907, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_31393 : Nat.Prime 31393 :=
  prime_of_lucas 31393 5 [2, 2, 2, 2, 2, 3, 3, 109] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_3, p_109, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_32993 : Nat.Prime 32993 :=
  prime_of_lucas 32993 3 [2, 2, 2, 2, 2, 1031] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_1031, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_34591 : Nat.Prime 34591 :=
  prime_of_lucas 34591 3 [2, 3, 5, 1153] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_1153, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_37561 : Nat.Prime 37561 :=
  prime_of_lucas 37561 11 [2, 2, 2, 3, 5, 313] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_5, p_313, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_44497 : Nat.Prime 44497 :=
  prime_of_lucas 44497 5 [2, 2, 2, 2, 3, 3, 3, 103] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_103, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_48533 : Nat.Prime 48533 :=
  prime_of_lucas 48533 2 [2, 2, 11, 1103] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_11, p_1103, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_55217 : Nat.Prime 55217 :=
  prime_of_lucas 55217 3 [2, 2, 2, 2, 7, 17, 29] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_7, p_17, p_29, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_60493 : Nat.Prime 60493 :=
  prime_of_lucas 60493 2 [2, 2, 3, 71, 71] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_71, p_71, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_61687 : Nat.Prime 61687 :=
  prime_of_lucas 61687 6 [2, 3, 3, 23, 149] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_23, p_149, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_69779 : Nat.Prime 69779 :=
  prime_of_lucas 69779 2 [2, 139, 251] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_139, p_251, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_79397 : Nat.Prime 79397 :=
  prime_of_lucas 79397 2 [2, 2, 23, 863] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_23, p_863, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_79889 : Nat.Prime 79889 :=
  prime_of_lucas 79889 3 [2, 2, 2, 2, 4993] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_4993, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_83813 : Nat.Prime 83813 :=
  prime_of_lucas 83813 2 [2, 2, 23, 911] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_23, p_911, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_86171 : Nat.Prime 86171 :=
  prime_of_lucas 86171 7 [2, 5, 7, 1231] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_7, p_1231, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_114089 : Nat.Prime 114089 :=
  prime_of_lucas 114089 3 [2, 2, 2, 13, 1097] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_13, p_1097, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_122921 : Nat.Prime 122921 :=
  prime_of_lucas 122921 3 [2, 2, 2, 5, 7, 439] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_7, p_439, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_129289 : Nat.Prime 129289 :=
  prime_of_lucas 129289 19 [2, 2, 2, 3, 5387] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_5387, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_132233 : Nat.Prime 132233 :=
  prime_of_lucas 132233 3 [2, 2, 2, 16529] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_16529, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_162251 : Nat.Prime 162251 :=
  prime_of_lucas 162251 2 [2, 5, 5, 5, 11, 59] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_5, p_5, p_11, p_59, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_170263 : Nat.Prime 170263 :=
  prime_of_lucas 170263 3 [2, 3, 3, 3, 3, 1051] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_3, p_3, p_1051, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_181457 : Nat.Prime 181457 :=
  prime_of_lucas 181457 3 [2, 2, 2, 2, 11, 1031] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_11, p_1031, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_184241 : Nat.Prime 184241 :=
  prime_of_lucas 184241 3 [2, 2, 2, 2, 5, 7, 7, 47] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_5, p_7, p_7, p_47, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_208049 : Nat.Prime 208049 :=
  prime_of_lucas 208049 3 [2, 2, 2, 2, 13003] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_13003, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_214561 : Nat.Prime 214561 :=
  prime_of_lucas 214561 19 [2, 2, 2, 2, 2, 3, 3, 5, 149] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_3, p_5, p_149, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_228223 : Nat.Prime 228223 :=
  prime_of_lucas 228223 5 [2, 3, 3, 31, 409] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_31, p_409, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_228451 : Nat.Prime 228451 :=
  prime_of_lucas 228451 2 [2, 3, 5, 5, 1523] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_5, p_1523, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_247613 : Nat.Prime 247613 :=
  prime_of_lucas 247613 2 [2, 2, 103, 601] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_103, p_601, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_248609 : Nat.Prime 248609 :=
  prime_of_lucas 248609 3 [2, 2, 2, 2, 2, 17, 457] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_17, p_457, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_254161 : Nat.Prime 254161 :=
  prime_of_lucas 254161 11 [2, 2, 2, 2, 3, 3, 5, 353] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_5, p_353, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_285559 : Nat.Prime 285559 :=
  prime_of_lucas 285559 6 [2, 3, 7, 13, 523] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_7, p_13, p_523, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_298937 : Nat.Prime 298937 :=
  prime_of_lucas 298937 3 [2, 2, 2, 11, 43, 79] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_11, p_43, p_79, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_305119 : Nat.Prime 305119 :=
  prime_of_lucas 305119 6 [2, 3, 3, 11, 23, 67] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_11, p_23, p_67, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_316241 : Nat.Prime 316241 :=
  prime_of_lucas 316241 3 [2, 2, 2, 2, 5, 59, 67] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_5, p_59, p_67, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_362953 : Nat.Prime 362953 :=
  prime_of_lucas 362953 5 [2, 2, 2, 3, 3, 71, 71] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_71, p_71, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_541531 : Nat.Prime 541531 :=
  prime_of_lucas 541531 7 [2, 3, 3, 5, 11, 547] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_5, p_11, p_547, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_639043 : Nat.Prime 639043 :=
  prime_of_lucas 639043 2 [2, 3, 73, 1459] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_73, p_1459, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_661721 : Nat.Prime 661721 :=
  prime_of_lucas 661721 3 [2, 2, 2, 5, 71, 233] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_71, p_233, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_748711 : Nat.Prime 748711 :=
  prime_of_lucas 748711 6 [2, 3, 3, 3, 5, 47, 59] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_3, p_5, p_47, p_59, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_889453 : Nat.Prime 889453 :=
  prime_of_lucas 889453 2 [2, 2, 3, 3, 31, 797] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_31, p_797, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_929059 : Nat.Prime 929059 :=
  prime_of_lucas 929059 2 [2, 3, 13, 43, 277] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_13, p_43, p_277, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1148753 : Nat.Prime 1148753 :=
  prime_of_lucas 1148753 3 [2, 2, 2, 2, 11, 61, 107] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_11, p_61, p_107, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1355119 : Nat.Prime 1355119 :=
  prime_of_lucas 1355119 3 [2, 3, 19, 11887] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_19, p_11887, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1565867 : Nat.Prime 1565867 :=
  prime_of_lucas 1565867 2 [2, 19, 89, 463] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_19, p_89, p_463, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1681003 : Nat.Prime 1681003 :=
  prime_of_lucas 1681003 11 [2, 3, 3, 47, 1987] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_47, p_1987, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1885151 : Nat.Prime 1885151 :=
  prime_of_lucas 1885151 7 [2, 5, 5, 37, 1019] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_5, p_37, p_1019, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_2281781 : Nat.Prime 2281781 :=
  prime_of_lucas 2281781 3 [2, 2, 5, 114089] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_5, p_114089, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_3468851 : Nat.Prime 3468851 :=
  prime_of_lucas 3468851 2 [2, 5, 5, 7, 11, 17, 53] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_5, p_7, p_11, p_17, p_53, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_4316231 : Nat.Prime 4316231 :=
  prime_of_lucas 4316231 19 [2, 5, 19, 22717] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_19, p_22717, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_4353761 : Nat.Prime 4353761 :=
  prime_of_lucas 4353761 3 [2, 2, 2, 2, 2, 5, 27211] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_5, p_27211, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_5171561 : Nat.Prime 5171561 :=
  prime_of_lucas 5171561 3 [2, 2, 2, 5, 129289] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_129289, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_5336719 : Nat.Prime 5336719 :=
  prime_of_lucas 5336719 3 [2, 3, 889453] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_889453, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_5707397 : Nat.Prime 5707397 :=
  prime_of_lucas 5707397 2 [2, 2, 193, 7393] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_193, p_7393, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_6891629 : Nat.Prime 6891629 :=
  prime_of_lucas 6891629 2 [2, 2, 23, 173, 433] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_23, p_173, p_433, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_7416361 : Nat.Prime 7416361 :=
  prime_of_lucas 7416361 11 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 109] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_3, p_3, p_3, p_5, p_7, p_109, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_7622113 : Nat.Prime 7622113 :=
  prime_of_lucas 7622113 10 [2, 2, 2, 2, 2, 3, 79397] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_79397, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_8160401 : Nat.Prime 8160401 :=
  prime_of_lucas 8160401 3 [2, 2, 2, 2, 5, 5, 23, 887] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_5, p_5, p_23, p_887, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_10472171 : Nat.Prime 10472171 :=
  prime_of_lucas 10472171 2 [2, 5, 17, 229, 269] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_17, p_229, p_269, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_11127041 : Nat.Prime 11127041 :=
  prime_of_lucas 11127041 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 8693] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_5, p_8693, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_13371103 : Nat.Prime 13371103 :=
  prime_of_lucas 13371103 3 [2, 3, 3, 3, 247613] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_3, p_247613, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_13690687 : Nat.Prime 13690687 :=
  prime_of_lucas 13690687 3 [2, 3, 2281781] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_2281781, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_14876401 : Nat.Prime 14876401 :=
  prime_of_lucas 14876401 17 [2, 2, 2, 2, 3, 5, 5, 7, 7, 11, 23] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_5, p_5, p_7, p_7, p_11, p_23, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_16320803 : Nat.Prime 16320803 :=
  prime_of_lucas 16320803 2 [2, 8160401] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_8160401, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_21202121 : Nat.Prime 21202121 :=
  prime_of_lucas 21202121 3 [2, 2, 2, 5, 53, 73, 137] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_53, p_73, p_137, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_23621321 : Nat.Prime 23621321 :=
  prime_of_lucas 23621321 7 [2, 2, 2, 5, 107, 5519] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_107, p_5519, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_24841867 : Nat.Prime 24841867 :=
  prime_of_lucas 24841867 2 [2, 3, 7, 79, 7487] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_7, p_79, p_7487, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_25897387 : Nat.Prime 25897387 :=
  prime_of_lucas 25897387 2 [2, 3, 4316231] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_4316231, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_45732679 : Nat.Prime 45732679 :=
  prime_of_lucas 45732679 3 [2, 3, 7622113] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_7622113, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_47392381 : Nat.Prime 47392381 :=
  prime_of_lucas 47392381 6 [2, 2, 3, 3, 5, 7, 29, 1297] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_5, p_7, p_29, p_1297, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_53484413 : Nat.Prime 53484413 :=
  prime_of_lucas 53484413 2 [2, 2, 13371103] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_13371103, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_55133033 : Nat.Prime 55133033 :=
  prime_of_lucas 55133033 3 [2, 2, 2, 6891629] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_6891629, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_62524499 : Nat.Prime 62524499 :=
  prime_of_lucas 62524499 2 [2, 373, 83813] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_373, p_83813, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_108077329 : Nat.Prime 108077329 :=
  prime_of_lucas 108077329 7 [2, 2, 2, 2, 3, 3, 3, 3, 89, 937] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_3, p_89, p_937, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_109772149 : Nat.Prime 109772149 :=
  prime_of_lucas 109772149 2 [2, 2, 3, 83, 307, 359] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_83, p_307, p_359, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_130612831 : Nat.Prime 130612831 :=
  prime_of_lucas 130612831 3 [2, 3, 5, 4353761] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_4353761, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_176165471 : Nat.Prime 176165471 :=
  prime_of_lucas 176165471 11 [2, 5, 13, 1355119] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_13, p_1355119, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_193485571 : Nat.Prime 193485571 :=
  prime_of_lucas 193485571 2 [2, 3, 5, 31, 208049] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_31, p_208049, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_302326397 : Nat.Prime 302326397 :=
  prime_of_lucas 302326397 2 [2, 2, 239, 316241] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_239, p_316241, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_319134293 : Nat.Prime 319134293 :=
  prime_of_lucas 319134293 2 [2, 2, 23, 3468851] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_23, p_3468851, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_336357673 : Nat.Prime 336357673 :=
  prime_of_lucas 336357673 15 [2, 2, 2, 3, 7, 71, 163, 173] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_7, p_71, p_163, p_173, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_344759057 : Nat.Prime 344759057 :=
  prime_of_lucas 344759057 3 [2, 2, 2, 2, 101, 317, 673] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_101, p_317, p_673, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_973248697 : Nat.Prime 973248697 :=
  prime_of_lucas 973248697 10 [2, 2, 2, 3, 3, 3, 3, 7, 214561] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_3, p_3, p_7, p_214561, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1036321259 : Nat.Prime 1036321259 :=
  prime_of_lucas 1036321259 2 [2, 7, 17, 23, 31, 31, 197] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_7, p_17, p_23, p_31, p_31, p_197, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1283625913 : Nat.Prime 1283625913 :=
  prime_of_lucas 1283625913 5 [2, 2, 2, 3, 53484413] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_53484413, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1445711081 : Nat.Prime 1445711081 :=
  prime_of_lucas 1445711081 3 [2, 2, 2, 5, 11, 1423, 2309] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_11, p_1423, p_2309, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1982764321 : Nat.Prime 1982764321 :=
  prime_of_lucas 1982764321 11 [2, 2, 2, 2, 2, 3, 5, 887, 4657] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_5, p_887, p_4657, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_2061411217 : Nat.Prime 2061411217 :=
  prime_of_lucas 2061411217 5 [2, 2, 2, 2, 3, 31, 1009, 1373] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_31, p_1009, p_1373, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_2097515909 : Nat.Prime 2097515909 :=
  prime_of_lucas 2097515909 3 [2, 2, 83, 797, 7927] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_83, p_797, p_7927, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_2491586893 : Nat.Prime 2491586893 :=
  prime_of_lucas 2491586893 2 [2, 2, 3, 3, 3, 3, 3, 41, 103, 607] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_3, p_3, p_3, p_41, p_103, p_607, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_2745098189 : Nat.Prime 2745098189 :=
  prime_of_lucas 2745098189 3 [2, 2, 7, 7, 17, 19, 131, 331] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_7, p_7, p_17, p_19, p_131, p_331, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_4290691997 : Nat.Prime 4290691997 :=
  prime_of_lucas 4290691997 3 [2, 2, 191, 1279, 4391] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_191, p_1279, p_4391, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_5080094611 : Nat.Prime 5080094611 :=
  prime_of_lucas 5080094611 2 [2, 3, 5, 593, 285559] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_593, p_285559, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_5937987557 : Nat.Prime 5937987557 :=
  prime_of_lucas 5937987557 2 [2, 2, 23, 101, 639043] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_23, p_101, p_639043, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_6627363511 : Nat.Prime 6627363511 :=
  prime_of_lucas 6627363511 6 [2, 3, 5, 967, 228451] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_967, p_228451, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_7889023609 : Nat.Prime 7889023609 :=
  prime_of_lucas 7889023609 7 [2, 2, 2, 3, 607, 541531] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_607, p_541531, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_10856405213 : Nat.Prime 10856405213 :=
  prime_of_lucas 10856405213 3 [2, 2, 19, 59, 373, 6491] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_19, p_59, p_373, p_6491, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_22696239091 : Nat.Prime 22696239091 :=
  prime_of_lucas 22696239091 10 [2, 3, 5, 7, 108077329] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_7, p_108077329, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_22850839129 : Nat.Prime 22850839129 :=
  prime_of_lucas 22850839129 7 [2, 2, 2, 3, 13, 2333, 31393] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_13, p_2333, p_31393, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_25893760589 : Nat.Prime 25893760589 :=
  prime_of_lucas 25893760589 3 [2, 2, 1213, 5336719] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_1213, p_5336719, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_35273039401 : Nat.Prime 35273039401 :=
  prime_of_lucas 35273039401 7 [2, 2, 2, 3, 3, 5, 5, 47, 293, 1423] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_5, p_5, p_47, p_293, p_1423, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_36716449417 : Nat.Prime 36716449417 :=
  prime_of_lucas 36716449417 11 [2, 2, 2, 3, 977, 1565867] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_977, p_1565867, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_44569559777 : Nat.Prime 44569559777 :=
  prime_of_lucas 44569559777 3 [2, 2, 2, 2, 2, 7, 19, 10472171] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_7, p_19, p_10472171, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_77852679293 : Nat.Prime 77852679293 :=
  prime_of_lucas 77852679293 3 [2, 2, 29, 239, 839, 3347] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_29, p_239, p_839, p_3347, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_91441702997 : Nat.Prime 91441702997 :=
  prime_of_lucas 91441702997 3 [2, 2, 7, 7, 101, 557, 8293] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_7, p_7, p_101, p_557, p_8293, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_111349165273 : Nat.Prime 111349165273 :=
  prime_of_lucas 111349165273 5 [2, 2, 2, 3, 47, 61, 331, 4889] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_47, p_61, p_331, p_4889, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_165768537521 : Nat.Prime 165768537521 :=
  prime_of_lucas 165768537521 3 [2, 2, 2, 2, 5, 47, 2887, 15271] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_5, p_47, p_2887, p_15271, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_217187360209 : Nat.Prime 217187360209 :=
  prime_of_lucas 217187360209 11 [2, 2, 2, 2, 3, 3, 3, 7, 13, 41, 47, 47, 61] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_7, p_13, p_41, p_47, p_47, p_61, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_437768622857 : Nat.Prime 437768622857 :=
  prime_of_lucas 437768622857 3 [2, 2, 2, 181, 302326397] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_181, p_302326397, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_728725553653 : Nat.Prime 728725553653 :=
  prime_of_lucas 728725553653 5 [2, 2, 3, 19, 23, 157, 769, 1151] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_19, p_23, p_157, p_769, p_1151, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_773339215189 : Nat.Prime 773339215189 :=
  prime_of_lucas 773339215189 6 [2, 2, 3, 443, 9283, 15671] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_443, p_9283, p_15671, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_914576164519 : Nat.Prime 914576164519 :=
  prime_of_lucas 914576164519 3 [2, 3, 23, 6627363511] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_23, p_6627363511, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1246977386971 : Nat.Prime 1246977386971 :=
  prime_of_lucas 1246977386971 2 [2, 3, 5, 7, 5937987557] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_7, p_5937987557, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1951402384429 : Nat.Prime 1951402384429 :=
  prime_of_lucas 1951402384429 14 [2, 2, 3, 7, 41, 317, 683, 2617] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_7, p_41, p_317, p_683, p_2617, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_2809306768001 : Nat.Prime 2809306768001 :=
  prime_of_lucas 2809306768001 11 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 953, 184241] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_5, p_5, p_5, p_953, p_184241, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_4946504506549 : Nat.Prime 4946504506549 :=
  prime_of_lucas 4946504506549 13 [2, 2, 3, 11, 1447, 25897387] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_11, p_1447, p_25897387, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_11133193001929 : Nat.Prime 11133193001929 :=
  prime_of_lucas 11133193001929 7 [2, 2, 2, 3, 1429, 5879, 55217] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_1429, p_5879, p_55217, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_11581663047767 : Nat.Prime 11581663047767 :=
  prime_of_lucas 11581663047767 5 [2, 7, 101, 131, 62524499] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_7, p_101, p_131, p_62524499, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_12131848713409 : Nat.Prime 12131848713409 :=
  prime_of_lucas 12131848713409 7 [2, 2, 2, 2, 2, 2, 3, 248609, 254161] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_248609, p_254161, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_33714884229217 : Nat.Prime 33714884229217 :=
  prime_of_lucas 33714884229217 5 [2, 2, 2, 2, 2, 3, 523, 15091, 44497] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_523, p_15091, p_44497, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_43644426217789 : Nat.Prime 43644426217789 :=
  prime_of_lucas 43644426217789 7 [2, 2, 3, 11, 983, 336357673] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_11, p_983, p_336357673, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_44682197880241 : Nat.Prime 44682197880241 :=
  prime_of_lucas 44682197880241 17 [2, 2, 2, 2, 3, 3, 5, 2927, 21202121] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_5, p_2927, p_21202121, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_44771151031319 : Nat.Prime 44771151031319 :=
  prime_of_lucas 44771151031319 11 [2, 21601, 1036321259] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_21601, p_1036321259, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_110366155999741 : Nat.Prime 110366155999741 :=
  prime_of_lucas 110366155999741 10 [2, 2, 3, 5, 1433, 1283625913] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_5, p_1433, p_1283625913, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_133705106129513 : Nat.Prime 133705106129513 :=
  prime_of_lucas 133705106129513 3 [2, 2, 2, 127, 11827, 11127041] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_127, p_11827, p_11127041, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_293731580424649 : Nat.Prime 293731580424649 :=
  prime_of_lucas 293731580424649 7 [2, 2, 2, 3, 89, 677, 1193, 170263] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_89, p_677, p_1193, p_170263, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_949133700281161 : Nat.Prime 949133700281161 :=
  prime_of_lucas 949133700281161 7 [2, 2, 2, 3, 3, 5, 23, 83, 83, 443, 37561] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_5, p_23, p_83, p_83, p_443, p_37561, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1049450347964387 : Nat.Prime 1049450347964387 :=
  prime_of_lucas 1049450347964387 2 [2, 362953, 1445711081] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_362953, p_1445711081, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_5941035366826969 : Nat.Prime 5941035366826969 :=
  prime_of_lucas 5941035366826969 7 [2, 2, 2, 3, 3, 23, 157, 22850839129] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_23, p_157, p_22850839129, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_12782703425963929 : Nat.Prime 12782703425963929 :=
  prime_of_lucas 12782703425963929 7 [2, 2, 2, 3, 31, 757, 22696239091] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_31, p_757, p_22696239091, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_13109690312806781 : Nat.Prime 13109690312806781 :=
  prime_of_lucas 13109690312806781 3 [2, 2, 5, 7, 11, 191, 44569559777] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_5, p_7, p_11, p_191, p_44569559777, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_92525303484856757 : Nat.Prime 92525303484856757 :=
  prime_of_lucas 92525303484856757 3 [2, 2, 211, 367, 2287, 130612831] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_211, p_367, p_2287, p_130612831, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_441085379960554789 : Nat.Prime 441085379960554789 :=
  prime_of_lucas 441085379960554789 6 [2, 2, 3, 821, 44771151031319] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_821, p_44771151031319, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_480170172376488257 : Nat.Prime 480170172376488257 :=
  prime_of_lucas 480170172376488257 3 [2, 2, 2, 2, 2, 2, 13, 71, 677, 877, 13690687] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_13, p_71, p_677, p_877, p_13690687, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_529616604756887839 : Nat.Prime 529616604756887839 :=
  prime_of_lucas 529616604756887839 11 [2, 3, 3, 31, 949133700281161] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_31, p_949133700281161, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_631355511143560387 : Nat.Prime 631355511143560387 :=
  prime_of_lucas 631355511143560387 2 [2, 3, 787, 133705106129513] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_787, p_133705106129513, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_3825173678485409449 : Nat.Prime 3825173678485409449 :=
  prime_of_lucas 3825173678485409449 31 [2, 2, 2, 3, 11, 29, 359, 829, 34591, 48533] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_11, p_29, p_359, p_829, p_34591, p_48533, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_6773252811881236867 : Nat.Prime 6773252811881236867 :=
  prime_of_lucas 6773252811881236867 2 [2, 3, 3, 11161, 33714884229217] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_3, p_11161, p_33714884229217, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_8069537398849408231 : Nat.Prime 8069537398849408231 :=
  prime_of_lucas 8069537398849408231 3 [2, 3, 5, 7, 173, 228223, 973248697] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_7, p_173, p_228223, p_973248697, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_36684968468392674349 : Nat.Prime 36684968468392674349 :=
  prime_of_lucas 36684968468392674349 6 [2, 2, 3, 907, 5981, 298937, 1885151] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_907, p_5981, p_298937, p_1885151, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_2616957249764352676829 : Nat.Prime 2616957249764352676829 :=
  prime_of_lucas 2616957249764352676829 3 [2, 2, 71, 1459, 6397, 60493, 16320803] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_71, p_1459, p_6397, p_60493, p_16320803, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_4105902567209832582077 : Nat.Prime 4105902567209832582077 :=
  prime_of_lucas 4105902567209832582077 3 [2, 2, 13, 19, 317, 13109690312806781] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_13, p_19, p_317, p_13109690312806781, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_4373689270176379261201 : Nat.Prime 4373689270176379261201 :=
  prime_of_lucas 4373689270176379261201 31 [2, 2, 2, 2, 3, 5, 5, 23, 151, 1049450347964387] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_5, p_5, p_23, p_151, p_1049450347964387, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_7490495630917903672489 : Nat.Prime 7490495630917903672489 :=
  prime_of_lucas 7490495630917903672489 17 [2, 2, 2, 3, 7, 79, 857, 27017, 79889, 305119] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_7, p_79, p_857, p_27017, p_79889, p_305119, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_59721686818805700276997 : Nat.Prime 59721686818805700276997 :=
  prime_of_lucas 59721686818805700276997 5 [2, 2, 3, 9397, 529616604756887839] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_9397, p_529616604756887839, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_87010881757473495441157 : Nat.Prime 87010881757473495441157 :=
  prime_of_lucas 87010881757473495441157 5 [2, 2, 3, 67, 499, 643, 1553, 217187360209] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_67, p_499, p_643, p_1553, p_217187360209, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_487854440461236965376721 : Nat.Prime 487854440461236965376721 :=
  prime_of_lucas 487854440461236965376721 11 [2, 2, 2, 2, 3, 5, 71, 113, 769, 132233, 2491586893] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_5, p_71, p_113, p_769, p_132233, p_2491586893, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_752401720735619977529137 : Nat.Prime 752401720735619977529137 :=
  prime_of_lucas 752401720735619977529137 10 [2, 2, 2, 2, 3, 3, 7, 47, 1423, 12203, 914576164519] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_7, p_47, p_1423, p_12203, p_914576164519, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_5705937976459656871723261 : Nat.Prime 5705937976459656871723261 :=
  prime_of_lucas 5705937976459656871723261 6 [2, 2, 3, 5, 11, 193485571, 44682197880241] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_5, p_11, p_193485571, p_44682197880241, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_23360190343863455255753897 : Nat.Prime 23360190343863455255753897 :=
  prime_of_lucas 23360190343863455255753897 3 [2, 2, 2, 593, 727, 6773252811881236867] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_593, p_727, p_6773252811881236867, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_6091196211463461996133977907 : Nat.Prime 6091196211463461996133977907 :=
  prime_of_lucas 6091196211463461996133977907 2 [2, 3, 11, 37, 1873, 109772149, 12131848713409] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_11, p_37, p_1873, p_109772149, p_12131848713409, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_26214220912037007616369852597 : Nat.Prime 26214220912037007616369852597 :=
  prime_of_lucas 26214220912037007616369852597 5 [2, 2, 3, 41, 653, 162251, 1148753, 437768622857] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_41, p_653, p_162251, p_1148753, p_437768622857, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_121838283289093422546720997417 : Nat.Prime 121838283289093422546720997417 :=
  prime_of_lucas 121838283289093422546720997417 11 [2, 2, 2, 3, 3, 3, 701, 45732679, 55133033, 319134293] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_3, p_701, p_45732679, p_55133033, p_319134293, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_199505629454028359771143201093 : Nat.Prime 199505629454028359771143201093 :=
  prime_of_lucas 199505629454028359771143201093 7 [2, 2, 3, 11, 23, 1291, 61687, 661721, 1246977386971] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_11, p_23, p_1291, p_61687, p_661721, p_1246977386971, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_240265636312763231554523074189 : Nat.Prime 240265636312763231554523074189 :=
  prime_of_lucas 240265636312763231554523074189 6 [2, 2, 3, 11, 11, 29, 5705937976459656871723261] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_11, p_11, p_29, p_5705937976459656871723261, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_118224566525297542841279813092349 : Nat.Prime 118224566525297542841279813092349 :=
  prime_of_lucas 118224566525297542841279813092349 3 [2, 2, 661, 748711, 59721686818805700276997] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_661, p_748711, p_59721686818805700276997, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_545106175245719003523001266221110757 : Nat.Prime 545106175245719003523001266221110757 :=
  prime_of_lucas 545106175245719003523001266221110757 3 [2, 2, 23, 317, 24841867, 752401720735619977529137] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_23, p_317, p_24841867, p_752401720735619977529137, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_1091319783206380945506418933765373607791 : Nat.Prime 1091319783206380945506418933765373607791 :=
  prime_of_lucas 1091319783206380945506418933765373607791 7 [2, 5, 7, 151, 1213, 5707397, 23621321, 631355511143560387] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_5, p_7, p_151, p_1213, p_5707397, p_23621321, p_631355511143560387, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_175739665310505752968877740350313227534889 : Nat.Prime 175739665310505752968877740350313227534889 :=
  prime_of_lucas 175739665310505752968877740350313227534889 7 [2, 2, 2, 3, 173, 176165471, 240265636312763231554523074189] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_173, p_176165471, p_240265636312763231554523074189, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_2473463192799863936418952436352014097575008009 : Nat.Prime 2473463192799863936418952436352014097575008009 :=
  prime_of_lucas 2473463192799863936418952436352014097575008009 17 [2, 2, 2, 3, 3, 3, 7, 1499, 1091319783206380945506418933765373607791] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_3, p_7, p_1499, p_1091319783206380945506418933765373607791, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_18663948642922687016174767992032753930412466248116369 : Nat.Prime 18663948642922687016174767992032753930412466248116369 :=
  prime_of_lucas 18663948642922687016174767992032753930412466248116369 3 [2, 2, 2, 2, 29, 337, 353, 4793, 11581663047767, 6091196211463461996133977907] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_29, p_337, p_353, p_4793, p_11581663047767, p_6091196211463461996133977907, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
private lemma p_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 :=
  prime_of_lucas 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7 [2, 2, 3, 3, 3, 5, 11, 29, 31, 41, 43, 71, 113, 127, 281, 283, 86171, 122921, 1681003, 7416361, 47392381, 35273039401, 111349165273, 165768537521] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_3, p_5, p_11, p_29, p_31, p_41, p_43, p_71, p_113, p_127, p_281, p_283, p_86171, p_122921, p_1681003, p_7416361, p_47392381, p_35273039401, p_111349165273, p_165768537521, fun _ h => absurd h List.not_mem_nil⟩) (by decide +kernel) (by decide +kernel)

private structure Ctx (a : ℕ) (P : Finset ℕ) : Prop where
  ha : a % 4 = 2
  h5 : 5 ∣ 2 ^ a + 1
  hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ)
  hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P, q)
  hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P, q
  hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 4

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
    (hq : q.Prime) (hq5 : q ≠ 5) (hqd : q ∣ 2 ^ (2 * d) + 1) : q ∈ P := by
  have hqa : q ∣ 2 ^ a + 1 := hqd.trans (fermat_dvd c.ha hd)
  have h5N : 5 * ((2 ^ a + 1) / 5) = 2 ^ a + 1 := Nat.mul_div_cancel' c.h5
  rw [← h5N] at hqa
  have hcop : Nat.Coprime q 5 := (Nat.coprime_primes hq (by norm_num)).mpr hq5
  exact mem_of_dvd_prod c hq ((hcop.dvd_of_dvd_mul_left hqa).trans c.hseed)

private lemma dvd_oc {n m : ℕ} (hm : Nat.Coprime m 2) (h : m ∣ n) : m ∣ ordCompl[2] n := by
  have hsp := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [← hsp] at h
  exact (Nat.Coprime.pow_right _ hm).dvd_of_dvd_mul_left h

private lemma dvd_rhs {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {m : ℕ}
    (h : m ∣ ∏ q ∈ P, ordCompl[2] (q + 1)) : m ∣ 81 * ∏ q ∈ P, q := by
  rw [← c.hbal]
  exact dvd_mul_of_dvd_right h _

private lemma coprime_two_of_prime {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : Nat.Coprime r 2 :=
  (Nat.coprime_primes hr Nat.prime_two).mpr hr2

private lemma memP_of_succ {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q r : ℕ} (hq : q ∈ P)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ q + 1) : r ∈ P := by
  have h1 : r ∣ ordCompl[2] (q + 1) := dvd_oc (coprime_two_of_prime hr hr2) hd
  have h2 := dvd_rhs c (h1.trans (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (x + 1)) hq))
  have hcop : Nat.Coprime r 81 := by
    have : Nat.Coprime r 3 := (Nat.coprime_primes hr Nat.prime_three).mpr hr3
    simpa using this.pow_right 4
  exact mem_of_dvd_prod c hr (hcop.dvd_of_dvd_mul_left h2)

private lemma sq_false {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3)
    (h : r * r ∣ 81 * ∏ q ∈ P, q) : False := by
  have hcop : Nat.Coprime (r * r) 81 := by
    have : Nat.Coprime r 3 := (Nat.coprime_primes hr Nat.prime_three).mpr hr3
    have h81 : Nat.Coprime r 81 := by simpa using this.pow_right 4
    exact Nat.Coprime.mul h81 h81
  have hsf : Squarefree (∏ q ∈ P, q) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.squarefree_prod_primes P fun q hq => (c.hP q hq).1
  exact hr.ne_one (Nat.isUnit_iff.mp (hsf r (hcop.dvd_of_dvd_mul_left h)))

private lemma kill_forb {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {r : ℕ} (hr : r ∈ P)
    (h : r = 5 ∨ r = 23 ∨ r = 137 ∨ r = 547) : False := by
  obtain ⟨_, _, _, h5, hF⟩ := c.hP r hr
  rcases h with rfl | rfl | rfl | rfl
  · exact h5 rfl
  all_goals exact hF (by decide)

private lemma kill_sq {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q r : ℕ} (hq : q ∈ P)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r * r ∣ q + 1) : False := by
  have hc2 : Nat.Coprime (r * r) 2 :=
    Nat.Coprime.mul (coprime_two_of_prime hr hr2) (coprime_two_of_prime hr hr2)
  have h1 := dvd_oc hc2 hd
  exact sq_false c hr hr3
    (dvd_rhs c (h1.trans (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (x + 1)) hq)))

private lemma kill_coll {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q₁ q₂ r : ℕ} (h₁ : q₁ ∈ P)
    (h₂ : q₂ ∈ P) (hne : q₁ ≠ q₂) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd₁ : r ∣ q₁ + 1) (hd₂ : r ∣ q₂ + 1) : False := by
  have hc := coprime_two_of_prime hr hr2
  have e1 := dvd_oc hc hd₁
  have e2 := dvd_oc hc hd₂
  have h₂' : q₂ ∈ P.erase q₁ := Finset.mem_erase.mpr ⟨fun h => hne h.symm, h₂⟩
  have hprod : ∏ x ∈ P, ordCompl[2] (x + 1) =
      ordCompl[2] (q₁ + 1) * (ordCompl[2] (q₂ + 1) *
        ∏ x ∈ (P.erase q₁).erase q₂, ordCompl[2] (x + 1)) := by
    rw [Finset.mul_prod_erase (P.erase q₁) (fun x => ordCompl[2] (x + 1)) h₂',
      Finset.mul_prod_erase P (fun x => ordCompl[2] (x + 1)) h₁]
  have hrr : r * r ∣ ∏ x ∈ P, ordCompl[2] (x + 1) := by
    rw [hprod, ← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul e1 e2) _
  exact sq_false c hr hr3 (dvd_rhs c hrr)

private lemma v3_ge_of_pow_dvd {q k : ℕ} (h : 3 ^ k ∣ q + 1) : k ≤ (q + 1).factorization 3 :=
  (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp h

private lemma kill_v3_pair {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q₁ q₂ k₁ k₂ : ℕ}
    (h₁ : q₁ ∈ P) (h₂ : q₂ ∈ P) (hne : q₁ ≠ q₂)
    (hd₁ : 3 ^ k₁ ∣ q₁ + 1) (hd₂ : 3 ^ k₂ ∣ q₂ + 1) (hsum : 5 ≤ k₁ + k₂) : False := by
  have hsub : ({q₁, q₂} : Finset ℕ) ⊆ P := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact h₁; exact h₂
  have hs := Finset.sum_le_sum_of_subset (f := fun x => (x + 1).factorization 3) hsub
  rw [Finset.sum_pair hne, c.hv3] at hs
  have hv1 := v3_ge_of_pow_dvd hd₁
  have hv2 := v3_ge_of_pow_dvd hd₂
  omega

private lemma kill_v3_triple {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q₁ q₂ q₃ k₁ k₂ k₃ : ℕ}
    (h₁ : q₁ ∈ P) (h₂ : q₂ ∈ P) (h₃ : q₃ ∈ P)
    (hne12 : q₁ ≠ q₂) (hne13 : q₁ ≠ q₃) (hne23 : q₂ ≠ q₃)
    (hd₁ : 3 ^ k₁ ∣ q₁ + 1) (hd₂ : 3 ^ k₂ ∣ q₂ + 1) (hd₃ : 3 ^ k₃ ∣ q₃ + 1)
    (hsum : 5 ≤ k₁ + k₂ + k₃) : False := by
  have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact h₁; exact h₂; exact h₃
  have hs := Finset.sum_le_sum_of_subset (f := fun x => (x + 1).factorization 3) hsub
  rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23, c.hv3] at hs
  have hv1 := v3_ge_of_pow_dvd hd₁
  have hv2 := v3_ge_of_pow_dvd hd₂
  have hv3 := v3_ge_of_pow_dvd hd₃
  omega

set_option maxRecDepth 200000 in
private lemma kill_131 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 131 ∣ a / 2) : False := by
  have hq : 2745098189 ∈ P := memP_of_fermat c hd p_2745098189 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_151 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 151 ∣ a / 2) : False := by
  have hq : 4373689270176379261201 ∈ P := memP_of_fermat c hd p_4373689270176379261201 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 8069537398849408231 ∈ P := memP_of_succ c hq p_8069537398849408231 (by decide) (by decide) (by norm_num)
  have hs : 29 ∈ P := memP_of_succ c hr p_29 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P := memP_of_succ c hs p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hf (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_157 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 157 ∣ a / 2) : False := by
  have hq : 5941035366826969 ∈ P := memP_of_fermat c hd p_5941035366826969 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_173 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 173 ∣ a / 2) : False := by
  have hq : 175739665310505752968877740350313227534889 ∈ P := memP_of_fermat c hd p_175739665310505752968877740350313227534889 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_239 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 239 ∣ a / 2) : False := by
  have hq : 77852679293 ∈ P := memP_of_fermat c hd p_77852679293 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5171561 ∈ P := memP_of_succ c hq p_5171561 (by decide) (by decide) (by norm_num)
  have hs : 26119 ∈ P := memP_of_succ c hr p_26119 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P := memP_of_succ c hs p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hf (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_283 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 283 ∣ a / 2) : False := by
  have hq : 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 ∈ P := memP_of_fermat c hd p_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 449 ∈ P := memP_of_succ c hq p_449 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P := memP_of_succ c hr p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hf (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_317 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 317 ∣ a / 2) : False := by
  have hq1 : 344759057 ∈ P := memP_of_fermat c hd p_344759057 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hq2 : 4105902567209832582077 ∈ P := memP_of_fermat c hd p_4105902567209832582077 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hq3 : 545106175245719003523001266221110757 ∈ P := memP_of_fermat c hd p_545106175245719003523001266221110757 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  exact kill_v3_triple c hq1 hq2 hq3 (by decide) (by decide) (by decide) (k₁ := 3) (k₂ := 1) (k₃ := 6) (by norm_num) (by norm_num) (by norm_num) (by decide)

set_option maxRecDepth 200000 in
private lemma kill_353 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 353 ∣ a / 2) : False := by
  have hq : 18663948642922687016174767992032753930412466248116369 ∈ P := memP_of_fermat c hd p_18663948642922687016174767992032753930412466248116369 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_367 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 367 ∣ a / 2) : False := by
  have hq : 92525303484856757 ∈ P := memP_of_fermat c hd p_92525303484856757 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 769 ∈ P := memP_of_succ c hq p_769 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P := memP_of_succ c hr p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hf (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_373 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 373 ∣ a / 2) : False := by
  have hq : 10856405213 ∈ P := memP_of_fermat c hd p_10856405213 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 23 ∈ P := memP_of_succ c hq p_23 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inl rfl))

set_option maxRecDepth 200000 in
private lemma kill_443 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 443 ∣ a / 2) : False := by
  have hq : 773339215189 ∈ P := memP_of_fermat c hd p_773339215189 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_557 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 557 ∣ a / 2) : False := by
  have hq : 91441702997 ∈ P := memP_of_fermat c hd p_91441702997 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5080094611 ∈ P := memP_of_succ c hq p_5080094611 (by decide) (by decide) (by norm_num)
  have hs : 929059 ∈ P := memP_of_succ c hr p_929059 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P := memP_of_succ c hs p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hf (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_593 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 593 ∣ a / 2) : False := by
  have hq : 23360190343863455255753897 ∈ P := memP_of_fermat c hd p_23360190343863455255753897 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 53 ∈ P := memP_of_succ c hq p_53 (by decide) (by decide) (by norm_num)
  exact kill_v3_pair c hq hr (by decide) (k₁ := 2) (k₂ := 3) (by norm_num) (by norm_num) (by decide)

set_option maxRecDepth 200000 in
private lemma kill_607 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 607 ∣ a / 2) : False := by
  have hq : 7889023609 ∈ P := memP_of_fermat c hd p_7889023609 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_643 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 643 ∣ a / 2) : False := by
  have hq : 87010881757473495441157 ∈ P := memP_of_fermat c hd p_87010881757473495441157 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 23 ∈ P := memP_of_succ c hq p_23 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inl rfl))

set_option maxRecDepth 200000 in
private lemma kill_653 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 653 ∣ a / 2) : False := by
  have hq : 26214220912037007616369852597 ∈ P := memP_of_fermat c hd p_26214220912037007616369852597 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 2659 ∈ P := memP_of_succ c hq p_2659 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P := memP_of_succ c hr p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hf (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_661 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 661 ∣ a / 2) : False := by
  have hq : 118224566525297542841279813092349 ∈ P := memP_of_fermat c hd p_118224566525297542841279813092349 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_677 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 677 ∣ a / 2) : False := by
  have hq1 : 5417 ∈ P := memP_of_fermat c hd p_5417 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hq2 : 480170172376488257 ∈ P := memP_of_fermat c hd p_480170172376488257 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  exact kill_coll c hq1 hq2 (by decide) p_7 (by decide) (by decide) (by norm_num) (by norm_num)

set_option maxRecDepth 200000 in
private lemma kill_683 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 683 ∣ a / 2) : False := by
  have hq : 1951402384429 ∈ P := memP_of_fermat c hd p_1951402384429 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_701 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 701 ∣ a / 2) : False := by
  have hq : 121838283289093422546720997417 ∈ P := memP_of_fermat c hd p_121838283289093422546720997417 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 23 ∈ P := memP_of_succ c hq p_23 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inl rfl))

set_option maxRecDepth 200000 in
private lemma kill_757 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 757 ∣ a / 2) : False := by
  have hq : 12782703425963929 ∈ P := memP_of_fermat c hd p_12782703425963929 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_769 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 769 ∣ a / 2) : False := by
  have hq1 : 728725553653 ∈ P := memP_of_fermat c hd p_728725553653 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hq2 : 487854440461236965376721 ∈ P := memP_of_fermat c hd p_487854440461236965376721 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  exact kill_coll c hq1 hq2 (by decide) p_7 (by decide) (by decide) (by norm_num) (by norm_num)

set_option maxRecDepth 200000 in
private lemma kill_797 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 797 ∣ a / 2) : False := by
  have hq : 2097515909 ∈ P := memP_of_fermat c hd p_2097515909 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_821 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 821 ∣ a / 2) : False := by
  have hq : 441085379960554789 ∈ P := memP_of_fermat c hd p_441085379960554789 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_829 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 829 ∣ a / 2) : False := by
  have hq : 3825173678485409449 ∈ P := memP_of_fermat c hd p_3825173678485409449 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_857 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 857 ∣ a / 2) : False := by
  have hq : 7490495630917903672489 ∈ P := memP_of_fermat c hd p_7490495630917903672489 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_887 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 887 ∣ a / 2) : False := by
  have hq : 1982764321 ∈ P := memP_of_fermat c hd p_1982764321 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  exact kill_sq c hq p_7 (by decide) (by decide) (by norm_num)

set_option maxRecDepth 200000 in
private lemma kill_907 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 907 ∣ a / 2) : False := by
  have hq : 36684968468392674349 ∈ P := memP_of_fermat c hd p_36684968468392674349 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_953 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 953 ∣ a / 2) : False := by
  have hq : 2809306768001 ∈ P := memP_of_fermat c hd p_2809306768001 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  exact kill_sq c hq p_83 (by decide) (by decide) (by norm_num)

set_option maxRecDepth 200000 in
private lemma kill_977 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 977 ∣ a / 2) : False := by
  have hq : 36716449417 ∈ P := memP_of_fermat c hd p_36716449417 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 23 ∈ P := memP_of_succ c hq p_23 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inl rfl))

set_option maxRecDepth 200000 in
private lemma kill_983 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 983 ∣ a / 2) : False := by
  have hq : 43644426217789 ∈ P := memP_of_fermat c hd p_43644426217789 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_1031 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1031 ∣ a / 2) : False := by
  have hq1 : 32993 ∈ P := memP_of_fermat c hd p_32993 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hq2 : 181457 ∈ P := memP_of_fermat c hd p_181457 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  exact kill_v3_pair c hq1 hq2 (by decide) (k₁ := 3) (k₂ := 2) (by norm_num) (by norm_num) (by decide)

set_option maxRecDepth 200000 in
private lemma kill_1193 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1193 ∣ a / 2) : False := by
  have hq : 293731580424649 ∈ P := memP_of_fermat c hd p_293731580424649 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_1213 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1213 ∣ a / 2) : False := by
  have hq : 25893760589 ∈ P := memP_of_fermat c hd p_25893760589 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_1279 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1279 ∣ a / 2) : False := by
  have hq : 4290691997 ∈ P := memP_of_fermat c hd p_4290691997 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 23 ∈ P := memP_of_succ c hq p_23 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inr (Or.inl rfl))

set_option maxRecDepth 200000 in
private lemma kill_1291 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1291 ∣ a / 2) : False := by
  have hq : 199505629454028359771143201093 ∈ P := memP_of_fermat c hd p_199505629454028359771143201093 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 14876401 ∈ P := memP_of_succ c hq p_14876401 (by decide) (by decide) (by norm_num)
  have hs : 1039 ∈ P := memP_of_succ c hr p_1039 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P := memP_of_succ c hs p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hf (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_1373 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1373 ∣ a / 2) : False := by
  have hq : 2061411217 ∈ P := memP_of_fermat c hd p_2061411217 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 69779 ∈ P := memP_of_succ c hq p_69779 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P := memP_of_succ c hr p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hf (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_1429 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1429 ∣ a / 2) : False := by
  have hq : 11133193001929 ∈ P := memP_of_fermat c hd p_11133193001929 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_1433 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1433 ∣ a / 2) : False := by
  have hq : 110366155999741 ∈ P := memP_of_fermat c hd p_110366155999741 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  exact kill_sq c hq p_19 (by decide) (by decide) (by norm_num)

set_option maxRecDepth 200000 in
private lemma kill_1447 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1447 ∣ a / 2) : False := by
  have hq : 4946504506549 ∈ P := memP_of_fermat c hd p_4946504506549 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_1459 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1459 ∣ a / 2) : False := by
  have hq : 2616957249764352676829 ∈ P := memP_of_fermat c hd p_2616957249764352676829 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

set_option maxRecDepth 200000 in
private lemma kill_1499 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1499 ∣ a / 2) : False := by
  have hq : 2473463192799863936418952436352014097575008009 ∈ P := memP_of_fermat c hd p_2473463192799863936418952436352014097575008009 (by decide)
    (modPow_dvd_two_pow_add_one (by norm_num) (by decide +kernel))
  have hr : 5 ∈ P := memP_of_succ c hq p_5 (by decide) (by decide) (by norm_num)
  exact kill_forb c hr (Or.inl rfl)

end OMA.Proof_R2_H2_R16_H2_R1_H2_R1_H2_R1_H1

open OMA.Proof_R2_H2_R16_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1_H2_R1.H1 := by
  refine Set.Subsingleton.finite fun a ha => ?_
  exfalso
  rcases ha with ⟨_, ha4, _, h5, _, ⟨p, hp_mem, hpdvd⟩, P, _, _, hP, hbal, _, hseed, _, hv3, _⟩
  have ctx : Ctx a P := ⟨ha4, h5, hP, hbal, hseed, hv3⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill_131 ctx hpdvd
  · exact kill_151 ctx hpdvd
  · exact kill_157 ctx hpdvd
  · exact kill_173 ctx hpdvd
  · exact kill_239 ctx hpdvd
  · exact kill_283 ctx hpdvd
  · exact kill_317 ctx hpdvd
  · exact kill_353 ctx hpdvd
  · exact kill_367 ctx hpdvd
  · exact kill_373 ctx hpdvd
  · exact kill_443 ctx hpdvd
  · exact kill_557 ctx hpdvd
  · exact kill_593 ctx hpdvd
  · exact kill_607 ctx hpdvd
  · exact kill_643 ctx hpdvd
  · exact kill_653 ctx hpdvd
  · exact kill_661 ctx hpdvd
  · exact kill_677 ctx hpdvd
  · exact kill_683 ctx hpdvd
  · exact kill_701 ctx hpdvd
  · exact kill_757 ctx hpdvd
  · exact kill_769 ctx hpdvd
  · exact kill_797 ctx hpdvd
  · exact kill_821 ctx hpdvd
  · exact kill_829 ctx hpdvd
  · exact kill_857 ctx hpdvd
  · exact kill_887 ctx hpdvd
  · exact kill_907 ctx hpdvd
  · exact kill_953 ctx hpdvd
  · exact kill_977 ctx hpdvd
  · exact kill_983 ctx hpdvd
  · exact kill_1031 ctx hpdvd
  · exact kill_1193 ctx hpdvd
  · exact kill_1213 ctx hpdvd
  · exact kill_1279 ctx hpdvd
  · exact kill_1291 ctx hpdvd
  · exact kill_1373 ctx hpdvd
  · exact kill_1429 ctx hpdvd
  · exact kill_1433 ctx hpdvd
  · exact kill_1447 ctx hpdvd
  · exact kill_1459 ctx hpdvd
  · exact kill_1499 ctx hpdvd
