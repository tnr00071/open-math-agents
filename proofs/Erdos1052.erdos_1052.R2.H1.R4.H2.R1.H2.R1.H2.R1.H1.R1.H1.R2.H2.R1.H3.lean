import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-! 2-adic valuation of the unitary divisor sum partitioned into singleton and repeated odd primes. -/

-- Step Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H3
-- Credit: @tnr00071

namespace OMA.P_R2H1R4H2R1H2R1H2R1H1R1H1R2H2R1H3

private lemma usig_mul_of_coprime {x y : ℕ} (hxy : Nat.Coprime x y) :
    (∑ d ∈ (x * y).divisors, if Nat.Coprime d (x * y / d) then d else 0) =
      (∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0) *
        (∑ d ∈ y.divisors, if Nat.Coprime d (y / d) then d else 0) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (fun u hu v hv huv =>
    hxy.mul_injOn_divisors hu hv huv), Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hax := (Nat.mem_divisors.mp ha).1
  have hby := (Nat.mem_divisors.mp hb).1
  have e1 : Nat.Coprime a (y / b) :=
    (hxy.coprime_dvd_left hax).coprime_dvd_right (Nat.div_dvd_of_dvd hby)
  have e2 : Nat.Coprime b (x / a) :=
    (hxy.symm.coprime_dvd_left hby).coprime_dvd_right (Nat.div_dvd_of_dvd hax)
  have key : Nat.Coprime (a * b) (x * y / (a * b)) ↔
      Nat.Coprime a (x / a) ∧ Nat.Coprime b (y / b) := by
    rw [← Nat.div_mul_div_comm hax hby, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, e1⟩, ⟨e2, h.2⟩⟩⟩
  by_cases h1 : Nat.Coprime a (x / a) <;> by_cases h2 : Nat.Coprime b (y / b)
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

private lemma usig_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p ^ k).divisors, if Nat.Coprime d (p ^ k / d) then d else 0) = 1 + p ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ i ∈ Finset.range j,
      (if Nat.Coprime (p ^ (i + 1)) (p ^ (j + 1) / p ^ (i + 1)) then p ^ (i + 1) else 0) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, if_neg]
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega), Nat.coprime_self]
    exact hp.one_lt.ne'
  rw [Finset.sum_congr rfl hmid, Nat.div_self (pow_pos hp.pos _)]
  simp

private lemma balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hset : n.properDivisors.filter (fun d => Nat.Coprime d (n / d)) =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Erdos1052.properUnitaryDivisors,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, hlt⟩, hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩
    · rintro ⟨⟨-, hlt⟩, hd, hc⟩
      exact ⟨⟨hd, hlt⟩, hc⟩
  have husig : (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) = 2 * n := by
    rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
      ← Finset.sum_filter, hset, hs, Nat.div_self hpos, if_pos (Nat.coprime_one_right n)]
    ring
  have hprod : (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    refine (Nat.multiplicative_factorization
      (fun m => ∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0)
      (fun x y hxy => usig_mul_of_coprime hxy) (by simp) hpos.ne').trans ?_
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl fun p hp => usig_prime_pow (Nat.prime_of_mem_primeFactors hp) ?_
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
  rw [← hprod, husig]

end OMA.P_R2H1R4H2R1H2R1H2R1H1R1H1R2H2R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H3 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set T := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  have hprod := OMA.P_R2H1R4H2R1H2R1H2R1H1R1H1R2H2R1H3.balance_eq hn
  have hval := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_same] at hval
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr (fun p hpS hpT => by
    have h1 := (Finset.mem_filter.mp hpS).2.2
    have h2 := (Finset.mem_filter.mp hpT).2.2
    omega)
  have hunion : S ∪ T = n.primeFactors.erase 2 := by
    ext p
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hpf, hp2, _⟩ | ⟨hpf, hp2, _⟩) <;> exact ⟨hp2, hpf⟩
    · rintro ⟨hp2, hpf⟩
      have hpos : 1 ≤ n.factorization p :=
        (Nat.prime_of_mem_primeFactors hpf).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
      by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hpf, hp2, h1⟩
      · exact Or.inr ⟨hpf, hp2, by omega⟩
  have herase : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.add_sum_erase _ _ h2]
      have ha : 1 ≤ n.factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h2)
      have h2nd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
        intro hd
        have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
        have := (Nat.dvd_add_left h2p).mp hd
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd h2nd, zero_add]
    · rw [Finset.erase_eq_of_notMem h2]
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ S, (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [herase, ← hunion, Finset.sum_union hdisj, hS_eq] at hval
  omega
