import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1
import Mathlib

/-! Divisibility `(2*p)^card ∣ 2*n` from unitary perfect product formula. -/

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1.H2.R2.H1.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H1R2H2R1H1R4H3R1H2R2H1R1H1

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

private lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hprod : (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    refine (Nat.multiplicative_factorization
      (fun m => ∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0)
      (fun x y hxy => usig_mul_of_coprime hxy) (by simp) hpos.ne').trans ?_
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl fun p hp => usig_prime_pow (Nat.prime_of_mem_primeFactors hp) ?_
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
  have hset : n.properDivisors.filter (fun d => Nat.Coprime d (n / d)) =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    exact ⟨fun ⟨⟨hd, hlt⟩, hc⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩,
      fun ⟨⟨_, hlt⟩, hd, hc⟩ => ⟨⟨hd, hlt⟩, hc⟩⟩
  rw [← hprod, ← Nat.insert_self_properDivisors hpos.ne',
    Finset.sum_insert Nat.self_notMem_properDivisors, ← Finset.sum_filter, hset, hs,
    Nat.div_self hpos, if_pos (Nat.coprime_one_right n)]
  ring

end OMA.P_R2H1R2H2R1H1R4H3R1H2R2H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1.H1 := by
  intro n p hn hp hp8
  have hprod := OMA.P_R2H1R2H2R1H1R4H3R1H2R2H1R1H1.prod_eq_two_mul hn
  set F := n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1)
  rw [← hprod]
  calc (2 * p) ^ F.card
      = ∏ _q ∈ F, (2 * p) := (Finset.prod_const _).symm
    _ ∣ ∏ q ∈ F, (1 + q ^ n.factorization q) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro q hq
        obtain ⟨hqpf, hodd, hpq⟩ := Finset.mem_filter.mp hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
        have hq2 : q ≠ 2 := by
          rintro rfl
          have := Nat.le_of_dvd (by norm_num) hpq
          omega
        have hqodd : Odd q := hqp.odd_of_ne_two hq2
        have h2dvd : 2 ∣ 1 + q ^ n.factorization q :=
          even_iff_two_dvd.mp (by rw [Nat.add_comm]; exact (hqodd.pow).add_one)
        have hfodd : Odd (n.factorization q) := Nat.odd_iff.mpr hodd
        have hpdvd : p ∣ 1 + q ^ n.factorization q :=
          hpq.trans (by simpa only [Nat.add_comm 1, one_pow] using hfodd.nat_add_dvd_pow_add_pow q 1)
        have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
        exact hcop.mul_dvd_of_dvd_of_dvd h2dvd hpdvd
    _ ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
