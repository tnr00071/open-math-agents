import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2_H3_R1
import Mathlib

/-! Disjoint downward successor-factor paths from seed primes in `T` to Mersenne or `c`-charged endpoints. -/

-- Step Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H1.R1.H2.R2.H3.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H2R7H1R1H1R1H2R2H3R1H1

private lemma not_dvd_succ_of_max {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hq2 : 2 < q) (hle : q ≤ p) : ¬ p ∣ q + 1 := by
  intro hd
  have h2q : 2 ∣ q + 1 := even_iff_two_dvd.mp ((hq.odd_of_ne_two (by omega)).add_one)
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2p : 2 * p ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd h2q hd
  have := Nat.le_of_dvd (by omega) h2p
  omega

private lemma sum_factorization_eq_length (c : ℕ) (hc : c ≠ 0) :
    ∑ r ∈ c.primeFactors, c.factorization r = c.primeFactorsList.length := by
  have haux : ∀ n : ℕ, n ≠ 0 → (n.factorization.sum fun _ v => v) = n.primeFactorsList.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst h1; simp
      · have hgt1 : 1 < n := by omega
        set p := n.minFac
        have hp : p.Prime := Nat.minFac_prime h1
        have hpn : p ∣ n := Nat.minFac_dvd n
        obtain ⟨m, hm⟩ := hpn
        have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hn hm
        have hmlt : m < n := by
          have := hp.two_le
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          nlinarith
        have hp_list : p.primeFactorsList = [p] := by
          have hperm : [p].Perm p.primeFactorsList :=
            Nat.primeFactorsList_unique (l := [p]) (by simp) (by intro q hq; simp at hq; rwa [hq])
          exact List.perm_singleton.mp hperm.symm
        have hlen : n.primeFactorsList.length = 1 + m.primeFactorsList.length := by
          rw [hm, (Nat.perm_primeFactorsList_mul hp.ne_zero hm0).length_eq,
            List.length_append, hp_list, List.length_singleton]
        have hfac : n.factorization = Finsupp.single p 1 + m.factorization := by
          rw [hm, Nat.factorization_mul hp.ne_zero hm0, hp.factorization]
        rw [hfac, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, ih m hmlt hm0, hlen]
  have hsum : ∑ r ∈ c.primeFactors, c.factorization r = c.factorization.sum (fun _ v => v) := by
    rw [Finsupp.sum, Nat.support_factorization]
  rw [hsum]
  exact haux c hc

private lemma exists_odd_prime_or_pow2 (n : ℕ) (hn : 0 < n) :
    (∃ k : ℕ, n = 2 ^ k) ∨ (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ n) := by
  by_cases hodd : ∃ r ∈ n.primeFactors, r ≠ 2
  · obtain ⟨r, hr, hr2⟩ := hodd
    exact Or.inr ⟨r, Nat.prime_of_mem_primeFactors hr, hr2, Nat.dvd_of_mem_primeFactors hr⟩
  · left
    push_neg at hodd
    refine ⟨n.factorization 2, ?_⟩
    have hprod : ∏ r ∈ n.primeFactors, r ^ n.factorization r = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hn.ne'
    have hsub : n.primeFactors ⊆ ({2} : Finset ℕ) := by
      intro r hr; simp [hodd r hr]
    by_cases h2 : 2 ∈ n.primeFactors
    · have heq : n.primeFactors = {2} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2)
      rw [heq, Finset.prod_singleton] at hprod
      exact hprod.symm
    · have heq : n.primeFactors = ∅ := Finset.eq_empty_of_forall_notMem (fun r hr => by
        have := hodd r hr; subst this; exact h2 hr)
      have hfac0 : n.factorization 2 = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact h2
      rw [heq, Finset.prod_empty] at hprod
      rw [hfac0, pow_zero]
      exact hprod.symm

end OMA.P_R2H2R7H1R1H1R1H2R2H3R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2_H3_R1.H1 := by
  classical
  intro c b d S T hc hd0 hS hdvd hTS hTd f hf
  have hSpos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hS1pos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos (fun p _ => by omega)
  have hLpos : 0 < d * ∏ p ∈ S, (p + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hd0) hS1pos
  have hRpos : 0 < (2 ^ b * c) * ∏ p ∈ S, p := by
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    positivity
  -- Valuation bound for any odd prime q
  have hval_le : ∀ q : ℕ, q.Prime → q ≠ 2 →
      d.factorization q + ∑ p ∈ S, (p + 1).factorization q ≤
      c.factorization q + (if q ∈ S then 1 else 0) := by
    intro q hq hq2
    have hle := (Nat.factorization_le_iff_dvd hLpos.ne' hRpos.ne').mpr hdvd q
    have h2b0 : (2 ^ b).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h); omega)
    rw [Nat.factorization_mul hd0 hS1pos.ne', Nat.factorization_mul (by positivity) hSpos.ne',
      Nat.factorization_mul (by positivity) hc,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, h2b0, zero_add,
      Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply] at hle
    have hsum_q : (∑ p ∈ S, p.factorization q) = if q ∈ S then 1 else 0 := by
      by_cases hqS : q ∈ S
      · rw [if_pos hqS, Finset.sum_eq_single q]
        · rw [hq.factorization, Finsupp.single_eq_same]
        · intro p hp hne; rw [(hS p hp).1.factorization, Finsupp.single_eq_of_ne hne.symm]
        · intro hnot; exact absurd hqS hnot
      · rw [if_neg hqS]
        apply Finset.sum_eq_zero
        intro p hp
        have hne : q ≠ p := fun h => hqS (h ▸ hp)
        rw [(hS p hp).1.factorization, Finsupp.single_eq_of_ne hne]
    rwa [hsum_q] at hle
  -- Unique parent in S and disjointness from d for any q ∈ S
  have hS_cap : ∀ q ∈ S, d.factorization q + ∑ p ∈ S, (p + 1).factorization q ≤ 1 := by
    intro q hq
    obtain ⟨hqp, hq2, hqnc⟩ := hS q hq
    have hv := hval_le q hqp (by omega)
    rw [if_pos hq, Nat.factorization_eq_zero_of_not_dvd hqnc, zero_add] at hv
    exact hv
  have huniq_parent : ∀ {q p1 p2 : ℕ}, q ∈ S → p1 ∈ S → p2 ∈ S →
      q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2 := by
    intro q p1 p2 hqS hp1 hp2 hd1 hd2
    by_contra hne
    have hcap := hS_cap q hqS
    have hqp := (hS q hqS).1
    have h1 : 1 ≤ (p1 + 1).factorization q := hqp.factorization_pos_of_dvd (by omega) hd1
    have h2 : 1 ≤ (p2 + 1).factorization q := hqp.factorization_pos_of_dvd (by omega) hd2
    have hpair : ({p1, p2} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 : (p1 + 1).factorization q + (p2 + 1).factorization q ≤ ∑ p ∈ S, (p + 1).factorization q := by
      have := Finset.sum_le_sum_of_subset (f := fun p => (p + 1).factorization q) hpair
      rwa [Finset.sum_pair hne] at this
    omega
  have hnot_T_of_dvd : ∀ {q p : ℕ}, q ∈ S → p ∈ S → q ∣ p + 1 → q ∉ T := by
    intro q p hqS hpS hqp hqT
    have hcap := hS_cap q hqS
    have hqprime := (hS q hqS).1
    have h1 : 1 ≤ d.factorization q := hqprime.factorization_pos_of_dvd hd0 (hTd q hqT)
    have h2 : 1 ≤ (p + 1).factorization q := hqprime.factorization_pos_of_dvd (by omega) hqp
    have h3 : (p + 1).factorization q ≤ ∑ x ∈ S, (x + 1).factorization q :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization q) (fun _ _ => Nat.zero_le _) hpS
    omega
  -- Define step relation
  let step : ℕ → ℕ → Prop := fun x y => y ∈ S ∧ y ∣ x + 1 ∧ y < x
  -- Every node reached from f t (for t ∈ T) is in S and not in T
  have hreach_mem : ∀ {t w : ℕ}, t ∈ T → Relation.ReflTransGen step (f t) w → w ∈ S ∧ w ∉ T := by
    intro t w ht hpath
    induction hpath with
    | refl =>
      obtain ⟨hftS, hftd, -⟩ := hf t ht
      exact ⟨hftS, hnot_T_of_dvd hftS (hTS ht) hftd⟩
    | tail _ hstep ih =>
      exact ⟨hstep.1, hnot_T_of_dvd hstep.1 ih.1 hstep.2.1⟩
  -- Uniqueness of starting t ∈ T for any reached node w
  have huniq_start : ∀ {t1 t2 w : ℕ}, t1 ∈ T → t2 ∈ T →
      Relation.ReflTransGen step (f t1) w → Relation.ReflTransGen step (f t2) w → t1 = t2 := by
    intro t1 t2 w ht1 ht2 h1 h2
    induction h1 with
    | refl =>
      rcases h2.cases_tail with h2eq | ⟨u, h2u, hstep⟩
      · exact huniq_parent (hf t1 ht1).1 (hTS ht1) (hTS ht2) (hf t1 ht1).2.1 (h2eq ▸ (hf t2 ht2).2.1)
      · have huS := (hreach_mem ht2 h2u).1
        have hu_eq : u = t1 := huniq_parent (hf t1 ht1).1 huS (hTS ht1) hstep.2.1 (hf t1 ht1).2.1
        exact absurd (hu_eq ▸ ht1) (hreach_mem ht2 h2u).2
    | tail h1u hstep1 ih =>
      rcases h2.cases_tail with h2eq | ⟨u2, h2u, hstep2⟩
      · have huS := (hreach_mem ht1 h1u).1
        have hu_eq : _ = t2 := huniq_parent hstep1.1 huS (hTS ht2) hstep1.2.1 (h2eq ▸ (hf t2 ht2).2.1)
        exact absurd (hu_eq ▸ ht2) (hreach_mem ht1 h1u).2
      · have hu1S := (hreach_mem ht1 h1u).1
        have hu2S := (hreach_mem ht2 h2u).1
        have hu_eq : _ = u2 := huniq_parent hstep1.1 hu1S hu2S hstep1.2.1 hstep2.2.1
        exact ih (hu_eq ▸ h2u)
  -- Every y ∈ S reaches either a Mersenne endpoint or an odd c-charged node in S
  have hterm : ∀ y : ℕ, y ∈ S →
      (∃ m ∈ S, (∃ k : ℕ, m + 1 = 2 ^ k) ∧ Relation.ReflTransGen step y m) ∨
      (∃ z ∈ S, ∃ r ∈ c.primeFactors, r ≠ 2 ∧ r ∣ z + 1 ∧ Relation.ReflTransGen step y z) := by
    intro y
    induction y using Nat.strong_induction_on with
    | h y ih =>
      intro hyS
      rcases OMA.P_R2H2R7H1R1H1R1H2R2H3R1H1.exists_odd_prime_or_pow2 (y + 1) (by omega) with hpow | ⟨r, hrp, hr2, hry⟩
      · exact Or.inl ⟨y, hyS, hpow, Relation.ReflTransGen.refl⟩
      · by_cases hrc : r ∣ c
        · exact Or.inr ⟨y, hyS, r, Nat.mem_primeFactors.mpr ⟨hrp, hrc, hc⟩, hr2, hry, Relation.ReflTransGen.refl⟩
        · -- Then r ∈ S and r < y!
          have hrS : r ∈ S := by
            have hv := hval_le r hrp hr2
            rw [Nat.factorization_eq_zero_of_not_dvd hrc, zero_add] at hv
            have hpos : 1 ≤ (y + 1).factorization r := hrp.factorization_pos_of_dvd (by omega) hry
            have hsum : (y + 1).factorization r ≤ ∑ p ∈ S, (p + 1).factorization r :=
              Finset.single_le_sum (f := fun p => (p + 1).factorization r) (fun _ _ => Nat.zero_le _) hyS
            by_contra hnrS
            rw [if_neg hnrS] at hv
            omega
          have hlt : r < y := by
            have h2y : 2 ∣ y + 1 := even_iff_two_dvd.mp (((hS y hyS).1.odd_of_ne_two (by have := (hS y hyS).2.1; omega)).add_one)
            have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr hr2.symm
            have h2r : 2 * r ∣ y + 1 := hcop.mul_dvd_of_dvd_of_dvd h2y hry
            have := Nat.le_of_dvd (by omega) h2r
            have := hrp.two_le
            omega
          have hstep : step y r := ⟨hrS, hry, hlt⟩
          rcases ih r hlt hrS with ⟨m, hmS, hpow, hpath⟩ | ⟨z, hzS, q, hqc, hq2, hqz, hpath⟩
          · exact Or.inl ⟨m, hmS, hpow, Relation.ReflTransGen.head hstep hpath⟩
          · exact Or.inr ⟨z, hzS, q, hqc, hq2, hqz, Relation.ReflTransGen.head hstep hpath⟩
  -- Partition T into T_M (reaching Mersenne) and T_C (reaching c-charged)
  set TM := T.filter (fun t => ∃ m ∈ S, (∃ k : ℕ, m + 1 = 2 ^ k) ∧ Relation.ReflTransGen step (f t) m)
  set TC := T.filter (fun t => ¬ ∃ m ∈ S, (∃ k : ℕ, m + 1 = 2 ^ k) ∧ Relation.ReflTransGen step (f t) m)
  have hT_card : T.card = TM.card + TC.card :=
    (Finset.card_filter_add_card_filter_not (s := T) _).symm
  -- Map TM injectively to M ⊆ S
  have hM_choose : ∀ t ∈ TM, ∃ m ∈ S, (∃ k : ℕ, m + 1 = 2 ^ k) ∧ Relation.ReflTransGen step (f t) m :=
    fun t ht => (Finset.mem_filter.mp ht).2
  let mFun : ℕ → ℕ := fun t => if h : t ∈ TM then (hM_choose t h).choose else 0
  have hm_spec : ∀ t ∈ TM, mFun t ∈ S ∧ (∃ k : ℕ, mFun t + 1 = 2 ^ k) ∧ Relation.ReflTransGen step (f t) (mFun t) := by
    intro t ht
    have hdef : mFun t = (hM_choose t ht).choose := dif_pos ht
    rw [hdef]
    exact (hM_choose t ht).choose_spec
  have hm_inj : Set.InjOn mFun (TM : Set ℕ) := by
    intro t1 ht1 t2 ht2 hmeq
    exact huniq_start (Finset.mem_filter.mp ht1).1 (Finset.mem_filter.mp ht2).1
      (hm_spec t1 ht1).2.2 (hmeq ▸ (hm_spec t2 ht2).2.2)
  set M := TM.image mFun
  have hMS : M ⊆ S := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    exact (hm_spec t ht).1
  have hM_card : M.card = TM.card := Finset.card_image_of_injOn hm_inj
  -- Define inverse g on M
  have hg_ex : ∀ m ∈ M, ∃ t ∈ TM, mFun t = m := fun m hm => Finset.mem_image.mp hm
  let g : ℕ → ℕ := fun m => if h : m ∈ M then (hg_ex m h).choose else 0
  have hg_spec : ∀ m ∈ M, g m ∈ TM ∧ mFun (g m) = m := by
    intro m hm
    have hdef : g m = (hg_ex m hm).choose := dif_pos hm
    rw [hdef]
    exact (hg_ex m hm).choose_spec
  have hg_inj : Set.InjOn g (M : Set ℕ) := by
    intro m1 hm1 m2 hm2 hgeq
    rw [← (hg_spec m1 hm1).2, ← (hg_spec m2 hm2).2, hgeq]
  -- Bound TC.card ≤ c.primeFactorsList.length
  have hC_choose : ∀ t ∈ TC, ∃ z ∈ S, ∃ r ∈ c.primeFactors, r ≠ 2 ∧ r ∣ z + 1 ∧ Relation.ReflTransGen step (f t) z := by
    intro t ht
    obtain ⟨htT, hnotM⟩ := Finset.mem_filter.mp ht
    exact (hterm (f t) (hf t htT).1).resolve_left hnotM
  let zFun : ℕ → ℕ := fun t => if h : t ∈ TC then (hC_choose t h).choose else 0
  have hz_ex_r : ∀ t ∈ TC, zFun t ∈ S ∧ ∃ r ∈ c.primeFactors, r ≠ 2 ∧ r ∣ zFun t + 1 ∧ Relation.ReflTransGen step (f t) (zFun t) := by
    intro t ht
    have hdef : zFun t = (hC_choose t ht).choose := dif_pos ht
    rw [hdef]
    exact (hC_choose t ht).choose_spec
  let rFun : ℕ → ℕ := fun t => if h : t ∈ TC then (hz_ex_r t h).2.choose else 0
  have hr_spec : ∀ t ∈ TC, rFun t ∈ c.primeFactors ∧ rFun t ≠ 2 ∧ rFun t ∣ zFun t + 1 ∧ Relation.ReflTransGen step (f t) (zFun t) := by
    intro t ht
    have hdef : rFun t = (hz_ex_r t ht).2.choose := dif_pos ht
    rw [hdef]
    exact (hz_ex_r t ht).2.choose_spec
  have hz_inj : Set.InjOn zFun (TC : Set ℕ) := by
    intro t1 ht1 t2 ht2 hzeq
    exact huniq_start (Finset.mem_filter.mp ht1).1 (Finset.mem_filter.mp ht2).1
      (hr_spec t1 ht1).2.2.2 (hzeq ▸ (hr_spec t2 ht2).2.2.2)
  have hTC_le : TC.card ≤ c.primeFactorsList.length := by
    rw [← OMA.P_R2H2R7H1R1H1R1H2R2H3R1H1.sum_factorization_eq_length c hc]
    have hfib : TC.card = ∑ r ∈ c.primeFactors, (TC.filter (fun t => rFun t = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ht; exact ⟨rFun t, (hr_spec t ht).1, ht, rfl⟩
        · rintro ⟨_, _, ht, _⟩; exact ht
      · intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    rw [hfib]
    apply Finset.sum_le_sum
    intro r hr
    by_cases hne_fib : (TC.filter (fun t => rFun t = r)).Nonempty
    · obtain ⟨t0, ht0⟩ := hne_fib
      obtain ⟨ht0C, ht0eq⟩ := Finset.mem_filter.mp ht0
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hrc : r ∣ c := Nat.dvd_of_mem_primeFactors hr
      have hrnS : r ∉ S := fun hrS => (hS r hrS).2.2 hrc
      have hr2 : r ≠ 2 := ht0eq ▸ (hr_spec t0 ht0C).2.1
      have hv := hval_le r hrp hr2
      rw [if_neg hrnS, add_zero] at hv
      have hfib_le_img : (TC.filter (fun t => rFun t = r)).card ≤ (S.filter (fun z => r ∣ z + 1)).card := by
        apply Finset.card_le_card_of_injOn zFun
        · intro t ht
          obtain ⟨htC, hteq⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨(hz_ex_r t htC).1, hteq ▸ (hr_spec t htC).2.2.1⟩
        · intro t1 ht1 t2 ht2 hzeq
          exact hz_inj (Finset.mem_filter.mp ht1).1 (Finset.mem_filter.mp ht2).1 hzeq
      have hS_le : (S.filter (fun z => r ∣ z + 1)).card ≤ ∑ z ∈ S, (z + 1).factorization r := by
        calc (S.filter (fun z => r ∣ z + 1)).card
            = ∑ _z ∈ S.filter (fun z => r ∣ z + 1), 1 := by simp
          _ ≤ ∑ z ∈ S.filter (fun z => r ∣ z + 1), (z + 1).factorization r := by
              apply Finset.sum_le_sum
              intro z hz
              exact hrp.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hz).2
          _ ≤ ∑ z ∈ S, (z + 1).factorization r := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_fib, Finset.card_empty]
      exact Nat.zero_le _
  refine ⟨M, hMS, g, hg_inj, ?_, ?_⟩
  · intro m hm
    obtain ⟨hgmTM, hmgm⟩ := hg_spec m hm
    obtain ⟨_, hpow, hpath⟩ := hm_spec (g m) hgmTM
    rw [hmgm] at hpow hpath
    exact ⟨hpow, (Finset.mem_filter.mp hgmTM).1, hpath⟩
  · omega
