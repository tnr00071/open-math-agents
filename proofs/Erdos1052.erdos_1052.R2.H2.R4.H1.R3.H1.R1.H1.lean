import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1
import Mathlib

/-! Recursive odd-prime expansion into terminal powers of two and label-counting homomorphisms. -/

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R3.H1.R1.H1
-- Credit: @tnr00071

namespace OMA.P_R2H2R4H1R3H1R1H1

private lemma mem_primeFactorsList_succ_lt {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q ∈ (1 + p).primeFactorsList) : q < p := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
  have hqd : q ∣ 1 + p := Nat.dvd_of_mem_primeFactorsList hq
  by_cases hq2 : q = 2
  · omega
  · have h2p : 2 ∣ 1 + p := even_iff_two_dvd.mp (by rw [Nat.add_comm]; exact (hp.odd_of_ne_two (by omega)).add_one)
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr (Ne.symm hq2)
    have h2q : 2 * q ∣ 1 + p := hcop.mul_dvd_of_dvd_of_dvd h2p hqd
    have := Nat.le_of_dvd (by omega) h2q
    omega

private def pt (p : ℕ) : ℕ :=
  if p = 2 then 1
  else if hp : p.Prime ∧ 3 ≤ p then
    ((1 + p).primeFactorsList.attach.map (fun ⟨q, hq⟩ =>
      have : q < p := mem_primeFactorsList_succ_lt hp.1 hp.2 hq
      pt q)).sum
  else 0
termination_by p

private def pL (p : ℕ) : List ℕ :=
  if p = 2 then []
  else if hp : p.Prime ∧ 3 ≤ p then
    p :: ((1 + p).primeFactorsList.attach.flatMap (fun ⟨q, hq⟩ =>
      have : q < p := mem_primeFactorsList_succ_lt hp.1 hp.2 hq
      pL q))
  else []
termination_by p

private def t (n : ℕ) : ℕ := (n.primeFactorsList.map pt).sum

private def L (n : ℕ) : List ℕ := n.primeFactorsList.flatMap pL

private lemma pt_two : pt 2 = 1 := by
  rw [pt]; simp

private lemma pL_two : pL 2 = [] := by
  rw [pL]; simp

private lemma pt_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    pt p = t (1 + p) := by
  rw [pt]
  have hne : p ≠ 2 := by omega
  rw [if_neg hne, dif_pos ⟨hp, hp3⟩]
  dsimp only [t]
  congr 1
  rw [List.map_attach_eq_pmap]
  simp [List.pmap_eq_map]

private lemma flatMap_attach_eq (f : ℕ → List ℕ) (l : List ℕ) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (f a ++ ·) ih

private lemma pL_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    pL p = p :: L (1 + p) := by
  rw [pL]
  have hne : p ≠ 2 := by omega
  rw [if_neg hne, dif_pos ⟨hp, hp3⟩]
  dsimp only [L]
  exact congrArg (p :: ·) (flatMap_attach_eq pL (1 + p).primeFactorsList)

private lemma t_one : t 1 = 0 := by
  simp [t]

private lemma L_one : L 1 = [] := by
  simp [L]

private lemma primeFactorsList_prime_eq {p : ℕ} (hp : p.Prime) : p.primeFactorsList = [p] := by
  have hperm : [p].Perm p.primeFactorsList :=
    Nat.primeFactorsList_unique (l := [p]) (by simp) (by intro q hq; simp at hq; rwa [hq])
  exact (List.perm_singleton.mp hperm.symm)

private lemma t_prime {p : ℕ} (hp : p.Prime) : t p = pt p := by
  simp [t, primeFactorsList_prime_eq hp]

private lemma L_prime {p : ℕ} (hp : p.Prime) : L p = pL p := by
  simp [L, primeFactorsList_prime_eq hp]

private lemma perm_flatMap (f : ℕ → List ℕ) {l1 l2 : List ℕ} (h : l1.Perm l2) :
    (l1.flatMap f).Perm (l2.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => exact ih.append_left (f a)
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm (l₁ := f b) (l₂ := f a)).append_right (l.flatMap f)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma t_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : t (a * b) = t a + t b := by
  dsimp only [t]
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [(hperm.map pt).sum_eq, List.map_append, List.sum_append]

private lemma L_mul_perm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (L (a * b)).Perm (L a ++ L b) := by
  dsimp only [L]
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [← List.flatMap_append]
  exact perm_flatMap pL hperm

private lemma L_count_mul (r : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (L (a * b)).count r = (L a).count r + (L b).count r := by
  rw [(L_mul_perm ha hb).count_eq, List.count_append]

private lemma pL_props : ∀ p : ℕ, p.Prime →
    (∀ q ∈ pL p, q.Prime ∧ 3 ≤ q) ∧
    p * ((pL p).map (fun q => 1 + q)).prod = 2 ^ pt p * (pL p).prod := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hp2 : p = 2
    · subst hp2
      rw [pL_two, pt_two]
      simp
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hlist_props : ∀ l : List ℕ, (∀ q ∈ l, q.Prime ∧ q < p) →
          (∀ r ∈ l.flatMap pL, r.Prime ∧ 3 ≤ r) ∧
          l.prod * ((l.flatMap pL).map (fun q => 1 + q)).prod =
            2 ^ (l.map pt).sum * (l.flatMap pL).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons q qs ihl =>
          have hq := hl q (List.mem_cons_self ..)
          obtain ⟨hq_mem, hq_bal⟩ := ih q hq.2 hq.1
          obtain ⟨hqs_mem, hqs_bal⟩ := ihl (fun x hx => hl x (List.mem_cons_of_mem q hx))
          constructor
          · intro r hr
            rw [List.flatMap_cons, List.mem_append] at hr
            rcases hr with h1 | h2
            · exact hq_mem r h1
            · exact hqs_mem r h2
          · simp only [List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append,
              List.map_cons, List.sum_cons, pow_add]
            calc (q * qs.prod) * (((pL q).map (fun r => 1 + r)).prod * ((qs.flatMap pL).map (fun r => 1 + r)).prod)
                = (q * ((pL q).map (fun r => 1 + r)).prod) * (qs.prod * ((qs.flatMap pL).map (fun r => 1 + r)).prod) := by ring
              _ = (2 ^ pt q * (pL q).prod) * (2 ^ (qs.map pt).sum * (qs.flatMap pL).prod) := by rw [hq_bal, hqs_bal]
              _ = 2 ^ pt q * 2 ^ (qs.map pt).sum * ((pL q).prod * (qs.flatMap pL).prod) := by ring
      obtain ⟨hsub_mem, hsub_bal⟩ := hlist_props (1 + p).primeFactorsList (fun q hq =>
        ⟨Nat.prime_of_mem_primeFactorsList hq, mem_primeFactorsList_succ_lt hp hp3 hq⟩)
      rw [Nat.prod_primeFactorsList (by omega : 1 + p ≠ 0)] at hsub_bal
      rw [pL_odd_prime hp hp3, pt_odd_prime hp hp3]
      constructor
      · intro r hr
        rw [List.mem_cons] at hr
        rcases hr with rfl | hrest
        · exact ⟨hp, hp3⟩
        · exact hsub_mem r hrest
      · simp only [List.map_cons, List.prod_cons]
        dsimp only [L, t] at hsub_bal ⊢
        calc p * ((1 + p) * ((Nat.primeFactorsList (1 + p) |>.flatMap pL).map (fun q => 1 + q)).prod)
            = p * ((1 + p) * ((Nat.primeFactorsList (1 + p) |>.flatMap pL).map (fun q => 1 + q)).prod) := rfl
          _ = p * (2 ^ ((1 + p).primeFactorsList.map pt).sum * ((1 + p).primeFactorsList.flatMap pL).prod) := by rw [hsub_bal]
          _ = 2 ^ ((1 + p).primeFactorsList.map pt).sum * (p * ((1 + p).primeFactorsList.flatMap pL).prod) := by ring

private lemma n_props {n : ℕ} (hn : n ≠ 0) :
    (∀ q ∈ L n, q.Prime ∧ 3 ≤ q) ∧
    n * ((L n).map (fun q => 1 + q)).prod = 2 ^ t n * (L n).prod := by
  have hlist : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) →
      (∀ q ∈ l.flatMap pL, q.Prime ∧ 3 ≤ q) ∧
      l.prod * ((l.flatMap pL).map (fun q => 1 + q)).prod =
        2 ^ (l.map pt).sum * (l.flatMap pL).prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨hp_mem, hp_bal⟩ := pL_props p (hl p (List.mem_cons_self ..))
      obtain ⟨hps_mem, hps_bal⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem p hx))
      constructor
      · intro q hq
        rw [List.flatMap_cons, List.mem_append] at hq
        rcases hq with h1 | h2
        · exact hp_mem q h1
        · exact hps_mem q h2
      · simp only [List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append,
          List.map_cons, List.sum_cons, pow_add]
        calc (p * ps.prod) * (((pL p).map (fun q => 1 + q)).prod * ((ps.flatMap pL).map (fun q => 1 + q)).prod)
            = (p * ((pL p).map (fun q => 1 + q)).prod) * (ps.prod * ((ps.flatMap pL).map (fun q => 1 + q)).prod) := by ring
          _ = (2 ^ pt p * (pL p).prod) * (2 ^ (ps.map pt).sum * (ps.flatMap pL).prod) := by rw [hp_bal, hps_bal]
          _ = 2 ^ pt p * 2 ^ (ps.map pt).sum * ((pL p).prod * (ps.flatMap pL).prod) := by ring
  obtain ⟨hmem, hbal⟩ := hlist n.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList hn] at hbal
  exact ⟨hmem, hbal⟩

private def fHom : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else 2 ^ t n
  map_one' := by simp [t_one]
  map_mul' a b := by
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [if_neg ha, if_neg hb, if_neg hab, t_mul ha hb, pow_add]

private def gHom (r : ℕ) : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else 2 ^ (L n).count r
  map_one' := by simp [L_one]
  map_mul' a b := by
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [if_neg ha, if_neg hb, if_neg hab, L_count_mul r ha hb, pow_add]

private lemma list_prod_le_map_succ (l : List ℕ) : l.prod ≤ (l.map (fun q => 1 + q)).prod := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.prod_cons, List.map_cons]
    exact Nat.mul_le_mul (by omega) ih

private lemma list_prod_pos (l : List ℕ) (hl : ∀ q ∈ l, 0 < q) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl a (List.mem_cons_self ..)) (ih (fun x hx => hl x (List.mem_cons_of_mem a hx)))

end OMA.P_R2H2R4H1R3H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1.H1 := by
  refine ⟨OMA.P_R2H2R4H1R3H1R1H1.L, OMA.P_R2H2R4H1R3H1R1H1.t,
    OMA.P_R2H2R4H1R3H1R1H1.fHom, OMA.P_R2H2R4H1R3H1R1H1.gHom, ?_, ?_, ?_, ?_, ?_⟩
  · -- f 2 = 2
    show (if (2 : ℕ) = 0 then 0 else 2 ^ OMA.P_R2H2R4H1R3H1R1H1.t 2) = 2
    rw [if_neg (by norm_num), OMA.P_R2H2R4H1R3H1R1H1.t_prime Nat.prime_two,
      OMA.P_R2H2R4H1R3H1R1H1.pt_two, pow_one]
  · -- ∀ m, m ≤ f m
    intro m
    by_cases hm : m = 0
    · subst hm; simp [OMA.P_R2H2R4H1R3H1R1H1.fHom]
    · show m ≤ if m = 0 then 0 else 2 ^ OMA.P_R2H2R4H1R3H1R1H1.t m
      rw [if_neg hm]
      obtain ⟨hmem, hbal⟩ := OMA.P_R2H2R4H1R3H1R1H1.n_props hm
      have hpos : 0 < (OMA.P_R2H2R4H1R3H1R1H1.L m).prod :=
        OMA.P_R2H2R4H1R3H1R1H1.list_prod_pos _ (fun q hq => (hmem q hq).1.pos)
      have hle := OMA.P_R2H2R4H1R3H1R1H1.list_prod_le_map_succ (OMA.P_R2H2R4H1R3H1R1H1.L m)
      have hmul : m * (OMA.P_R2H2R4H1R3H1R1H1.L m).prod ≤
          2 ^ OMA.P_R2H2R4H1R3H1R1H1.t m * (OMA.P_R2H2R4H1R3H1R1H1.L m).prod := by
        rw [← hbal]
        exact Nat.mul_le_mul_left m hle
      exact Nat.le_of_mul_le_mul_right hmul hpos
  · -- ∀ p, p.Prime → 3 ≤ p → f p ≤ f (1 + p)
    intro p hp hp3
    show (if p = 0 then 0 else 2 ^ OMA.P_R2H2R4H1R3H1R1H1.t p) ≤
      if 1 + p = 0 then 0 else 2 ^ OMA.P_R2H2R4H1R3H1R1H1.t (1 + p)
    rw [if_neg hp.ne_zero, if_neg (by omega),
      OMA.P_R2H2R4H1R3H1R1H1.t_prime hp, OMA.P_R2H2R4H1R3H1R1H1.pt_odd_prime hp hp3]
  · -- ∀ r, g r 2 = 1 ∧ (∀ m, 0 < m → 0 < g r m) ∧ ∀ p, p.Prime → 3 ≤ p → g r p ≤ (if p = r then 2 else 1) * g r (1 + p)
    intro r
    refine ⟨?_, ?_, ?_⟩
    · show (if (2 : ℕ) = 0 then 0 else 2 ^ (OMA.P_R2H2R4H1R3H1R1H1.L 2).count r) = 1
      rw [if_neg (by norm_num), OMA.P_R2H2R4H1R3H1R1H1.L_prime Nat.prime_two,
        OMA.P_R2H2R4H1R3H1R1H1.pL_two]
      simp
    · intro m hm
      show 0 < if m = 0 then 0 else 2 ^ (OMA.P_R2H2R4H1R3H1R1H1.L m).count r
      rw [if_neg hm.ne']
      positivity
    · intro p hp hp3
      show (if p = 0 then 0 else 2 ^ (OMA.P_R2H2R4H1R3H1R1H1.L p).count r) ≤
        (if p = r then 2 else 1) * (if 1 + p = 0 then 0 else 2 ^ (OMA.P_R2H2R4H1R3H1R1H1.L (1 + p)).count r)
      rw [if_neg hp.ne_zero, if_neg (show 1 + p ≠ 0 by omega),
        OMA.P_R2H2R4H1R3H1R1H1.L_prime hp, OMA.P_R2H2R4H1R3H1R1H1.pL_odd_prime hp hp3,
        List.count_cons]
      by_cases hpr : p = r
      · subst hpr
        simp [pow_succ, mul_comm]
      · simp [hpr, beq_false_of_ne hpr]
  · -- ∀ n, Odd n → ...
    intro n hn
    have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
    obtain ⟨hmem, hbal⟩ := OMA.P_R2H2R4H1R3H1R1H1.n_props hn0
    have hf : OMA.P_R2H2R4H1R3H1R1H1.fHom n = 2 ^ OMA.P_R2H2R4H1R3H1R1H1.t n := by
      show (if n = 0 then 0 else 2 ^ OMA.P_R2H2R4H1R3H1R1H1.t n) = _
      rw [if_neg hn0]
    refine ⟨hf, ?_, hmem, ?_⟩
    · intro r
      show (if n = 0 then 0 else 2 ^ (OMA.P_R2H2R4H1R3H1R1H1.L n).count r) = _
      rw [if_neg hn0]
    · rw [hf]; exact hbal
