import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1
import Mathlib

/-! Splitting a list of positive integers at non-doubling edges into geometric runs. -/

-- Step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2.H1.R1.H3
-- Credit: @tnr00071

namespace OMA.P_R4H1R4H2R2H2R2H1R1H3

private lemma run_geom (P : ℕ → Prop) :
    ∀ (l : List ℕ) (hne : l ≠ []),
      (∀ p ∈ l, 0 < p ∧ P p) →
      (∀ e ∈ l.zip l.tail, e.1 + 1 = 2 * e.2) →
      ∃ b : ℕ, l.head hne = 1 + 2 ^ (l.length - 1) * b ∧ ∀ i < l.length, P (1 + 2 ^ i * b) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a xs ih =>
    intro _ hP hchain
    cases xs with
    | nil =>
      have ha := hP a (List.mem_cons_self ..)
      refine ⟨a - 1, ?_, ?_⟩
      · simp; omega
      · intro i hi
        simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        have heq : 1 + 2 ^ 0 * (a - 1) = a := by simp; omega
        rw [heq]; exact ha.2
    | cons x ys =>
      have hne : x :: ys ≠ [] := List.cons_ne_nil x ys
      have hP' : ∀ p ∈ x :: ys, 0 < p ∧ P p := fun p hp => hP p (List.mem_cons_of_mem a hp)
      have hchain' : ∀ e ∈ (x :: ys).zip (x :: ys).tail, e.1 + 1 = 2 * e.2 := fun e he => by
        apply hchain
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        exact Or.inr he
      obtain ⟨b, hhead, hPi⟩ := ih hne hP' hchain'
      have hax : a + 1 = 2 * x := by
        have hmem : (a, x) ∈ (a :: x :: ys).zip (a :: x :: ys).tail := by simp
        exact hchain (a, x) hmem
      simp only [List.head_cons, List.length_cons, Nat.add_sub_cancel] at hhead ⊢
      have ha_eq : a = 1 + 2 ^ (ys.length + 1) * b := by
        rw [hhead] at hax
        have hpow : 2 ^ (ys.length + 1) = 2 * 2 ^ ys.length := by rw [pow_succ, mul_comm]
        rw [hpow]
        linarith
      refine ⟨b, ha_eq, ?_⟩
      intro i hi
      by_cases hlt : i < ys.length + 1
      · exact hPi i hlt
      · have hieq : i = ys.length + 1 := by omega
        subst hieq
        rw [← ha_eq]
        exact (hP a (List.mem_cons_self ..)).2

private lemma split_first_break :
    ∀ l : List ℕ,
      (∀ e ∈ l.zip l.tail, e.1 + 1 = 2 * e.2) ∨
      ∃ l1 l2 : List ℕ, l1 ≠ [] ∧ l2 ≠ [] ∧ l = l1 ++ l2 ∧
        (∀ e ∈ l1.zip l1.tail, e.1 + 1 = 2 * e.2) ∧
        ((l.zip l.tail).filter (fun e => decide (e.1 + 1 ≠ 2 * e.2))).length =
          1 + ((l2.zip l2.tail).filter (fun e => decide (e.1 + 1 ≠ 2 * e.2))).length := by
  intro l
  induction l with
  | nil => left; simp
  | cons a xs ih =>
    cases xs with
    | nil => left; simp
    | cons b ys =>
      by_cases hab : a + 1 = 2 * b
      · rcases ih with hclean | ⟨l1, l2, hl1, hl2, heq, hclean1, hlen⟩
        · left
          intro e he
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
          rcases he with rfl | hrest
          · exact hab
          · exact hclean e hrest
        · right
          refine ⟨a :: l1, l2, List.cons_ne_nil a l1, hl2, by simp [heq], ?_, ?_⟩
          · intro e he
            cases l1 with
            | nil => exact absurd rfl hl1
            | cons c cs =>
              have hcb : c = b := by
                have := congrArg List.head? heq
                simpa using this.symm
              subst hcb
              simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
              rcases he with rfl | hrest
              · exact hab
              · exact hclean1 e hrest
          · simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons,
              decide_eq_true_eq, not_not.mpr hab, if_false]
            exact hlen
      · right
        refine ⟨[a], b :: ys, List.cons_ne_nil a [], List.cons_ne_nil b ys, rfl, by simp, ?_⟩
        simp [hab]
        ring

end OMA.P_R4H1R4H2R2H2R2H1R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1.H3 := by
  intro P A hA l
  have hmain : ∀ n : ℕ, ∀ l : List ℕ, l.length = n → (∀ p ∈ l, 0 < p ∧ P p) →
      l.length ≤ (((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1) * A := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hP
      rcases OMA.P_R4H1R4H2R2H2R2H1R1H3.split_first_break l with hclean | ⟨l1, l2, hl1, hl2, heq, hclean1, hbrk⟩
      · have hleA : l.length ≤ A := by
          cases l with
          | nil => simp
          | cons a xs =>
            obtain ⟨b, -, hPi⟩ := OMA.P_R4H1R4H2R2H2R2H1R1H3.run_geom P (a :: xs) (List.cons_ne_nil a xs) hP hclean
            exact hA b (a :: xs).length hPi
        have h1 : 1 ≤ ((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1 := by omega
        calc l.length ≤ A := hleA
          _ = 1 * A := (one_mul A).symm
          _ ≤ (((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1) * A :=
              Nat.mul_le_mul_right A h1
      · have hP1 : ∀ p ∈ l1, 0 < p ∧ P p := fun p hp => hP p (heq ▸ List.mem_append_left l2 hp)
        have hP2 : ∀ p ∈ l2, 0 < p ∧ P p := fun p hp => hP p (heq ▸ List.mem_append_right l1 hp)
        obtain ⟨b, -, hPi⟩ := OMA.P_R4H1R4H2R2H2R2H1R1H3.run_geom P l1 hl1 hP1 hclean1
        have hl1_le : l1.length ≤ A := hA b l1.length hPi
        have hl1_pos : 0 < l1.length := List.length_pos_of_ne_nil hl1
        have hl_sum : l.length = l1.length + l2.length := by rw [heq, List.length_append]
        have hl2_lt : l2.length < n := by omega
        have hl2_le := ih l2.length hl2_lt l2 rfl hP2
        have hbrk' : ((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length =
            1 + ((l2.zip l2.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length := hbrk
        rw [hl_sum, hbrk']
        calc l1.length + l2.length
            ≤ A + (((l2.zip l2.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1) * A :=
              Nat.add_le_add hl1_le hl2_le
          _ = (1 + ((l2.zip l2.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1) * A := by ring
  exact hmain l.length l rfl
