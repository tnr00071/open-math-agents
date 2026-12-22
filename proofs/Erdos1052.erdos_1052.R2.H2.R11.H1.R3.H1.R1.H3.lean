import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1
import Mathlib

/-! A descending forest with unique parents is covered by one chain per terminal vertex. -/

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R3.H1.R1.H3
-- Credit: @tnr00071

namespace OMA.P_R2H2R11H1R3H1R1H3

private lemma chain_eq_of_same_last_and_len {P : Finset ℕ}
    (huniq : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q < p → q < r → q ∣ p + 1 → q ∣ r + 1 → p = r) :
    ∀ (n : ℕ) (L1 L2 : List ℕ) (t : ℕ),
      L1.length = n → L2.length = n →
      (∀ p ∈ L1, p ∈ P) → (∀ p ∈ L2, p ∈ P) →
      L1.IsChain (fun p q => q < p ∧ q ∣ p + 1) →
      L2.IsChain (fun p q => q < p ∧ q ∣ p + 1) →
      L1.getLast? = some t → L2.getLast? = some t →
      L1 = L2 := by
  intro n
  induction n with
  | zero =>
    intro L1 L2 _ h1 h2 _ _ _ _ _ _
    rw [List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2]
  | succ m ih =>
    intro L1 L2 t h1 h2 hP1 hP2 hc1 hc2 hl1 hl2
    have hne1 : L1 ≠ [] := by intro h; rw [h] at h1; simp at h1
    have hne2 : L2 ≠ [] := by intro h; rw [h] at h2; simp at h2
    have hdrop1 : L1 = L1.dropLast ++ [t] := by
      have := List.dropLast_append_getLast hne1
      have hlast : L1.getLast hne1 = t := by
        rw [List.getLast?_eq_some_getLast hne1] at hl1
        exact Option.some.inj hl1
      rw [hlast] at this
      exact this.symm
    have hdrop2 : L2 = L2.dropLast ++ [t] := by
      have := List.dropLast_append_getLast hne2
      have hlast : L2.getLast hne2 = t := by
        rw [List.getLast?_eq_some_getLast hne2] at hl2
        exact Option.some.inj hl2
      rw [hlast] at this
      exact this.symm
    cases m with
    | zero =>
      have hd1 : L1.dropLast = [] := List.length_eq_zero_iff.mp (by rw [List.length_dropLast, h1])
      have hd2 : L2.dropLast = [] := List.length_eq_zero_iff.mp (by rw [List.length_dropLast, h2])
      rw [hdrop1, hdrop2, hd1, hd2]
    | succ k =>
      have hdne1 : L1.dropLast ≠ [] := by
        intro h; have := L1.length_dropLast; rw [h, h1] at this; simp at this
      have hdne2 : L2.dropLast ≠ [] := by
        intro h; have := L2.length_dropLast; rw [h, h2] at this; simp at this
      set u1 := L1.dropLast.getLast hdne1
      set u2 := L2.dropLast.getLast hdne2
      have hu1_P : u1 ∈ P := hP1 u1 (hdrop1 ▸ List.mem_append_left [t] (List.getLast_mem hdne1))
      have hu2_P : u2 ∈ P := hP2 u2 (hdrop2 ▸ List.mem_append_left [t] (List.getLast_mem hdne2))
      have ht_P : t ∈ P := hP1 t (hdrop1 ▸ List.mem_append_right _ (List.mem_singleton_self t))
      have hedge : ∀ (A : List ℕ) (a b : ℕ), (A ++ [a, b]).IsChain (fun p q => q < p ∧ q ∣ p + 1) →
          b < a ∧ b ∣ a + 1 := by
        intro A a b hc
        induction A with
        | nil => simpa using hc
        | cons x xs iha =>
          have hsub : (xs ++ [a, b]).IsChain (fun p q => q < p ∧ q ∣ p + 1) := by
            cases xs with
            | nil => exact (List.isChain_cons_cons.mp hc).2
            | cons y ys => exact (List.isChain_cons_cons.mp hc).2
          exact iha hsub
      have he1 : t < u1 ∧ t ∣ u1 + 1 := by
        have hdecomp : L1 = L1.dropLast.dropLast ++ [u1, t] := by
          conv_lhs => rw [hdrop1, ← List.dropLast_append_getLast hdne1]
          simp [u1]
        exact hedge L1.dropLast.dropLast u1 t (hdecomp ▸ hc1)
      have he2 : t < u2 ∧ t ∣ u2 + 1 := by
        have hdecomp : L2 = L2.dropLast.dropLast ++ [u2, t] := by
          conv_lhs => rw [hdrop2, ← List.dropLast_append_getLast hdne2]
          simp [u2]
        exact hedge L2.dropLast.dropLast u2 t (hdecomp ▸ hc2)
      have hu_eq : u1 = u2 := huniq t ht_P u1 hu1_P u2 hu2_P he1.1 he2.1 he1.2 he2.2
      have hchain_prefix : ∀ (A B : List ℕ), (A ++ B).IsChain (fun p q => q < p ∧ q ∣ p + 1) →
          A.IsChain (fun p q => q < p ∧ q ∣ p + 1) := by
        intro A B hc
        induction A with
        | nil => simp
        | cons x xs iha =>
          cases xs with
          | nil => simp
          | cons y ys =>
            rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
            exact List.isChain_cons_cons.mpr ⟨hc.1, iha hc.2⟩
      have hdrop_eq := ih L1.dropLast L2.dropLast u1
        (by rw [List.length_dropLast, h1]; omega)
        (by rw [List.length_dropLast, h2]; omega)
        (fun p hp => hP1 p (hdrop1 ▸ List.mem_append_left [t] hp))
        (fun p hp => hP2 p (hdrop2 ▸ List.mem_append_left [t] hp))
        (hchain_prefix L1.dropLast [t] (hdrop1 ▸ hc1))
        (hchain_prefix L2.dropLast [t] (hdrop2 ▸ hc2))
        (List.getLast?_eq_some_getLast hdne1)
        (by rw [List.getLast?_eq_some_getLast hdne2]; exact congrArg some hu_eq.symm)
      rw [hdrop1, hdrop2, hdrop_eq]

end OMA.P_R2H2R11H1R3H1R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1.H3 := by
  classical
  intro P D huniq hdepth
  set Terms := P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p + 1)
  -- Every x ∈ P has a chain in P starting at x and ending at some t ∈ Terms
  have hex_chain : ∀ x : ℕ, x ∈ P →
      ∃ L : List ℕ, L ≠ [] ∧ (∀ p ∈ L, p ∈ P) ∧
        L.IsChain (fun p q => q < p ∧ q ∣ p + 1) ∧
        L.head? = some x ∧ ∃ t ∈ Terms, L.getLast? = some t := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hxP
      by_cases hterm : ∀ q ∈ P, q < x → ¬ q ∣ x + 1
      · refine ⟨[x], List.cons_ne_nil x [], by simp [hxP], by simp, by simp,
          x, Finset.mem_filter.mpr ⟨hxP, hterm⟩, by simp⟩
      · push_neg at hterm
        obtain ⟨q, hqP, hqlt, hqdvd⟩ := hterm
        obtain ⟨L, hLne, hLP, hLc, hLhead, t, htT, hLlast⟩ := ih q hqlt hqP
        refine ⟨x :: L, List.cons_ne_nil x L, ?_, ?_, by simp, t, htT, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpL
          · exact hxP
          · exact hLP p hpL
        · cases L with
          | nil => exact absurd rfl hLne
          | cons y ys =>
            have hyq : y = q := Option.some.inj (by simpa using hLhead)
            subst hyq
            exact List.isChain_cons_cons.mpr ⟨⟨hqlt, hqdvd⟩, hLc⟩
        · cases L with
          | nil => exact absurd rfl hLne
          | cons y ys => simpa using hLlast
  -- Map each x ∈ P to (term x, (chain x).length - 1) ∈ Terms ×ˢ Finset.range D
  let ch : ℕ → List ℕ := fun x => if h : x ∈ P then (hex_chain x h).choose else []
  have hch_spec : ∀ x ∈ P, ch x ≠ [] ∧ (∀ p ∈ ch x, p ∈ P) ∧
      (ch x).IsChain (fun p q => q < p ∧ q ∣ p + 1) ∧
      (ch x).head? = some x ∧ ∃ t ∈ Terms, (ch x).getLast? = some t := by
    intro x hx
    have hdef : ch x = (hex_chain x hx).choose := dif_pos hx
    rw [hdef]
    exact (hex_chain x hx).choose_spec
  let term : ℕ → ℕ := fun x => if h : x ∈ P then (hch_spec x h).2.2.2.2.choose else 0
  have hterm_spec : ∀ x ∈ P, term x ∈ Terms ∧ (ch x).getLast? = some (term x) := by
    intro x hx
    have hdef : term x = (hch_spec x hx).2.2.2.2.choose := dif_pos hx
    rw [hdef]
    exact (hch_spec x hx).2.2.2.2.choose_spec
  let f : ℕ → ℕ × ℕ := fun x => (term x, (ch x).length - 1)
  have hf_mem : ∀ x ∈ P, f x ∈ Terms ×ˢ Finset.range D := by
    intro x hx
    obtain ⟨hne, hLP, hLc, -, -⟩ := hch_spec x hx
    have hlen_pos : 0 < (ch x).length := List.length_pos_of_ne_nil hne
    have hlen_le : (ch x).length ≤ D := hdepth (ch x) hLP hLc
    dsimp only [f]
    exact Finset.mem_product.mpr ⟨(hterm_spec x hx).1, Finset.mem_range.mpr (by omega)⟩
  have hf_inj : Set.InjOn f (P : Set ℕ) := by
    intro x1 hx1 x2 hx2 hfeq
    have ht_eq : term x1 = term x2 := congrArg Prod.fst hfeq
    have hl_eq : (ch x1).length - 1 = (ch x2).length - 1 := congrArg Prod.snd hfeq
    obtain ⟨hne1, hLP1, hLc1, hhead1, -⟩ := hch_spec x1 hx1
    obtain ⟨hne2, hLP2, hLc2, hhead2, -⟩ := hch_spec x2 hx2
    have hlen1_pos : 0 < (ch x1).length := List.length_pos_of_ne_nil hne1
    have hlen2_pos : 0 < (ch x2).length := List.length_pos_of_ne_nil hne2
    have hlen_eq : (ch x1).length = (ch x2).length := by omega
    have hch_eq := OMA.P_R2H2R11H1R3H1R1H3.chain_eq_of_same_last_and_len huniq
      (ch x1).length (ch x1) (ch x2) (term x1) rfl hlen_eq.symm
      hLP1 hLP2 hLc1 hLc2 (hterm_spec x1 hx1).2 (ht_eq ▸ (hterm_spec x2 hx2).2)
    rw [hch_eq] at hhead1
    exact Option.some.inj (hhead1.symm.trans hhead2)
  have hle := Finset.card_le_card_of_injOn f hf_mem hf_inj
  simpa only [Finset.card_product, Finset.card_range] using hle
