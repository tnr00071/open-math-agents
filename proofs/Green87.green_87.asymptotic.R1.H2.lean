import OMAReductions.R_Green87_green_87_asymptotic_R1

/-!
Proof of `Green87.green_87.asymptotic.R1.H2`:
For every `n : ℕ`, `Green87.i n 0 ≤ 1` (in fact `= 1`), so any limit `p 0` of `fun n ↦ i n 0`
as `n → ∞` satisfies `p 0 ≤ 1`, contradicting `1 < p 0`.
-/

open Green87 Filter
open scoped Topology

theorem OMA.solution : OMA.R_Green87_green_87_asymptotic_R1.H2 := by
  intro p hp1 htend
  have hle : ∀ n : ℕ, i n 0 ≤ 1 := by
    intro n
    unfold Green87.i
    have hcard : Nat.card {σ : Equiv.Perm (Fin n) // FixesSet σ 0} ≤
        Nat.card (Equiv.Perm (Fin n)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hden_pos : (0 : ℝ) < (Nat.card (Equiv.Perm (Fin n)) : ℝ) := by
      have hpos : 0 < Nat.card (Equiv.Perm (Fin n)) := Nat.card_pos
      exact_mod_cast hpos
    rw [div_le_one hden_pos]
    exact_mod_cast hcard
  have hp_le1 : p 0 ≤ 1 :=
    le_of_tendsto (htend 0) (Filter.Eventually.of_forall hle)
  linarith
