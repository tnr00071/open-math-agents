import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2`:
For every prime `p ≡ 1 (mod 4)` with `p ≡ 2 (mod 3)`, `(3 : ZMod p) ^ (p / 2) = -1`,
via Euler's criterion and quadratic reciprocity.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro p hp hp4 hp3
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : p ≠ 2 := by omega
  have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (3 : ℕ) ≠ 2) (by omega : p ≠ 3)
  have heven : Even (p / 2 * (3 / 2)) := ⟨p / 4, by omega⟩
  rw [heven.neg_one_pow] at hqr
  have hmod : legendreSym 3 (p : ℤ) = legendreSym 3 (2 : ℤ) := by
    rw [legendreSym.mod 3 (p : ℤ)]
    congr 1
    omega
  have h2 : legendreSym 3 (2 : ℤ) = -1 := by
    rw [legendreSym.at_two (by decide : (3 : ℕ) ≠ 2)]
    decide
  rw [hmod, h2] at hqr
  have hleg : legendreSym p (3 : ℤ) = -1 := by
    change -1 * legendreSym p (3 : ℤ) = 1 at hqr
    linarith
  have heul := legendreSym.eq_pow p (3 : ℤ)
  rw [hleg] at heul
  simpa using heul.symm
