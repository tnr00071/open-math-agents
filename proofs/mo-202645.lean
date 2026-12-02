import OMAStatements.S_mo_202645

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx
  push Not
  have hxq : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicNorm.eq_zpow_of_nonzero hxq]
  have hval : padicValRat 2 (x : ℚ) = (padicValInt 2 x : ℤ) := by
    rw [padicValRat.of_int]
  rw [hval]
  have hdvd : (2 : ℕ) ^ padicValInt 2 x ∣ x.natAbs := by
    rw [padicValInt]
    exact pow_padicValNat_dvd
  have hle : ((2 : ℕ) ^ padicValInt 2 x : ℚ) ≤ (x.natAbs : ℚ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdvd
  have habs : |(x : ℚ)| = (x.natAbs : ℚ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    simp
  rw [habs, zpow_neg, zpow_natCast]
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ padicValInt 2 x := by positivity
  calc
    (1 : ℚ) = ((2 : ℚ) ^ padicValInt 2 x) * ((2 : ℚ) ^ padicValInt 2 x)⁻¹ :=
      (mul_inv_cancel₀ hpow_pos.ne').symm
    _ ≤ (x.natAbs : ℚ) * ((2 : ℚ) ^ padicValInt 2 x)⁻¹ := by
      gcongr
      simpa using hle
