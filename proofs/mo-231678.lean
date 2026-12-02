import OMAStatements.S_mo_231678

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231678.main := by
  intro M N _ _ _ _ _ _ A _hA_nonneg hA_row
  refine ⟨fun _ => 0, fun _ => Matrix.isHermitian_zero, fun μ _hμ => ?_⟩
  have hblk : blockDiagonal (fun _ : N => (1 : Matrix M M ℂ) - (μ : ℂ) • (0 : Matrix M M ℂ)) = 1 := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [blockDiagonal_apply, smul_zero, sub_zero, one_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · simp [hk]
  rw [hblk, Matrix.mul_one]
  let B : Matrix (M × N) (M × N) ℂ := A.map Complex.ofReal
  have hspec : (1 : ℂ) ∈ spectrum ℂ B := by
    rw [spectrum.mem_iff]
    intro hunit
    have hdet : IsUnit (algebraMap ℂ (Matrix (M × N) (M × N) ℂ) 1 - B).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    let v : M × N → ℂ := fun _ => 1
    have hv_ne : v ≠ 0 := by
      intro h0
      have m₀ : M := Classical.arbitrary M
      have n₀ : N := Classical.arbitrary N
      have := congrFun h0 (m₀, n₀)
      simp [v] at this
    have hmul : (algebraMap ℂ (Matrix (M × N) (M × N) ℂ) 1 - B) *ᵥ v = 0 := by
      ext i
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, map_one, Matrix.one_mulVec]
      have hBi : (B *ᵥ v) i = 1 := by
        simp only [B, v, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one]
        have hsum : ∑ j : M × N, (A i j : ℂ) = ((∑ j : M × N, A i j : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hsum, hA_row i, Complex.ofReal_one]
      rw [hBi]
      simp [v]
    have hzero : (algebraMap ℂ (Matrix (M × N) (M × N) ℂ) 1 - B).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv_ne, hmul⟩
    rw [hzero] at hdet
    exact not_isUnit_zero hdet
  calc
    (1 : ENNReal) = ↑‖(1 : ℂ)‖₊ := by simp
    _ ≤ spectralRadius ℂ B := by
      rw [spectralRadius]
      exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ B) => (‖k‖₊ : ENNReal)) (1 : ℂ) hspec
