import OMAStatements.S_mo_98434

open scoped BigOperators ZMod

theorem OMA.solution : type_of% @OMA.S_mo_98434.main := by
  intro n _ a d C lambda _hC _hd z
  let M : Matrix (ZMod n) (ZMod n) ℂ :=
    (C + Matrix.diagonal d).map (fun t => (t : ℂ))
  have hinv : ∀ t : ZMod n,
      (n : ℂ)⁻¹ * ∑ k : ZMod n, ZMod.stdAddChar (k * t) * lambda k = (a t : ℂ) := by
    intro t
    have h := congrFun (ZMod.dft.symm_apply_apply (fun j : ZMod n => (a j : ℂ))) t
    rw [ZMod.invDFT_apply] at h
    simpa [lambda, smul_eq_mul] using h
  have hmat :
      (Matrix.of fun i j : ZMod n =>
        (if i = j then z - (d i : ℂ) else 0) -
          (n : ℂ)⁻¹ * ∑ k : ZMod n,
            ZMod.stdAddChar (k * (j - i)) * lambda k) =
      Matrix.scalar (ZMod n) z - M := by
    ext i j
    simp only [Matrix.of_apply, hinv (j - i), Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, M, Matrix.map_apply, Matrix.add_apply]
    by_cases hij : i = j
    · subst hij
      simp [C]
      ring
    · simp [C, hij]
  rw [hmat]
  exact Matrix.eval_charpoly M z
