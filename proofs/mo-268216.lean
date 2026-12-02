import OMAStatements.S_mo_268216

open OMA.S_mo_268216

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  let label : Fin s × Fin r ≃ Fin (r * s) :=
    (Equiv.prodComm (Fin s) (Fin r)).trans finProdFinEquiv
  have hmod : ∀ u : Fin s × Fin r, (label u).val % s = u.1.val := by
    rintro ⟨i, j⟩
    simp only [label, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  let G : SimpleGraph (Fin s × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  refine ⟨G, label, ?_, ?_, ?_⟩
  · intro u v
    rw [hmod u, hmod v]
    exact ⟨fun h => fun heq => h (Fin.ext heq), fun h => fun heq => h (congrArg Fin.val heq)⟩
  · let M : (Fin s × Fin r) → (Fin s × Fin r) → ℝ :=
      fun u v => if u.1 = v.1 then 1 else 0
    refine ⟨M, ?_, ?_, ?_⟩
    · intro u v
      dsimp [M]
      by_cases h : u.1 = v.1
      · simp [h]
      · simp [h, Ne.symm h]
    · intro u v hna
      have heq : u.1 = v.1 := by
        by_contra hne
        exact hna hne
      simp [M, heq]
    · intro x
      have hlhs : (∑ u : Fin s × Fin r, x u * ∑ v : Fin s × Fin r, M u v * x v) =
          ∑ i : Fin s, (∑ j : Fin r, x (i, j)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : ∀ j : Fin r,
            (∑ v : Fin s × Fin r, M (i, j) v * x v) = ∑ k : Fin r, x (i, k) := by
          intro j
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun k _ => by simp [M]
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun k _ => ?_
            simp [M, Ne.symm hi']
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        simp_rw [hinner]
        rw [← Finset.sum_mul, sq]
      have hrhs : (r : ℝ) * ∑ u : Fin s × Fin r, (x u) ^ 2 =
          ∑ i : Fin s, (r : ℝ) * ∑ j : Fin r, (x (i, j)) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
      rw [hlhs, hrhs]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin r => (1 : ℝ)) (fun j : Fin r => x (i, j))
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hcs
  · intro t ht
    rcases ht with ⟨M, _hsym, hnonadj, hquad⟩
    let i₀ : Fin s := ⟨0, hs⟩
    let x : Fin s × Fin r → ℝ := fun u => if u.1 = i₀ then 1 else 0
    have hq := hquad x
    have hlhs : (∑ u : Fin s × Fin r, x u * ∑ v : Fin s × Fin r, M u v * x v) =
        (r : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i₀]
      · have hinner : ∀ j : Fin r,
            (∑ v : Fin s × Fin r, M (i₀, j) v * x v) = (r : ℝ) := by
          intro j
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i₀]
          · have h1 : ∀ k : Fin r, M (i₀, j) (i₀, k) * x (i₀, k) = 1 := by
              intro k
              have hM : M (i₀, j) (i₀, k) = 1 := hnonadj (i₀, j) (i₀, k) (by simp [G])
              simp [hM, x]
            simp [h1]
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun k _ => by simp [x, hi']
          · intro h; exact absurd (Finset.mem_univ i₀) h
        simp_rw [hinner]
        simp [x, sq]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => by simp [x, hi']
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hrhs : ∑ u : Fin s × Fin r, (x u) ^ 2 = (r : ℝ) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i₀]
      · simp [x]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => by simp [x, hi']
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hlhs, hrhs] at hq
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    nlinarith
