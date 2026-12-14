import OMAStatements.S_mo_402907

/-!
# Proof of MathOverflow 402907

We prove `JoinedIn valid (endpoint golden) (endpoint (1 - golden))` via a 3-stage geometric
deformation preserving positive edge lengths, affine dimension 2 on every face, and affine
dimension 3 globally:

1. **Projective homology (`endpoint g ⇝ tent g`)**: For any `g` with `g^2 = g + 1` (covering both
   `golden` and `1 - golden`), vertex `0` sits at `(0, 0, 1)` while every other vertex `i ≠ 0` has
   `z_i < 1`. The 1-parameter projective homology `H_t(x, y, z) = (x/(1 - t z), y/(1 - t z),
   (1 - t) z / (1 - t z))` (fixing vertex `0` at `(0, 0, 1)`) is an invertible projective map
   for all `t ∈ [0, 1)`, hence preserves all `valid` conditions, and at `t = 1` gives `tent g`
   with vertex `0` at `(0, 0, 1)` and all 19 other vertices in `z = 0`.
2. **Flat-base deformation and antipodal peak handoff**: The 20 vertices partition into 10 "top"
   vertices (`F0 ∪ F1 ∪ F2`) and 10 "bottom" vertices (`F7 ∪ F10 ∪ F11`). Holding one 10-vertex
   hemisphere fixed (with its peak at `z = ±1`), the space of valid 2D placements of the opposite
   10 vertices in `z = 0` is open and path-connected (via general-position perturbation inside an
   open ball + one-vertex-at-a-time 2-segment moves avoiding 19 points). We deform `bot` in `z = 0`
   to an explicit integer tent base `B*`, lift `v_7` to `z = -1`, lower `v_0` to `z = 0`, deform
   `top` in `z = 0` from `tent golden` to `tent (1 - golden)`, lift `v_0` back to `z = 1`, lower
   `v_7` back to `z = 0`, and deform `bot` in `z = 0` from `B*` to `tent (1 - golden)`.
3. **Reverse projective homology (`tent (1 - golden) ⇝ endpoint (1 - golden)`)**.
-/

namespace OMA.P_mo_402907

open OMA.S_mo_402907
open scoped Matrix

noncomputable section

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs : ∀ i : Fin 3, (i.succ : Fin 4) = match i with | 0 => 1 | 1 => 2 | 2 => 3 := by
    intro i; fin_cases i <;> rfl
  have ha0 : ∀ i : Fin 3, (0 : Fin 4).succAbove i = match i with | 0 => 1 | 1 => 2 | 2 => 3 := by
    intro i; fin_cases i <;> decide
  have ha1 : ∀ i : Fin 3, (1 : Fin 4).succAbove i = match i with | 0 => 0 | 1 => 2 | 2 => 3 := by
    intro i; fin_cases i <;> decide
  have ha2 : ∀ i : Fin 3, (2 : Fin 4).succAbove i = match i with | 0 => 0 | 1 => 1 | 2 => 3 := by
    intro i; fin_cases i <;> decide
  have ha3 : ∀ i : Fin 3, (3 : Fin 4).succAbove i = match i with | 0 => 0 | 1 => 1 | 2 => 2 := by
    intro i; fin_cases i <;> decide
  simp only [hs, ha0, ha1, ha2, ha3]
  norm_num
  ring

private lemma homog_zero (p : Configuration) (i : Fin 20) : homog p i 0 = 1 := rfl
private lemma homog_one (p : Configuration) (i : Fin 20) : homog p i 1 = p i 0 := rfl
private lemma homog_two (p : Configuration) (i : Fin 20) : homog p i 2 = p i 1 := rfl
private lemma homog_three (p : Configuration) (i : Fin 20) : homog p i 3 = p i 2 := rfl

-- ============================================================================
-- Section 1: Basic linear algebra and algebraic helpers
-- ============================================================================

private lemma linear_golden_ne_zero {g a b : ℝ} (hg : g ^ 2 = g + 1)
    (h : a ^ 2 + a * b - b ^ 2 ≠ 0) : a + b * g ≠ 0 := by
  intro hab
  apply h
  have : (a + b * g) * (a + b - b * g) = a ^ 2 + a * b - b ^ 2 := by
    linear_combination -b ^ 2 * hg
  rw [hab, zero_mul] at this
  exact this.symm

private lemma golden_sq : golden ^ 2 = golden + 1 := by
  unfold golden
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma conj_golden_sq : (1 - golden) ^ 2 = (1 - golden) + 1 := by
  have := golden_sq
  nlinarith

private lemma minor_eq_zero_of_plane {p : Configuration} {verts : Fin 4 → Fin 20}
    (a b c d : ℝ) (hnon : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (hplane : ∀ k : Fin 4,
      a + b * p (verts k) 0 + c * p (verts k) 1 + d * p (verts k) 2 = 0) :
    minor (homog p) verts id = 0 := by
  unfold minor
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · intro hv
    rcases hnon with h | h | h | h
    · exact h (by simpa using congrFun hv 0)
    · exact h (by simpa using congrFun hv 1)
    · exact h (by simpa using congrFun hv 2)
    · exact h (by simpa using congrFun hv 3)
  · ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, id_eq,
      homog_zero, homog_one, homog_two, homog_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
    have hk := hplane k
    linarith

private lemma minor_face_eq_zero_of_plane {p : Configuration} {f : Fin 12}
    (a b c d : ℝ) (hnon : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (hplane : ∀ k : Fin 5,
      a + b * p (faces f k) 0 + c * p (faces f k) 1 + d * p (faces f k) 2 = 0)
    (skip : Fin 5) :
    minor (homog p) (faces f ∘ skip.succAbove) id = 0 :=
  minor_eq_zero_of_plane a b c d hnon fun k => hplane (skip.succAbove k)

private lemma minor_eq_zero_of_z_zero {p : Configuration} {verts : Fin 4 → Fin 20}
    (hz : ∀ k : Fin 4, p (verts k) 2 = 0) :
    minor (homog p) verts id = 0 :=
  minor_eq_zero_of_plane 0 0 0 1 (Or.inr (Or.inr (Or.inr one_ne_zero))) fun k => by
    simp [hz k]

private lemma minor_face_eq_zero_of_z_zero {p : Configuration} {f : Fin 12}
    (hz : ∀ k : Fin 5, p (faces f k) 2 = 0) (skip : Fin 5) :
    minor (homog p) (faces f ∘ skip.succAbove) id = 0 :=
  minor_eq_zero_of_z_zero fun k => hz (skip.succAbove k)

private def area2D (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma minor3_xy_eq (p : Configuration) (u v w : Fin 20) :
    minor (homog p) ![u, v, w] ![0, 1, 2] =
      area2D (p u 0, p u 1) (p v 0, p v 1) (p w 0, p w 1) := by
  unfold minor area2D
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, homog_zero, homog_one, homog_two]
  ring

private lemma minor4_z_lift_eq (p : Configuration) (u v w r : Fin 20)
    (hv : p v 2 = 0) (hw : p w 2 = 0) (hr : p r 2 = 0) :
    minor (homog p) ![u, v, w, r] id =
      - p u 2 * area2D (p v 0, p v 1) (p w 0, p w 1) (p r 0, p r 1) := by
  unfold minor area2D
  rw [det_fin_four]
  simp only [Matrix.of_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    homog_zero, homog_one, homog_two, homog_three, hv, hw, hr]
  ring

private lemma exists_minor3_ne_zero_iff (M : Matrix (Fin 3) (Fin 4) ℝ) :
    (∃ axes : Fin 3 → Fin 4, (M.submatrix id axes).det ≠ 0) ↔
      (∀ v : Fin 3 → ℝ, v ᵥ* M = 0 → v = 0) := by
  constructor
  · rintro ⟨axes, hdet⟩ v hv
    by_contra hne
    apply hdet
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨v, hne, ?_⟩
    ext j
    have := congrFun hv (axes j)
    simpa [Matrix.vecMul, dotProduct] using this
  · intro hinj
    let S : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ (Set.range fun i : Fin 3 => M i)
    have hfin : Module.finrank ℝ S ≤ 3 := by
      calc Module.finrank ℝ S
          ≤ (Set.range fun i : Fin 3 => M i).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (Fin 3) := by
            simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := fun i => M i)
        _ = 3 := Fintype.card_fin 3
    have hne_top : S ≠ ⊤ := by
      intro htop
      have h4 : Module.finrank ℝ S = 4 := by
        rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
      omega
    have hex : ∃ w : Fin 4 → ℝ, w ∉ S := by
      by_contra hall
      push Not at hall
      exact hne_top (eq_top_iff.mpr fun w _ => hall w)
    obtain ⟨w, hw⟩ := hex
    let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i => Fin.lastCases w (fun k => M k) i
    have hN_det : N.det ≠ 0 := by
      intro h0
      rw [← Matrix.exists_vecMul_eq_zero_iff] at h0
      obtain ⟨u, hu_ne, hu_zero⟩ := h0
      have hdecomp : (Fin.init u) ᵥ* M + u (Fin.last 3) • w = 0 := by
        ext j
        have hj := congrFun hu_zero j
        rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] at hj
        simp only [N, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
          Pi.zero_apply] at hj
        simpa only [Matrix.vecMul, dotProduct, Fin.init, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] using hj
      by_cases hlast : u (Fin.last 3) = 0
      · rw [hlast, zero_smul, add_zero] at hdecomp
        have hinit0 : Fin.init u = 0 := hinj _ hdecomp
        apply hu_ne
        ext i
        refine Fin.lastCases hlast (fun k => ?_) i
        simpa [Fin.init] using congrFun hinit0 k
      · apply hw
        have hw_eq : w = (-(u (Fin.last 3))⁻¹) • ((Fin.init u) ᵥ* M) := by
          have h1 : u (Fin.last 3) • w = -((Fin.init u) ᵥ* M) := eq_neg_of_add_eq_zero_right hdecomp
          calc w = (u (Fin.last 3))⁻¹ • (u (Fin.last 3) • w) := by rw [inv_smul_smul₀ hlast]
            _ = (u (Fin.last 3))⁻¹ • (-((Fin.init u) ᵥ* M)) := by rw [h1]
            _ = (-(u (Fin.last 3))⁻¹) • ((Fin.init u) ᵥ* M) := by rw [smul_neg, neg_smul]
        rw [hw_eq]
        refine S.smul_mem _ ?_
        have hsum : (Fin.init u) ᵥ* M = ∑ i : Fin 3, (Fin.init u i) • M i := by
          ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul]
        rw [hsum]
        exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Matrix.det_succ_row N (Fin.last 3)] at hN_det
    by_contra hall
    push Not at hall
    apply hN_det
    refine Finset.sum_eq_zero fun j _ => ?_
    have hsub : N.submatrix (Fin.last 3).succAbove j.succAbove = M.submatrix id j.succAbove := by
      ext i k
      simp only [N, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      rw [Fin.succAbove_last, Fin.lastCases_castSucc]
    rw [hsub, hall j.succAbove, mul_zero]

private lemma valid_of_proj_transform {p q : Configuration}
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0)
    (c : Fin 20 → ℝ) (hc : ∀ i, c i ≠ 0)
    (hrel : ∀ i : Fin 20, homog q i = (c i)⁻¹ • (M *ᵥ homog p i))
    (hp : p ∈ valid) : q ∈ valid := by
  have hM_inj : ∀ v : Fin 4 → ℝ, M *ᵥ v = 0 → v = 0 := fun v hv => by
    by_contra hne
    exact hM (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩)
  have hMT_inj : ∀ v : Fin 4 → ℝ, v ᵥ* Mᵀ = 0 → v = 0 := fun v hv => by
    by_contra hne
    have hdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    exact hdetT (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hne, hv⟩)
  have hminor4 : ∀ verts : Fin 4 → Fin 20,
      minor (homog q) verts id =
        (∏ k : Fin 4, (c (verts k))⁻¹) * minor (homog p) verts id * M.det := by
    intro verts
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k j => homog p (verts k) j
    let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun k => (c (verts k))⁻¹
    have hmat : (Matrix.of fun k j => homog q (verts k) j) = D * A * Mᵀ := by
      ext k j
      simp only [Matrix.of_apply, D, A, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
      have hk := congrFun (hrel (verts k)) j
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum] at hk
      rw [hk]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold minor
    change (Matrix.of fun k j => homog q (verts k) j).det = _
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    rfl
  rcases hp with ⟨hedges, hfaces, v4, hv4⟩
  refine ⟨?_, ?_, v4, ?_⟩
  · intro e hqeq
    apply hedges e
    have hhom : homog q (edges e 0) = homog q (edges e 1) := by
      ext j; refine Fin.cases rfl (fun k => ?_) j; simp [homog, hqeq]
    rw [hrel, hrel] at hhom
    have hdiff : M *ᵥ ((c (edges e 0))⁻¹ • homog p (edges e 0) -
        (c (edges e 1))⁻¹ • homog p (edges e 1)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hhom, sub_self]
    have heq_s := sub_eq_zero.mp (hM_inj _ hdiff)
    have hc_eq : (c (edges e 0))⁻¹ = (c (edges e 1))⁻¹ := by
      have h0 := congrFun heq_s 0
      simpa [homog] using h0
    have hhom_p : homog p (edges e 0) = homog p (edges e 1) := by
      rw [hc_eq] at heq_s
      exact smul_right_injective _ (inv_ne_zero (hc _)) heq_s
    ext k
    have hk := congrFun hhom_p k.succ
    simpa [homog] using hk
  · intro f
    rcases hfaces f with ⟨hcopl, verts, axes, hnoncol⟩
    refine ⟨fun skip => ?_, ?_⟩
    · rw [hminor4, hcopl skip, mul_zero, zero_mul]
    · refine ⟨verts, ?_⟩
      change ∃ axes' : Fin 3 → Fin 4,
        ((Matrix.of fun k j => homog q (faces f (verts k)) j).submatrix id axes').det ≠ 0
      rw [exists_minor3_ne_zero_iff]
      have hA_inj : ∀ v : Fin 3 → ℝ,
          v ᵥ* (Matrix.of fun k j => homog p (faces f (verts k)) j) = 0 → v = 0 :=
        (exists_minor3_ne_zero_iff _).mp ⟨axes, hnoncol⟩
      intro v hv
      let A : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun k j => homog p (faces f (verts k)) j
      let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun k => (c (faces f (verts k)))⁻¹
      have hmat : (Matrix.of fun k j => homog q (faces f (verts k)) j) = D * A * Mᵀ := by
        ext k j
        simp only [Matrix.of_apply, D, A, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
        have hk := congrFun (hrel (faces f (verts k))) j
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum] at hk
        rw [hk]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hmat, ← Matrix.vecMul_vecMul] at hv
      have h1 : (v ᵥ* (D * A)) = 0 := hMT_inj _ hv
      rw [← Matrix.vecMul_vecMul] at h1
      have h2 : v ᵥ* D = 0 := hA_inj _ h1
      ext k
      have hk := congrFun h2 k
      simp only [D, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_right (inv_ne_zero (hc _))
  · rw [hminor4]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => inv_ne_zero (hc _)) hv4) hM

-- ============================================================================
-- Section 2: Endpoint validity and projective homology to `tent g`
-- ============================================================================

private def vcNat (g : ℝ) : ℕ → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, 1, -1]
  | 2 => ![1, -1, 1]
  | 3 => ![1, -1, -1]
  | 4 => ![-1, 1, 1]
  | 5 => ![-1, 1, -1]
  | 6 => ![-1, -1, 1]
  | 7 => ![-1, -1, -1]
  | 8 => ![0, g, g - 1]
  | 9 => ![0, g, 1 - g]
  | 10 => ![0, -g, g - 1]
  | 11 => ![0, -g, 1 - g]
  | 12 => ![g, g - 1, 0]
  | 13 => ![g, 1 - g, 0]
  | 14 => ![-g, g - 1, 0]
  | 15 => ![-g, 1 - g, 0]
  | 16 => ![g - 1, 0, g]
  | 17 => ![1 - g, 0, g]
  | 18 => ![g - 1, 0, -g]
  | _ => ![1 - g, 0, -g]

private def vcVal (g : ℝ) (i : Fin 20) : Fin 3 → ℝ := vcNat g i.val

private lemma vertexCoords_eq_vcVal (g : ℝ) (i : Fin 20) : vertexCoords g i = vcVal g i := by
  fin_cases i <;> rfl

private def edgeIdx (e : Fin 30) : ℕ × ℕ :=
  match e.val with
  | 0 => (0, 8) | 1 => (0, 12) | 2 => (0, 16) | 3 => (1, 9) | 4 => (1, 12)
  | 5 => (1, 18) | 6 => (2, 10) | 7 => (2, 13) | 8 => (2, 16) | 9 => (3, 11)
  | 10 => (3, 13) | 11 => (3, 18) | 12 => (4, 8) | 13 => (4, 14) | 14 => (4, 17)
  | 15 => (5, 9) | 16 => (5, 14) | 17 => (5, 19) | 18 => (6, 10) | 19 => (6, 15)
  | 20 => (6, 17) | 21 => (7, 11) | 22 => (7, 15) | 23 => (7, 19) | 24 => (8, 9)
  | 25 => (10, 11) | 26 => (12, 13) | 27 => (14, 15) | 28 => (16, 17) | _ => (18, 19)

private lemma edges_val_eq (e : Fin 30) :
    (edges e 0).val = (edgeIdx e).1 ∧ (edges e 1).val = (edgeIdx e).2 := by
  fin_cases e <;> exact ⟨rfl, rfl⟩

private def faceVal (f : Fin 12) : Fin 5 → Fin 20 :=
  match f.val with
  | 0 => ![0, 8, 4, 17, 16] | 1 => ![0, 8, 9, 1, 12] | 2 => ![0, 12, 13, 2, 16]
  | 3 => ![1, 9, 5, 19, 18] | 4 => ![1, 12, 13, 3, 18] | 5 => ![2, 10, 6, 17, 16]
  | 6 => ![2, 10, 11, 3, 13] | 7 => ![3, 11, 7, 19, 18] | 8 => ![4, 8, 9, 5, 14]
  | 9 => ![4, 14, 15, 6, 17] | 10 => ![5, 14, 15, 7, 19] | _ => ![6, 10, 11, 7, 15]

private lemma faces_eq_faceVal (f : Fin 12) : faces f = faceVal f := by
  fin_cases f <;> rfl

private lemma cons3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma cons3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma cons3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma vertexCoords_edges {g : ℝ} (hg : g ^ 2 = g + 1) :
    ∀ e : Fin 30, vertexCoords g (edges e 0) ≠ vertexCoords g (edges e 1) := by
  have hg_ne0 : g ≠ 0 := fun h => linear_golden_ne_zero hg (a := 0) (b := 1) (by norm_num) (by linarith)
  have hg_ne1 : g - 1 ≠ 0 := fun h => linear_golden_ne_zero hg (a := -1) (b := 1) (by norm_num) (by linarith)
  intro e heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  rw [vertexCoords_eq_vcVal, vertexCoords_eq_vcVal] at h0 h1 h2
  dsimp only [vcVal] at h0 h1 h2
  rw [(edges_val_eq e).1, (edges_val_eq e).2] at h0 h1 h2
  fin_cases e <;>
  · dsimp only [edgeIdx, vcNat] at h0 h1 h2
    simp only [cons3_0, cons3_1, cons3_2] at h0 h1 h2
    first | linarith | exact hg_ne0 (by linarith) | exact hg_ne1 (by linarith)

private lemma vertexCoords_faces_copl {g : ℝ} (hg : g ^ 2 = g + 1) :
    ∀ (f : Fin 12) (skip : Fin 5), minor (homog (vertexCoords g)) (faces f ∘ skip.succAbove) id = 0 := by
  intro f
  fin_cases f
  · exact minor_face_eq_zero_of_plane (-g) 0 (g - 1) 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) (g - 1) 1 0 (Or.inr (Or.inr (Or.inl one_ne_zero)))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) 1 0 (g - 1) (Or.inr (Or.inl one_ne_zero))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) 0 (g - 1) (-1) (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) 1 0 (1 - g) (Or.inr (Or.inl one_ne_zero))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) 0 (1 - g) 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) (g - 1) (-1) 0 (Or.inr (Or.inr (Or.inl (by norm_num))))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) 0 (1 - g) (-1) (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) (1 - g) 1 0 (Or.inr (Or.inr (Or.inl one_ne_zero)))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) (-1) 0 (g - 1) (Or.inr (Or.inl (by norm_num)))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) (-1) 0 (1 - g) (Or.inr (Or.inl (by norm_num)))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])
  · exact minor_face_eq_zero_of_plane (-g) (1 - g) (-1) 0 (Or.inr (Or.inr (Or.inl (by norm_num))))
      fun k => by fin_cases k <;> (simp [faces_eq_faceVal, faceVal, vertexCoords_eq_vcVal, vcVal, vcNat]; try nlinarith only [hg])

private lemma minor3_xz_eq (p : Configuration) (u v w : Fin 20) :
    minor (homog p) ![u, v, w] ![0, 1, 3] =
      area2D (p u 0, p u 2) (p v 0, p v 2) (p w 0, p w 2) := by
  unfold minor area2D
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, homog_zero, homog_one, homog_three]
  ring

private lemma minor3_comp_xy (p : Configuration) (f : Fin 12) (v : Fin 3 → Fin 5) (a b c : Fin 20)
    (h : faces f ∘ v = ![a, b, c]) :
    minor (homog p) (faces f ∘ v) ![0, 1, 2] =
      area2D (p a 0, p a 1) (p b 0, p b 1) (p c 0, p c 1) := by
  rw [h, minor3_xy_eq]

private lemma minor3_comp_xz (p : Configuration) (f : Fin 12) (v : Fin 3 → Fin 5) (a b c : Fin 20)
    (h : faces f ∘ v = ![a, b, c]) :
    minor (homog p) (faces f ∘ v) ![0, 1, 3] =
      area2D (p a 0, p a 2) (p b 0, p b 2) (p c 0, p c 2) := by
  rw [h, minor3_xz_eq]

private lemma vertexCoords_faces_noncol {g : ℝ} (hg : g ^ 2 = g + 1) :
    ∀ f : Fin 12, ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
      minor (homog (vertexCoords g)) (faces f ∘ verts) axes ≠ 0 := by
  intro f
  fin_cases f
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨4, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_1]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 3], ?_⟩
    rw [minor3_comp_xz _ _ _ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_2]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 3], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨0, by decide⟩ ⟨12, by decide⟩ ⟨2, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_1]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨1, by decide⟩ ⟨9, by decide⟩ ⟨5, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_1]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 3], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨1, by decide⟩ ⟨12, by decide⟩ ⟨3, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_1]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨2, by decide⟩ ⟨10, by decide⟩ ⟨6, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_1]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 3], ?_⟩
    rw [minor3_comp_xz _ _ _ ⟨2, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_2]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨3, by decide⟩ ⟨11, by decide⟩ ⟨7, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_1]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 3], ?_⟩
    rw [minor3_comp_xz _ _ _ ⟨4, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_2]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 3], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨4, by decide⟩ ⟨14, by decide⟩ ⟨6, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_1]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 3], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨5, by decide⟩ ⟨14, by decide⟩ ⟨7, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_1]
    intro h; nlinarith only [h, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 3], ?_⟩
    rw [minor3_comp_xz _ _ _ ⟨6, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [vertexCoords_eq_vcVal, vcVal]; dsimp only [vcNat, area2D]; simp only [cons3_0, cons3_2]
    intro h; nlinarith only [h, hg]

private lemma vertexCoords_valid {g : ℝ} (hg : g ^ 2 = g + 1) :
    vertexCoords g ∈ valid := by
  refine ⟨vertexCoords_edges hg, fun f => ⟨vertexCoords_faces_copl hg f, vertexCoords_faces_noncol hg f⟩,
    ![0, 1, 2, 4], ?_⟩
  unfold minor
  rw [det_fin_four]
  simp [homog_zero, homog_one, homog_two, homog_three, vertexCoords_eq_vcVal, vcVal, vcNat]
  norm_num

private lemma endpoint_valid {g : ℝ} (hg : g ^ 2 = g + 1) : endpoint g ∈ valid := by
  let L : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1, 0, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 1 / 3, 1 / 3, 1 / 3]]
  have hL : L.det ≠ 0 := by
    rw [det_fin_four]
    simp [L]
    norm_num
  refine valid_of_proj_transform L hL (fun _ => 1) (fun _ => one_ne_zero) (fun i => ?_)
    (vertexCoords_valid hg)
  ext j
  fin_cases j <;>
    simp [L, homog_zero, homog_one, homog_two, homog_three, endpoint, viewCoords,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

private def homology (p : Configuration) (t : ℝ) : Configuration :=
  fun i =>
    if i = 0 then ![0, 0, 1]
    else
      let d := 1 - t * p i 2
      ![p i 0 / d, p i 1 / d, (1 - t) * p i 2 / d]

private def tentNat (g : ℝ) : ℕ → Fin 3 → ℝ
  | 0 => ![0, 0, 1]
  | 1 => ![0, 3, 0]
  | 2 => ![3, -3, 0]
  | 3 => ![3 / 2, 0, 0]
  | 4 => ![-3, 0, 0]
  | 5 => ![-3 / 2, 3 / 2, 0]
  | 6 => ![0, -3 / 2, 0]
  | 7 => ![0, 0, 0]
  | 8 => ![-3 / 2 - 3 * g, 3 / 2 + 3 / 2 * g, 0]
  | 9 => ![-(3 / 2) * g, -3 / 2 + 3 * g, 0]
  | 10 => ![3 / 4 * g, 3 / 4 - 3 / 2 * g, 0]
  | 11 => ![-3 / 2 + 3 / 2 * g, -3 + 3 / 2 * g, 0]
  | 12 => ![3 / 2 + 3 / 2 * g, 3 / 2 * g, 0]
  | 13 => ![-3 / 2 + 3 * g, 3 / 2 - 3 / 2 * g, 0]
  | 14 => ![3 / 4 - 3 / 2 * g, -3 / 4 + 3 / 4 * g, 0]
  | 15 => ![-3 + 3 / 2 * g, 9 / 2 - 3 * g, 0]
  | 16 => ![3 / 2 * g, -3 / 2 - 3 * g, 0]
  | 17 => ![3 / 2 - 3 / 2 * g, -(3 / 2) * g, 0]
  | 18 => ![-3 / 4 + 3 / 4 * g, 3 / 4 * g, 0]
  | _ => ![9 / 2 - 3 * g, -3 / 2 + 3 / 2 * g, 0]

private def tent (g : ℝ) (i : Fin 20) : Fin 3 → ℝ := tentNat g i.val

private lemma endpoint_zero (g : ℝ) : endpoint g 0 = ![0, 0, 1] := by
  ext k; fin_cases k <;> (simp [endpoint, viewCoords, vertexCoords_eq_vcVal, vcVal, vcNat]; try norm_num)

private lemma endpoint_z_lt_one {g : ℝ} (hg : g ^ 2 = g + 1) {i : Fin 20} (hi : i ≠ 0) :
    endpoint g i 2 < 1 := by
  have h2g : (2 * g - 1) ^ 2 = 5 := by linear_combination 4 * hg
  have hlt3 : 2 * g - 1 < 3 := by nlinarith
  have hgt3 : -3 < 2 * g - 1 := by nlinarith
  fin_cases i
  · exact absurd rfl hi
  all_goals
    simp [endpoint, viewCoords, vertexCoords_eq_vcVal, vcVal, vcNat]
    linarith

private lemma homology_one_eq_tent {g : ℝ} (hg : g ^ 2 = g + 1) :
    homology (endpoint g) 1 = tent g := by
  have hden : ∀ i : Fin 20, i ≠ 0 → 1 - endpoint g i 2 ≠ 0 := fun i hi =>
    sub_ne_zero.mpr (endpoint_z_lt_one hg hi).ne'
  ext i k
  by_cases hi : i = 0
  · subst hi; fin_cases k <;> simp [homology, tent, tentNat]
  · have hd : 1 - endpoint g i 2 ≠ 0 := hden i hi
    simp only [homology, if_neg hi, one_mul]
    fin_cases k
    · change endpoint g i 0 / (1 - endpoint g i 2) = tent g i 0
      rw [div_eq_iff hd]
      fin_cases i
      · exact absurd rfl hi
      all_goals
        simp only [endpoint, viewCoords, vertexCoords_eq_vcVal, vcVal, vcNat, tent, tentNat, cons3_0, cons3_1, cons3_2]
        first | ring1 | (ring_nf; simp only [hg]; ring)
    · change endpoint g i 1 / (1 - endpoint g i 2) = tent g i 1
      rw [div_eq_iff hd]
      fin_cases i
      · exact absurd rfl hi
      all_goals
        simp only [endpoint, viewCoords, vertexCoords_eq_vcVal, vcVal, vcNat, tent, tentNat, cons3_0, cons3_1, cons3_2]
        first | ring1 | (ring_nf; simp only [hg]; ring)
    · change (1 - 1) * endpoint g i 2 / (1 - endpoint g i 2) = tent g i 2
      fin_cases i
      · exact absurd rfl hi
      all_goals simp [tent, tentNat]

private lemma tent_edges {g : ℝ} (hg : g ^ 2 = g + 1) :
    ∀ e : Fin 30, tent g (edges e 0) ≠ tent g (edges e 1) := by
  intro e heq
  have hx := congrFun heq 0
  dsimp only [tent] at hx
  rw [(edges_val_eq e).1, (edges_val_eq e).2] at hx
  fin_cases e <;>
  · dsimp only [edgeIdx, tentNat] at hx
    simp only [cons3_0] at hx
    nlinarith only [hx, hg]

private lemma tent_faces_copl {g : ℝ} (hg : g ^ 2 = g + 1) :
    ∀ (f : Fin 12) (skip : Fin 5), minor (homog (tent g)) (faces f ∘ skip.succAbove) id = 0 := by
  intro f
  fin_cases f
  · exact minor_face_eq_zero_of_plane (-3) (-1) (4 - 3 * g) 3 (Or.inr (Or.inl (by norm_num)))
      fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, tent, tentNat] <;> first | ring1 | (ring_nf; simp only [hg]; ring)
  · exact minor_face_eq_zero_of_plane (-3) (5 - 3 * g) 1 3 (Or.inr (Or.inr (Or.inl one_ne_zero)))
      fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, tent, tentNat] <;> first | ring1 | (ring_nf; simp only [hg]; ring)
  · exact minor_face_eq_zero_of_plane (-3) (-4 + 3 * g) (-5 + 3 * g) 3 (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, tent, tentNat] <;> first | ring1 | (ring_nf; simp only [hg]; ring)
  all_goals
    exact minor_face_eq_zero_of_z_zero fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, tent, tentNat]

private def faceTriIdx (f : Fin 12) : ℕ × ℕ × ℕ :=
  match f.val with
  | 0 => (0, 8, 4) | 1 => (0, 8, 9) | 2 => (0, 12, 13)
  | 3 => (1, 9, 5) | 4 => (1, 12, 13) | 5 => (2, 10, 6)
  | 6 => (2, 10, 11) | 7 => (3, 11, 7) | 8 => (4, 8, 9)
  | 9 => (4, 14, 15) | 10 => (5, 14, 15) | _ => (6, 10, 11)

private lemma faces_tri_val_eq (f : Fin 12) :
    (faces f 0).val = (faceTriIdx f).1 ∧ (faces f 1).val = (faceTriIdx f).2.1 ∧
      (faces f 2).val = (faceTriIdx f).2.2 := by
  fin_cases f <;> exact ⟨rfl, rfl, rfl⟩

private lemma tent_faces_noncol {g : ℝ} (hg : g ^ 2 = g + 1) :
    ∀ f : Fin 12, ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
      minor (homog (tent g)) (faces f ∘ verts) axes ≠ 0 := by
  intro f
  refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
  rw [minor3_comp_xy _ f ![0, 1, 2] (faces f 0) (faces f 1) (faces f 2) (by ext k; fin_cases k <;> rfl)]
  dsimp only [tent]
  rw [(faces_tri_val_eq f).1, (faces_tri_val_eq f).2.1, (faces_tri_val_eq f).2.2]
  fin_cases f <;>
  · dsimp only [faceTriIdx, tentNat, area2D]
    simp only [cons3_0, cons3_1]
    intro h0
    ring_nf at h0; try simp only [hg] at h0
    nlinarith only [h0, hg]

private lemma tent_valid {g : ℝ} (hg : g ^ 2 = g + 1) : tent g ∈ valid := by
  have hnz : ∀ (a b : ℝ), a ^ 2 + a * b - b ^ 2 ≠ 0 → a + b * g ≠ 0 :=
    fun a b h => linear_golden_ne_zero hg h
  refine ⟨tent_edges hg, fun f => ⟨tent_faces_copl hg f, tent_faces_noncol hg f⟩,
    ![0, 8, 12, 16], ?_⟩
  rw [minor4_z_lift_eq _ 0 8 12 16 (by simp [tent, tentNat]) (by simp [tent, tentNat]) (by simp [tent, tentNat])]
  simp [tent, tentNat, area2D]
  intro h0
  ring_nf at h0; simp only [hg] at h0
  exact hnz 27 (81 / 2) (by norm_num) (by linarith)

private lemma joined_endpoint_tent {g : ℝ} (hg : g ^ 2 = g + 1) :
    JoinedIn valid (endpoint g) (tent g) := by
  have hden_pos : ∀ (t : unitInterval) (i : Fin 20), i ≠ 0 → 0 < 1 - (t : ℝ) * endpoint g i 2 := by
    intro t i hi
    have hz : endpoint g i 2 < 1 := endpoint_z_lt_one hg hi
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    by_cases hz0 : 0 ≤ endpoint g i 2 <;> nlinarith
  have hcont : Continuous (fun t : unitInterval => homology (endpoint g) t) := by
    apply continuous_pi; intro i
    apply continuous_pi; intro k
    by_cases hi : i = 0
    · subst hi; simp [homology]; exact continuous_const
    · simp only [homology, if_neg hi]
      have hden_cont : Continuous (fun t : unitInterval => 1 - (t : ℝ) * endpoint g i 2) :=
        continuous_const.sub (continuous_subtype_val.mul continuous_const)
      have hden_ne : ∀ t : unitInterval, 1 - (t : ℝ) * endpoint g i 2 ≠ 0 :=
        fun t => (hden_pos t i hi).ne'
      fin_cases k
      · exact continuous_const.div hden_cont hden_ne
      · exact continuous_const.div hden_cont hden_ne
      · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).div
          hden_cont hden_ne
  refine ⟨⟨⟨fun t => homology (endpoint g) t, hcont⟩, ?_, ?_⟩, ?_⟩
  · ext i k
    by_cases hi : i = 0
    · subst hi; simp [homology, endpoint_zero]
    · fin_cases k <;> simp [homology, hi]
  · exact homology_one_eq_tent hg
  · intro t
    change homology (endpoint g) (t : ℝ) ∈ valid
    by_cases ht1 : (t : ℝ) = 1
    · rw [ht1, homology_one_eq_tent hg]
      exact tent_valid hg
    · have h1t_ne : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      let M : Matrix (Fin 4) (Fin 4) ℝ :=
        ![![1, 0, 0, -(t : ℝ)], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1 - (t : ℝ)]]
      have hM : M.det ≠ 0 := by
        rw [det_fin_four]
        simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three]
        ring_nf
        simpa [sub_eq_add_neg, add_comm] using h1t_ne
      let c : Fin 20 → ℝ := fun i => 1 - (t : ℝ) * endpoint g i 2
      have hc : ∀ i : Fin 20, c i ≠ 0 := fun i => by
        by_cases hi : i = 0
        · subst hi; simp [c, endpoint_zero, h1t_ne]
        · exact (hden_pos t i hi).ne'
      refine valid_of_proj_transform M hM c hc (fun i => ?_) (endpoint_valid hg)
      ext j
      by_cases hi : i = 0
      · subst hi
        fin_cases j <;>
        · simp [M, c, homology, homog_zero, homog_one, homog_two, homog_three, endpoint_zero,
            Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          try (rw [← sub_eq_add_neg]; exact (inv_mul_cancel₀ h1t_ne).symm)
          try exact (inv_mul_cancel₀ h1t_ne).symm
      · fin_cases j <;>
        · have hc_i : 1 - (t : ℝ) * endpoint g i 2 ≠ 0 := hc i
          simp [M, c, homology, homog_zero, homog_one, homog_two, homog_three, hi,
            Matrix.mulVec, dotProduct, Fin.sum_univ_four, div_eq_inv_mul]
          try (field_simp [hc_i]; ring)

-- ============================================================================
-- Section 3: Path-connectedness of valid 2D placements of a 10-vertex hemisphere
-- ============================================================================

private lemma exists_avoid_finite_lines_in_ball (c : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε)
    (lines : Finset (ℝ × ℝ × ℝ)) (hlines : ∀ l ∈ lines, l.1 ≠ 0 ∨ l.2.1 ≠ 0) :
    ∃ x : ℝ × ℝ, dist x c < ε ∧ ∀ l ∈ lines, l.1 * x.1 + l.2.1 * x.2 ≠ l.2.2 := by
  classical
  -- Pick slope m : ℕ avoiding all slopes where l.1 + l.2.1 * m = 0
  let badM : Finset ℕ := lines.biUnion fun l =>
    if h : l.2.1 = 0 then ∅
    else
      let r : ℝ := -l.1 / l.2.1
      if hr : ∃ m : ℕ, (m : ℝ) = r then {Classical.choose hr} else ∅
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset badM
  have hm_good : ∀ l ∈ lines, l.1 + l.2.1 * (m : ℝ) ≠ 0 := by
    intro l hl h0
    rcases hlines l hl with h1 | h2
    · by_cases hb : l.2.1 = 0
      · rw [hb, zero_mul, add_zero] at h0; exact h1 h0
      · apply hm
        rw [Finset.mem_biUnion]
        refine ⟨l, hl, ?_⟩
        rw [dif_neg hb]
        have hex : ∃ n : ℕ, (n : ℝ) = -l.1 / l.2.1 :=
          ⟨m, by rw [eq_div_iff hb]; linarith⟩
        dsimp only
        rw [dif_pos hex, Finset.mem_singleton]
        have hch := Classical.choose_spec hex
        exact Nat.cast_injective ((show (m : ℝ) = -l.1 / l.2.1 by rw [eq_div_iff hb]; linarith).trans hch.symm)
    · apply hm
      rw [Finset.mem_biUnion]
      refine ⟨l, hl, ?_⟩
      rw [dif_neg h2]
      have hex : ∃ n : ℕ, (n : ℝ) = -l.1 / l.2.1 :=
        ⟨m, by rw [eq_div_iff h2]; linarith⟩
      dsimp only
      rw [dif_pos hex, Finset.mem_singleton]
      have hch := Classical.choose_spec hex
      exact Nat.cast_injective ((show (m : ℝ) = -l.1 / l.2.1 by rw [eq_div_iff h2]; linarith).trans hch.symm)
  -- Now along t ↦ (c.1 + t, c.2 + t * m), each line hits at most one t
  let badT : Finset ℝ := lines.image fun l =>
    (l.2.2 - l.1 * c.1 - l.2.1 * c.2) / (l.1 + l.2.1 * (m : ℝ))
  let δ : ℝ := ε / (1 + (m : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  obtain ⟨t, ht_mem, ht_not⟩ := hinf.exists_notMem_finset badT
  refine ⟨(c.1 + t, c.2 + t * (m : ℝ)), ?_, ?_⟩
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have ht0 : 0 < t := ht_mem.1
    have htδ : t < δ := ht_mem.2
    have h1 : |c.1 + t - c.1| < ε := by
      rw [add_sub_cancel_left, abs_of_pos ht0]
      have hle : δ ≤ ε := div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have h2 : |c.2 + t * (m : ℝ) - c.2| < ε := by
      rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg ht0.le (Nat.cast_nonneg m))]
      have hpos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      have htm : t * (1 + (m : ℝ)) < ε := by
        have := (lt_div_iff₀ hpos).mp htδ
        linarith
      nlinarith
    exact max_lt h1 h2
  · intro l hl heq
    apply ht_not
    rw [Finset.mem_image]
    refine ⟨l, hl, ?_⟩
    rw [div_eq_iff (hm_good l hl)]
    linarith

private def lineOfPoints (a b : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (b.2 - a.2, a.1 - b.1, a.1 * b.2 - a.2 * b.1)

private lemma lineOfPoints_valid {a b : ℝ × ℝ} (hab : a ≠ b) :
    (lineOfPoints a b).1 ≠ 0 ∨ (lineOfPoints a b).2.1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hab
  ext
  · simp [lineOfPoints] at h; linarith
  · simp [lineOfPoints] at h; linarith

private lemma lineOfPoints_area2D (a b c : ℝ × ℝ) :
    (lineOfPoints a b).1 * c.1 + (lineOfPoints a b).2.1 * c.2 - (lineOfPoints a b).2.2 =
      - area2D a b c := by
  simp only [lineOfPoints, area2D]; ring

private def linesOfPointSet (S : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ × ℝ) :=
  -- Point-avoidance horizontal lines (1, 0, s.1) plus all lines through distinct pairs of S
  (S.image fun s => (1, 0, s.1)) ∪
  (((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => lineOfPoints p.1 p.2)

private lemma linesOfPointSet_valid (S : Finset (ℝ × ℝ)) :
    ∀ l ∈ linesOfPointSet S, l.1 ≠ 0 ∨ l.2.1 ≠ 0 := by
  intro l hl
  rw [linesOfPointSet, Finset.mem_union] at hl
  rcases hl with h1 | h2
  · rw [Finset.mem_image] at h1
    rcases h1 with ⟨s, _, rfl⟩
    exact Or.inl one_ne_zero
  · rw [Finset.mem_image] at h2
    rcases h2 with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_filter] at hab
    exact lineOfPoints_valid hab.2

private lemma avoid_linesOfPointSet {S : Finset (ℝ × ℝ)} {x : ℝ × ℝ}
    (hx : ∀ l ∈ linesOfPointSet S, l.1 * x.1 + l.2.1 * x.2 ≠ l.2.2) :
    (∀ s ∈ S, x ≠ s) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → area2D a b x ≠ 0) := by
  constructor
  · intro s hs hxs
    have hmem : (1, 0, s.1) ∈ linesOfPointSet S :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    apply hx _ hmem
    simp [hxs]
  · intro a ha b hb hab harea
    have hmem : lineOfPoints a b ∈ linesOfPointSet S :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩)
    apply hx _ hmem
    have := lineOfPoints_area2D a b x
    linarith

private lemma area2D_perm_ne_zero {a b c : ℝ × ℝ} (h : area2D a b c ≠ 0) :
    area2D a c b ≠ 0 ∧ area2D b a c ≠ 0 ∧ area2D b c a ≠ 0 ∧
    area2D c a b ≠ 0 ∧ area2D c b a ≠ 0 := by
  unfold area2D at h ⊢
  refine ⟨fun h1 => h (by linarith), fun h1 => h (by linarith), fun h1 => h (by linarith),
    fun h1 => h (by linarith), fun h1 => h (by linarith)⟩

private def combine (isFree : Fin 20 → Bool) (base : Configuration)
    (q : Fin 20 → ℝ × ℝ) : Configuration :=
  fun i => if isFree i then ![(q i).1, (q i).2, 0] else base i

private lemma combine_continuous (isFree : Fin 20 → Bool) (base : Configuration) :
    Continuous (combine isFree base) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro k
  by_cases hf : isFree i = true
  · simp only [combine, hf, ↓reduceIte]
    fin_cases k
    · exact continuous_fst.comp (continuous_apply i)
    · exact continuous_snd.comp (continuous_apply i)
    · exact continuous_const
  · simp only [combine, hf, Bool.false_eq_true, ↓reduceIte]
    exact continuous_const

private lemma joined_validFree (isFree : Fin 20 → Bool) (base : Configuration)
    (hface_copl : ∀ f : Fin 12,
      (∀ k : Fin 5, isFree (faces f k) = false) ∨
      (∀ k : Fin 5, isFree (faces f k) = false → base (faces f k) 2 = 0))
    (hface_struct : ∀ f : Fin 12,
      (∀ k : Fin 5, isFree (faces f k) = false) ∨
      (∃ a b c : Fin 5, isFree (faces f a) = false ∧ isFree (faces f b) = false ∧
        isFree (faces f c) = false ∧
        area2D (base (faces f a) 0, base (faces f a) 1)
          (base (faces f b) 0, base (faces f b) 1)
          (base (faces f c) 0, base (faces f c) 1) ≠ 0) ∨
      (∃ a b : Fin 5, isFree (faces f a) = false ∧ isFree (faces f b) = false ∧
        (base (faces f a) 0, base (faces f a) 1) ≠ (base (faces f b) 0, base (faces f b) 1) ∧
        3 ≤ (Finset.univ.filter fun k : Fin 5 => isFree (faces f k) = true).card) ∨
      (∀ k : Fin 5, isFree (faces f k) = true))
    (hfixed_v4 : ∃ v4 : Fin 4 → Fin 20,
      (∀ k : Fin 4, isFree (v4 k) = false) ∧ minor (homog base) v4 id ≠ 0)
    (q₁ q₂ : Fin 20 → ℝ × ℝ)
    (hq₁ : combine isFree base q₁ ∈ valid)
    (hq₂ : combine isFree base q₂ ∈ valid) :
    JoinedIn valid (combine isFree base q₁) (combine isFree base q₂) := by
  let U : Set (Fin 20 → ℝ × ℝ) := {q | combine isFree base q ∈ valid}
  -- First, U is open because coplanarity and 3D non-coplanarity hold for ALL q!
  have hcopl_all : ∀ (q : Fin 20 → ℝ × ℝ) (f : Fin 12) (skip : Fin 5),
      minor (homog (combine isFree base q)) (faces f ∘ skip.succAbove) id = 0 := by
    intro q f skip
    rcases hface_copl f with hfix | hz
    · have hmat : (Matrix.of fun k j => homog (combine isFree base q) ((faces f ∘ skip.succAbove) k) (id j)) =
          (Matrix.of fun k j => homog (combine isFree base q₁) ((faces f ∘ skip.succAbove) k) (id j)) := by
        ext k j
        simp only [Matrix.of_apply, Function.comp_apply, id_eq, homog]
        rw [show combine isFree base q (faces f (skip.succAbove k)) =
            combine isFree base q₁ (faces f (skip.succAbove k)) by simp [combine, hfix (skip.succAbove k)]]
      unfold minor
      rw [hmat]
      exact (hq₁.2.1 f).1 skip
    · apply minor_eq_zero_of_z_zero; intro k
      by_cases hf : isFree (faces f (skip.succAbove k)) = true
      · simp [combine, hf]
      · have hff : isFree (faces f (skip.succAbove k)) = false := by
          cases h : isFree (faces f (skip.succAbove k)) <;> simp_all
        simp [combine, hff, hz _ hff]
  have h3d_all : ∀ q : Fin 20 → ℝ × ℝ,
      ∃ v4 : Fin 4 → Fin 20, minor (homog (combine isFree base q)) v4 id ≠ 0 := by
    intro q
    rcases hfixed_v4 with ⟨v4, hv4_fix, hv4_ne⟩
    refine ⟨v4, ?_⟩
    have hmat : (Matrix.of fun k j => homog (combine isFree base q) (v4 k) (id j)) =
        (Matrix.of fun k j => homog base (v4 k) (id j)) := by
      ext k j
      simp only [Matrix.of_apply, id_eq, homog]
      rw [show combine isFree base q (v4 k) = base (v4 k) by simp [combine, hv4_fix k]]
    unfold minor
    rwa [hmat]
  have hU_open : IsOpen U := by
    have hminor_cont : ∀ {n : ℕ} (verts : Fin n → Fin 20) (axes : Fin n → Fin 4),
        Continuous (fun q : Fin 20 → ℝ × ℝ => minor (homog (combine isFree base q)) verts axes) := by
      intro n verts axes
      unfold minor
      apply Continuous.matrix_det
      refine continuous_matrix fun k j => ?_
      change Continuous (fun q : Fin 20 → ℝ × ℝ => homog (combine isFree base q) (verts k) (axes j))
      refine Fin.cases continuous_const (fun r => ?_) (axes j)
      exact (continuous_apply r).comp ((continuous_apply (verts k)).comp (combine_continuous isFree base))
    have hU_eq : U =
        (⋂ e : Fin 30, {q | combine isFree base q (edges e 0) ≠ combine isFree base q (edges e 1)}) ∩
        (⋂ f : Fin 12, ⋃ (verts : Fin 3 → Fin 5), ⋃ (axes : Fin 3 → Fin 4),
          {q | minor (homog (combine isFree base q)) (faces f ∘ verts) axes ≠ 0}) := by
      ext q
      simp only [U, valid, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨he, hf, _⟩
        exact ⟨he, fun f => (hf f).2⟩
      · rintro ⟨he, hf⟩
        exact ⟨he, fun f => ⟨hcopl_all q f, hf f⟩, h3d_all q⟩
    rw [hU_eq]
    refine IsOpen.inter (isOpen_iInter_of_finite fun e => ?_)
      (isOpen_iInter_of_finite fun f => isOpen_iUnion fun verts => isOpen_iUnion fun axes => ?_)
    · exact isOpen_ne_fun ((continuous_apply (edges e 0)).comp (combine_continuous isFree base))
        ((continuous_apply (edges e 1)).comp (combine_continuous isFree base))
    · exact isOpen_ne_fun (hminor_cont (faces f ∘ verts) axes) continuous_const
  -- Helper: sequential general-position choice inside Metric.ball q ε avoiding a base set S0
  have hgen : ∀ (q : Fin 20 → ℝ × ℝ) (ε : ℝ), 0 < ε → ∀ (S0 : Finset (ℝ × ℝ)),
      ∃ g : Fin 20 → ℝ × ℝ,
        (∀ i : Fin 20, dist (g i) (q i) < ε) ∧
        (∀ i : Fin 20, g i ∉ S0) ∧
        (∀ i j : Fin 20, i ≠ j → g i ≠ g j) ∧
        (∀ i : Fin 20, ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → area2D a b (g i) ≠ 0) ∧
        (∀ i j : Fin 20, i ≠ j → ∀ a ∈ S0, area2D a (g i) (g j) ≠ 0) ∧
        (∀ i j k : Fin 20, i ≠ j → i ≠ k → j ≠ k → area2D (g i) (g j) (g k) ≠ 0) := by
    intro q ε hε S0
    -- Build g by induction on m ≤ 20
    have hrec : ∀ m : ℕ, m ≤ 20 →
        ∃ g : Fin 20 → ℝ × ℝ,
          (∀ i : Fin 20, i.val < m → dist (g i) (q i) < ε) ∧
          (∀ i : Fin 20, i.val < m → g i ∉ S0) ∧
          (∀ i j : Fin 20, i.val < m → j.val < m → i ≠ j → g i ≠ g j) ∧
          (∀ i : Fin 20, i.val < m → ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → area2D a b (g i) ≠ 0) ∧
          (∀ i j : Fin 20, i.val < m → j.val < m → i ≠ j → ∀ a ∈ S0, area2D a (g i) (g j) ≠ 0) ∧
          (∀ i j k : Fin 20, i.val < m → j.val < m → k.val < m →
            i ≠ j → i ≠ k → j ≠ k → area2D (g i) (g j) (g k) ≠ 0) := by
      intro m hm
      induction m with
      | zero =>
        exact ⟨q, fun _ h => by omega, fun _ h => by omega, fun _ _ h => by omega,
          fun _ h => by omega, fun _ _ h => by omega, fun _ _ _ h => by omega⟩
      | succ m ih =>
        obtain ⟨g, hdist, hnotS, hne, ha1, ha2, ha3⟩ := ih (by omega)
        let idx : Fin 20 := ⟨m, hm⟩
        let S : Finset (ℝ × ℝ) := S0 ∪ (Finset.univ.filter (fun i : Fin 20 => i.val < m)).image g
        obtain ⟨x, hx_dist, hx_avoid⟩ :=
          exists_avoid_finite_lines_in_ball (q idx) hε (linesOfPointSet S) (linesOfPointSet_valid S)
        obtain ⟨hx_ne, hx_area⟩ := avoid_linesOfPointSet hx_avoid
        refine ⟨Function.update g idx x, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases h : i = idx
          · subst h; simpa using hx_dist
          · rw [Function.update_of_ne h]
            exact hdist i (by have := Fin.val_ne_of_ne h; simp [idx] at this; omega)
        · intro i hi
          by_cases h : i = idx
          · subst h; simp only [Function.update_self]
            intro hmem; exact hx_ne x (Finset.mem_union_left _ hmem) rfl
          · rw [Function.update_of_ne h]
            exact hnotS i (by have := Fin.val_ne_of_ne h; simp [idx] at this; omega)
        · intro i j hi hj hij
          by_cases hi' : i = idx
          · subst hi'
            have hj' : j ≠ idx := hij.symm
            have hjm : j.val < m := by have := Fin.val_ne_of_ne hj'; simp [idx] at this; omega
            rw [Function.update_self, Function.update_of_ne hj']
            exact hx_ne (g j) (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩))
          · by_cases hj' : j = idx
            · subst hj'
              have him : i.val < m := by have := Fin.val_ne_of_ne hi'; simp [idx] at this; omega
              rw [Function.update_self, Function.update_of_ne hi']
              exact (hx_ne (g i) (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩, rfl⟩))).symm
            · rw [Function.update_of_ne hi', Function.update_of_ne hj']
              exact hne i j (by have := Fin.val_ne_of_ne hi'; simp [idx] at this; omega)
                (by have := Fin.val_ne_of_ne hj'; simp [idx] at this; omega) hij
        · intro i hi a ha b hb hab
          by_cases hi' : i = idx
          · subst hi'; rw [Function.update_self]
            exact hx_area a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) hab
          · rw [Function.update_of_ne hi']
            exact ha1 i (by have := Fin.val_ne_of_ne hi'; simp [idx] at this; omega) a ha b hb hab
        · intro i j hi hj hij a ha
          by_cases hi' : i = idx
          · subst hi'
            have hj' : j ≠ idx := hij.symm
            have hjm : j.val < m := by have := Fin.val_ne_of_ne hj'; simp [idx] at this; omega
            rw [Function.update_self, Function.update_of_ne hj']
            have hag : a ≠ g j := fun h => hnotS j hjm (h ▸ ha)
            exact (area2D_perm_ne_zero (hx_area a (Finset.mem_union_left _ ha) (g j)
              (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩)) hag)).1
          · by_cases hj' : j = idx
            · subst hj'
              have him : i.val < m := by have := Fin.val_ne_of_ne hi'; simp [idx] at this; omega
              rw [Function.update_self, Function.update_of_ne hi']
              have hag : a ≠ g i := fun h => hnotS i him (h ▸ ha)
              exact hx_area a (Finset.mem_union_left _ ha) (g i)
                (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩, rfl⟩)) hag
            · rw [Function.update_of_ne hi', Function.update_of_ne hj']
              exact ha2 i j (by have := Fin.val_ne_of_ne hi'; simp [idx] at this; omega)
                (by have := Fin.val_ne_of_ne hj'; simp [idx] at this; omega) hij a ha
        · intro i j k hi hj hk hij hik hjk
          by_cases hi' : i = idx
          · subst hi'
            have hj' : j ≠ idx := hij.symm
            have hk' : k ≠ idx := hik.symm
            have hjm : j.val < m := by have := Fin.val_ne_of_ne hj'; simp [idx] at this; omega
            have hkm : k.val < m := by have := Fin.val_ne_of_ne hk'; simp [idx] at this; omega
            rw [Function.update_self, Function.update_of_ne hj', Function.update_of_ne hk']
            exact (area2D_perm_ne_zero (hx_area (g j)
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩))
              (g k)
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩))
              (hne j k hjm hkm hjk))).2.2.2.1
          · by_cases hj' : j = idx
            · subst hj'
              have hk' : k ≠ idx := hjk.symm
              have him : i.val < m := by have := Fin.val_ne_of_ne hi'; simp [idx] at this; omega
              have hkm : k.val < m := by have := Fin.val_ne_of_ne hk'; simp [idx] at this; omega
              rw [Function.update_self, Function.update_of_ne hi', Function.update_of_ne hk']
              exact (area2D_perm_ne_zero (hx_area (g i)
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩, rfl⟩))
                (g k)
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩))
                (hne i k him hkm hik))).1
            · by_cases hk' : k = idx
              · subst hk'
                have him : i.val < m := by have := Fin.val_ne_of_ne hi'; simp [idx] at this; omega
                have hjm : j.val < m := by have := Fin.val_ne_of_ne hj'; simp [idx] at this; omega
                rw [Function.update_self, Function.update_of_ne hi', Function.update_of_ne hj']
                exact hx_area (g i)
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩, rfl⟩))
                  (g j)
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩))
                  (hne i j him hjm hij)
              · rw [Function.update_of_ne hi', Function.update_of_ne hj', Function.update_of_ne hk']
                exact ha3 i j k (by have := Fin.val_ne_of_ne hi'; simp [idx] at this; omega)
                  (by have := Fin.val_ne_of_ne hj'; simp [idx] at this; omega)
                  (by have := Fin.val_ne_of_ne hk'; simp [idx] at this; omega) hij hik hjk
    obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := hrec 20 le_rfl
    exact ⟨g, fun i => h1 i i.isLt, fun i => h2 i i.isLt, fun i j => h3 i j i.isLt j.isLt,
      fun i => h4 i i.isLt, fun i j => h5 i j i.isLt j.isLt,
      fun i j k => h6 i j k i.isLt j.isLt k.isLt⟩
  -- Balls around q₁ and q₂ inside U
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hU_open q₁ hq₁
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hU_open q₂ hq₂
  let Sfix : Finset (ℝ × ℝ) := (Finset.univ.filter fun i : Fin 20 => isFree i = false).image
    fun i => (base i 0, base i 1)
  obtain ⟨g₁, hg₁_dist, hg₁_notS, hg₁_ne, hg₁_a1, hg₁_a2, hg₁_a3⟩ := hgen q₁ ε₁ hε₁ Sfix
  let Sfix1 : Finset (ℝ × ℝ) := Sfix ∪ Finset.univ.image g₁
  obtain ⟨g₂, hg₂_dist, hg₂_notS, hg₂_ne, hg₂_a1, hg₂_a2, hg₂_a3⟩ := hgen q₂ ε₂ hε₂ Sfix1
  -- Straight-line join from q to g inside Metric.ball q ε ⊆ U
  have hjoin_ball : ∀ (q g : Fin 20 → ℝ × ℝ) (ε : ℝ),
      Metric.ball q ε ⊆ U → (∀ i, dist (g i) (q i) < ε) →
      JoinedIn valid (combine isFree base q) (combine isFree base g) := by
    intro q g ε hsub hdg
    let seg : ℝ → (Fin 20 → ℝ × ℝ) := fun t i =>
      ((1 - t) * (q i).1 + t * (g i).1, (1 - t) * (q i).2 + t * (g i).2)
    have hseg_cont : Continuous (fun t : unitInterval => combine isFree base (seg t)) := by
      refine (combine_continuous isFree base).comp ?_
      apply continuous_pi; intro i
      exact (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).prodMk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const))
    refine ⟨⟨⟨fun t => combine isFree base (seg t), hseg_cont⟩, ?_, ?_⟩, ?_⟩
    · ext i; simp [seg]
    · ext i; simp [seg]
    · intro t
      apply hsub
      rw [Metric.mem_ball, dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg (hdg 0))]
      intro i
      have hdi : dist (g i) (q i) < ε := hdg i
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdi ⊢
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have h1 : |(1 - (t : ℝ)) * (q i).1 + (t : ℝ) * (g i).1 - (q i).1| < ε := by
        have heq : (1 - (t : ℝ)) * (q i).1 + (t : ℝ) * (g i).1 - (q i).1 =
            (t : ℝ) * ((g i).1 - (q i).1) := by ring
        rw [heq, abs_mul, abs_of_nonneg ht0]
        calc (t : ℝ) * |(g i).1 - (q i).1|
            ≤ 1 * |(g i).1 - (q i).1| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
          _ = |(g i).1 - (q i).1| := one_mul _
          _ ≤ max |(g i).1 - (q i).1| |(g i).2 - (q i).2| := le_max_left _ _
          _ < ε := hdi
      have h2 : |(1 - (t : ℝ)) * (q i).2 + (t : ℝ) * (g i).2 - (q i).2| < ε := by
        have heq : (1 - (t : ℝ)) * (q i).2 + (t : ℝ) * (g i).2 - (q i).2 =
            (t : ℝ) * ((g i).2 - (q i).2) := by ring
        rw [heq, abs_mul, abs_of_nonneg ht0]
        calc (t : ℝ) * |(g i).2 - (q i).2|
            ≤ 1 * |(g i).2 - (q i).2| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
          _ = |(g i).2 - (q i).2| := one_mul _
          _ ≤ max |(g i).1 - (q i).1| |(g i).2 - (q i).2| := le_max_right _ _
          _ < ε := hdi
      exact max_lt h1 h2
  have hj1 : JoinedIn valid (combine isFree base q₁) (combine isFree base g₁) :=
    hjoin_ball q₁ g₁ ε₁ hball₁ hg₁_dist
  have hj2 : JoinedIn valid (combine isFree base q₂) (combine isFree base g₂) :=
    hjoin_ball q₂ g₂ ε₂ hball₂ hg₂_dist
  -- Connect g₁ to g₂ by updating one coordinate m = 0..19 at a time!
  let mix (m : ℕ) : Fin 20 → ℝ × ℝ := fun i => if i.val < m then g₂ i else g₁ i
  -- Key property of `mix m`: for any `idx : Fin 20` and any `x : ℝ × ℝ` avoiding all other 19 points,
  -- `combine isFree base (Function.update (mix m) idx x) ∈ valid`!
  have hmix_valid : ∀ (m : ℕ) (idx : Fin 20) (x : ℝ × ℝ),
      (∀ j : Fin 20, j ≠ idx → isFree j = false → x ≠ (base j 0, base j 1)) →
      (∀ j : Fin 20, j ≠ idx → isFree j = true → x ≠ mix m j) →
      combine isFree base (Function.update (mix m) idx x) ∈ valid := by
    intro m idx x hx_fix hx_free
    let q := Function.update (mix m) idx x
    -- Notice all `mix m j` for `j ≠ idx` are distinct from each other and from Sfix, and no 3 are collinear!
    have hmix_ne_Sfix : ∀ j : Fin 20, mix m j ∉ Sfix := by
      intro j; dsimp only [mix]
      split_ifs
      · intro h; exact hg₂_notS j (Finset.mem_union_left _ h)
      · exact hg₁_notS j
    have hmix_ne : ∀ i j : Fin 20, i ≠ j → mix m i ≠ mix m j := by
      intro i j hij; dsimp only [mix]
      split_ifs with hi hj
      · exact hg₂_ne i j hij
      · intro heq; exact hg₂_notS i (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩))
      · intro heq; exact hg₂_notS j (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩))
      · exact hg₁_ne i j hij
    have hmix_a1 : ∀ j : Fin 20, ∀ a ∈ Sfix, ∀ b ∈ Sfix, a ≠ b → area2D a b (mix m j) ≠ 0 := by
      intro j a ha b hb hab; dsimp only [mix]
      split_ifs
      · exact hg₂_a1 j a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) hab
      · exact hg₁_a1 j a ha b hb hab
    have hmix_a3 : ∀ i j k : Fin 20, i ≠ j → i ≠ k → j ≠ k →
        area2D (mix m i) (mix m j) (mix m k) ≠ 0 := by
      intro i j k hij hik hjk; dsimp only [mix]
      split_ifs with hi hj hk
      · exact hg₂_a3 i j k hij hik hjk
      · exact (area2D_perm_ne_zero (hg₂_a2 i j hij (g₁ k)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)))).2.2.1
      · exact (area2D_perm_ne_zero (hg₂_a2 i k hik (g₁ j)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))).2.1
      · exact (area2D_perm_ne_zero (hg₂_a1 i (g₁ j)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
          (g₁ k)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
          (hg₁_ne j k hjk))).2.2.2.1
      · exact hg₂_a2 j k hjk (g₁ i)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      · exact (area2D_perm_ne_zero (hg₂_a1 j (g₁ i)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
          (g₁ k)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
          (hg₁_ne i k hik))).1
      · exact hg₂_a1 k (g₁ i)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
          (g₁ j)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
          (hg₁_ne i j hij)
      · exact hg₁_a3 i j k hij hik hjk
    refine ⟨?_, ?_, h3d_all q⟩
    · -- All 30 edges have distinct endpoints
      intro e heq
      have hne_idx : edges e 0 ≠ edges e 1 := by
        fin_cases e <;> decide
      have hxy : (combine isFree base q (edges e 0) 0, combine isFree base q (edges e 0) 1) =
          (combine isFree base q (edges e 1) 0, combine isFree base q (edges e 1) 1) := by
        rw [heq]
      cases h0 : isFree (edges e 0) <;> cases h1 : isFree (edges e 1)
      · -- Both fixed: same as at q₁!
        apply hq₁.1 e
        simp only [combine, h0, h1, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        exact heq
      · -- e0 fixed, e1 free
        simp only [combine, h0, h1, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Prod.mk.eta] at hxy
        by_cases h1i : edges e 1 = idx
        · rw [h1i] at hxy
          have hqidx : q idx = x := by simp [q]
          rw [hqidx] at hxy
          exact hx_fix (edges e 0) (h1i ▸ hne_idx) h0 hxy.symm
        · have hq1e : q (edges e 1) = mix m (edges e 1) := by simp [q, h1i]
          rw [hq1e] at hxy
          exact hmix_ne_Sfix (edges e 1) (by
            rw [← hxy]
            exact Finset.mem_image.mpr ⟨edges e 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, rfl⟩)
      · -- e0 free, e1 fixed
        simp only [combine, h0, h1, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Prod.mk.eta] at hxy
        by_cases h0i : edges e 0 = idx
        · rw [h0i] at hxy
          have hqidx : q idx = x := by simp [q]
          rw [hqidx] at hxy
          exact hx_fix (edges e 1) (h0i ▸ hne_idx.symm) h1 hxy
        · have hq0e : q (edges e 0) = mix m (edges e 0) := by simp [q, h0i]
          rw [hq0e] at hxy
          exact hmix_ne_Sfix (edges e 0) (by
            rw [hxy]
            exact Finset.mem_image.mpr ⟨edges e 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      · -- Both free
        simp only [combine, h0, h1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
        by_cases h0i : edges e 0 = idx
        · have h1i : edges e 1 ≠ idx := h0i ▸ hne_idx.symm
          rw [h0i] at hxy
          simp only [q, Function.update_self, Function.update_of_ne h1i] at hxy
          exact hx_free (edges e 1) h1i h1 hxy
        · by_cases h1i : edges e 1 = idx
          · rw [h1i] at hxy
            simp only [q, Function.update_self, Function.update_of_ne h0i] at hxy
            exact hx_free (edges e 0) h0i h0 hxy.symm
          · simp only [q, Function.update_of_ne h0i, Function.update_of_ne h1i] at hxy
            exact hmix_ne (edges e 0) (edges e 1) hne_idx hxy
    · -- All 12 faces are coplanar and non-collinear
      intro f
      refine ⟨hcopl_all q f, ?_⟩
      rcases hface_struct f with hfix | ⟨a, b, c, ha, hb, hc, harea⟩ | ⟨a, b, ha, hb, hab, hcard⟩ | hall
      · -- All 5 fixed: same witness as q₁
        rcases (hq₁.2.1 f).2 with ⟨verts, axes, hdet⟩
        refine ⟨verts, axes, ?_⟩
        have hmat : (Matrix.of fun k j => homog (combine isFree base q) ((faces f ∘ verts) k) (axes j)) =
            (Matrix.of fun k j => homog (combine isFree base q₁) ((faces f ∘ verts) k) (axes j)) := by
          ext k j
          simp only [Matrix.of_apply, Function.comp_apply, homog]
          rw [show combine isFree base q (faces f (verts k)) =
              combine isFree base q₁ (faces f (verts k)) by simp [combine, hfix (verts k)]]
        unfold minor at hdet ⊢
        rwa [hmat]
      · -- 3 fixed non-collinear vertices
        refine ⟨![a, b, c], ![0, 1, 2], ?_⟩
        change minor (homog (combine isFree base q)) ![faces f a, faces f b, faces f c] ![0, 1, 2] ≠ 0
        rw [minor3_xy_eq]
        simpa [combine, ha, hb, hc] using harea
      · -- 2 distinct fixed vertices + ≥3 free vertices: pick a free vertex ≠ idx!
        have hface_inj : Function.Injective (faces f) := by
          fin_cases f <;> decide
        have hex_w : ∃ w : Fin 5, isFree (faces f w) = true ∧ faces f w ≠ idx := by
          let Sfree := Finset.univ.filter fun k : Fin 5 => isFree (faces f k) = true
          have hcard2 : 2 ≤ (Sfree.filter fun k => ¬faces f k = idx).card := by
            have hsub : (Sfree.filter fun k => faces f k = idx).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro k1 hk1 k2 hk2
              rw [Finset.mem_filter] at hk1 hk2
              exact hface_inj (hk1.2.trans hk2.2.symm)
            have hsum := Finset.card_filter_add_card_filter_not (s := Sfree)
              (p := fun k => faces f k = idx)
            have hSfree_card : 3 ≤ Sfree.card := hcard
            omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Sfree.filter fun k => ¬faces f k = idx).card)
          rw [Finset.mem_filter, Finset.mem_filter] at hw
          exact ⟨w, hw.1.2, hw.2⟩
        obtain ⟨w, hw_free, hw_ne⟩ := hex_w
        refine ⟨![a, b, w], ![0, 1, 2], ?_⟩
        change minor (homog (combine isFree base q)) ![faces f a, faces f b, faces f w] ![0, 1, 2] ≠ 0
        rw [minor3_xy_eq]
        simp only [combine, ha, hb, hw_free, Bool.false_eq_true, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, q, Function.update_of_ne hw_ne]
        exact hmix_a1 (faces f w) _ (Finset.mem_image.mpr ⟨faces f a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
          _ (Finset.mem_image.mpr ⟨faces f b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩) hab
      · -- All 5 free: pick 3 distinct vertices of `f` all ≠ idx!
        have hface_inj : Function.Injective (faces f) := by
          fin_cases f <;> decide
        let Sgood := Finset.univ.filter fun k : Fin 5 => ¬faces f k = idx
        have hcard3 : 3 ≤ Sgood.card := by
          have hsub : (Finset.univ.filter fun k : Fin 5 => faces f k = idx).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro k1 hk1 k2 hk2
            rw [Finset.mem_filter] at hk1 hk2
            exact hface_inj (hk1.2.trans hk2.2.symm)
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
            (p := fun k => faces f k = idx)
          simp only [Finset.card_univ, Fintype.card_fin] at hsum
          dsimp only [Sgood]
          omega
        obtain ⟨s3, hs3_sub, hs3_card⟩ := Finset.exists_subset_card_eq hcard3
        rw [Finset.card_eq_three] at hs3_card
        rcases hs3_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
        have ha_ne : faces f a ≠ idx := (Finset.mem_filter.mp (hs3_sub (by simp))).2
        have hb_ne : faces f b ≠ idx := (Finset.mem_filter.mp (hs3_sub (by simp))).2
        have hc_ne : faces f c ≠ idx := (Finset.mem_filter.mp (hs3_sub (by simp))).2
        refine ⟨![a, b, c], ![0, 1, 2], ?_⟩
        change minor (homog (combine isFree base q)) ![faces f a, faces f b, faces f c] ![0, 1, 2] ≠ 0
        rw [minor3_xy_eq]
        simp only [combine, hall a, hall b, hall c, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, q, Function.update_of_ne ha_ne, Function.update_of_ne hb_ne,
          Function.update_of_ne hc_ne]
        exact hmix_a3 (faces f a) (faces f b) (faces f c) (hface_inj.ne hab) (hface_inj.ne hac) (hface_inj.ne hbc)
  -- Now prove `JoinedIn valid (combine isFree base (mix 0)) (combine isFree base (mix m))` by induction on m ≤ 20!
  have hmix_join : ∀ m : ℕ, m ≤ 20 →
      JoinedIn valid (combine isFree base g₁) (combine isFree base (mix m)) := by
    intro m hm
    induction m with
    | zero =>
      have : mix 0 = g₁ := by ext i <;> simp [mix]
      rw [this]; exact JoinedIn.refl (hball₁ (by
        rw [Metric.mem_ball, dist_pi_lt_iff hε₁]; exact hg₁_dist))
    | succ m ih =>
      have hprev := ih (by omega)
      let idx : Fin 20 := ⟨m, hm⟩
      have hupd : mix (m + 1) = Function.update (mix m) idx (g₂ idx) := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [mix, idx]
        · rw [Function.update_of_ne hi]
          have hval : i.val ≠ m := by simpa [idx] using Fin.val_ne_of_ne hi
          simp only [mix]
          by_cases hlt : i.val < m
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      have hself : mix m = Function.update (mix m) idx (g₁ idx) := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [mix, idx]
        · rw [Function.update_of_ne hi]
      -- Collect all 19 other points to avoid
      let Sbad : Finset (ℝ × ℝ) :=
        Sfix ∪ ((Finset.univ.filter fun j : Fin 20 => j ≠ idx).image (mix m))
      have hg1_not : g₁ idx ∉ Sbad := by
        rw [Finset.mem_union, not_or]
        refine ⟨hg₁_notS idx, ?_⟩
        rw [Finset.mem_image]; push Not
        intro j hj
        rw [Finset.mem_filter] at hj
        dsimp only [mix]
        split_ifs
        · intro heq; exact hg₂_notS j (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, heq.symm⟩))
        · exact hg₁_ne j idx hj.2
      have hg2_not : g₂ idx ∉ Sbad := by
        rw [Finset.mem_union, not_or]
        refine ⟨fun h => hg₂_notS idx (Finset.mem_union_left _ h), ?_⟩
        rw [Finset.mem_image]; push Not
        intro j hj
        rw [Finset.mem_filter] at hj
        dsimp only [mix]
        split_ifs
        · exact hg₂_ne j idx hj.2
        · intro heq; exact hg₂_notS idx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩))
      -- Pick a midpoint w ∈ ℝ² avoiding Sbad and all lines from g₁ idx and g₂ idx through Sbad!
      let L : Finset (ℝ × ℝ × ℝ) :=
        (Sbad.image fun s => (1, 0, s.1)) ∪
        (Sbad.image fun s => lineOfPoints (g₁ idx) s) ∪
        (Sbad.image fun s => lineOfPoints (g₂ idx) s)
      have hL_valid : ∀ l ∈ L, l.1 ≠ 0 ∨ l.2.1 ≠ 0 := by
        intro l hl
        simp only [L, Finset.mem_union, Finset.mem_image] at hl
        rcases hl with (⟨s, _, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
        · exact Or.inl one_ne_zero
        · exact lineOfPoints_valid (fun h => hg1_not (h ▸ hs))
        · exact lineOfPoints_valid (fun h => hg2_not (h ▸ hs))
      obtain ⟨w, _, hw_avoid⟩ := exists_avoid_finite_lines_in_ball (0, 0) zero_lt_one L hL_valid
      -- Helper: straight segment from `a` to `w` (for `a ∈ {g₁ idx, g₂ idx}`) avoids `Sbad`!
      have hseg_join : ∀ a : ℝ × ℝ, a ∉ Sbad →
          (∀ s ∈ Sbad, (lineOfPoints a s).1 * w.1 + (lineOfPoints a s).2.1 * w.2 ≠ (lineOfPoints a s).2.2) →
          JoinedIn valid (combine isFree base (Function.update (mix m) idx a))
            (combine isFree base (Function.update (mix m) idx w)) := by
        intro a ha_not ha_lines
        let pathPt (t : ℝ) : ℝ × ℝ := ((1 - t) * a.1 + t * w.1, (1 - t) * a.2 + t * w.2)
        have hcont : Continuous (fun t : unitInterval =>
            combine isFree base (Function.update (mix m) idx (pathPt t))) := by
          refine (combine_continuous isFree base).comp ?_
          apply continuous_pi; intro i
          by_cases hi : i = idx
          · subst hi; simp only [Function.update_self]
            exact (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)).prodMk
              (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const))
          · simp only [Function.update_of_ne hi]; exact continuous_const
        refine ⟨⟨⟨fun t => combine isFree base (Function.update (mix m) idx (pathPt t)), hcont⟩, ?_, ?_⟩, ?_⟩
        · ext i; by_cases hi : i = idx <;> simp [hi, pathPt]
        · ext i; by_cases hi : i = idx <;> simp [hi, pathPt]
        · intro t
          have hpt_not : ∀ s ∈ Sbad, pathPt t ≠ s := by
            intro s hs heq
            by_cases ht0 : (t : ℝ) = 0
            · apply ha_not
              have : a = s := by
                ext <;> [have h := congrArg Prod.fst heq; have h := congrArg Prod.snd heq] <;>
                  simpa [pathPt, ht0] using h
              rwa [this]
            · apply ha_lines s hs
              have hx := congrArg Prod.fst heq
              have hy := congrArg Prod.snd heq
              simp only [pathPt] at hx hy
              have hcol : (t : ℝ) * ((lineOfPoints a s).1 * w.1 + (lineOfPoints a s).2.1 * w.2 -
                  (lineOfPoints a s).2.2) = 0 := by
                simp only [lineOfPoints]
                linear_combination (s.2 - a.2) * hx + (a.1 - s.1) * hy
              have := (mul_eq_zero.mp hcol).resolve_left ht0
              linarith
          exact hmix_valid m idx (pathPt t)
            (fun j _ hj => hpt_not _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)))
            (fun j hj _ => hpt_not _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)))
      have hstep1 : JoinedIn valid (combine isFree base (mix m))
          (combine isFree base (Function.update (mix m) idx w)) := by
        nth_rw 1 [hself]
        exact hseg_join (g₁ idx) hg1_not fun s hs =>
          hw_avoid _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)))
      have hstep2 : JoinedIn valid (combine isFree base (mix (m + 1)))
          (combine isFree base (Function.update (mix m) idx w)) := by
        rw [hupd]
        exact hseg_join (g₂ idx) hg2_not fun s hs =>
          hw_avoid _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
      exact hprev.trans (hstep1.trans hstep2.symm)
  have hmix20 : mix 20 = g₂ := by ext i <;> simp [mix, i.isLt]
  have hj12 : JoinedIn valid (combine isFree base g₁) (combine isFree base g₂) := by
    rw [← hmix20]; exact hmix_join 20 le_rfl
  exact hj1.trans (hj12.trans hj2.symm)

-- ============================================================================
-- Section 4: Explicit bottom tent `B*`, vertical peak lifts, and final chain
-- ============================================================================

private def isBotNat : ℕ → Bool
  | 7 | 11 | 15 | 19 | 3 | 18 | 5 | 14 | 6 | 10 => true
  | _ => false

private def isBot (i : Fin 20) : Bool := isBotNat i.val

private def isTop (i : Fin 20) : Bool := !isBot i

private def botStarXYNat : ℕ → ℝ × ℝ
  | 11 => (20, 20)
  | 15 => (23, 20)
  | 19 => (20, 23)
  | 7 => (21, 21)
  | 3 => (20, 21)
  | 18 => (20, 22)
  | 5 => (21, 22)
  | 14 => (22, 21)
  | 10 => (21, 20)
  | 6 => (22, 20)
  | _ => (0, 0)

private def botStarXY (i : Fin 20) : ℝ × ℝ := botStarXYNat i.val

private def botStarConfig (z7 : ℝ) : Configuration :=
  fun i => if i = 7 then ![21, 21, z7] else ![(botStarXY i).1, (botStarXY i).2, 0]

private def hybridConfigNat (g z0 z7 : ℝ) : ℕ → Fin 3 → ℝ
  | 0 => ![0, 0, z0]
  | 7 => ![21, 21, z7]
  | 11 => ![20, 20, 0]
  | 15 => ![23, 20, 0]
  | 19 => ![20, 23, 0]
  | 3 => ![20, 21, 0]
  | 18 => ![20, 22, 0]
  | 5 => ![21, 22, 0]
  | 14 => ![22, 21, 0]
  | 10 => ![21, 20, 0]
  | 6 => ![22, 20, 0]
  | n => tentNat g n

private def hybridConfig (g z0 z7 : ℝ) : Configuration :=
  fun i =>
    if i = 0 then ![0, 0, z0]
    else if isBot i then botStarConfig z7 i
    else tent g i

private lemma hybridConfig_eq_nat (g z0 z7 : ℝ) (i : Fin 20) :
    hybridConfig g z0 z7 i = hybridConfigNat g z0 z7 i.val := by
  fin_cases i <;> rfl

private lemma hybridConfig_edges {g : ℝ} (hg : g ^ 2 = g + 1) (z0 z7 : ℝ) :
    ∀ e : Fin 30, hybridConfig g z0 z7 (edges e 0) ≠ hybridConfig g z0 z7 (edges e 1) := by
  intro e heq
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  rw [hybridConfig_eq_nat, hybridConfig_eq_nat, (edges_val_eq e).1, (edges_val_eq e).2] at hx hy
  fin_cases e <;>
  · dsimp only [edgeIdx, hybridConfigNat, tentNat] at hx hy
    simp only [cons3_0, cons3_1] at hx hy
    first | nlinarith only [hx, hg] | nlinarith only [hy, hg]

private lemma hybridConfig_faces_copl {g : ℝ} (hg : g ^ 2 = g + 1) (z0 z7 : ℝ) :
    ∀ (f : Fin 12) (skip : Fin 5),
      minor (homog (hybridConfig g z0 z7)) (faces f ∘ skip.succAbove) id = 0 := by
  intro f
  fin_cases f
  · exact minor_face_eq_zero_of_plane (-3 * z0) (-z0) ((4 - 3 * g) * z0) 3
      (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;>
        simp [faces_eq_faceVal, faceVal, hybridConfig, isBot, isBotNat, tent, tentNat] <;> first | ring1 | (ring_nf; simp only [hg]; ring)
  · exact minor_face_eq_zero_of_plane (-3 * z0) ((5 - 3 * g) * z0) z0 3
      (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;>
        simp [faces_eq_faceVal, faceVal, hybridConfig, isBot, isBotNat, tent, tentNat] <;> first | ring1 | (ring_nf; simp only [hg]; ring)
  · exact minor_face_eq_zero_of_plane (-3 * z0) ((-4 + 3 * g) * z0) ((-5 + 3 * g) * z0) 3
      (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;>
        simp [faces_eq_faceVal, faceVal, hybridConfig, isBot, isBotNat, tent, tentNat] <;> first | ring1 | (ring_nf; simp only [hg]; ring)
  · exact minor_face_eq_zero_of_z_zero fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat, tent, tentNat]
  · exact minor_face_eq_zero_of_z_zero fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat, tent, tentNat]
  · exact minor_face_eq_zero_of_z_zero fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat, tent, tentNat]
  · exact minor_face_eq_zero_of_z_zero fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat, tent, tentNat]
  · -- F7 = [3, 11, 7, 19, 18]: plane (x - 20) * z7 - z = 0
    exact minor_face_eq_zero_of_plane (-20 * z7) z7 0 (-1) (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;>
        simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat] <;> ring
  · exact minor_face_eq_zero_of_z_zero fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat, tent, tentNat]
  · exact minor_face_eq_zero_of_z_zero fun k => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat, tent, tentNat]
  · -- F10 = [5, 14, 15, 7, 19]: plane (43 - x - y) * z7 - z = 0
    exact minor_face_eq_zero_of_plane (43 * z7) (-z7) (-z7) (-1) (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;>
        simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat] <;> ring
  · -- F11 = [6, 10, 11, 7, 15]: plane (y - 20) * z7 - z = 0
    exact minor_face_eq_zero_of_plane (-20 * z7) 0 z7 (-1) (Or.inr (Or.inr (Or.inr (by norm_num))))
      fun k => by fin_cases k <;>
        simp [faces_eq_faceVal, faceVal, hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat] <;> ring

private lemma hybridConfig_faces_noncol {g : ℝ} (hg : g ^ 2 = g + 1) (z0 z7 : ℝ) :
    ∀ f : Fin 12, ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
      minor (homog (hybridConfig g z0 z7)) (faces f ∘ verts) axes ≠ 0 := by
  intro f
  fin_cases f
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨4, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]
    intro h0; nlinarith only [h0, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]
    intro h0; ring_nf at h0; simp only [hg] at h0; nlinarith only [h0, hg]
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨0, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]
    intro h0; ring_nf at h0; simp only [hg] at h0; nlinarith only [h0, hg]
  · refine ⟨![2, 3, 4], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨5, by decide⟩ ⟨19, by decide⟩ ⟨18, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]; norm_num
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨1, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]
    intro h0; ring_nf at h0; simp only [hg] at h0; nlinarith only [h0, hg]
  · refine ⟨![0, 3, 4], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨2, by decide⟩ ⟨17, by decide⟩ ⟨16, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]
    intro h0; ring_nf at h0; simp only [hg] at h0; nlinarith only [h0, hg]
  · refine ⟨![1, 2, 3], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨10, by decide⟩ ⟨11, by decide⟩ ⟨3, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]; norm_num
  · refine ⟨![1, 2, 3], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨11, by decide⟩ ⟨7, by decide⟩ ⟨19, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]; norm_num
  · refine ⟨![0, 1, 2], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨4, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]
    intro h0; ring_nf at h0; simp only [hg] at h0; nlinarith only [h0, hg]
  · refine ⟨![1, 2, 3], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨14, by decide⟩ ⟨15, by decide⟩ ⟨6, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]; norm_num
  · refine ⟨![2, 3, 4], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨15, by decide⟩ ⟨7, by decide⟩ ⟨19, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]; norm_num
  · refine ⟨![2, 3, 4], ![0, 1, 2], ?_⟩
    rw [minor3_comp_xy _ _ _ ⟨11, by decide⟩ ⟨7, by decide⟩ ⟨15, by decide⟩ (by ext k; fin_cases k <;> rfl)]
    simp only [hybridConfig_eq_nat]; dsimp only [hybridConfigNat, tentNat, area2D]; simp only [cons3_0, cons3_1]; norm_num

private lemma hybridConfig_valid {g : ℝ} (hg : g ^ 2 = g + 1) {z0 z7 : ℝ}
    (h3d : z0 ≠ 0 ∨ z7 ≠ 0) : hybridConfig g z0 z7 ∈ valid := by
  refine ⟨hybridConfig_edges hg z0 z7,
    fun f => ⟨hybridConfig_faces_copl hg z0 z7 f, hybridConfig_faces_noncol hg z0 z7 f⟩, ?_⟩
  rcases h3d with hz0 | hz7
  · refine ⟨![0, 11, 15, 19], ?_⟩
    rw [minor4_z_lift_eq _ 0 11 15 19 (by simp [hybridConfig, botStarConfig, isBot, isBotNat])
      (by simp [hybridConfig, botStarConfig, isBot, isBotNat]) (by simp [hybridConfig, botStarConfig, isBot, isBotNat])]
    simp [hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat, area2D]
    exact ⟨hz0, by norm_num⟩
  · refine ⟨![7, 11, 15, 19], ?_⟩
    rw [minor4_z_lift_eq _ 7 11 15 19 (by simp [hybridConfig, botStarConfig, isBot, isBotNat])
      (by simp [hybridConfig, botStarConfig, isBot, isBotNat]) (by simp [hybridConfig, botStarConfig, isBot, isBotNat])]
    simp [hybridConfig, botStarConfig, botStarXY, botStarXYNat, isBot, isBotNat, area2D]
    exact ⟨hz7, by norm_num⟩

private lemma joined_tent_to_hybrid {g : ℝ} (hg : g ^ 2 = g + 1) :
    JoinedIn valid (tent g) (hybridConfig g 1 0) := by
  have hnz : ∀ (a b : ℝ), a ^ 2 + a * b - b ^ 2 ≠ 0 → a + b * g ≠ 0 :=
    fun a b h => linear_golden_ne_zero hg h
  let q1 : Fin 20 → ℝ × ℝ := fun i => (tent g i 0, tent g i 1)
  have heq1 : combine isBot (tent g) q1 = tent g := by
    ext i k
    dsimp only [combine, q1]
    split_ifs with hb
    · fin_cases k
      · rfl
      · rfl
      · change (0 : ℝ) = tent g i 2
        fin_cases i <;> simp_all [isBot, isBotNat, tent, tentNat]
    · rfl
  have heq2 : combine isBot (tent g) botStarXY = hybridConfig g 1 0 := by
    ext i k
    dsimp only [combine, hybridConfig, botStarConfig]
    by_cases h0 : i = 0
    · subst h0; rfl
    · rw [if_neg h0]
      by_cases hb : isBot i = true
      · rw [if_pos hb, if_pos hb]
        by_cases h7 : i = 7
        · subst h7; rfl
        · rw [if_neg h7]
      · rw [if_neg hb, if_neg hb]
  rw [← heq1, ← heq2]
  refine joined_validFree isBot (tent g) ?_ ?_ ?_ q1 botStarXY
    (heq1.symm ▸ tent_valid hg) (heq2.symm ▸ hybridConfig_valid hg (Or.inl one_ne_zero))
  · intro f
    fin_cases f
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    all_goals
      exact Or.inr fun k _ => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, tent, tentNat]
  · intro f
    fin_cases f
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · -- F3: 2 fixed [1, 9], 3 free
      refine Or.inr (Or.inr (Or.inl ⟨0, 1, by decide, by decide, ?_, by decide⟩))
      intro h; have hx := congrArg Prod.fst h
      simp [faces_eq_faceVal, faceVal, tent, tentNat] at hx
      exact hnz 0 (3 / 2) (by norm_num) (by linarith)
    · -- F4: 3 fixed [1, 12, 13]
      refine Or.inr (Or.inl ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩)
      simp [faces_eq_faceVal, faceVal, tent, tentNat, area2D]
      intro h0; ring_nf at h0; simp only [hg] at h0; linarith
    · -- F5: 3 fixed [2, 17, 16]
      refine Or.inr (Or.inl ⟨0, 3, 4, by decide, by decide, by decide, ?_⟩)
      simp [faces_eq_faceVal, faceVal, tent, tentNat, area2D]
      intro h0; ring_nf at h0; simp only [hg] at h0; linarith
    · -- F6: 2 fixed [2, 13], 3 free
      refine Or.inr (Or.inr (Or.inl ⟨0, 4, by decide, by decide, ?_, by decide⟩))
      intro h; have hx := congrArg Prod.fst h
      simp [faces_eq_faceVal, faceVal, tent, tentNat] at hx
      exact hnz (9 / 2) (-3) (by norm_num) (by linarith)
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · -- F8: 3 fixed [4, 8, 9]
      refine Or.inr (Or.inl ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩)
      simp [faces_eq_faceVal, faceVal, tent, tentNat, area2D]
      intro h0; ring_nf at h0; simp only [hg] at h0; linarith
    · -- F9: 2 fixed [4, 17], 3 free
      refine Or.inr (Or.inr (Or.inl ⟨0, 4, by decide, by decide, ?_, by decide⟩))
      intro h; have hx := congrArg Prod.fst h
      simp [faces_eq_faceVal, faceVal, tent, tentNat] at hx
      exact hnz (-9 / 2) (3 / 2) (by norm_num) (by linarith)
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
  · refine ⟨![0, 8, 12, 16], by decide, ?_⟩
    rw [minor4_z_lift_eq _ 0 8 12 16 (by simp [tent, tentNat]) (by simp [tent, tentNat]) (by simp [tent, tentNat])]
    simp [tent, tentNat, area2D]
    intro h0; ring_nf at h0; simp only [hg] at h0
    exact hnz 27 (81 / 2) (by norm_num) (by linarith)

private lemma joined_hybrid_lift {g : ℝ} (hg : g ^ 2 = g + 1) :
    JoinedIn valid (hybridConfig g 1 0) (hybridConfig g 0 (-1)) := by
  have hcont7 : Continuous (fun t : unitInterval => hybridConfig g 1 (-(t : ℝ))) := by
    apply continuous_pi; intro i; apply continuous_pi; intro k
    by_cases hi : i = 7
    · subst hi
      fin_cases k
      · exact continuous_const
      · exact continuous_const
      · exact continuous_subtype_val.neg
    · simp only [hybridConfig, botStarConfig, hi, ↓reduceIte]; exact continuous_const
  have h1 : JoinedIn valid (hybridConfig g 1 0) (hybridConfig g 1 (-1)) :=
    ⟨⟨⟨fun t => hybridConfig g 1 (-(t : ℝ)), hcont7⟩, by simp, by simp⟩,
      fun t => hybridConfig_valid hg (Or.inl one_ne_zero)⟩
  have hcont0 : Continuous (fun t : unitInterval => hybridConfig g (1 - (t : ℝ)) (-1)) := by
    apply continuous_pi; intro i; apply continuous_pi; intro k
    by_cases hi : i = 0
    · subst hi
      fin_cases k
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const.sub continuous_subtype_val
    · simp only [hybridConfig, hi, ↓reduceIte]; exact continuous_const
  have h2 : JoinedIn valid (hybridConfig g 1 (-1)) (hybridConfig g 0 (-1)) :=
    ⟨⟨⟨fun t => hybridConfig g (1 - (t : ℝ)) (-1), hcont0⟩, by simp, by simp⟩,
      fun t => hybridConfig_valid hg (Or.inr (by norm_num))⟩
  exact h1.trans h2

private lemma joined_hybrid_swap :
    JoinedIn valid (hybridConfig golden 0 (-1)) (hybridConfig (1 - golden) 0 (-1)) := by
  let q1 : Fin 20 → ℝ × ℝ := fun i => (tent golden i 0, tent golden i 1)
  let q2 : Fin 20 → ℝ × ℝ := fun i => (tent (1 - golden) i 0, tent (1 - golden) i 1)
  have hcomb_eq : ∀ g : ℝ,
      combine isTop (botStarConfig (-1)) (fun i => (tent g i 0, tent g i 1)) =
        hybridConfig g 0 (-1) := fun g => by
    ext i k
    dsimp only [combine, isTop, hybridConfig]
    by_cases h0 : i = 0
    · subst h0; fin_cases k <;> rfl
    · rw [if_neg h0]
      by_cases hb : isBot i = true
      · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · have hbf : isBot i = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        fin_cases k
        · rfl
        · rfl
        · change (0 : ℝ) = tent g i 2
          fin_cases i <;> simp_all [isBot, isBotNat, tent, tentNat]
  have heq1 : combine isTop (botStarConfig (-1)) q1 = hybridConfig golden 0 (-1) := hcomb_eq golden
  have heq2 : combine isTop (botStarConfig (-1)) q2 = hybridConfig (1 - golden) 0 (-1) := hcomb_eq (1 - golden)
  rw [← heq1, ← heq2]
  refine joined_validFree isTop (botStarConfig (-1)) ?_ ?_ ?_ q1 q2
    (heq1.symm ▸ hybridConfig_valid golden_sq (Or.inr (by norm_num)))
    (heq2.symm ▸ hybridConfig_valid conj_golden_sq (Or.inr (by norm_num)))
  · intro f
    fin_cases f
    · exact Or.inr fun k hk => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, isTop, isBot, isBotNat] at hk
    · exact Or.inr fun k hk => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, isTop, isBot, isBotNat] at hk
    · exact Or.inr fun k hk => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, isTop, isBot, isBotNat] at hk
    · exact Or.inr fun k _ => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, botStarConfig]
    · exact Or.inr fun k _ => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, botStarConfig]
    · exact Or.inr fun k _ => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, botStarConfig]
    · exact Or.inr fun k _ => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, botStarConfig]
    · exact Or.inl (by decide)
    · exact Or.inr fun k _ => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, botStarConfig]
    · exact Or.inr fun k _ => by fin_cases k <;> simp [faces_eq_faceVal, faceVal, botStarConfig]
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · intro f
    fin_cases f
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · -- F3: 3 fixed [5, 19, 18]
      refine Or.inr (Or.inl ⟨2, 3, 4, by decide, by decide, by decide, ?_⟩)
      simp [faces_eq_faceVal, faceVal, botStarConfig, botStarXY, botStarXYNat, area2D]; norm_num
    · -- F4: 2 fixed [3, 18], 3 free
      refine Or.inr (Or.inr (Or.inl ⟨3, 4, by decide, by decide, ?_, by decide⟩))
      simp [faces_eq_faceVal, faceVal, botStarConfig, botStarXY, botStarXYNat]
    · -- F5: 2 fixed [10, 6], 3 free
      refine Or.inr (Or.inr (Or.inl ⟨1, 2, by decide, by decide, ?_, by decide⟩))
      simp [faces_eq_faceVal, faceVal, botStarConfig, botStarXY, botStarXYNat]
    · -- F6: 3 fixed [10, 11, 3]
      refine Or.inr (Or.inl ⟨1, 2, 3, by decide, by decide, by decide, ?_⟩)
      simp [faces_eq_faceVal, faceVal, botStarConfig, botStarXY, botStarXYNat, area2D]; norm_num
    · exact Or.inl (by decide)
    · -- F8: 2 fixed [5, 14], 3 free
      refine Or.inr (Or.inr (Or.inl ⟨3, 4, by decide, by decide, ?_, by decide⟩))
      simp [faces_eq_faceVal, faceVal, botStarConfig, botStarXY, botStarXYNat]
    · -- F9: 3 fixed [14, 15, 6]
      refine Or.inr (Or.inl ⟨1, 2, 3, by decide, by decide, by decide, ?_⟩)
      simp [faces_eq_faceVal, faceVal, botStarConfig, botStarXY, botStarXYNat, area2D]; norm_num
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · refine ⟨![7, 11, 15, 19], by decide, ?_⟩
    rw [minor4_z_lift_eq _ 7 11 15 19 (by simp [botStarConfig]) (by simp [botStarConfig]) (by simp [botStarConfig])]
    simp [botStarConfig, botStarXY, botStarXYNat, area2D]
    norm_num

theorem solution : JoinedIn valid (endpoint golden) (endpoint (1 - golden)) :=
  (joined_endpoint_tent golden_sq).trans <|
  (joined_tent_to_hybrid golden_sq).trans <|
  (joined_hybrid_lift golden_sq).trans <|
  joined_hybrid_swap.trans <|
  (joined_hybrid_lift conj_golden_sq).symm.trans <|
  (joined_tent_to_hybrid conj_golden_sq).symm.trans <|
  (joined_endpoint_tent conj_golden_sq).symm

end

end OMA.P_mo_402907

theorem OMA.solution : type_of% @OMA.S_mo_402907.main := OMA.P_mo_402907.solution
