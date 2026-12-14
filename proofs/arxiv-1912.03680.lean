import OMAStatements.S_arxiv_1912_03680

/-!
# Disproof of arXiv:1912.03680 Conjecture 4.1 (Sextet Polynomial Log-Concavity)

We disprove Conjecture 4.1 of Li–Liu–Wang (*Analytic properties of sextet polynomials of
hexagonal systems*) by constructing an explicit 3-fold rotationally symmetric, 52-hexagon
all-kinked catacondensed hexagonal system `H₅₂`: a central hexagon at `(0, 0)` joined in
directions `0, 2, 4` to three 120°-rotated copies of a 17-hexagon kinked binary tree `arm`.

1. Because every pair of hexagons in `H₅₂` shares corners iff they are adjacent in the 52-node
   dual tree `T`, incremental leaf addition gives `|verts H₅₂| = 4 * 52 + 2 = 210` and
   `|dedges H₅₂| = 10 * 52 + 2 = 522`, establishing `IsHexagonalSystem H₅₂`.
2. By structural induction on the kinked binary tree, a subset `S ⊆ H₅₂` is a resonant pattern
   (`IsResonant H₅₂ S`) iff `S` is an independent set of `T` (no two hexagons share a corner).
3. Exact tree DP computes the independent-set polynomial `P₅₂ = P₀³ + x · B₀³`, yielding
   `s H₅₂ 25 = 70806`, `s H₅₂ 26 = 261`, `s H₅₂ 27 = 1`, which violates log-concavity:
   `70806 * 1 > 261 ^ 2 = 68121`.
-/

namespace OMA.P_arxiv_1912_03680

open OMA.S_arxiv_1912_03680

-- ============================================================================
-- Section 1: Hexagonal lattice geometry
-- ============================================================================

private def dirVec (d : Fin 6) : ℤ × ℤ :=
  match d.val with
  | 0 => (2, -1)
  | 1 => (1, 1)
  | 2 => (-1, 2)
  | 3 => (-2, 1)
  | 4 => (-1, -1)
  | _ => (1, -2)

private def sharedPair (c : ℤ × ℤ) (d : Fin 6) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match d.val with
  | 0 => (c + (1, 0), c + (1, -1))
  | 1 => (c + (1, 0), c + (0, 1))
  | 2 => (c + (0, 1), c + (-1, 1))
  | 3 => (c + (-1, 1), c + (-1, 0))
  | 4 => (c + (-1, 0), c + (0, -1))
  | _ => (c + (0, -1), c + (1, -1))

private def sharedCorners (c : ℤ × ℤ) (d : Fin 6) : Finset (ℤ × ℤ) :=
  {(sharedPair c d).1, (sharedPair c d).2}

private def hexDedges (c : ℤ × ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (corners c ×ˢ corners c).filter fun p => p.2 - p.1 ∈ unitVec

private lemma dedges_eq_biUnion (H : Finset (ℤ × ℤ)) :
    dedges H = H.biUnion hexDedges := rfl

private lemma dirVec_mem_cellDir (d : Fin 6) : dirVec d ∈ cellDir := by
  fin_cases d <;> decide

private lemma neg_mem_cellDir {v : ℤ × ℤ} (hv : v ∈ cellDir) : -v ∈ cellDir := by
  simp only [cellDir, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma mem_corners_iff (c v : ℤ × ℤ) : v ∈ corners c ↔ v - c ∈ unitVec := by
  simp only [corners, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨v - c, h, by simp⟩

private lemma corners_card (c : ℤ × ℤ) : (corners c).card = 6 := by
  rw [corners, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  decide

private lemma sub_zero_pair (x : ℤ × ℤ) : x - (0, 0) = x := by ext <;> simp
private lemma zero_pair_add (x : ℤ × ℤ) : (0, 0) + x = x := by ext <;> simp

private lemma mem_hexDedges_iff (c : ℤ × ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    p ∈ hexDedges c ↔ (p.1 - c, p.2 - c) ∈ hexDedges (0, 0) := by
  simp only [hexDedges, Finset.mem_filter, Finset.mem_product, mem_corners_iff, sub_zero_pair]
  have hsub : (p.2 - c) - (p.1 - c) = p.2 - p.1 := by ext <;> simp
  rw [hsub]

private lemma hexDedges_card (c : ℤ × ℤ) : (hexDedges c).card = 12 := by
  have heq : hexDedges c = (hexDedges (0, 0)).image fun p => (c + p.1, c + p.2) := by
    ext ⟨a, b⟩
    rw [mem_hexDedges_iff, Finset.mem_image]
    constructor
    · intro h; exact ⟨(a - c, b - c), h, by ext <;> simp⟩
    · rintro ⟨⟨x, y⟩, hxy, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simpa using hxy
  rw [heq, Finset.card_image_of_injective]
  · decide
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (add_left_cancel h1) (add_left_cancel h2)

private lemma sharedPair_mem_hexDedges (c : ℤ × ℤ) (d : Fin 6) :
    sharedPair c d ∈ hexDedges c := by
  rw [mem_hexDedges_iff]
  fin_cases d <;>
  · simp only [sharedPair, add_sub_cancel_left]
    decide

private lemma sharedCorners_card (c : ℤ × ℤ) (d : Fin 6) :
    (sharedCorners c d).card = 2 := by
  rw [sharedCorners, Finset.card_pair]
  intro h
  have h0 : (sharedPair c d).1 - c = (sharedPair c d).2 - c := by rw [h]
  fin_cases d <;> simp [sharedPair] at h0

private lemma corners_inter_adj (c : ℤ × ℤ) (d : Fin 6) :
    corners c ∩ corners (c + dirVec d) = sharedCorners c d := by
  ext v
  simp only [Finset.mem_inter, mem_corners_iff, sharedCorners, Finset.mem_insert,
    Finset.mem_singleton]
  have hshift : v - (c + dirVec d) = (v - c) - dirVec d := by ext <;> simp <;> ring
  rw [hshift]
  have h1 : ∀ u : ℤ × ℤ, (u ∈ unitVec ∧ u - dirVec d ∈ unitVec) ↔
      (u = (sharedPair (0, 0) d).1 ∨ u = (sharedPair (0, 0) d).2) := by
    intro u
    constructor
    · rintro ⟨hu, hud⟩
      simp only [unitVec, Finset.mem_insert, Finset.mem_singleton] at hu
      fin_cases d <;>
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dirVec, sharedPair, unitVec] at hud ⊢
    · rintro (rfl | rfl) <;> fin_cases d <;> decide
  have h2 := h1 (v - c)
  have hsp1 : v = (sharedPair c d).1 ↔ v - c = (sharedPair (0, 0) d).1 := by
    fin_cases d <;> simp [sharedPair, Prod.ext_iff] <;> omega
  have hsp2 : v = (sharedPair c d).2 ↔ v - c = (sharedPair (0, 0) d).2 := by
    fin_cases d <;> simp [sharedPair, Prod.ext_iff] <;> omega
  rw [hsp1, hsp2]
  exact h2

private lemma hexDedges_inter_adj_card (c : ℤ × ℤ) (d : Fin 6) :
    (hexDedges c ∩ hexDedges (c + dirVec d)).card = 2 := by
  have heq : hexDedges c ∩ hexDedges (c + dirVec d) =
      (hexDedges (0, 0) ∩ hexDedges (dirVec d)).image fun p => (c + p.1, c + p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, Finset.mem_image]
    rw [mem_hexDedges_iff c, mem_hexDedges_iff (c + dirVec d)]
    have hs1 : a - (c + dirVec d) = (a - c) - dirVec d := by ext <;> simp <;> ring
    have hs2 : b - (c + dirVec d) = (b - c) - dirVec d := by ext <;> simp <;> ring
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(a - c, b - c), ⟨h1, ?_⟩, by ext <;> simp⟩
      rw [mem_hexDedges_iff]
      simpa [hs1, hs2] using h2
    · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [mem_hexDedges_iff] at h2
      refine ⟨by simpa using h1, ?_⟩
      simpa [hs1, hs2] using h2
  rw [heq, Finset.card_image_of_injective]
  · fin_cases d <;> decide
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (add_left_cancel h1) (add_left_cancel h2)

private lemma sharedCorners_opp (c : ℤ × ℤ) (d : Fin 6) :
    sharedCorners (c + dirVec d) (d + 3) = sharedCorners c d := by
  ext v
  simp only [sharedCorners, Finset.mem_insert, Finset.mem_singleton]
  fin_cases d <;> simp [dirVec, sharedPair, Prod.ext_iff] <;> omega

private lemma corners_partition_dir (c : ℤ × ℤ) (d : Fin 6) :
    corners c = sharedCorners c (d + 3) ∪ sharedCorners c (d + 1) ∪ sharedCorners c (d + 5) ∧
    Disjoint (sharedCorners c (d + 3)) (sharedCorners c (d + 1)) ∧
    Disjoint (sharedCorners c (d + 3)) (sharedCorners c (d + 5)) ∧
    Disjoint (sharedCorners c (d + 1)) (sharedCorners c (d + 5)) := by
  have hmem : ∀ v, v ∈ corners c ↔
      v ∈ sharedCorners c (d + 3) ∪ sharedCorners c (d + 1) ∪ sharedCorners c (d + 5) := by
    intro v
    simp only [mem_corners_iff, Finset.mem_union, sharedCorners, Finset.mem_insert,
      Finset.mem_singleton, unitVec]
    fin_cases d <;> simp [sharedPair, Prod.ext_iff] <;> omega
  refine ⟨Finset.ext hmem, ?_, ?_, ?_⟩ <;>
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [sharedCorners, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    fin_cases d <;> simp [sharedPair, Prod.ext_iff] at h1 h2 <;> omega

private lemma corners_partition_root :
    corners (0, 0) = sharedCorners (0, 0) 0 ∪ sharedCorners (0, 0) 2 ∪ sharedCorners (0, 0) 4 ∧
    Disjoint (sharedCorners (0, 0) 0) (sharedCorners (0, 0) 2) ∧
    Disjoint (sharedCorners (0, 0) 0) (sharedCorners (0, 0) 4) ∧
    Disjoint (sharedCorners (0, 0) 2) (sharedCorners (0, 0) 4) := by
  decide

private lemma corners_disjoint_iff {c₁ c₂ : ℤ × ℤ}
    (hc₁ : (3 : ℤ) ∣ c₁.1 - c₁.2) (hc₂ : (3 : ℤ) ∣ c₂.1 - c₂.2) :
    Disjoint (corners c₁) (corners c₂) ↔ c₁ ≠ c₂ ∧ c₂ - c₁ ∉ cellDir := by
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hdisj (mem_corners_iff c₁ (c₁ + (1, 0)) |>.mpr (by rw [add_sub_cancel_left]; decide))
        (mem_corners_iff c₁ (c₁ + (1, 0)) |>.mpr (by rw [add_sub_cancel_left]; decide))
    · intro hmem
      have hex : ∃ d : Fin 6, c₂ = c₁ + dirVec d := by
        simp only [cellDir, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h
        · exact ⟨0, by dsimp only [dirVec]; rw [← h]; ext <;> simp⟩
        · exact ⟨1, by dsimp only [dirVec]; rw [← h]; ext <;> simp⟩
        · exact ⟨2, by dsimp only [dirVec]; rw [← h]; ext <;> simp⟩
        · exact ⟨3, by dsimp only [dirVec]; rw [← h]; ext <;> simp⟩
        · exact ⟨4, by dsimp only [dirVec]; rw [← h]; ext <;> simp⟩
        · exact ⟨5, by dsimp only [dirVec]; rw [← h]; ext <;> simp⟩
      rcases hex with ⟨d, rfl⟩
      have hne : (corners c₁ ∩ corners (c₁ + dirVec d)).Nonempty := by
        rw [corners_inter_adj]
        exact ⟨(sharedPair c₁ d).1, Finset.mem_insert_self _ _⟩
      rcases hne with ⟨v, hv⟩
      rw [Finset.mem_inter] at hv
      exact hdisj hv.1 hv.2
  · rintro ⟨hne, hnot⟩ v hv₁ hv₂
    rw [mem_corners_iff] at hv₁ hv₂
    have hdiff : c₂ - c₁ = (v - c₁) - (v - c₂) := by ext <;> simp
    have hdiv : (3 : ℤ) ∣ (c₂ - c₁).1 - (c₂ - c₁).2 := by
      rcases hc₁ with ⟨k₁, hk₁⟩
      rcases hc₂ with ⟨k₂, hk₂⟩
      exact ⟨k₂ - k₁, by simp only [Prod.fst_sub, Prod.snd_sub]; linarith⟩
    rw [hdiff] at hdiv hnot
    have hne' : (v - c₁) - (v - c₂) ≠ 0 := by
      rw [← hdiff]; exact sub_ne_zero.mpr hne.symm
    simp only [unitVec, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hv₂ with h2 | h2 | h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at hdiv hnot hne' <;>
      simp [cellDir, Prod.zero_eq_mk] at hdiv hnot hne'

private lemma hexDedges_disjoint_of_corners_disjoint {c₁ c₂ : ℤ × ℤ}
    (h : Disjoint (corners c₁) (corners c₂)) :
    Disjoint (hexDedges c₁) (hexDedges c₂) := by
  rw [Finset.disjoint_left] at h ⊢
  intro p hp₁ hp₂
  simp only [hexDedges, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  exact h hp₁.1.1 hp₂.1.1

-- ============================================================================
-- Section 2: Perfect matching helpers
-- ============================================================================

private def IsPM (H V : Finset (ℤ × ℤ)) (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
  M ⊆ dedges H ∧ (∀ e ∈ M, e.1 ∈ V ∧ e.2 ∈ V) ∧
    ∀ v ∈ V, ∃! e, e ∈ M ∧ (e.1 = v ∨ e.2 = v)

private lemma isPM_empty (H : Finset (ℤ × ℤ)) : IsPM H ∅ ∅ :=
  ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _)⟩

private lemma isPM_mono {H₁ H₂ V : Finset (ℤ × ℤ)} {M : Finset ((ℤ × ℤ) × (ℤ × ℤ))}
    (hsub : H₁ ⊆ H₂) (hpm : IsPM H₁ V M) : IsPM H₂ V M :=
  ⟨hpm.1.trans (Finset.biUnion_subset_biUnion_of_subset_left _ hsub), hpm.2.1, hpm.2.2⟩

private lemma isPM_sharedEdge {H : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ H) (d : Fin 6) :
    IsPM H (sharedCorners c d) {sharedPair c d} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.singleton_subset_iff, dedges_eq_biUnion, Finset.mem_biUnion]
    exact ⟨c, hc, sharedPair_mem_hexDedges c d⟩
  · intro e he
    rw [Finset.mem_singleton] at he; subst he
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  · intro v hv
    refine ⟨sharedPair c d, ⟨Finset.mem_singleton_self _, ?_⟩, fun e he => ?_⟩
    · simp only [sharedCorners, Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv.imp Eq.symm Eq.symm
    · exact Finset.mem_singleton.mp he.1

private lemma isPM_union {H V₁ V₂ : Finset (ℤ × ℤ)} {M₁ M₂ : Finset ((ℤ × ℤ) × (ℤ × ℤ))}
    (hdisj : Disjoint V₁ V₂) (h1 : IsPM H V₁ M₁) (h2 : IsPM H V₂ M₂) :
    IsPM H (V₁ ∪ V₂) (M₁ ∪ M₂) := by
  refine ⟨Finset.union_subset h1.1 h2.1, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · exact ⟨Finset.mem_union_left _ (h1.2.1 e he1).1, Finset.mem_union_left _ (h1.2.1 e he1).2⟩
    · exact ⟨Finset.mem_union_right _ (h2.2.1 e he2).1, Finset.mem_union_right _ (h2.2.1 e he2).2⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨e, ⟨heM, hev⟩, huniq⟩ := h1.2.2 v hv1
      refine ⟨e, ⟨Finset.mem_union_left _ heM, hev⟩, fun e' ⟨he'M, he'v⟩ => ?_⟩
      rcases Finset.mem_union.mp he'M with he'1 | he'2
      · exact huniq e' ⟨he'1, he'v⟩
      · exfalso
        have hmem2 : v ∈ V₂ := by
          rcases he'v with rfl | rfl
          · exact (h2.2.1 e' he'2).1
          · exact (h2.2.1 e' he'2).2
        exact Finset.disjoint_left.mp hdisj hv1 hmem2
    · obtain ⟨e, ⟨heM, hev⟩, huniq⟩ := h2.2.2 v hv2
      refine ⟨e, ⟨Finset.mem_union_right _ heM, hev⟩, fun e' ⟨he'M, he'v⟩ => ?_⟩
      rcases Finset.mem_union.mp he'M with he'1 | he'2
      · exfalso
        have hmem1 : v ∈ V₁ := by
          rcases he'v with rfl | rfl
          · exact (h1.2.1 e' he'1).1
          · exact (h1.2.1 e' he'1).2
        exact Finset.disjoint_left.mp hdisj hmem1 hv2
      · exact huniq e' ⟨he'2, he'v⟩

-- ============================================================================
-- Section 3: All-kinked binary arm tree, matching induction, and DP counting
-- ============================================================================

private inductive OptArm
  | none
  | some (left right : OptArm)
  deriving DecidableEq

private def OptArm.centers : OptArm → (ℤ × ℤ) → Fin 6 → List (ℤ × ℤ)
  | .none, _, _ => []
  | .some l r, c, d =>
    c :: l.centers (c + dirVec (d + 1)) (d + 1) ++ r.centers (c + dirVec (d + 5)) (d + 5)

private def OptArm.hset (t : OptArm) (c : ℤ × ℤ) (d : Fin 6) : Finset (ℤ × ℤ) :=
  (t.centers c d).toFinset

private lemma OptArm.hset_none (c : ℤ × ℤ) (d : Fin 6) : OptArm.none.hset c d = ∅ := rfl

private lemma OptArm.root_mem_hset (l r : OptArm) (c : ℤ × ℤ) (d : Fin 6) :
    c ∈ (OptArm.some l r).hset c d := by
  simp [hset, centers]

private def IsIndep (H S : Finset (ℤ × ℤ)) : Prop :=
  S ⊆ H ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (corners x) (corners y)

/-- Structural well-placedness of an `OptArm`: all nodes satisfy `3 ∣ c.1 - c.2`,
no non-tree pairs share a corner, and left/right subtrees are vertex-disjoint from each other
and from non-incident sides of `c`. -/
private def OptArm.WellPlaced : OptArm → (ℤ × ℤ) → Fin 6 → Prop
  | .none, _, _ => True
  | .some l r, c, d =>
    (3 : ℤ) ∣ c.1 - c.2 ∧
    (let cl := c + dirVec (d + 1)
     l.WellPlaced cl (d + 1) ∧
     c ∉ l.hset cl (d + 1) ∧
     (∀ x ∈ l.hset cl (d + 1), x ≠ cl → Disjoint (corners c) (corners x))) ∧
    (let cr := c + dirVec (d + 5)
     r.WellPlaced cr (d + 5) ∧
     c ∉ r.hset cr (d + 5) ∧
     (∀ x ∈ r.hset cr (d + 5), x ≠ cr → Disjoint (corners c) (corners x))) ∧
    (∀ x ∈ l.hset (c + dirVec (d + 1)) (d + 1),
      ∀ y ∈ r.hset (c + dirVec (d + 5)) (d + 5), Disjoint (corners x) (corners y))

private lemma OptArm.wellPlaced_div3 {t : OptArm} {c : ℤ × ℤ} {d : Fin 6}
    (hw : t.WellPlaced c d) : ∀ x ∈ t.hset c d, (3 : ℤ) ∣ x.1 - x.2 := by
  induction t generalizing c d with
  | none => intro x hx; simp [hset_none] at hx
  | some l r ihl ihr =>
    rcases hw with ⟨hc3, hl, hr, _⟩
    intro x hx
    simp only [hset, centers, List.toFinset_cons, List.toFinset_append, Finset.mem_insert,
      Finset.mem_union] at hx
    rcases hx with (rfl | hxl) | hxr
    · exact hc3
    · exact ihl hl.1 x hxl
    · exact ihr hr.1 x hxr

private lemma OptArm.wellPlaced_verts_inter_parent {l r : OptArm} {c : ℤ × ℤ} {d : Fin 6}
    (hw : (OptArm.some l r).WellPlaced c d) (v : ℤ × ℤ) (hv_e : v ∈ sharedCorners c (d + 3)) :
    ∀ x ∈ (OptArm.some l r).hset c d, x ≠ c → v ∉ corners x := by
  rcases hw with ⟨_, hl, hr, _⟩
  have hpart := corners_partition_dir c d
  intro x hx hne hvx
  simp only [hset, centers, List.toFinset_cons, List.toFinset_append, Finset.mem_insert,
    Finset.mem_union] at hx
  rcases hx with (rfl | hxl) | hxr
  · exact hne rfl
  · by_cases hxcl : x = c + dirVec (d + 1)
    · subst hxcl
      have hvc : v ∈ corners c := by
        rw [hpart.1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv_e)
      have hv1 : v ∈ sharedCorners c (d + 1) := by
        rw [← corners_inter_adj]; exact Finset.mem_inter.mpr ⟨hvc, hvx⟩
      exact Finset.disjoint_left.mp hpart.2.1 hv_e hv1
    · have hvc : v ∈ corners c := by
        rw [hpart.1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv_e)
      exact Finset.disjoint_left.mp (hl.2.2 x hxl hxcl) hvc hvx
  · by_cases hxcr : x = c + dirVec (d + 5)
    · subst hxcr
      have hvc : v ∈ corners c := by
        rw [hpart.1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv_e)
      have hv2 : v ∈ sharedCorners c (d + 5) := by
        rw [← corners_inter_adj]; exact Finset.mem_inter.mpr ⟨hvc, hvx⟩
      exact Finset.disjoint_left.mp hpart.2.2.1 hv_e hv2
    · have hvc : v ∈ corners c := by
        rw [hpart.1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv_e)
      exact Finset.disjoint_left.mp (hr.2.2 x hxr hxcr) hvc hvx

private lemma OptArm.wellPlaced_matching {t : OptArm} {c : ℤ × ℤ} {d : Fin 6}
    (hw : t.WellPlaced c d) (S : Finset (ℤ × ℤ)) (hS : IsIndep (t.hset c d) S) :
    (∃ M, IsPM (t.hset c d) (verts (t.hset c d) \ verts S) M) ∧
    (t ≠ .none → c ∉ S → ∃ M, IsPM (t.hset c d) ((verts (t.hset c d) \ verts S) \ sharedCorners c (d + 3)) M) := by
  induction t generalizing c d S with
  | none =>
    refine ⟨?_, fun h => absurd rfl h⟩
    have h0 : verts (OptArm.none.hset c d) \ verts S = ∅ := by simp [hset_none, verts]
    rw [h0]
    exact ⟨∅, isPM_empty _⟩
  | some l r ihl ihr =>
    have hpart := corners_partition_dir c d
    set H := (OptArm.some l r).hset c d
    set E0 := sharedCorners c (d + 3)
    set E1 := sharedCorners c (d + 1)
    set E2 := sharedCorners c (d + 5)
    set HL : Finset (ℤ × ℤ) := l.hset (c + dirVec (d + 1)) (d + 1)
    set HR : Finset (ℤ × ℤ) := r.hset (c + dirVec (d + 5)) (d + 5)
    have hH_eq : H = insert c (HL ∪ HR) := by
      simp [H, HL, HR, hset, centers]
    have hcH : c ∈ H := by rw [hH_eq]; exact Finset.mem_insert_self _ _
    have hHL_sub : HL ⊆ H := fun x hx => by
      rw [hH_eq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    have hHR_sub : HR ⊆ H := fun x hx => by
      rw [hH_eq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    have hdisj_vLR : Disjoint (verts HL) (verts HR) := by
      rw [Finset.disjoint_left]
      intro v hvL hvR
      simp only [verts, Finset.mem_biUnion] at hvL hvR
      rcases hvL with ⟨x, hx, hvx⟩
      rcases hvR with ⟨y, hy, hvy⟩
      exact Finset.disjoint_left.mp (hw.2.2.2 x hx y hy) hvx hvy
    have hE0_disj_L : Disjoint E0 (verts HL) := by
      rw [Finset.disjoint_left]
      intro v hv0 hvL
      simp only [verts, Finset.mem_biUnion] at hvL
      rcases hvL with ⟨x, hx, hvx⟩
      have hxne : x ≠ c := by rintro rfl; exact hw.2.1.2.1 hx
      exact OptArm.wellPlaced_verts_inter_parent hw v hv0 x (hHL_sub hx) hxne hvx
    have hE0_disj_R : Disjoint E0 (verts HR) := by
      rw [Finset.disjoint_left]
      intro v hv0 hvR
      simp only [verts, Finset.mem_biUnion] at hvR
      rcases hvR with ⟨x, hx, hvx⟩
      have hxne : x ≠ c := by rintro rfl; exact hw.2.2.1.2.1 hx
      exact OptArm.wellPlaced_verts_inter_parent hw v hv0 x (hHR_sub hx) hxne hvx
    have hE1_disj_R : Disjoint E1 (verts HR) := by
      rw [Finset.disjoint_left]
      intro v hv1 hvR
      simp only [verts, Finset.mem_biUnion] at hvR
      rcases hvR with ⟨y, hy, hvy⟩
      have hvc : v ∈ corners c := by
        rw [hpart.1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hv1)
      by_cases hyr : y = c + dirVec (d + 5)
      · subst hyr
        have hv2 : v ∈ E2 := by
          change v ∈ sharedCorners c (d + 5)
          rw [← corners_inter_adj]; exact Finset.mem_inter.mpr ⟨hvc, hvy⟩
        exact Finset.disjoint_left.mp hpart.2.2.2 hv1 hv2
      · exact Finset.disjoint_left.mp (hw.2.2.1.2.2 y hy hyr) hvc hvy
    have hE2_disj_L : Disjoint E2 (verts HL) := by
      rw [Finset.disjoint_left]
      intro v hv2 hvL
      simp only [verts, Finset.mem_biUnion] at hvL
      rcases hvL with ⟨x, hx, hvx⟩
      have hvc : v ∈ corners c := by
        rw [hpart.1]; exact Finset.mem_union_right _ hv2
      by_cases hxl : x = c + dirVec (d + 1)
      · subst hxl
        have hv1 : v ∈ E1 := by
          change v ∈ sharedCorners c (d + 1)
          rw [← corners_inter_adj]; exact Finset.mem_inter.mpr ⟨hvc, hvx⟩
        exact Finset.disjoint_left.mp hpart.2.2.2 hv1 hv2
      · exact Finset.disjoint_left.mp (hw.2.1.2.2 x hx hxl) hvc hvx
    -- First prove part (B): when c ∉ S
    have hB : c ∉ S → ∃ M, IsPM H ((verts H \ verts S) \ E0) M := by
      intro hcS
      set SL := S ∩ HL
      set SR := S ∩ HR
      have hS_eq : S = SL ∪ SR := by
        ext x; simp only [SL, SR, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          have hxH := hS.1 hx
          rw [hH_eq, Finset.mem_insert, Finset.mem_union] at hxH
          rcases hxH with rfl | h1 | h2
          · exact absurd hx hcS
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, h2⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hSL_ind : IsIndep HL SL :=
        ⟨Finset.inter_subset_right, fun x hx y hy hne =>
          hS.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩
      have hSR_ind : IsIndep HR SR :=
        ⟨Finset.inter_subset_right, fun x hx y hy hne =>
          hS.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩
      -- Left piece WL and its matching
      let WL : Finset (ℤ × ℤ) := if l = .none then E1 else verts HL \ verts SL
      let WR : Finset (ℤ × ℤ) := if r = .none then E2 else verts HR \ verts SR
      have hL_pm : ∃ ML, IsPM H WL ML := by
        dsimp only [WL]
        cases l with
        | none => simp only [↓reduceIte]; exact ⟨{sharedPair c (d + 1)}, isPM_sharedEdge hcH (d + 1)⟩
        | some l1 l2 =>
          simp only [reduceCtorEq, ↓reduceIte]
          obtain ⟨ML, hML⟩ := (ihl hw.2.1.1 SL hSL_ind).1
          exact ⟨ML, isPM_mono hHL_sub hML⟩
      -- Right piece WR and its matching
      have hR_pm : ∃ MR, IsPM H WR MR := by
        dsimp only [WR]
        cases r with
        | none => simp only [↓reduceIte]; exact ⟨{sharedPair c (d + 5)}, isPM_sharedEdge hcH (d + 5)⟩
        | some r1 r2 =>
          simp only [reduceCtorEq, ↓reduceIte]
          obtain ⟨MR, hMR⟩ := (ihr hw.2.2.1.1 SR hSR_ind).1
          exact ⟨MR, isPM_mono hHR_sub hMR⟩
      rcases hL_pm with ⟨ML, hML⟩
      rcases hR_pm with ⟨MR, hMR⟩
      have hWL_disj_WR : Disjoint WL WR := by
        dsimp only [WL, WR]
        cases l <;> cases r <;> simp only [↓reduceIte, reduceCtorEq]
        · exact hpart.2.2.2
        · exact hE1_disj_R.mono_right Finset.sdiff_subset
        · exact hE2_disj_L.symm.mono_left Finset.sdiff_subset
        · exact hdisj_vLR.mono Finset.sdiff_subset Finset.sdiff_subset
      have hVB_eq : (verts H \ verts S) \ E0 = WL ∪ WR := by
        have hvH : verts H = E0 ∪ E1 ∪ E2 ∪ verts HL ∪ verts HR := by
          rw [hH_eq]; simp only [verts, Finset.biUnion_insert, Finset.union_biUnion, hpart.1]
          ext v; simp only [Finset.mem_union]; tauto
        have hvS : verts S = verts SL ∪ verts SR := by
          rw [hS_eq]; simp [verts, Finset.union_biUnion]
        have hE1_in_L : ∀ l1 l2, l = .some l1 l2 → E1 ⊆ verts HL := by
          rintro l1 l2 rfl v hv
          have hmem : c + dirVec (d + 1) ∈ HL := OptArm.root_mem_hset l1 l2 _ _
          simp only [verts, Finset.mem_biUnion]
          refine ⟨c + dirVec (d + 1), hmem, ?_⟩
          have : v ∈ corners c ∩ corners (c + dirVec (d + 1)) := by
            rw [corners_inter_adj]; exact hv
          exact (Finset.mem_inter.mp this).2
        have hE2_in_R : ∀ r1 r2, r = .some r1 r2 → E2 ⊆ verts HR := by
          rintro r1 r2 rfl v hv
          have hmem : c + dirVec (d + 5) ∈ HR := OptArm.root_mem_hset r1 r2 _ _
          simp only [verts, Finset.mem_biUnion]
          refine ⟨c + dirVec (d + 5), hmem, ?_⟩
          have : v ∈ corners c ∩ corners (c + dirVec (d + 5)) := by
            rw [corners_inter_adj]; exact hv
          exact (Finset.mem_inter.mp this).2
        have hvSL_sub : verts SL ⊆ verts HL :=
          Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right
        have hvSR_sub : verts SR ⊆ verts HR :=
          Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union, hvH, hvS]
        dsimp only [WL, WR]
        rcases eq_or_ne l .none with hl_eq | hl_ne <;> rcases eq_or_ne r .none with hr_eq | hr_ne
        · simp only [hl_eq, hr_eq, ↓reduceIte]
          have hvL0 : verts HL = ∅ := by simp [HL, hl_eq, hset_none, verts]
          have hvR0 : verts HR = ∅ := by simp [HR, hr_eq, hset_none, verts]
          have hvSL0 : verts SL = ∅ := Finset.subset_empty.mp (hvL0 ▸ hvSL_sub)
          have hvSR0 : verts SR = ∅ := Finset.subset_empty.mp (hvR0 ▸ hvSR_sub)
          simp only [hvL0, hvR0, hvSL0, hvSR0, Finset.notMem_empty, or_false, not_false_eq_true,
            and_true]
          have d01 := Finset.disjoint_left.mp hpart.2.1
          have d02 := Finset.disjoint_left.mp hpart.2.2.1
          tauto
        · obtain ⟨r1, r2, hr_eq⟩ : ∃ r1 r2, r = .some r1 r2 := by
            cases r with | none => exact absurd rfl hr_ne | some r1 r2 => exact ⟨r1, r2, rfl⟩
          simp only [hl_eq, hr_ne, ↓reduceIte]
          have hvL0 : verts HL = ∅ := by simp [HL, hl_eq, hset_none, verts]
          have hvSL0 : verts SL = ∅ := Finset.subset_empty.mp (hvL0 ▸ hvSL_sub)
          have h2R := hE2_in_R r1 r2 hr_eq
          have d01 := Finset.disjoint_left.mp hpart.2.1
          have d0R := Finset.disjoint_left.mp hE0_disj_R
          have d1R := Finset.disjoint_left.mp hE1_disj_R
          simp only [hvL0, hvSL0, Finset.notMem_empty, or_false, false_or, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨((hv0 | hv1) | hv2) | hvR, hvSR⟩, hv0'⟩
            · exact absurd hv0 hv0'
            · exact Or.inl hv1
            · exact Or.inr ⟨h2R hv2, hvSR⟩
            · exact Or.inr ⟨hvR, hvSR⟩
          · rintro (hv1 | ⟨hvR, hvSR⟩)
            · exact ⟨⟨Or.inl (Or.inl (Or.inr hv1)), fun h => d1R hv1 (hvSR_sub h)⟩,
                fun h => d01 h hv1⟩
            · exact ⟨⟨Or.inr hvR, hvSR⟩, fun h => d0R h hvR⟩
        · obtain ⟨l1, l2, hl_eq⟩ : ∃ l1 l2, l = .some l1 l2 := by
            cases l with | none => exact absurd rfl hl_ne | some l1 l2 => exact ⟨l1, l2, rfl⟩
          simp only [hl_ne, hr_eq, ↓reduceIte]
          have hvR0 : verts HR = ∅ := by simp [HR, hr_eq, hset_none, verts]
          have hvSR0 : verts SR = ∅ := Finset.subset_empty.mp (hvR0 ▸ hvSR_sub)
          have h1L := hE1_in_L l1 l2 hl_eq
          have d02 := Finset.disjoint_left.mp hpart.2.2.1
          have d0L := Finset.disjoint_left.mp hE0_disj_L
          have d2L := Finset.disjoint_left.mp hE2_disj_L
          simp only [hvR0, hvSR0, Finset.notMem_empty, or_false, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨((hv0 | hv1) | hv2) | hvL, hvSL⟩, hv0'⟩
            · exact absurd hv0 hv0'
            · exact Or.inl ⟨h1L hv1, hvSL⟩
            · exact Or.inr hv2
            · exact Or.inl ⟨hvL, hvSL⟩
          · rintro (⟨hvL, hvSL⟩ | hv2)
            · exact ⟨⟨Or.inr hvL, hvSL⟩, fun h => d0L h hvL⟩
            · exact ⟨⟨Or.inl (Or.inr hv2), fun h => d2L hv2 (hvSL_sub h)⟩, fun h => d02 h hv2⟩
        · obtain ⟨l1, l2, hl_eq⟩ : ∃ l1 l2, l = .some l1 l2 := by
            cases l with | none => exact absurd rfl hl_ne | some l1 l2 => exact ⟨l1, l2, rfl⟩
          obtain ⟨r1, r2, hr_eq⟩ : ∃ r1 r2, r = .some r1 r2 := by
            cases r with | none => exact absurd rfl hr_ne | some r1 r2 => exact ⟨r1, r2, rfl⟩
          simp only [hl_ne, hr_ne, ↓reduceIte]
          have h1L := hE1_in_L l1 l2 hl_eq
          have h2R := hE2_in_R r1 r2 hr_eq
          have d0L := Finset.disjoint_left.mp hE0_disj_L
          have d0R := Finset.disjoint_left.mp hE0_disj_R
          have dLR := Finset.disjoint_left.mp hdisj_vLR
          simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨(((hv0 | hv1) | hv2) | hvL) | hvR, hvS'⟩, hv0'⟩
            · exact absurd hv0 hv0'
            · exact Or.inl ⟨h1L hv1, fun h => hvS' (Or.inl h)⟩
            · exact Or.inr ⟨h2R hv2, fun h => hvS' (Or.inr h)⟩
            · exact Or.inl ⟨hvL, fun h => hvS' (Or.inl h)⟩
            · exact Or.inr ⟨hvR, fun h => hvS' (Or.inr h)⟩
          · rintro (⟨hvL, hvSL⟩ | ⟨hvR, hvSR⟩)
            · refine ⟨⟨Or.inl (Or.inr hvL), ?_⟩, fun h => d0L h hvL⟩
              rintro (h | h)
              · exact hvSL h
              · exact dLR hvL (hvSR_sub h)
            · refine ⟨⟨Or.inr hvR, ?_⟩, fun h => d0R h hvR⟩
              rintro (h | h)
              · exact dLR (hvSL_sub h) hvR
              · exact hvSR h
      rw [hVB_eq]
      exact ⟨ML ∪ MR, isPM_union hWL_disj_WR hML hMR⟩
    -- Now prove part (A)
    refine ⟨?_, fun _ => hB⟩
    by_cases hcS : c ∈ S
    · -- c ∈ S: children's roots are not in S, use IH (B) on each child
      set SL := S ∩ HL
      set SR := S ∩ HR
      have hS_eq : S = insert c (SL ∪ SR) := by
        ext x; simp only [SL, SR, Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          have hxH := hS.1 hx
          rw [hH_eq, Finset.mem_insert, Finset.mem_union] at hxH
          rcases hxH with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hx, h1⟩)
          · exact Or.inr (Or.inr ⟨hx, h2⟩)
        · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
          · exact hcS
          · exact hx
          · exact hx
      have hSL_ind : IsIndep HL SL :=
        ⟨Finset.inter_subset_right, fun x hx y hy hne =>
          hS.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩
      have hSR_ind : IsIndep HR SR :=
        ⟨Finset.inter_subset_right, fun x hx y hy hne =>
          hS.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩
      have hL_pm : ∃ ML, IsPM H ((verts HL \ verts SL) \ E1) ML := by
        cases l with
        | none =>
          have : (verts HL \ verts SL) \ E1 = ∅ := by simp [HL, hset_none, verts]
          rw [this]; exact ⟨∅, isPM_empty H⟩
        | some l1 l2 =>
          have hcl_not : c + dirVec (d + 1) ∉ SL := by
            intro hmem
            have hne : c ≠ c + dirVec (d + 1) := by
              intro h; exact hw.2.1.2.1 (h ▸ OptArm.root_mem_hset l1 l2 _ _)
            have hdisj := hS.2 c hcS _ (Finset.mem_inter.mp hmem).1 hne
            have hneI : (corners c ∩ corners (c + dirVec (d + 1))).Nonempty := by
              rw [corners_inter_adj]; exact ⟨(sharedPair c (d + 1)).1, Finset.mem_insert_self _ _⟩
            rcases hneI with ⟨v, hv⟩
            exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
          obtain ⟨ML, hML⟩ := (ihl hw.2.1.1 SL hSL_ind).2 (by simp) hcl_not
          have heq : sharedCorners (c + dirVec (d + 1)) (d + 1 + 3) = E1 := sharedCorners_opp c (d + 1)
          rw [heq] at hML
          exact ⟨ML, isPM_mono hHL_sub hML⟩
      have hR_pm : ∃ MR, IsPM H ((verts HR \ verts SR) \ E2) MR := by
        cases r with
        | none =>
          have : (verts HR \ verts SR) \ E2 = ∅ := by simp [HR, hset_none, verts]
          rw [this]; exact ⟨∅, isPM_empty H⟩
        | some r1 r2 =>
          have hcr_not : c + dirVec (d + 5) ∉ SR := by
            intro hmem
            have hne : c ≠ c + dirVec (d + 5) := by
              intro h; exact hw.2.2.1.2.1 (h ▸ OptArm.root_mem_hset r1 r2 _ _)
            have hdisj := hS.2 c hcS _ (Finset.mem_inter.mp hmem).1 hne
            have hneI : (corners c ∩ corners (c + dirVec (d + 5))).Nonempty := by
              rw [corners_inter_adj]; exact ⟨(sharedPair c (d + 5)).1, Finset.mem_insert_self _ _⟩
            rcases hneI with ⟨v, hv⟩
            exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
          obtain ⟨MR, hMR⟩ := (ihr hw.2.2.1.1 SR hSR_ind).2 (by simp) hcr_not
          have heq : sharedCorners (c + dirVec (d + 5)) (d + 5 + 3) = E2 := sharedCorners_opp c (d + 5)
          rw [heq] at hMR
          exact ⟨MR, isPM_mono hHR_sub hMR⟩
      rcases hL_pm with ⟨ML, hML⟩
      rcases hR_pm with ⟨MR, hMR⟩
      have hVA_eq : verts H \ verts S =
          ((verts HL \ verts SL) \ E1) ∪ ((verts HR \ verts SR) \ E2) := by
        have hvH : verts H = corners c ∪ verts HL ∪ verts HR := by
          rw [hH_eq]; simp [verts, Finset.biUnion_insert, Finset.union_biUnion, Finset.union_assoc]
        have hvS : verts S = corners c ∪ verts SL ∪ verts SR := by
          rw [hS_eq]; simp [verts, Finset.biUnion_insert, Finset.union_biUnion, Finset.union_assoc]
        have hvSL_sub : verts SL ⊆ verts HL :=
          Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right
        have hvSR_sub : verts SR ⊆ verts HR :=
          Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right
        have dLR := Finset.disjoint_left.mp hdisj_vLR
        have d0L := Finset.disjoint_left.mp hE0_disj_L
        have d0R := Finset.disjoint_left.mp hE0_disj_R
        have d1R := Finset.disjoint_left.mp hE1_disj_R
        have d2L := Finset.disjoint_left.mp hE2_disj_L
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union, hvH, hvS, hpart.1]
        constructor
        · rintro ⟨((((hv0 | hv1) | hv2) | hvL) | hvR), hvS'⟩
          · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl hv0)))) hvS'
          · exact absurd (Or.inl (Or.inl (Or.inl (Or.inr hv1)))) hvS'
          · exact absurd (Or.inl (Or.inl (Or.inr hv2))) hvS'
          · exact Or.inl ⟨⟨hvL, fun h => hvS' (Or.inl (Or.inr h))⟩,
              fun h => hvS' (Or.inl (Or.inl (Or.inl (Or.inr h))))⟩
          · exact Or.inr ⟨⟨hvR, fun h => hvS' (Or.inr h)⟩,
              fun h => hvS' (Or.inl (Or.inl (Or.inr h)))⟩
        · rintro (⟨⟨hvL, hvSL⟩, hv1⟩ | ⟨⟨hvR, hvSR⟩, hv2⟩)
          · refine ⟨Or.inl (Or.inr hvL), ?_⟩
            rintro ((((h | h) | h) | h) | h)
            · exact d0L h hvL
            · exact hv1 h
            · exact d2L h hvL
            · exact hvSL h
            · exact dLR hvL (hvSR_sub h)
          · refine ⟨Or.inr hvR, ?_⟩
            rintro ((((h | h) | h) | h) | h)
            · exact d0R h hvR
            · exact d1R h hvR
            · exact hv2 h
            · exact dLR (hvSL_sub h) hvR
            · exact hvSR h
      rw [hVA_eq]
      exact ⟨ML ∪ MR, isPM_union
        (hdisj_vLR.mono (Finset.sdiff_subset.trans Finset.sdiff_subset)
          (Finset.sdiff_subset.trans Finset.sdiff_subset)) hML hMR⟩
    · -- c ∉ S: add single edge on E0 to part (B)
      obtain ⟨MB, hMB⟩ := hB hcS
      have hE0_sub : E0 ⊆ verts H \ verts S := by
        intro v hv0
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · simp only [verts, Finset.mem_biUnion]
          exact ⟨c, hcH, by rw [hpart.1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv0)⟩
        · intro hvS
          simp only [verts, Finset.mem_biUnion] at hvS
          rcases hvS with ⟨x, hxS, hvx⟩
          have hne : x ≠ c := fun h => hcS (h ▸ hxS)
          exact OptArm.wellPlaced_verts_inter_parent hw v hv0 x (hS.1 hxS) hne hvx
      have hVA_eq : verts H \ verts S = E0 ∪ ((verts H \ verts S) \ E0) :=
        (Finset.union_sdiff_of_subset hE0_sub).symm
      rw [hVA_eq]
      exact ⟨{sharedPair c (d + 3)} ∪ MB,
        isPM_union Finset.disjoint_sdiff (isPM_sharedEdge hcH (d + 3)) hMB⟩

-- ============================================================================
-- Section 4: Polynomial DP for independent sets of `OptArm`
-- ============================================================================

private def polyAdd (p q : List ℕ) : List ℕ :=
  (List.range (max p.length q.length)).map fun k => p.getD k 0 + q.getD k 0

private def polyMul (p q : List ℕ) : List ℕ :=
  (List.range (p.length + q.length)).map fun k =>
    ((List.range (k + 1)).map fun i => p.getD i 0 * q.getD (k - i) 0).sum

private lemma list_range_map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma polyAdd_getD (p q : List ℕ) (k : ℕ) :
    (polyAdd p q).getD k 0 = p.getD k 0 + q.getD k 0 := by
  by_cases hk : k < max p.length q.length
  · simp [polyAdd, List.getD_eq_getElem?_getD, hk]
  · have hp : p.length ≤ k := le_trans (le_max_left _ _) (Nat.le_of_not_lt hk)
    have hq : q.length ≤ k := le_trans (le_max_right _ _) (Nat.le_of_not_lt hk)
    simp [polyAdd, List.getD_eq_getElem?_getD, hk, List.getElem?_eq_none hp,
      List.getElem?_eq_none hq]

private lemma polyMul_getD (p q : List ℕ) (k : ℕ) :
    (polyMul p q).getD k 0 =
      ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0 := by
  by_cases hk : k < p.length + q.length
  · simp only [polyMul, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    exact list_range_map_sum (k + 1) _
  · have hlen : (polyMul p q).length ≤ k := by simp [polyMul]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h1 : i < p.length
    · have h2 : q.length ≤ k - i := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h2]
    · have h1' : p.length ≤ i := Nat.le_of_not_lt h1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1']

private def OptArm.dp : OptArm → List ℕ × List ℕ
  | .none => ([1], [0])
  | .some l r =>
    let (bl, ol) := l.dp
    let (br, or_) := r.dp
    (polyMul (polyAdd bl ol) (polyAdd br or_), 0 :: polyMul bl br)

private lemma card_union_pairs {A B : Finset (ℤ × ℤ)} (hdisj : Disjoint A B)
    (P Q : Finset (ℤ × ℤ) → Prop) [DecidablePred P] [DecidablePred Q] (k : ℕ) :
    ((A ∪ B).powerset.filter fun S => P (S ∩ A) ∧ Q (S ∩ B) ∧ S.card = k).card =
      ∑ i ∈ Finset.range (k + 1),
        (A.powerset.filter fun S1 => P S1 ∧ S1.card = i).card *
        (B.powerset.filter fun S2 => Q S2 ∧ S2.card = k - i).card := by
  let LHS := (A ∪ B).powerset.filter fun S => P (S ∩ A) ∧ Q (S ∩ B) ∧ S.card = k
  let RHS := (Finset.range (k + 1)).biUnion fun i =>
    (A.powerset.filter fun S1 => P S1 ∧ S1.card = i) ×ˢ
    (B.powerset.filter fun S2 => Q S2 ∧ S2.card = k - i)
  have hcardR : RHS.card = ∑ i ∈ Finset.range (k + 1),
      (A.powerset.filter fun S1 => P S1 ∧ S1.card = i).card *
      (B.powerset.filter fun S2 => Q S2 ∧ S2.card = k - i).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => Finset.card_product _ _
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨s1, s2⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hij (h1.1.2.2.symm.trans h2.1.2.2)
  rw [← hcardR]
  refine Finset.card_bij (fun S _ => (S ∩ A, S ∩ B)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    have hSA_disj : Disjoint (S ∩ A) (S ∩ B) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hS_eq : S = (S ∩ A) ∪ (S ∩ B) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS.1]
    have hcard : (S ∩ A).card + (S ∩ B).card = k := by
      rw [← Finset.card_union_of_disjoint hSA_disj, ← hS_eq, hS.2.2.2]
    simp only [RHS, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      Finset.mem_powerset]
    exact ⟨(S ∩ A).card, by omega, ⟨Finset.inter_subset_right, hS.2.1, rfl⟩,
      ⟨Finset.inter_subset_right, hS.2.2.1, by omega⟩⟩
  · intro S1 hS1 S2 hS2 heq
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS1 hS2
    rcases Prod.mk.inj heq with ⟨hA, hB⟩
    have h1 : S1 = (S1 ∩ A) ∪ (S1 ∩ B) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS1.1]
    have h2 : S2 = (S2 ∩ A) ∪ (S2 ∩ B) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS2.1]
    rw [h1, h2, hA, hB]
  · intro ⟨s1, s2⟩ hmem
    simp only [RHS, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      Finset.mem_powerset] at hmem
    rcases hmem with ⟨i, hi, ⟨hs1A, hP1, hcard1⟩, ⟨hs2B, hQ2, hcard2⟩⟩
    have hs12 : Disjoint s1 s2 := hdisj.mono hs1A hs2B
    have h1 : (s1 ∪ s2) ∩ A = s1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs1A,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hs2B), Finset.union_empty]
    have h2 : (s1 ∪ s2) ∩ B = s2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs2B,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hs1A), Finset.empty_union]
    refine ⟨s1 ∪ s2, ?_, Prod.ext h1 h2⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset_union hs1A hs2B, by rwa [h1], by rwa [h2], ?_⟩
    rw [Finset.card_union_of_disjoint hs12, hcard1, hcard2]; omega

private lemma OptArm.wellPlaced_dp {t : OptArm} {c : ℤ × ℤ} {d : Fin 6}
    (hw : t.WellPlaced c d) :
    ∀ k : ℕ,
      letI : DecidablePred (IsIndep (t.hset c d)) := Classical.decPred _
      ((t.hset c d).powerset.filter fun S => IsIndep (t.hset c d) S ∧ c ∉ S ∧ S.card = k).card =
        (t.dp).1.getD k 0 ∧
      ((t.hset c d).powerset.filter fun S => IsIndep (t.hset c d) S ∧ c ∈ S ∧ S.card = k).card =
        (t.dp).2.getD k 0 := by
  classical
  induction t generalizing c d with
  | none =>
    intro k
    cases k with
    | zero =>
      refine ⟨?_, ?_⟩
      · change ((∅ : Finset (ℤ × ℤ)).powerset.filter fun S =>
            IsIndep (∅ : Finset (ℤ × ℤ)) S ∧ c ∉ S ∧ S.card = 0).card = 1
        have hset : ((∅ : Finset (ℤ × ℤ)).powerset.filter fun S =>
            IsIndep (∅ : Finset (ℤ × ℤ)) S ∧ c ∉ S ∧ S.card = 0) = {∅} := by
          ext S
          rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, ⟨Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _)⟩,
              Finset.notMem_empty _, Finset.card_empty⟩
        rw [hset, Finset.card_singleton]
      · simp [hset_none, dp, IsIndep]
    | succ k => simp [hset_none, dp, IsIndep]
  | some l r ihl ihr =>
    set H := (OptArm.some l r).hset c d
    set HL : Finset (ℤ × ℤ) := l.hset (c + dirVec (d + 1)) (d + 1)
    set HR : Finset (ℤ × ℤ) := r.hset (c + dirVec (d + 5)) (d + 5)
    have hH_eq : H = insert c (HL ∪ HR) := by
      simp [H, HL, HR, hset, centers]
    have hc_not_LR : c ∉ HL ∪ HR := by
      rw [Finset.mem_union, not_or]
      exact ⟨hw.2.1.2.1, hw.2.2.1.2.1⟩
    have hdisj_LR : Disjoint HL HR := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      have hdisj := hw.2.2.2 x hxL x hxR
      have hne : (corners x).Nonempty := Finset.card_pos.mp (by rw [corners_card]; omega)
      rcases hne with ⟨v, hv⟩
      exact Finset.disjoint_left.mp hdisj hv hv
    have hcorners_LR : ∀ x ∈ HL, ∀ y ∈ HR, Disjoint (corners x) (corners y) := hw.2.2.2
    have hL_counts : ∀ j,
        (HL.powerset.filter fun S => IsIndep HL S ∧ S.card = j).card =
          (polyAdd (l.dp).1 (l.dp).2).getD j 0 ∧
        (HL.powerset.filter fun S => IsIndep HL S ∧ (c + dirVec (d + 1)) ∉ S ∧ S.card = j).card =
          (l.dp).1.getD j 0 := by
      intro j
      have ih := ihl hw.2.1.1 j
      refine ⟨?_, ih.1⟩
      rw [polyAdd_getD, ← ih.1, ← ih.2]
      let cl := c + dirVec (d + 1)
      have hsplit : (HL.powerset.filter fun S => IsIndep HL S ∧ S.card = j) =
          (HL.powerset.filter fun S => IsIndep HL S ∧ cl ∉ S ∧ S.card = j) ∪
          (HL.powerset.filter fun S => IsIndep HL S ∧ cl ∈ S ∧ S.card = j) := by
        ext S; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : cl ∈ S <;> tauto
      rw [hsplit, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro S h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h1.2.2.1 h2.2.2.1
    have hR_counts : ∀ j,
        (HR.powerset.filter fun S => IsIndep HR S ∧ S.card = j).card =
          (polyAdd (r.dp).1 (r.dp).2).getD j 0 ∧
        (HR.powerset.filter fun S => IsIndep HR S ∧ (c + dirVec (d + 5)) ∉ S ∧ S.card = j).card =
          (r.dp).1.getD j 0 := by
      intro j
      have ih := ihr hw.2.2.1.1 j
      refine ⟨?_, ih.1⟩
      rw [polyAdd_getD, ← ih.1, ← ih.2]
      let cr := c + dirVec (d + 5)
      have hsplit : (HR.powerset.filter fun S => IsIndep HR S ∧ S.card = j) =
          (HR.powerset.filter fun S => IsIndep HR S ∧ cr ∉ S ∧ S.card = j) ∪
          (HR.powerset.filter fun S => IsIndep HR S ∧ cr ∈ S ∧ S.card = j) := by
        ext S; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : cr ∈ S <;> tauto
      rw [hsplit, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro S h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h1.2.2.1 h2.2.2.1
    intro k
    constructor
    · -- Part 1: c ∉ S
      have heq_set : (H.powerset.filter fun S => IsIndep H S ∧ c ∉ S ∧ S.card = k) =
          ((HL ∪ HR).powerset.filter fun S =>
            IsIndep HL (S ∩ HL) ∧ IsIndep HR (S ∩ HR) ∧ S.card = k) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hSH, hInd, hcS, hcard⟩
          have hsub : S ⊆ HL ∪ HR := fun x hx => by
            have := hSH hx
            rw [hH_eq, Finset.mem_insert] at this
            exact this.resolve_left (fun h => hcS (h ▸ hx))
          refine ⟨hsub,
            ⟨Finset.inter_subset_right, fun x hx y hy hne =>
              hInd.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩,
            ⟨Finset.inter_subset_right, fun x hx y hy hne =>
              hInd.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩,
            hcard⟩
        · rintro ⟨hsub, hIndL, hIndR, hcard⟩
          have hSH : S ⊆ H := hsub.trans (by rw [hH_eq]; exact Finset.subset_insert _ _)
          have hcS : c ∉ S := fun h => hc_not_LR (hsub h)
          refine ⟨hSH, ⟨hSH, fun x hx y hy hne => ?_⟩, hcS, hcard⟩
          rcases Finset.mem_union.mp (hsub hx) with hxL | hxR <;>
            rcases Finset.mem_union.mp (hsub hy) with hyL | hyR
          · exact hIndL.2 x (Finset.mem_inter.mpr ⟨hx, hxL⟩) y (Finset.mem_inter.mpr ⟨hy, hyL⟩) hne
          · exact hcorners_LR x hxL y hyR
          · exact (hcorners_LR y hyL x hxR).symm
          · exact hIndR.2 x (Finset.mem_inter.mpr ⟨hx, hxR⟩) y (Finset.mem_inter.mpr ⟨hy, hyR⟩) hne
      rw [heq_set, card_union_pairs hdisj_LR]
      change _ = (polyMul (polyAdd (l.dp).1 (l.dp).2) (polyAdd (r.dp).1 (r.dp).2)).getD k 0
      rw [polyMul_getD]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hL_counts i).1, (hR_counts (k - i)).1]
    · -- Part 2: c ∈ S
      cases k with
      | zero =>
        simp only [OptArm.dp, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S _ ⟨_, hcS, hcard0⟩
        rw [Finset.card_eq_zero] at hcard0
        subst hcard0; exact Finset.notMem_empty c hcS
      | succ k =>
        have hbij : (H.powerset.filter fun S => IsIndep H S ∧ c ∈ S ∧ S.card = k + 1).card =
            ((HL ∪ HR).powerset.filter fun T =>
              (IsIndep HL (T ∩ HL) ∧ (c + dirVec (d + 1)) ∉ (T ∩ HL)) ∧
              (IsIndep HR (T ∩ HR) ∧ (c + dirVec (d + 5)) ∉ (T ∩ HR)) ∧
              T.card = k).card := by
          refine Finset.card_bij (fun S _ => S.erase c) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            rcases hS with ⟨hSH, hInd, hcS, hcard⟩
            have hTsub : S.erase c ⊆ HL ∪ HR := fun x hx => by
              rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
              have := hSH hxS
              rw [hH_eq, Finset.mem_insert] at this
              exact this.resolve_left hne
            have hnot_cl : c + dirVec (d + 1) ∉ S.erase c ∩ HL := by
              intro hmem
              have hclS : c + dirVec (d + 1) ∈ S := Finset.mem_of_mem_erase (Finset.mem_inter.mp hmem).1
              have hne : c ≠ c + dirVec (d + 1) := (Finset.mem_erase.mp (Finset.mem_inter.mp hmem).1).1.symm
              have hdisj := hInd.2 c hcS _ hclS hne
              have hneI : (corners c ∩ corners (c + dirVec (d + 1))).Nonempty := by
                rw [corners_inter_adj]; exact ⟨(sharedPair c (d + 1)).1, Finset.mem_insert_self _ _⟩
              rcases hneI with ⟨v, hv⟩
              exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
            have hnot_cr : c + dirVec (d + 5) ∉ S.erase c ∩ HR := by
              intro hmem
              have hcrS : c + dirVec (d + 5) ∈ S := Finset.mem_of_mem_erase (Finset.mem_inter.mp hmem).1
              have hne : c ≠ c + dirVec (d + 5) := (Finset.mem_erase.mp (Finset.mem_inter.mp hmem).1).1.symm
              have hdisj := hInd.2 c hcS _ hcrS hne
              have hneI : (corners c ∩ corners (c + dirVec (d + 5))).Nonempty := by
                rw [corners_inter_adj]; exact ⟨(sharedPair c (d + 5)).1, Finset.mem_insert_self _ _⟩
              rcases hneI with ⟨v, hv⟩
              exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
            refine ⟨hTsub,
              ⟨⟨Finset.inter_subset_right, fun x hx y hy hne =>
                hInd.2 x (Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).1)
                  y (Finset.mem_of_mem_erase (Finset.mem_inter.mp hy).1) hne⟩, hnot_cl⟩,
              ⟨⟨Finset.inter_subset_right, fun x hx y hy hne =>
                hInd.2 x (Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).1)
                  y (Finset.mem_of_mem_erase (Finset.mem_inter.mp hy).1) hne⟩, hnot_cr⟩,
              by rw [Finset.card_erase_of_mem hcS, hcard]; omega⟩
          · intro S1 hS1 S2 hS2 heq
            simp only [Finset.mem_filter] at hS1 hS2
            rw [← Finset.insert_erase hS1.2.2.1, ← Finset.insert_erase hS2.2.2.1, heq]
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_powerset] at hT
            rcases hT with ⟨hTsub, ⟨hIndL, hnotL⟩, ⟨hIndR, hnotR⟩, hcard⟩
            have hcT : c ∉ T := fun h => hc_not_LR (hTsub h)
            refine ⟨insert c T, ?_, Finset.erase_insert hcT⟩
            simp only [Finset.mem_filter, Finset.mem_powerset]
            have hSH : insert c T ⊆ H := by
              rw [hH_eq]; exact Finset.insert_subset_insert c hTsub
            refine ⟨hSH, ⟨hSH, fun x hx y hy hne => ?_⟩, Finset.mem_insert_self _ _,
              by rw [Finset.card_insert_of_notMem hcT, hcard]⟩
            have hc_disj : ∀ z ∈ T, Disjoint (corners c) (corners z) := by
              intro z hz
              rcases Finset.mem_union.mp (hTsub hz) with hzL | hzR
              · have hzne : z ≠ c + dirVec (d + 1) := fun h =>
                  hnotL (Finset.mem_inter.mpr ⟨h ▸ hz, h ▸ hzL⟩)
                exact hw.2.1.2.2 z hzL hzne
              · have hzne : z ≠ c + dirVec (d + 5) := fun h =>
                  hnotR (Finset.mem_inter.mpr ⟨h ▸ hz, h ▸ hzR⟩)
                exact hw.2.2.1.2.2 z hzR hzne
            rcases Finset.mem_insert.mp hx with rfl | hxT <;>
              rcases Finset.mem_insert.mp hy with rfl | hyT
            · exact absurd rfl hne
            · exact hc_disj y hyT
            · exact (hc_disj x hxT).symm
            · rcases Finset.mem_union.mp (hTsub hxT) with hxL | hxR <;>
                rcases Finset.mem_union.mp (hTsub hyT) with hyL | hyR
              · exact hIndL.2 x (Finset.mem_inter.mpr ⟨hxT, hxL⟩)
                  y (Finset.mem_inter.mpr ⟨hyT, hyL⟩) hne
              · exact hcorners_LR x hxL y hyR
              · exact (hcorners_LR y hyL x hxR).symm
              · exact hIndR.2 x (Finset.mem_inter.mpr ⟨hxT, hxR⟩)
                  y (Finset.mem_inter.mpr ⟨hyT, hyR⟩) hne
        rw [hbij, card_union_pairs hdisj_LR
          (fun S1 => IsIndep HL S1 ∧ c + dirVec (d + 1) ∉ S1)
          (fun S2 => IsIndep HR S2 ∧ c + dirVec (d + 5) ∉ S2)]
        have hdp : ((OptArm.some l r).dp).2.getD (k + 1) 0 =
            (polyMul (l.dp).1 (r.dp).1).getD k 0 := rfl
        rw [hdp, polyMul_getD]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (HL.powerset.filter fun S1 =>
            (IsIndep HL S1 ∧ c + dirVec (d + 1) ∉ S1) ∧ S1.card = i).card =
            (HL.powerset.filter fun S1 =>
            IsIndep HL S1 ∧ c + dirVec (d + 1) ∉ S1 ∧ S1.card = i).card := by
          congr 1; ext S; simp only [Finset.mem_filter]; tauto
        have h2 : (HR.powerset.filter fun S2 =>
            (IsIndep HR S2 ∧ c + dirVec (d + 5) ∉ S2) ∧ S2.card = k - i).card =
            (HR.powerset.filter fun S2 =>
            IsIndep HR S2 ∧ c + dirVec (d + 5) ∉ S2 ∧ S2.card = k - i).card := by
          congr 1; ext S; simp only [Finset.mem_filter]; tauto
        rw [h1, h2, (hL_counts i).2, (hR_counts (k - i)).2]

-- ============================================================================
-- Section 5: Incremental leaf addition for Euler's formula & connectivity
-- ============================================================================

private lemma insert_leaf_euler {G : Finset (ℤ × ℤ)} {c p : ℤ × ℤ} {d : Fin 6}
    (hp : p ∈ G) (hc_not : c ∉ G) (hc_eq : c = p + dirVec d)
    (hdisj_other : ∀ q ∈ G, q ≠ p → Disjoint (corners c) (corners q)) :
    (verts (insert c G)).card = (verts G).card + 4 ∧
    (dedges (insert c G)).card = (dedges G).card + 10 := by
  subst hc_eq
  have hv_inter : verts G ∩ corners (p + dirVec d) = sharedCorners p d := by
    ext v
    simp only [Finset.mem_inter, verts, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨q, hq, hvq⟩, hvc⟩
      by_cases hqp : q = p
      · subst hqp
        rw [← corners_inter_adj]; exact Finset.mem_inter.mpr ⟨hvq, hvc⟩
      · exact absurd hvq (Finset.disjoint_left.mp (hdisj_other q hq hqp) hvc)
    · intro hv
      rw [← corners_inter_adj, Finset.mem_inter] at hv
      exact ⟨⟨p, hp, hv.1⟩, hv.2⟩
  have he_inter : dedges G ∩ hexDedges (p + dirVec d) = hexDedges p ∩ hexDedges (p + dirVec d) := by
    ext e
    simp only [Finset.mem_inter, dedges_eq_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨q, hq, heq⟩, hec⟩
      by_cases hqp : q = p
      · subst hqp; exact ⟨heq, hec⟩
      · exact absurd heq (Finset.disjoint_left.mp
          (hexDedges_disjoint_of_corners_disjoint (hdisj_other q hq hqp)) hec)
    · rintro ⟨hep, hec⟩
      exact ⟨⟨p, hp, hep⟩, hec⟩
  have h1 : (verts (insert (p + dirVec d) G)).card = (verts G).card + 4 := by
    have hu : verts (insert (p + dirVec d) G) = verts G ∪ corners (p + dirVec d) := by
      simp [verts, Finset.biUnion_insert, Finset.union_comm]
    rw [hu]
    have hcu := Finset.card_union_add_card_inter (verts G) (corners (p + dirVec d))
    rw [hv_inter, corners_card, sharedCorners_card] at hcu
    omega
  have h2 : (dedges (insert (p + dirVec d) G)).card = (dedges G).card + 10 := by
    have hu : dedges (insert (p + dirVec d) G) = dedges G ∪ hexDedges (p + dirVec d) := by
      simp [dedges_eq_biUnion, Finset.biUnion_insert, Finset.union_comm]
    rw [hu]
    have hcu := Finset.card_union_add_card_inter (dedges G) (hexDedges (p + dirVec d))
    rw [he_inter, hexDedges_card, hexDedges_inter_adj_card] at hcu
    omega
  exact ⟨h1, h2⟩

private lemma leaf_chain_isHexagonalSystem :
    ∀ (steps : List ((ℤ × ℤ) × Fin 6)),
      (∀ c ∈ steps.foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) ({(0, 0)} : Finset (ℤ × ℤ)),
        (3 : ℤ) ∣ c.1 - c.2) →
      (∀ i (hi : i < steps.length),
        let G := (steps.take i).foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) ({(0, 0)} : Finset (ℤ × ℤ))
        let pd := steps[i]
        pd.1 ∈ G ∧ pd.1 + dirVec pd.2 ∉ G ∧
        ∀ q ∈ G, q ≠ pd.1 → (pd.1 + dirVec pd.2) - q ∉ cellDir) →
      IsHexagonalSystem (steps.foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) ({(0, 0)} : Finset (ℤ × ℤ))) := by
  intro steps
  induction steps using List.reverseRecOn with
  | nil =>
    intro h3 _
    simp only [List.foldl_nil] at h3 ⊢
    refine ⟨Finset.singleton_nonempty _, h3, ?_, ?_⟩
    · intro c hc d hd
      rw [Finset.mem_singleton] at hc hd; subst hc; subst hd; exact Relation.ReflTransGen.refl
    · have hv : (verts ({(0, 0)} : Finset (ℤ × ℤ))).card = 6 := by simp [verts, corners_card]
      have he : (dedges ({(0, 0)} : Finset (ℤ × ℤ))).card = 12 := by simp [dedges_eq_biUnion, hexDedges_card]
      simp [hv, he]
  | append_singleton steps pd ih =>
    intro h3 hvalid
    set G := steps.foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) ({(0, 0)} : Finset (ℤ × ℤ))
    set c := pd.1 + dirVec pd.2
    have hH_eq : (steps ++ [pd]).foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) ({(0, 0)} : Finset (ℤ × ℤ)) =
        insert c G := by simp [G, c]
    rw [hH_eq] at h3 ⊢
    have hG3 : ∀ x ∈ G, (3 : ℤ) ∣ x.1 - x.2 := fun x hx => h3 x (Finset.mem_insert_of_mem hx)
    have hGvalid : ∀ i (hi : i < steps.length),
        let Gi := (steps.take i).foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) ({(0, 0)} : Finset (ℤ × ℤ))
        let pdi := steps[i]
        pdi.1 ∈ Gi ∧ pdi.1 + dirVec pdi.2 ∉ Gi ∧
        ∀ q ∈ Gi, q ≠ pdi.1 → (pdi.1 + dirVec pdi.2) - q ∉ cellDir := by
      intro i hi
      have h := hvalid i (by simp; omega)
      simpa [List.take_append_of_le_length (Nat.le_of_lt hi), List.getElem_append_left hi] using h
    have hGhex : IsHexagonalSystem G := ih hG3 hGvalid
    have hlast := hvalid steps.length (by simp)
    simp only [List.take_left, List.getElem_concat_length] at hlast
    rcases hlast with ⟨hpG, hcNotG, hnotAdj⟩
    have hdisj : ∀ q ∈ G, q ≠ pd.1 → Disjoint (corners c) (corners q) := by
      intro q hq hne
      rw [corners_disjoint_iff (h3 c (Finset.mem_insert_self _ _)) (hG3 q hq)]
      refine ⟨by rintro rfl; exact hcNotG hq, fun hmem => hnotAdj q hq hne ?_⟩
      simpa [neg_sub] using neg_mem_cellDir hmem
    have heuler := insert_leaf_euler hpG hcNotG rfl hdisj
    refine ⟨Finset.insert_nonempty _ _, h3, ?_, ?_⟩
    · intro x hx y hy
      have hstep_pc : Relation.ReflTransGen (fun a b => b ∈ insert c G ∧ b - a ∈ cellDir) pd.1 c :=
        Relation.ReflTransGen.single ⟨Finset.mem_insert_self _ _, by
          simp [c, dirVec_mem_cellDir]⟩
      have hstep_cp : Relation.ReflTransGen (fun a b => b ∈ insert c G ∧ b - a ∈ cellDir) c pd.1 :=
        Relation.ReflTransGen.single ⟨Finset.mem_insert_of_mem hpG, by
          have : pd.1 - c = -dirVec pd.2 := by ext <;> simp [c]
          rw [this]; exact neg_mem_cellDir (dirVec_mem_cellDir _)⟩
      have hG_lift : ∀ a ∈ G, ∀ b ∈ G,
          Relation.ReflTransGen (fun u v => v ∈ insert c G ∧ v - u ∈ cellDir) a b := by
        intro a ha b hb
        have hp := hGhex.2.2.1 a ha b hb
        clear hb
        induction hp with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail ⟨Finset.mem_insert_of_mem hstep.1, hstep.2⟩
      rcases Finset.mem_insert.mp hx with rfl | hxG <;>
        rcases Finset.mem_insert.mp hy with rfl | hyG
      · exact Relation.ReflTransGen.refl
      · exact hstep_cp.trans (hG_lift pd.1 hpG y hyG)
      · exact (hG_lift x hxG pd.1 hpG).trans hstep_pc
      · exact hG_lift x hxG y hyG
    · rw [heuler.1, heuler.2, Finset.card_insert_of_notMem hcNotG]
      have hGeul := hGhex.2.2.2
      dsimp only [G] at hGeul ⊢
      omega

-- ============================================================================
-- Section 6: Concrete 52-hexagon counterexample `H₅₂`
-- ============================================================================

private def leaf : OptArm := .some .none .none
private def L (t : OptArm) : OptArm := .some t .none
private def R (t : OptArm) : OptArm := .some .none t
private def B (l r : OptArm) : OptArm := .some l r

/-- The 17-hexagon kinked arm `A₀`. -/
private def armTree : OptArm :=
  L (R (B (L (B (R (R (L leaf))) (R leaf))) (L (B (R leaf) (L leaf)))))

private def H0 : Finset (ℤ × ℤ) := armTree.hset (dirVec 0) 0
private def H2 : Finset (ℤ × ℤ) := armTree.hset (dirVec 2) 2
private def H4 : Finset (ℤ × ℤ) := armTree.hset (dirVec 4) 4
private def H52 : Finset (ℤ × ℤ) := insert (0, 0) (H0 ∪ H2 ∪ H4)

private def isCellDirBool (v : ℤ × ℤ) : Bool :=
  v == (2, -1) || v == (1, 1) || v == (-1, 2) || v == (-2, 1) || v == (-1, -1) || v == (1, -2)

private lemma isCellDirBool_iff (v : ℤ × ℤ) : isCellDirBool v = true ↔ v ∈ cellDir := by
  simp [isCellDirBool, cellDir]; tauto

private def checkWP : OptArm → (ℤ × ℤ) → Fin 6 → Bool
  | .none, _, _ => true
  | .some l r, c, d =>
    ((c.1 - c.2) % 3 == 0) &&
    (let cl := c + dirVec (d + 1)
     let cs := l.centers cl (d + 1)
     checkWP l cl (d + 1) &&
     !(cs.contains c) &&
     cs.all fun x => (x == cl) || ((x != c) && !isCellDirBool (x - c))) &&
    (let cr := c + dirVec (d + 5)
     let cs := r.centers cr (d + 5)
     checkWP r cr (d + 5) &&
     !(cs.contains c) &&
     cs.all fun x => (x == cr) || ((x != c) && !isCellDirBool (x - c))) &&
    (let csL := l.centers (c + dirVec (d + 1)) (d + 1)
     let csR := r.centers (c + dirVec (d + 5)) (d + 5)
     csL.all fun x => csR.all fun y => (x != y) && !isCellDirBool (y - x))

private lemma wellPlaced_of_checkWP {t : OptArm} {c : ℤ × ℤ} {d : Fin 6}
    (h : checkWP t c d = true) : t.WellPlaced c d := by
  induction t generalizing c d with
  | none => trivial
  | some l r ihl ihr =>
    simp only [checkWP, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h3, hl⟩, hr⟩, hlr⟩
    have hc3 : (3 : ℤ) ∣ c.1 - c.2 := Int.dvd_of_emod_eq_zero (by simpa using h3)
    have hL :
        let cl := c + dirVec (d + 1)
        l.WellPlaced cl (d + 1) ∧ c ∉ l.hset cl (d + 1) ∧
        ∀ x ∈ l.hset cl (d + 1), x ≠ cl → Disjoint (corners c) (corners x) := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, bne_iff_ne] at hl
      have hwp := ihl hl.1.1
      refine ⟨hwp, ?_, fun x hx hne => ?_⟩
      · intro hcM; rw [OptArm.hset, List.mem_toFinset] at hcM
        have : (l.centers (c + dirVec (d + 1)) (d + 1)).contains c = true :=
          List.contains_iff_mem.mpr hcM
        rw [this] at hl; exact Bool.false_ne_true hl.1.2.symm
      · rw [OptArm.hset, List.mem_toFinset] at hx
        have h1 := hl.2 x hx
        rcases h1 with rfl | ⟨hne', hnd⟩
        · exact absurd rfl hne
        · rw [corners_disjoint_iff hc3 (OptArm.wellPlaced_div3 hwp x (List.mem_toFinset.mpr hx))]
          refine ⟨hne'.symm, fun hcd => ?_⟩
          rw [← isCellDirBool_iff] at hcd
          simp [hcd] at hnd
    have hR :
        let cr := c + dirVec (d + 5)
        r.WellPlaced cr (d + 5) ∧ c ∉ r.hset cr (d + 5) ∧
        ∀ x ∈ r.hset cr (d + 5), x ≠ cr → Disjoint (corners c) (corners x) := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, bne_iff_ne] at hr
      have hwp := ihr hr.1.1
      refine ⟨hwp, ?_, fun x hx hne => ?_⟩
      · intro hcM; rw [OptArm.hset, List.mem_toFinset] at hcM
        have : (r.centers (c + dirVec (d + 5)) (d + 5)).contains c = true :=
          List.contains_iff_mem.mpr hcM
        rw [this] at hr; exact Bool.false_ne_true hr.1.2.symm
      · rw [OptArm.hset, List.mem_toFinset] at hx
        have h1 := hr.2 x hx
        rcases h1 with rfl | ⟨hne', hnd⟩
        · exact absurd rfl hne
        · rw [corners_disjoint_iff hc3 (OptArm.wellPlaced_div3 hwp x (List.mem_toFinset.mpr hx))]
          refine ⟨hne'.symm, fun hcd => ?_⟩
          rw [← isCellDirBool_iff] at hcd
          simp [hcd] at hnd
    have hLR :
        ∀ x ∈ l.hset (c + dirVec (d + 1)) (d + 1),
          ∀ y ∈ r.hset (c + dirVec (d + 5)) (d + 5), Disjoint (corners x) (corners y) := by
      simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hlr
      intro x hx y hy
      rw [OptArm.hset, List.mem_toFinset] at hx hy
      obtain ⟨hne, hnd⟩ := hlr x hx y hy
      rw [corners_disjoint_iff
        (OptArm.wellPlaced_div3 hL.1 x (List.mem_toFinset.mpr hx))
        (OptArm.wellPlaced_div3 hR.1 y (List.mem_toFinset.mpr hy))]
      refine ⟨hne, fun hcd => ?_⟩
      rw [← isCellDirBool_iff] at hcd
      simp [hcd] at hnd
    exact ⟨hc3, hL, hR, hLR⟩

private lemma arm0_wp : armTree.WellPlaced (dirVec 0) 0 :=
  wellPlaced_of_checkWP (by decide)

private lemma arm2_wp : armTree.WellPlaced (dirVec 2) 2 :=
  wellPlaced_of_checkWP (by decide)

private lemma arm4_wp : armTree.WellPlaced (dirVec 4) 4 :=
  wellPlaced_of_checkWP (by decide)

private lemma arms_pairwise_corners_disjoint :
    (∀ x ∈ H0, ∀ y ∈ H2, Disjoint (corners x) (corners y)) ∧
    (∀ x ∈ H0, ∀ y ∈ H4, Disjoint (corners x) (corners y)) ∧
    (∀ x ∈ H2, ∀ y ∈ H4, Disjoint (corners x) (corners y)) ∧
    ((0, 0) ∉ H0 ∧ (0, 0) ∉ H2 ∧ (0, 0) ∉ H4) ∧
    (∀ x ∈ H0, x ≠ dirVec 0 → Disjoint (corners (0, 0)) (corners x)) ∧
    (∀ x ∈ H2, x ≠ dirVec 2 → Disjoint (corners (0, 0)) (corners x)) ∧
    (∀ x ∈ H4, x ≠ dirVec 4 → Disjoint (corners (0, 0)) (corners x)) := by
  have hcheck :
      (((armTree.centers (dirVec 0) 0).all fun x =>
        (armTree.centers (dirVec 2) 2).all fun y => (x != y) && !isCellDirBool (y - x)) &&
      ((armTree.centers (dirVec 0) 0).all fun x =>
        (armTree.centers (dirVec 4) 4).all fun y => (x != y) && !isCellDirBool (y - x)) &&
      ((armTree.centers (dirVec 2) 2).all fun x =>
        (armTree.centers (dirVec 4) 4).all fun y => (x != y) && !isCellDirBool (y - x)) &&
      !((armTree.centers (dirVec 0) 0).contains (0, 0)) &&
      !((armTree.centers (dirVec 2) 2).contains (0, 0)) &&
      !((armTree.centers (dirVec 4) 4).contains (0, 0)) &&
      ((armTree.centers (dirVec 0) 0).all fun x =>
        (x == dirVec 0) || ((x != (0, 0)) && !isCellDirBool x)) &&
      ((armTree.centers (dirVec 2) 2).all fun x =>
        (x == dirVec 2) || ((x != (0, 0)) && !isCellDirBool x)) &&
      ((armTree.centers (dirVec 4) 4).all fun x =>
        (x == dirVec 4) || ((x != (0, 0)) && !isCellDirBool x))) = true := by decide
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨h02, h04⟩, h24⟩, hn0⟩, hn2⟩, hn4⟩, hr0⟩, hr2⟩, hr4⟩
  have h03 : (3 : ℤ) ∣ (0 : ℤ) - 0 := by decide
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [H0, OptArm.hset, List.mem_toFinset] at hx
    rw [H2, OptArm.hset, List.mem_toFinset] at hy
    obtain ⟨hne, hnd⟩ := h02 x hx y hy
    rw [corners_disjoint_iff (OptArm.wellPlaced_div3 arm0_wp x (List.mem_toFinset.mpr hx))
      (OptArm.wellPlaced_div3 arm2_wp y (List.mem_toFinset.mpr hy))]
    exact ⟨hne, fun h => by rw [← isCellDirBool_iff] at h; simp [h] at hnd⟩
  · intro x hx y hy
    rw [H0, OptArm.hset, List.mem_toFinset] at hx
    rw [H4, OptArm.hset, List.mem_toFinset] at hy
    obtain ⟨hne, hnd⟩ := h04 x hx y hy
    rw [corners_disjoint_iff (OptArm.wellPlaced_div3 arm0_wp x (List.mem_toFinset.mpr hx))
      (OptArm.wellPlaced_div3 arm4_wp y (List.mem_toFinset.mpr hy))]
    exact ⟨hne, fun h => by rw [← isCellDirBool_iff] at h; simp [h] at hnd⟩
  · intro x hx y hy
    rw [H2, OptArm.hset, List.mem_toFinset] at hx
    rw [H4, OptArm.hset, List.mem_toFinset] at hy
    obtain ⟨hne, hnd⟩ := h24 x hx y hy
    rw [corners_disjoint_iff (OptArm.wellPlaced_div3 arm2_wp x (List.mem_toFinset.mpr hx))
      (OptArm.wellPlaced_div3 arm4_wp y (List.mem_toFinset.mpr hy))]
    exact ⟨hne, fun h => by rw [← isCellDirBool_iff] at h; simp [h] at hnd⟩
  · intro h; rw [H0, OptArm.hset, List.mem_toFinset] at h
    have := List.contains_iff_mem.mpr h; rw [this] at hn0; exact Bool.false_ne_true hn0.symm
  · intro h; rw [H2, OptArm.hset, List.mem_toFinset] at h
    have := List.contains_iff_mem.mpr h; rw [this] at hn2; exact Bool.false_ne_true hn2.symm
  · intro h; rw [H4, OptArm.hset, List.mem_toFinset] at h
    have := List.contains_iff_mem.mpr h; rw [this] at hn4; exact Bool.false_ne_true hn4.symm
  · intro x hx hne
    rw [H0, OptArm.hset, List.mem_toFinset] at hx
    rcases hr0 x hx with rfl | ⟨hne0, hnd⟩
    · exact absurd rfl hne
    · rw [corners_disjoint_iff h03 (OptArm.wellPlaced_div3 arm0_wp x (List.mem_toFinset.mpr hx))]
      exact ⟨hne0.symm, fun h => by
        rw [sub_zero_pair, ← isCellDirBool_iff] at h; simp [h] at hnd⟩
  · intro x hx hne
    rw [H2, OptArm.hset, List.mem_toFinset] at hx
    rcases hr2 x hx with rfl | ⟨hne0, hnd⟩
    · exact absurd rfl hne
    · rw [corners_disjoint_iff h03 (OptArm.wellPlaced_div3 arm2_wp x (List.mem_toFinset.mpr hx))]
      exact ⟨hne0.symm, fun h => by
        rw [sub_zero_pair, ← isCellDirBool_iff] at h; simp [h] at hnd⟩
  · intro x hx hne
    rw [H4, OptArm.hset, List.mem_toFinset] at hx
    rcases hr4 x hx with rfl | ⟨hne0, hnd⟩
    · exact absurd rfl hne
    · rw [corners_disjoint_iff h03 (OptArm.wellPlaced_div3 arm4_wp x (List.mem_toFinset.mpr hx))]
      exact ⟨hne0.symm, fun h => by
        rw [sub_zero_pair, ← isCellDirBool_iff] at h; simp [h] at hnd⟩

/-- Preorder construction steps for an `OptArm`. -/
private def OptArm.steps : OptArm → (ℤ × ℤ) → Fin 6 → List ((ℤ × ℤ) × Fin 6)
  | .none, _, _ => []
  | .some l r, c, d =>
    (match l with
      | .none => []
      | .some _ _ => (c, d + 1) :: l.steps (c + dirVec (d + 1)) (d + 1)) ++
    (match r with
      | .none => []
      | .some _ _ => (c, d + 5) :: r.steps (c + dirVec (d + 5)) (d + 5))

private def steps52 : List ((ℤ × ℤ) × Fin 6) :=
  ((0, 0), 0) :: armTree.steps (dirVec 0) 0 ++
  ((0, 0), 2) :: armTree.steps (dirVec 2) 2 ++
  ((0, 0), 4) :: armTree.steps (dirVec 4) 4

private def checkChain (steps : List ((ℤ × ℤ) × Fin 6)) : Bool :=
  let rec go (seen : List (ℤ × ℤ)) : List ((ℤ × ℤ) × Fin 6) → Bool
    | [] => true
    | (p, d) :: rest =>
      let c := p + dirVec d
      seen.contains p &&
      !(seen.contains c) &&
      (seen.all fun q => (q == p) || !isCellDirBool (c - q)) &&
      go (c :: seen) rest
  go [(0, 0)] steps

private lemma checkChain_go_valid :
    ∀ (steps : List ((ℤ × ℤ) × Fin 6)) (seen : List (ℤ × ℤ)),
      checkChain.go seen steps = true →
      ∀ i (hi : i < steps.length),
        let G := (steps.take i).foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) seen.toFinset
        let pd := steps[i]
        pd.1 ∈ G ∧ pd.1 + dirVec pd.2 ∉ G ∧
        ∀ q ∈ G, q ≠ pd.1 → (pd.1 + dirVec pd.2) - q ∉ cellDir := by
  intro steps
  induction steps with
  | nil => intro _ _ i hi; simp at hi
  | cons hd tl ih =>
    intro seen hgo i hi
    rcases hd with ⟨p, d⟩
    simp only [checkChain.go, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq] at hgo
    rcases hgo with ⟨⟨⟨hp, hc⟩, hall⟩, hrest⟩
    cases i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero]
      refine ⟨List.mem_toFinset.mpr (List.contains_iff_mem.mp hp), ?_, ?_⟩
      · intro h; rw [List.mem_toFinset] at h
        have := List.contains_iff_mem.mpr h; rw [this] at hc; exact Bool.false_ne_true hc.symm
      · intro q hq hne hcd
        rw [List.mem_toFinset] at hq
        rcases hall q hq with rfl | hnd
        · exact hne rfl
        · rw [← isCellDirBool_iff] at hcd; simp [hcd] at hnd
    | succ i =>
      have h := ih ((p + dirVec d) :: seen) hrest i (by simpa using hi)
      simpa [List.take_succ_cons, List.foldl_cons, List.toFinset_cons] using h

private lemma steps52_foldl_eq :
    steps52.foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) {(0, 0)} = H52 := by
  have h1 : (steps52.foldl (fun G pd => (pd.1 + dirVec pd.2) :: G) [(0, 0)]).toFinset = H52 := by
    have hlist : ∀ x, x ∈ steps52.foldl (fun G pd => (pd.1 + dirVec pd.2) :: G) [(0, 0)] ↔
        x ∈ ((0, 0) :: armTree.centers (dirVec 0) 0 ++ armTree.centers (dirVec 2) 2 ++
          armTree.centers (dirVec 4) 4) := by
      have hboth :
          ((steps52.foldl (fun G pd => (pd.1 + dirVec pd.2) :: G) [(0, 0)]).all
            (fun x => ((0, 0) :: armTree.centers (dirVec 0) 0 ++ armTree.centers (dirVec 2) 2 ++
              armTree.centers (dirVec 4) 4).contains x) &&
          (((0, 0) :: armTree.centers (dirVec 0) 0 ++ armTree.centers (dirVec 2) 2 ++
            armTree.centers (dirVec 4) 4).all
            (fun x => (steps52.foldl (fun G pd => (pd.1 + dirVec pd.2) :: G) [(0, 0)]).contains x))) = true := by
        decide
      rcases Bool.and_eq_true _ _ |>.mp hboth with ⟨hL, hR⟩
      intro x
      exact ⟨fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp hL x hx),
        fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp hR x hx)⟩
    ext x
    rw [List.mem_toFinset, hlist x]
    simp [H52, H0, H2, H4, OptArm.hset]
  have hfold : ∀ (l : List ((ℤ × ℤ) × Fin 6)) (acc : List (ℤ × ℤ)),
      l.foldl (fun G pd => insert (pd.1 + dirVec pd.2) G) acc.toFinset =
        (l.foldl (fun G pd => (pd.1 + dirVec pd.2) :: G) acc).toFinset := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [← List.toFinset_cons, ih]
  rw [← h1]
  simpa using hfold steps52 [(0, 0)]

private lemma H52_isHexagonalSystem : IsHexagonalSystem H52 := by
  rw [← steps52_foldl_eq]
  refine leaf_chain_isHexagonalSystem steps52 ?_ ?_
  · rw [steps52_foldl_eq]
    intro c hc
    simp only [H52, Finset.mem_insert, Finset.mem_union] at hc
    rcases hc with rfl | (hc0 | hc2) | hc4
    · decide
    · exact OptArm.wellPlaced_div3 arm0_wp c hc0
    · exact OptArm.wellPlaced_div3 arm2_wp c hc2
    · exact OptArm.wellPlaced_div3 arm4_wp c hc4
  · have hcc : checkChain steps52 = true := by decide
    have hsing : ([(0, 0)] : List (ℤ × ℤ)).toFinset = {(0, 0)} := by simp
    simpa [hsing] using checkChain_go_valid steps52 [(0, 0)] hcc

-- ============================================================================
-- Section 7: `IsResonant H52 S ↔ IsIndep H52 S` and exact counts at k = 25, 26, 27
-- ============================================================================

private lemma isPM_to_resonant {H S : Finset (ℤ × ℤ)} {M : Finset ((ℤ × ℤ) × (ℤ × ℤ))}
    (hPM : IsPM H (verts H \ verts S) M) :
    M ⊆ dedges H ∧ (∀ e ∈ M, e.1 ∉ verts S ∧ e.2 ∉ verts S) ∧
    ∀ v ∈ verts H, v ∉ verts S → ∃! e, e ∈ M ∧ (e.1 = v ∨ e.2 = v) :=
  ⟨hPM.1, fun e he => ⟨(Finset.mem_sdiff.mp (hPM.2.1 e he).1).2,
    (Finset.mem_sdiff.mp (hPM.2.1 e he).2).2⟩, fun v hv hvn =>
    hPM.2.2 v (Finset.mem_sdiff.mpr ⟨hv, hvn⟩)⟩

private lemma H52_isResonant_iff (S : Finset (ℤ × ℤ)) :
    IsResonant H52 S ↔ IsIndep H52 S := by
  constructor
  · rintro ⟨hsub, hdisj, _⟩; exact ⟨hsub, hdisj⟩
  · intro hS
    refine ⟨hS.1, hS.2, ?_⟩
    have hdisj_all := arms_pairwise_corners_disjoint
    have h0sub : H0 ⊆ H52 := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have h2sub : H2 ⊆ H52 := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have h4sub : H4 ⊆ H52 := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    have hdisj_v02 : Disjoint (verts H0) (verts H2) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [verts, Finset.mem_biUnion] at h1 h2
      rcases h1 with ⟨x, hx, hvx⟩; rcases h2 with ⟨y, hy, hvy⟩
      exact Finset.disjoint_left.mp (hdisj_all.1 x hx y hy) hvx hvy
    have hdisj_v04 : Disjoint (verts H0) (verts H4) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [verts, Finset.mem_biUnion] at h1 h2
      rcases h1 with ⟨x, hx, hvx⟩; rcases h2 with ⟨y, hy, hvy⟩
      exact Finset.disjoint_left.mp (hdisj_all.2.1 x hx y hy) hvx hvy
    have hdisj_v24 : Disjoint (verts H2) (verts H4) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [verts, Finset.mem_biUnion] at h1 h2
      rcases h1 with ⟨x, hx, hvx⟩; rcases h2 with ⟨y, hy, hvy⟩
      exact Finset.disjoint_left.mp (hdisj_all.2.2.1 x hx y hy) hvx hvy
    have hE0_sub : sharedCorners (0, 0) 0 ⊆ verts H0 := fun v hv => by
      simp only [verts, Finset.mem_biUnion]
      refine ⟨dirVec 0, OptArm.root_mem_hset _ _ _ _, ?_⟩
      have : v ∈ corners (0, 0) ∩ corners ((0, 0) + dirVec 0) := by
        rw [corners_inter_adj]; exact hv
      rw [zero_pair_add] at this
      exact (Finset.mem_inter.mp this).2
    have hE2_sub : sharedCorners (0, 0) 2 ⊆ verts H2 := fun v hv => by
      simp only [verts, Finset.mem_biUnion]
      refine ⟨dirVec 2, OptArm.root_mem_hset _ _ _ _, ?_⟩
      have : v ∈ corners (0, 0) ∩ corners ((0, 0) + dirVec 2) := by
        rw [corners_inter_adj]; exact hv
      rw [zero_pair_add] at this
      exact (Finset.mem_inter.mp this).2
    have hE4_sub : sharedCorners (0, 0) 4 ⊆ verts H4 := fun v hv => by
      simp only [verts, Finset.mem_biUnion]
      refine ⟨dirVec 4, OptArm.root_mem_hset _ _ _ _, ?_⟩
      have : v ∈ corners (0, 0) ∩ corners ((0, 0) + dirVec 4) := by
        rw [corners_inter_adj]; exact hv
      rw [zero_pair_add] at this
      exact (Finset.mem_inter.mp this).2
    have hvH52 : verts H52 = verts H0 ∪ verts H2 ∪ verts H4 := by
      have hc0 : corners (0, 0) ⊆ verts H0 ∪ verts H2 ∪ verts H4 := by
        rw [corners_partition_root.1]
        exact Finset.union_subset (Finset.union_subset
          (hE0_sub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (hE2_sub.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
          (hE4_sub.trans Finset.subset_union_right)
      simp only [H52, verts, Finset.biUnion_insert, Finset.union_biUnion]
      exact Finset.union_eq_right.mpr hc0
    set S0 := S ∩ H0
    set S2 := S ∩ H2
    set S4 := S ∩ H4
    have hS0_ind : IsIndep H0 S0 :=
      ⟨Finset.inter_subset_right, fun x hx y hy hne =>
        hS.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩
    have hS2_ind : IsIndep H2 S2 :=
      ⟨Finset.inter_subset_right, fun x hx y hy hne =>
        hS.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩
    have hS4_ind : IsIndep H4 S4 :=
      ⟨Finset.inter_subset_right, fun x hx y hy hne =>
        hS.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩
    have hvS0_sub : verts S0 ⊆ verts H0 :=
      Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right
    have hvS2_sub : verts S2 ⊆ verts H2 :=
      Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right
    have hvS4_sub : verts S4 ⊆ verts H4 :=
      Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right
    by_cases h0S : (0, 0) ∈ S
    · -- Root (0, 0) ∈ S: use (B) matchings on all 3 arms
      have hnr0 : dirVec 0 ∉ S0 := fun h => by
        have hdisj := hS.2 (0, 0) h0S _ (Finset.mem_inter.mp h).1 (by decide)
        have hv : (sharedPair (0, 0) 0).1 ∈ corners (0, 0) ∩ corners ((0, 0) + dirVec 0) := by
          rw [corners_inter_adj]; exact Finset.mem_insert_self _ _
        rw [zero_pair_add] at hv
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
      have hnr2 : dirVec 2 ∉ S2 := fun h => by
        have hdisj := hS.2 (0, 0) h0S _ (Finset.mem_inter.mp h).1 (by decide)
        have hv : (sharedPair (0, 0) 2).1 ∈ corners (0, 0) ∩ corners ((0, 0) + dirVec 2) := by
          rw [corners_inter_adj]; exact Finset.mem_insert_self _ _
        rw [zero_pair_add] at hv
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
      have hnr4 : dirVec 4 ∉ S4 := fun h => by
        have hdisj := hS.2 (0, 0) h0S _ (Finset.mem_inter.mp h).1 (by decide)
        have hv : (sharedPair (0, 0) 4).1 ∈ corners (0, 0) ∩ corners ((0, 0) + dirVec 4) := by
          rw [corners_inter_adj]; exact Finset.mem_insert_self _ _
        rw [zero_pair_add] at hv
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
      obtain ⟨M0, hM0⟩ := (OptArm.wellPlaced_matching arm0_wp S0 hS0_ind).2 (by decide) hnr0
      obtain ⟨M2, hM2⟩ := (OptArm.wellPlaced_matching arm2_wp S2 hS2_ind).2 (by decide) hnr2
      obtain ⟨M4, hM4⟩ := (OptArm.wellPlaced_matching arm4_wp S4 hS4_ind).2 (by decide) hnr4
      have heq0 : sharedCorners (dirVec 0) (0 + 3) = sharedCorners (0, 0) 0 := by
        simpa only [zero_pair_add] using sharedCorners_opp (0, 0) 0
      have heq2 : sharedCorners (dirVec 2) (2 + 3) = sharedCorners (0, 0) 2 := by
        simpa only [zero_pair_add] using sharedCorners_opp (0, 0) 2
      have heq4 : sharedCorners (dirVec 4) (4 + 3) = sharedCorners (0, 0) 4 := by
        simpa only [zero_pair_add] using sharedCorners_opp (0, 0) 4
      rw [heq0] at hM0; rw [heq2] at hM2; rw [heq4] at hM4
      have hS_eq : S = insert (0, 0) (S0 ∪ S2 ∪ S4) := by
        ext x; simp only [S0, S2, S4, Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx; have := hS.1 hx
          simp only [H52, Finset.mem_insert, Finset.mem_union] at this
          rcases this with rfl | (h | h) | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl ⟨hx, h⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨hx, h⟩))
          · exact Or.inr (Or.inr ⟨hx, h⟩)
        · rintro (rfl | (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> first | exact h0S | exact hx
      have hV_eq : verts H52 \ verts S =
          (((verts H0 \ verts S0) \ sharedCorners (0, 0) 0) ∪
           ((verts H2 \ verts S2) \ sharedCorners (0, 0) 2)) ∪
           ((verts H4 \ verts S4) \ sharedCorners (0, 0) 4) := by
        have hvS : verts S = corners (0, 0) ∪ verts S0 ∪ verts S2 ∪ verts S4 := by
          rw [hS_eq]; simp [verts, Finset.biUnion_insert, Finset.union_biUnion, Finset.union_assoc]
        have d02 := Finset.disjoint_left.mp hdisj_v02
        have d04 := Finset.disjoint_left.mp hdisj_v04
        have d24 := Finset.disjoint_left.mp hdisj_v24
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union, hvH52, hvS, corners_partition_root.1]
        constructor
        · rintro ⟨(hv0 | hv2) | hv4, hvS'⟩
          · exact Or.inl (Or.inl ⟨⟨hv0, fun h => hvS' (Or.inl (Or.inl (Or.inr h)))⟩,
              fun h => hvS' (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))⟩)
          · exact Or.inl (Or.inr ⟨⟨hv2, fun h => hvS' (Or.inl (Or.inr h))⟩,
              fun h => hvS' (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))⟩)
          · exact Or.inr ⟨⟨hv4, fun h => hvS' (Or.inr h)⟩,
              fun h => hvS' (Or.inl (Or.inl (Or.inl (Or.inr h))))⟩
        · rintro ((⟨⟨hv0, hns0⟩, hne0⟩ | ⟨⟨hv2, hns2⟩, hne2⟩) | ⟨⟨hv4, hns4⟩, hne4⟩)
          · refine ⟨Or.inl (Or.inl hv0), ?_⟩
            rintro (((((h | h) | h) | h) | h) | h)
            · exact hne0 h
            · exact d02 hv0 (hE2_sub h)
            · exact d04 hv0 (hE4_sub h)
            · exact hns0 h
            · exact d02 hv0 (hvS2_sub h)
            · exact d04 hv0 (hvS4_sub h)
          · refine ⟨Or.inl (Or.inr hv2), ?_⟩
            rintro (((((h | h) | h) | h) | h) | h)
            · exact d02 (hE0_sub h) hv2
            · exact hne2 h
            · exact d24 hv2 (hE4_sub h)
            · exact d02 (hvS0_sub h) hv2
            · exact hns2 h
            · exact d24 hv2 (hvS4_sub h)
          · refine ⟨Or.inr hv4, ?_⟩
            rintro (((((h | h) | h) | h) | h) | h)
            · exact d04 (hE0_sub h) hv4
            · exact d24 (hE2_sub h) hv4
            · exact hne4 h
            · exact d04 (hvS0_sub h) hv4
            · exact d24 (hvS2_sub h) hv4
            · exact hns4 h
      refine ⟨(M0 ∪ M2) ∪ M4, isPM_to_resonant ?_⟩
      rw [hV_eq]
      have h02pm := isPM_union
        (hdisj_v02.mono (Finset.sdiff_subset.trans Finset.sdiff_subset)
          (Finset.sdiff_subset.trans Finset.sdiff_subset))
        (isPM_mono h0sub hM0) (isPM_mono h2sub hM2)
      refine isPM_union ?_ h02pm (isPM_mono h4sub hM4)
      exact Finset.disjoint_union_left.mpr
        ⟨hdisj_v04.mono (Finset.sdiff_subset.trans Finset.sdiff_subset)
          (Finset.sdiff_subset.trans Finset.sdiff_subset),
         hdisj_v24.mono (Finset.sdiff_subset.trans Finset.sdiff_subset)
          (Finset.sdiff_subset.trans Finset.sdiff_subset)⟩
    · -- Root (0, 0) ∉ S: use (A) matchings on all 3 arms
      obtain ⟨M0, hM0⟩ := (OptArm.wellPlaced_matching arm0_wp S0 hS0_ind).1
      obtain ⟨M2, hM2⟩ := (OptArm.wellPlaced_matching arm2_wp S2 hS2_ind).1
      obtain ⟨M4, hM4⟩ := (OptArm.wellPlaced_matching arm4_wp S4 hS4_ind).1
      have hS_eq : S = S0 ∪ S2 ∪ S4 := by
        ext x; simp only [S0, S2, S4, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx; have := hS.1 hx
          simp only [H52, Finset.mem_insert, Finset.mem_union] at this
          rcases this with rfl | (h | h) | h
          · exact absurd hx h0S
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hV_eq : verts H52 \ verts S =
          ((verts H0 \ verts S0) ∪ (verts H2 \ verts S2)) ∪ (verts H4 \ verts S4) := by
        have hvS : verts S = verts S0 ∪ verts S2 ∪ verts S4 := by
          rw [hS_eq]; simp [verts, Finset.union_biUnion]
        have d02 := Finset.disjoint_left.mp hdisj_v02
        have d04 := Finset.disjoint_left.mp hdisj_v04
        have d24 := Finset.disjoint_left.mp hdisj_v24
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union, hvH52, hvS]
        constructor
        · rintro ⟨(hv0 | hv2) | hv4, hvS'⟩
          · exact Or.inl (Or.inl ⟨hv0, fun h => hvS' (Or.inl (Or.inl h))⟩)
          · exact Or.inl (Or.inr ⟨hv2, fun h => hvS' (Or.inl (Or.inr h))⟩)
          · exact Or.inr ⟨hv4, fun h => hvS' (Or.inr h)⟩
        · rintro ((⟨hv0, hns0⟩ | ⟨hv2, hns2⟩) | ⟨hv4, hns4⟩)
          · refine ⟨Or.inl (Or.inl hv0), ?_⟩
            rintro ((h | h) | h)
            · exact hns0 h
            · exact d02 hv0 (hvS2_sub h)
            · exact d04 hv0 (hvS4_sub h)
          · refine ⟨Or.inl (Or.inr hv2), ?_⟩
            rintro ((h | h) | h)
            · exact d02 (hvS0_sub h) hv2
            · exact hns2 h
            · exact d24 hv2 (hvS4_sub h)
          · refine ⟨Or.inr hv4, ?_⟩
            rintro ((h | h) | h)
            · exact d04 (hvS0_sub h) hv4
            · exact d24 (hvS2_sub h) hv4
            · exact hns4 h
      refine ⟨(M0 ∪ M2) ∪ M4, isPM_to_resonant ?_⟩
      rw [hV_eq]
      have h02pm := isPM_union (hdisj_v02.mono Finset.sdiff_subset Finset.sdiff_subset)
        (isPM_mono h0sub hM0) (isPM_mono h2sub hM2)
      refine isPM_union ?_ h02pm (isPM_mono h4sub hM4)
      exact Finset.disjoint_union_left.mpr
        ⟨hdisj_v04.mono Finset.sdiff_subset Finset.sdiff_subset,
         hdisj_v24.mono Finset.sdiff_subset Finset.sdiff_subset⟩

private lemma three_arm_indep_count (A0 A2 A4 : Finset (ℤ × ℤ)) (p0 b0 : List ℕ)
    (h02 : ∀ x ∈ A0, ∀ y ∈ A2, Disjoint (corners x) (corners y))
    (h04 : ∀ x ∈ A0, ∀ y ∈ A4, Disjoint (corners x) (corners y))
    (h24 : ∀ x ∈ A2, ∀ y ∈ A4, Disjoint (corners x) (corners y))
    (hn0 : (0, 0) ∉ A0) (hn2 : (0, 0) ∉ A2) (hn4 : (0, 0) ∉ A4)
    (hr0 : ∀ x ∈ A0, x ≠ dirVec 0 → Disjoint (corners (0, 0)) (corners x))
    (hr2 : ∀ x ∈ A2, x ≠ dirVec 2 → Disjoint (corners (0, 0)) (corners x))
    (hr4 : ∀ x ∈ A4, x ≠ dirVec 4 → Disjoint (corners (0, 0)) (corners x))
    (htot0 : ∀ j, letI := Classical.decPred (IsIndep A0);
      (A0.powerset.filter fun S => IsIndep A0 S ∧ S.card = j).card = p0.getD j 0)
    (htot2 : ∀ j, letI := Classical.decPred (IsIndep A2);
      (A2.powerset.filter fun S => IsIndep A2 S ∧ S.card = j).card = p0.getD j 0)
    (htot4 : ∀ j, letI := Classical.decPred (IsIndep A4);
      (A4.powerset.filter fun S => IsIndep A4 S ∧ S.card = j).card = p0.getD j 0)
    (hno0 : ∀ j, letI := Classical.decPred (IsIndep A0);
      (A0.powerset.filter fun S => IsIndep A0 S ∧ dirVec 0 ∉ S ∧ S.card = j).card = b0.getD j 0)
    (hno2 : ∀ j, letI := Classical.decPred (IsIndep A2);
      (A2.powerset.filter fun S => IsIndep A2 S ∧ dirVec 2 ∉ S ∧ S.card = j).card = b0.getD j 0)
    (hno4 : ∀ j, letI := Classical.decPred (IsIndep A4);
      (A4.powerset.filter fun S => IsIndep A4 S ∧ dirVec 4 ∉ S ∧ S.card = j).card = b0.getD j 0)
    {k : ℕ} (hk : 0 < k) :
    letI := Classical.decPred (IsIndep (insert (0, 0) (A0 ∪ A2 ∪ A4)))
    ((insert (0, 0) (A0 ∪ A2 ∪ A4)).powerset.filter fun S =>
      IsIndep (insert (0, 0) (A0 ∪ A2 ∪ A4)) S ∧ S.card = k).card =
      (polyAdd (polyMul (polyMul p0 p0) p0) (0 :: polyMul (polyMul b0 b0) b0)).getD k 0 := by
  classical
  set H := insert (0, 0) (A0 ∪ A2 ∪ A4)
  have hdisj_02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h := h02 x hx1 x hx2
    have hne : (corners x).Nonempty := Finset.card_pos.mp (by rw [corners_card x]; omega)
    rcases hne with ⟨v, hv⟩
    exact Finset.disjoint_left.mp h hv hv
  have hdisj_04 : Disjoint A0 A4 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h := h04 x hx1 x hx2
    have hne : (corners x).Nonempty := Finset.card_pos.mp (by rw [corners_card x]; omega)
    rcases hne with ⟨v, hv⟩
    exact Finset.disjoint_left.mp h hv hv
  have hdisj_24 : Disjoint A2 A4 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h := h24 x hx1 x hx2
    have hne : (corners x).Nonempty := Finset.card_pos.mp (by rw [corners_card x]; omega)
    rcases hne with ⟨v, hv⟩
    exact Finset.disjoint_left.mp h hv hv
  have hdisj_02_4 : Disjoint (A0 ∪ A2) A4 := Finset.disjoint_union_left.mpr ⟨hdisj_04, hdisj_24⟩
  have h0_not : (0, 0) ∉ A0 ∪ A2 ∪ A4 := by simp [hn0, hn2, hn4]
  have hsplit : (H.powerset.filter fun S => IsIndep H S ∧ S.card = k) =
      (H.powerset.filter fun S => IsIndep H S ∧ (0, 0) ∉ S ∧ S.card = k) ∪
      (H.powerset.filter fun S => IsIndep H S ∧ (0, 0) ∈ S ∧ S.card = k) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : (0, 0) ∈ S <;> tauto
  rw [hsplit, Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_filter] at h1 h2
    exact h1.2.2.1 h2.2.2.1)]
  have hpartA : (H.powerset.filter fun S => IsIndep H S ∧ (0, 0) ∉ S ∧ S.card = k).card =
      (polyMul (polyMul p0 p0) p0).getD k 0 := by
    have heqA : (H.powerset.filter fun S => IsIndep H S ∧ (0, 0) ∉ S ∧ S.card = k) =
        ((A0 ∪ A2 ∪ A4).powerset.filter fun S =>
          (IsIndep A0 ((S ∩ (A0 ∪ A2)) ∩ A0) ∧ IsIndep A2 ((S ∩ (A0 ∪ A2)) ∩ A2)) ∧
          IsIndep A4 (S ∩ A4) ∧ S.card = k) := by
      ext S
      have hi1 : (S ∩ (A0 ∪ A2)) ∩ A0 = S ∩ A0 := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
      have hi2 : (S ∩ (A0 ∪ A2)) ∩ A2 = S ∩ A2 := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
      simp only [Finset.mem_filter, Finset.mem_powerset, hi1, hi2]
      constructor
      · rintro ⟨hSH, hInd, h0S, hcard⟩
        have hsub : S ⊆ A0 ∪ A2 ∪ A4 := fun x hx => by
          have := hSH hx; simp only [H, Finset.mem_insert] at this
          exact this.resolve_left (fun h => h0S (h ▸ hx))
        refine ⟨hsub,
          ⟨⟨Finset.inter_subset_right, fun x hx y hy hne =>
              hInd.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩,
           ⟨Finset.inter_subset_right, fun x hx y hy hne =>
              hInd.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩⟩,
          ⟨Finset.inter_subset_right, fun x hx y hy hne =>
              hInd.2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne⟩, hcard⟩
      · rintro ⟨hsub, ⟨hI0, hI2⟩, hI4, hcard⟩
        have hSH : S ⊆ H := hsub.trans (Finset.subset_insert _ _)
        refine ⟨hSH, ⟨hSH, fun x hx y hy hne => ?_⟩, fun h => h0_not (hsub h), hcard⟩
        rcases Finset.mem_union.mp (hsub hx) with hx02 | hx4 <;>
          rcases Finset.mem_union.mp (hsub hy) with hy02 | hy4
        · rcases Finset.mem_union.mp hx02 with hx0 | hx2 <;>
            rcases Finset.mem_union.mp hy02 with hy0 | hy2
          · exact hI0.2 x (Finset.mem_inter.mpr ⟨hx, hx0⟩) y (Finset.mem_inter.mpr ⟨hy, hy0⟩) hne
          · exact h02 x hx0 y hy2
          · exact (h02 y hy0 x hx2).symm
          · exact hI2.2 x (Finset.mem_inter.mpr ⟨hx, hx2⟩) y (Finset.mem_inter.mpr ⟨hy, hy2⟩) hne
        · rcases Finset.mem_union.mp hx02 with hx0 | hx2
          · exact h04 x hx0 y hy4
          · exact h24 x hx2 y hy4
        · rcases Finset.mem_union.mp hy02 with hy0 | hy2
          · exact (h04 y hy0 x hx4).symm
          · exact (h24 y hy2 x hx4).symm
        · exact hI4.2 x (Finset.mem_inter.mpr ⟨hx, hx4⟩) y (Finset.mem_inter.mpr ⟨hy, hy4⟩) hne
    rw [heqA, card_union_pairs hdisj_02_4
      (fun S1 => IsIndep A0 (S1 ∩ A0) ∧ IsIndep A2 (S1 ∩ A2)) (IsIndep A4), polyMul_getD]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h02c : ((A0 ∪ A2).powerset.filter fun S1 =>
        (IsIndep A0 (S1 ∩ A0) ∧ IsIndep A2 (S1 ∩ A2)) ∧ S1.card = i).card =
        (polyMul p0 p0).getD i 0 := by
      have heq02 : ((A0 ∪ A2).powerset.filter fun S1 =>
            (IsIndep A0 (S1 ∩ A0) ∧ IsIndep A2 (S1 ∩ A2)) ∧ S1.card = i) =
          ((A0 ∪ A2).powerset.filter fun S1 =>
            IsIndep A0 (S1 ∩ A0) ∧ IsIndep A2 (S1 ∩ A2) ∧ S1.card = i) := by
        ext S; simp only [Finset.mem_filter]; tauto
      rw [heq02, card_union_pairs hdisj_02 (IsIndep A0) (IsIndep A2), polyMul_getD]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htot0 j, htot2 (i - j)]
    rw [h02c, htot4 (k - i)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hpartB : (H.powerset.filter fun S => IsIndep H S ∧ (0, 0) ∈ S ∧ S.card = m + 1).card =
      (polyMul (polyMul b0 b0) b0).getD m 0 := by
    have hbij : (H.powerset.filter fun S => IsIndep H S ∧ (0, 0) ∈ S ∧ S.card = m + 1).card =
        ((A0 ∪ A2 ∪ A4).powerset.filter fun T =>
          ((IsIndep A0 ((T ∩ (A0 ∪ A2)) ∩ A0) ∧ dirVec 0 ∉ (T ∩ (A0 ∪ A2)) ∩ A0) ∧
           (IsIndep A2 ((T ∩ (A0 ∪ A2)) ∩ A2) ∧ dirVec 2 ∉ (T ∩ (A0 ∪ A2)) ∩ A2)) ∧
          (IsIndep A4 (T ∩ A4) ∧ dirVec 4 ∉ T ∩ A4) ∧ T.card = m).card := by
      refine Finset.card_bij (fun S _ => S.erase (0, 0)) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        rcases hS with ⟨hSH, hInd, h0S, hcard⟩
        have hTsub : S.erase (0, 0) ⊆ A0 ∪ A2 ∪ A4 := fun x hx => by
          rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
          have := hSH hxS; simp only [H, Finset.mem_insert] at this
          exact this.resolve_left hne
        have hnotd : ∀ d : Fin 6, dirVec d ∉ S := fun d hmem => by
          have hdisj := hInd.2 (0, 0) h0S (dirVec d) hmem (by fin_cases d <;> decide)
          have hv : (sharedPair (0, 0) d).1 ∈ corners (0, 0) ∩ corners ((0, 0) + dirVec d) := by
            rw [corners_inter_adj]; exact Finset.mem_insert_self _ _
          rw [zero_pair_add] at hv
          exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
        have h1 : (S.erase (0, 0) ∩ (A0 ∪ A2)) ∩ A0 = S.erase (0, 0) ∩ A0 := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
        have h2 : (S.erase (0, 0) ∩ (A0 ∪ A2)) ∩ A2 = S.erase (0, 0) ∩ A2 := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
        rw [h1, h2]
        refine ⟨hTsub,
          ⟨⟨⟨Finset.inter_subset_right, fun x hx y hy hne =>
              hInd.2 x (Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).1)
                y (Finset.mem_of_mem_erase (Finset.mem_inter.mp hy).1) hne⟩,
            fun h => hnotd 0 (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).1)⟩,
           ⟨⟨Finset.inter_subset_right, fun x hx y hy hne =>
              hInd.2 x (Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).1)
                y (Finset.mem_of_mem_erase (Finset.mem_inter.mp hy).1) hne⟩,
            fun h => hnotd 2 (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).1)⟩⟩,
          ⟨⟨Finset.inter_subset_right, fun x hx y hy hne =>
              hInd.2 x (Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).1)
                y (Finset.mem_of_mem_erase (Finset.mem_inter.mp hy).1) hne⟩,
            fun h => hnotd 4 (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).1)⟩,
          by rw [Finset.card_erase_of_mem h0S, hcard]; omega⟩
      · intro S1 hS1 S2 hS2 heq
        simp only [Finset.mem_filter] at hS1 hS2
        rw [← Finset.insert_erase hS1.2.2.1, ← Finset.insert_erase hS2.2.2.1, heq]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        have h1 : (T ∩ (A0 ∪ A2)) ∩ A0 = T ∩ A0 := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
        have h2 : (T ∩ (A0 ∪ A2)) ∩ A2 = T ∩ A2 := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
        rw [h1, h2] at hT
        rcases hT with ⟨hTsub, ⟨⟨hI0, hn0'⟩, ⟨hI2, hn2'⟩⟩, ⟨hI4, hn4'⟩, hcard⟩
        have h0T : (0, 0) ∉ T := fun h => h0_not (hTsub h)
        refine ⟨insert (0, 0) T, ?_, Finset.erase_insert h0T⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        have hSH : insert (0, 0) T ⊆ H := Finset.insert_subset_insert _ hTsub
        refine ⟨hSH, ⟨hSH, fun x hx y hy hne => ?_⟩, Finset.mem_insert_self _ _,
          by rw [Finset.card_insert_of_notMem h0T, hcard]⟩
        have h0_disj : ∀ z ∈ T, Disjoint (corners (0, 0)) (corners z) := by
          intro z hz
          rcases Finset.mem_union.mp (hTsub hz) with hz02 | hz4
          · rcases Finset.mem_union.mp hz02 with hz0 | hz2
            · exact hr0 z hz0 fun h => hn0' (Finset.mem_inter.mpr ⟨h ▸ hz, h ▸ hz0⟩)
            · exact hr2 z hz2 fun h => hn2' (Finset.mem_inter.mpr ⟨h ▸ hz, h ▸ hz2⟩)
          · exact hr4 z hz4 fun h => hn4' (Finset.mem_inter.mpr ⟨h ▸ hz, h ▸ hz4⟩)
        rcases Finset.mem_insert.mp hx with rfl | hxT <;>
          rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact absurd rfl hne
        · exact h0_disj y hyT
        · exact (h0_disj x hxT).symm
        · rcases Finset.mem_union.mp (hTsub hxT) with hx02 | hx4 <;>
            rcases Finset.mem_union.mp (hTsub hyT) with hy02 | hy4
          · rcases Finset.mem_union.mp hx02 with hx0 | hx2 <;>
              rcases Finset.mem_union.mp hy02 with hy0 | hy2
            · exact hI0.2 x (Finset.mem_inter.mpr ⟨hxT, hx0⟩) y (Finset.mem_inter.mpr ⟨hyT, hy0⟩) hne
            · exact h02 x hx0 y hy2
            · exact (h02 y hy0 x hx2).symm
            · exact hI2.2 x (Finset.mem_inter.mpr ⟨hxT, hx2⟩) y (Finset.mem_inter.mpr ⟨hyT, hy2⟩) hne
          · rcases Finset.mem_union.mp hx02 with hx0 | hx2
            · exact h04 x hx0 y hy4
            · exact h24 x hx2 y hy4
          · rcases Finset.mem_union.mp hy02 with hy0 | hy2
            · exact (h04 y hy0 x hx4).symm
            · exact (h24 y hy2 x hx4).symm
          · exact hI4.2 x (Finset.mem_inter.mpr ⟨hxT, hx4⟩) y (Finset.mem_inter.mpr ⟨hyT, hy4⟩) hne
    rw [hbij, card_union_pairs hdisj_02_4
      (fun S1 => (IsIndep A0 (S1 ∩ A0) ∧ dirVec 0 ∉ S1 ∩ A0) ∧
        (IsIndep A2 (S1 ∩ A2) ∧ dirVec 2 ∉ S1 ∩ A2))
      (fun S2 => IsIndep A4 S2 ∧ dirVec 4 ∉ S2), polyMul_getD]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h02c : ((A0 ∪ A2).powerset.filter fun S1 =>
        ((IsIndep A0 (S1 ∩ A0) ∧ dirVec 0 ∉ S1 ∩ A0) ∧
         (IsIndep A2 (S1 ∩ A2) ∧ dirVec 2 ∉ S1 ∩ A2)) ∧ S1.card = i).card =
        (polyMul b0 b0).getD i 0 := by
      have heq02 : ((A0 ∪ A2).powerset.filter fun S1 =>
            ((IsIndep A0 (S1 ∩ A0) ∧ dirVec 0 ∉ S1 ∩ A0) ∧
             (IsIndep A2 (S1 ∩ A2) ∧ dirVec 2 ∉ S1 ∩ A2)) ∧ S1.card = i) =
          ((A0 ∪ A2).powerset.filter fun S1 =>
            (IsIndep A0 (S1 ∩ A0) ∧ dirVec 0 ∉ S1 ∩ A0) ∧
            (IsIndep A2 (S1 ∩ A2) ∧ dirVec 2 ∉ S1 ∩ A2) ∧ S1.card = i) := by
        ext S; simp only [Finset.mem_filter]; tauto
      rw [heq02, card_union_pairs hdisj_02
        (fun S1 => IsIndep A0 S1 ∧ dirVec 0 ∉ S1)
        (fun S2 => IsIndep A2 S2 ∧ dirVec 2 ∉ S2), polyMul_getD]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0c : (A0.powerset.filter fun S1 => (IsIndep A0 S1 ∧ dirVec 0 ∉ S1) ∧ S1.card = j).card =
          (A0.powerset.filter fun S1 => IsIndep A0 S1 ∧ dirVec 0 ∉ S1 ∧ S1.card = j).card := by
        congr 1; ext S; simp only [Finset.mem_filter]; tauto
      have h2c : (A2.powerset.filter fun S2 => (IsIndep A2 S2 ∧ dirVec 2 ∉ S2) ∧ S2.card = i - j).card =
          (A2.powerset.filter fun S2 => IsIndep A2 S2 ∧ dirVec 2 ∉ S2 ∧ S2.card = i - j).card := by
        congr 1; ext S; simp only [Finset.mem_filter]; tauto
      rw [h0c, h2c, hno0 j, hno2 (i - j)]
    have h4c : (A4.powerset.filter fun S2 => (IsIndep A4 S2 ∧ dirVec 4 ∉ S2) ∧ S2.card = m - i).card =
        (A4.powerset.filter fun S2 => IsIndep A4 S2 ∧ dirVec 4 ∉ S2 ∧ S2.card = m - i).card := by
      congr 1; ext S; simp only [Finset.mem_filter]; tauto
    rw [h02c, h4c, hno4 (m - i)]
  rw [hpartA, hpartB, polyAdd_getD]
  rfl

private lemma OptArm.wellPlaced_tot_dp {t : OptArm} {c : ℤ × ℤ} {d : Fin 6}
    (hw : t.WellPlaced c d) (j : ℕ) :
    letI := Classical.decPred (IsIndep (t.hset c d))
    ((t.hset c d).powerset.filter fun S => IsIndep (t.hset c d) S ∧ S.card = j).card =
      (polyAdd (t.dp).1 (t.dp).2).getD j 0 := by
  classical
  have ih := OptArm.wellPlaced_dp hw j
  rw [polyAdd_getD, ← ih.1, ← ih.2]
  have hs : ((t.hset c d).powerset.filter fun S => IsIndep (t.hset c d) S ∧ S.card = j) =
      ((t.hset c d).powerset.filter fun S => IsIndep (t.hset c d) S ∧ c ∉ S ∧ S.card = j) ∪
      ((t.hset c d).powerset.filter fun S => IsIndep (t.hset c d) S ∧ c ∈ S ∧ S.card = j) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : c ∈ S <;> tauto
  rw [hs, Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_filter] at h1 h2
    exact h1.2.2.1 h2.2.2.1)]

private def poly52 : List ℕ :=
  let (b0, o0) := armTree.dp
  let p0 := polyAdd b0 o0
  polyAdd (polyMul (polyMul p0 p0) p0) (0 :: polyMul (polyMul b0 b0) b0)

private lemma s_H52_eq_poly52 {k : ℕ} (hk : 0 < k) :
    s H52 k = poly52.getD k 0 := by
  classical
  have hs_eq : s H52 k = (H52.powerset.filter fun S => IsIndep H52 S ∧ S.card = k).card := by
    rw [s, if_neg hk.ne']
    have hset : {S : Finset (ℤ × ℤ) | IsResonant H52 S ∧ S.card = k} =
        ↑(H52.powerset.filter fun S => IsIndep H52 S ∧ S.card = k) := by
      ext S
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
        H52_isResonant_iff]
      exact ⟨fun h => ⟨h.1.1, h⟩, fun h => h.2⟩
    rw [hset, Set.ncard_coe_finset]
  rw [hs_eq]
  have hd := arms_pairwise_corners_disjoint
  exact three_arm_indep_count H0 H2 H4 (polyAdd (armTree.dp).1 (armTree.dp).2) (armTree.dp).1
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1.1 hd.2.2.2.1.2.1 hd.2.2.2.1.2.2
    hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2
    (OptArm.wellPlaced_tot_dp arm0_wp)
    (OptArm.wellPlaced_tot_dp arm2_wp)
    (OptArm.wellPlaced_tot_dp arm4_wp)
    (fun j => (OptArm.wellPlaced_dp arm0_wp j).1)
    (fun j => (OptArm.wellPlaced_dp arm2_wp j).1)
    (fun j => (OptArm.wellPlaced_dp arm4_wp j).1) hk

theorem disproof : ¬ (∀ H : Finset (ℤ × ℤ), IsHexagonalSystem H →
    ∀ k : ℕ, s H k * s H (k + 2) ≤ s H (k + 1) ^ 2) := by
  intro hall
  have hle := hall H52 H52_isHexagonalSystem 25
  rw [s_H52_eq_poly52 (by decide), s_H52_eq_poly52 (by decide), s_H52_eq_poly52 (by decide)] at hle
  have h25 : poly52.getD 25 0 = 70806 := by decide
  have h26 : poly52.getD 26 0 = 261 := by decide
  have h27 : poly52.getD 27 0 = 1 := by decide
  rw [h25, h26, h27] at hle
  omega

end OMA.P_arxiv_1912_03680

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_03680.main) :=
  OMA.P_arxiv_1912_03680.disproof
