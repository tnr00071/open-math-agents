import OMAStatements.S_arxiv_2206_02940

/-!
Disproof of the O(n^2) running time conjecture for the K_4^(3)-bootstrap process
(Noel–Ranganathan, arXiv:2206.02940; disproved by Hartarsky–Lichev, arXiv:2208.13489).

For every `m = 6 * r` (`r ≥ 1`), we construct an explicit 3-uniform hypergraph `H₀` on
`9 * m` vertices whose `K_4^(3)`-bootstrap process activates a pure lexicographic 3D snake
of length `L = m^3 + m^2 + m - 3 ≥ m^3` one hyperedge per step, with zero spurious edges
ever created. Taking `r = 15 * C + 1` yields `runTime H₀ ≥ L > C * (9 * m)^2`.
-/

namespace OMA.P_arxiv_2206_02940

open OMA.S_arxiv_2206_02940

section AbstractStep

/-- One step of the `K_4^(3)`-bootstrap process on an arbitrary finite vertex type `α`. -/
private noncomputable def stepOn {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact H ∪ Finset.univ.filter (fun e : Finset α => e.card = 3 ∧
    ∃ S : Finset α, S.card = 4 ∧ e ⊆ S ∧
      ∀ f ∈ S.powerset, f.card = 3 → f ≠ e → f ∈ H)

private lemma mem_stepOn_iff {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} {e : Finset α} :
    e ∈ stepOn H ↔ e ∈ H ∨ (e.card = 3 ∧
      ∃ S : Finset α, S.card = 4 ∧ e ⊆ S ∧
        ∀ f ∈ S.powerset, f.card = 3 → f ≠ e → f ∈ H) := by
  classical
  simp [stepOn]

private lemma subset_step {n : ℕ} (H : Finset (Finset (Fin n))) : H ⊆ step H :=
  Finset.subset_union_left

private lemma exists_fixed_point {n : ℕ} (H : Finset (Finset (Fin n))) :
    ∃ t : ℕ, step^[t + 1] H = step^[t] H := by
  suffices ∀ k : ℕ, ∀ A : Finset (Finset (Fin n)),
      (Finset.univ : Finset (Finset (Fin n))).card - A.card ≤ k →
      ∃ t : ℕ, step^[t + 1] A = step^[t] A by
    exact this _ H le_rfl
  intro k
  induction k with
  | zero =>
    intro A hA
    refine ⟨0, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    have hle : (step A).card ≤ A.card := by
      have h1 : (step A).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
        Finset.card_le_univ _
      omega
    exact Finset.eq_of_subset_of_card_le (subset_step A) hle |>.symm
  | succ k ih =>
    intro A hA
    by_cases heq : step A = A
    · exact ⟨0, by simpa using heq⟩
    · have hss : A ⊂ step A := Finset.ssubset_iff_subset_ne.mpr ⟨subset_step A, Ne.symm heq⟩
      have hlt : A.card < (step A).card := Finset.card_lt_card hss
      have hle : (Finset.univ : Finset (Finset (Fin n))).card - (step A).card ≤ k := by omega
      rcases ih (step A) hle with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      simpa [Function.iterate_succ_apply] using ht

private def mapHyper {α : Type*} {n : ℕ} (eqv : α ≃ Fin n) :
    Finset (Finset α) ↪ Finset (Finset (Fin n)) :=
  (Finset.mapEmbedding (Finset.mapEmbedding eqv.toEmbedding).toEmbedding).toEmbedding

private lemma mem_mapHyper_iff {α : Type*} {n : ℕ} (eqv : α ≃ Fin n)
    (H : Finset (Finset α)) (e : Finset (Fin n)) :
    e ∈ mapHyper eqv H ↔ e.map eqv.symm.toEmbedding ∈ H := by
  change e ∈ H.map (Finset.mapEmbedding eqv.toEmbedding).toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    convert ha using 1
    ext x
    simp
  · intro h
    refine ⟨e.map eqv.symm.toEmbedding, h, ?_⟩
    ext x
    simp

private lemma step_mapHyper {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (eqv : α ≃ Fin n) (H : Finset (Finset α)) :
    step (mapHyper eqv H) = mapHyper eqv (stepOn H) := by
  classical
  ext e
  rw [mem_mapHyper_iff, mem_stepOn_iff]
  simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_mapHyper_iff]
  apply or_congr_right
  refine and_congr (by simp) ?_
  constructor
  · rintro ⟨S, hSc, heS, hS⟩
    refine ⟨S.map eqv.symm.toEmbedding, by simpa using hSc, Finset.map_subset_map.mpr heS, ?_⟩
    intro f hf hfc hne
    have hf' : f.map eqv.toEmbedding ∈ S.powerset := by
      rw [Finset.mem_powerset] at hf ⊢
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp (hf hy) with ⟨z, hz, hzy⟩
      have : eqv y = z := by simpa using (congrArg eqv hzy).symm
      show eqv y ∈ S
      rwa [this]
    have hne' : f.map eqv.toEmbedding ≠ e := by
      intro heq
      apply hne
      rw [← heq]
      ext x
      simp
    have hmem := hS (f.map eqv.toEmbedding) hf' (by simpa using hfc) hne'
    convert hmem using 1
    ext x
    simp
  · rintro ⟨S, hSc, heS, hS⟩
    refine ⟨S.map eqv.toEmbedding, by simpa using hSc, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_map]
      exact ⟨eqv.symm x, heS (Finset.mem_map.mpr ⟨x, hx, rfl⟩), by simp⟩
    · intro f hf hfc hne
      refine hS (f.map eqv.symm.toEmbedding) ?_ (by simpa using hfc) ?_
      · rw [Finset.mem_powerset] at hf ⊢
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_map.mp (hf hx) with ⟨z, hz, rfl⟩
        simpa using hz
      · intro heq
        apply hne
        ext x
        have := congrArg (fun s => eqv.symm x ∈ s) heq
        simpa using this

private lemma step_iterate_mapHyper {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (eqv : α ≃ Fin n) (H : Finset (Finset α)) (t : ℕ) :
    step^[t] (mapHyper eqv H) = mapHyper eqv (stepOn^[t] H) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_mapHyper]

end AbstractStep

section SnakeConstruction

/-- Vertex set of size `9 * m` split into parts `A` (`m`), `B` (`2m`), and `C` (`6m`). -/
private inductive V (m : ℕ) : Type
  | A (i : Fin m)
  | B (p : Fin 2) (j : Fin m)
  | C (p : Fin 2) (q : Fin 3) (k : Fin m)
  deriving DecidableEq

private def vToFin {m : ℕ} : V m → Fin (9 * m)
  | .A i => ⟨i.1, by omega⟩
  | .B p j => ⟨m + p.1 * m + j.1, by have := p.2; have := j.2; nlinarith⟩
  | .C p q k => ⟨3 * m + (p.1 * 3 + q.1) * m + k.1, by
      have := p.2; have := q.2; have := k.2; nlinarith⟩

private def vOfFin {m : ℕ} (x : Fin (9 * m)) : V m :=
  if h1 : x.1 < m then
    .A ⟨x.1, h1⟩
  else if h2 : x.1 < 3 * m then
    let r := x.1 - m
    .B ⟨r / m, by
        have hm : 0 < m := by omega
        exact Nat.div_lt_of_lt_mul (by omega)⟩
       ⟨r % m, Nat.mod_lt _ (by omega)⟩
  else
    let r := x.1 - 3 * m
    let blk := r / m
    .C ⟨blk / 3, by
        have hm : 0 < m := by omega
        have hblk : blk < 6 := Nat.div_lt_of_lt_mul (by omega)
        omega⟩
       ⟨blk % 3, Nat.mod_lt _ (by omega)⟩
       ⟨r % m, Nat.mod_lt _ (by omega)⟩

private def vEquiv (m : ℕ) : V m ≃ Fin (9 * m) where
  toFun := vToFin
  invFun := vOfFin
  left_inv v := by
    cases v with
    | A i =>
      simp [vToFin, vOfFin, i.2]
    | B p j =>
      have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
      have hnot1 : ¬ (m + p.1 * m + j.1 < m) := by omega
      have hlt2 : m + p.1 * m + j.1 < 3 * m := by
        have := p.2; have := j.2; nlinarith
      simp only [vToFin, vOfFin, hnot1, ↓reduceDIte, hlt2]
      have hsub : m + p.1 * m + j.1 - m = j.1 + m * p.1 := by ring_nf; omega
      congr 1
      · apply Fin.ext
        dsimp only
        rw [hsub, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
      · apply Fin.ext
        dsimp only
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    | C p q k =>
      have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 k)
      have hnot1 : ¬ (3 * m + (p.1 * 3 + q.1) * m + k.1 < m) := by omega
      have hnot2 : ¬ (3 * m + (p.1 * 3 + q.1) * m + k.1 < 3 * m) := by omega
      simp only [vToFin, vOfFin, hnot1, hnot2, ↓reduceDIte]
      have hsub : 3 * m + (p.1 * 3 + q.1) * m + k.1 - 3 * m = k.1 + m * (p.1 * 3 + q.1) := by
        ring_nf; omega
      have hdiv : (3 * m + (p.1 * 3 + q.1) * m + k.1 - 3 * m) / m = p.1 * 3 + q.1 := by
        rw [hsub, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt k.2, zero_add]
      congr 1
      · apply Fin.ext
        dsimp only
        rw [hdiv]
        have := q.2; omega
      · apply Fin.ext
        dsimp only
        rw [hdiv]
        have := q.2; omega
      · apply Fin.ext
        dsimp only
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
  right_inv x := by
    apply Fin.ext
    by_cases h1 : x.1 < m
    · simp [vOfFin, vToFin, h1]
    · by_cases h2 : x.1 < 3 * m
      · simp only [vOfFin, h1, h2, ↓reduceDIte, vToFin]
        have hdm := Nat.div_add_mod (x.1 - m) m
        have hsub : m + (x.1 - m) = x.1 := by omega
        nlinarith
      · simp only [vOfFin, h1, h2, ↓reduceDIte, vToFin]
        have hdm1 := Nat.div_add_mod (x.1 - 3 * m) m
        have hdm2 := Nat.div_add_mod ((x.1 - 3 * m) / m) 3
        have hsub : 3 * m + (x.1 - 3 * m) = x.1 := by omega
        nlinarith

private instance instFintypeV (m : ℕ) : Fintype (V m) :=
  Fintype.ofEquiv (Fin (9 * m)) (vEquiv m).symm

/-- Part label of a vertex: `0` for `A`, `1` for `B`, `2` for `C`. -/
private def part {m : ℕ} : V m → Fin 3
  | .A _ => 0
  | .B _ _ => 1
  | .C _ _ _ => 2

/-- Coordinates of a `(1, 1, 1)`-triple. -/
private abbrev Tri (m : ℕ) := Fin m × (Fin 2 × Fin m) × (Fin 2 × Fin 3 × Fin m)

/-- The 3-element vertex subset associated to a `(1, 1, 1)`-triple. -/
private def triSet {m : ℕ} (T : Tri m) : Finset (V m) :=
  {V.A T.1, V.B T.2.1.1 T.2.1.2, V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2}

private lemma triSet_card {m : ℕ} (T : Tri m) : (triSet T).card = 3 := by
  unfold triSet
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp

private lemma triSet_injective {m : ℕ} : Function.Injective (@triSet m) := by
  intro ⟨a1, ⟨bp1, bj1⟩, ⟨cp1, cq1, ck1⟩⟩ ⟨a2, ⟨bp2, bj2⟩, ⟨cp2, cq2, ck2⟩⟩ h
  have ha : V.A a1 ∈ triSet (a2, (bp2, bj2), (cp2, cq2, ck2)) := by rw [← h]; simp [triSet]
  have hb : V.B bp1 bj1 ∈ triSet (a2, (bp2, bj2), (cp2, cq2, ck2)) := by rw [← h]; simp [triSet]
  have hc : V.C cp1 cq1 ck1 ∈ triSet (a2, (bp2, bj2), (cp2, cq2, ck2)) := by rw [← h]; simp [triSet]
  simp only [triSet, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, false_or,
    V.A.injEq, V.B.injEq, V.C.injEq] at ha hb hc
  rcases hb with ⟨rfl, rfl⟩
  rcases hc with ⟨rfl, rfl, rfl⟩
  subst ha
  rfl

/-- Number of steps in the 3D snake for parameter `m` (assumed `m = 6 * r`, `r ≥ 1`). -/
private def snakeLen (m : ℕ) : ℕ := m ^ 3 + m ^ 2 + m - 3

private def layerSize (m : ℕ) : ℕ := m ^ 2 + m + 1
private def rowSize (m : ℕ) : ℕ := m + 1

/-- Index of a valid `(1, 1, 1)`-triple along the 3D snake (defined for the 4 path kinds). -/
private inductive PathKind (m : ℕ) (a : Fin m) (b : Fin 2 × Fin m) (c : Fin 2 × Fin 3 × Fin m) :
    ℕ → Prop
  | normal (i j k : ℕ) (hi : i < m) (hj : j < m) (hk : k < m) :
      a.1 = i → b.1.1 = i % 2 → b.2.1 = j →
      c.1.1 = i % 2 → c.2.1.1 = j % 3 → c.2.2.1 = k →
      PathKind m a b c (i * layerSize m + j * rowSize m + k)
  | jBridge (i j : ℕ) (hi : i < m) (hj : j + 1 < m) :
      a.1 = i → b.1.1 = i % 2 → b.2.1 = j + 1 →
      c.1.1 = i % 2 → c.2.1.1 = j % 3 → c.2.2.1 = m - 1 →
      PathKind m a b c (i * layerSize m + j * rowSize m + m)
  | iBridge1 (i : ℕ) (hi : i + 1 < m) :
      a.1 = i + 1 → b.1.1 = i % 2 → b.2.1 = m - 1 →
      c.1.1 = i % 2 → c.2.1.1 = 2 → c.2.2.1 = m - 1 →
      PathKind m a b c (i * layerSize m + (m - 1) * rowSize m + m)
  | iBridge2 (i : ℕ) (hi : i + 1 < m) :
      a.1 = i + 1 → b.1.1 = (i + 1) % 2 → b.2.1 = 0 →
      c.1.1 = i % 2 → c.2.1.1 = 2 → c.2.2.1 = m - 1 →
      PathKind m a b c (i * layerSize m + (m - 1) * rowSize m + m + 1)

private lemma pathKind_le_snakeLen {m : ℕ} (hm : 6 ≤ m) {a b c t}
    (h : PathKind m a b c t) : t ≤ snakeLen m := by
  unfold snakeLen
  cases h with
  | normal i j k hi hj hk =>
    unfold layerSize rowSize
    have h1 : i * (m ^ 2 + m + 1) + j * (m + 1) + k ≤
        (m - 1) * (m ^ 2 + m + 1) + (m - 1) * (m + 1) + (m - 1) := by
      have hi' : i ≤ m - 1 := by omega
      have hj' : j ≤ m - 1 := by omega
      have hk' : k ≤ m - 1 := by omega
      nlinarith
    have h2 : (m - 1) * (m ^ 2 + m + 1) + (m - 1) * (m + 1) + (m - 1) =
        m ^ 3 + m ^ 2 + m - 3 := by
      zify [show 1 ≤ m by omega, show 3 ≤ m ^ 3 + m ^ 2 + m by nlinarith]
      ring
    omega
  | jBridge i j hi hj =>
    unfold layerSize rowSize
    have h1 : i * (m ^ 2 + m + 1) + j * (m + 1) + m ≤
        (m - 1) * (m ^ 2 + m + 1) + (m - 2) * (m + 1) + m := by
      have hi' : i ≤ m - 1 := by omega
      have hj' : j ≤ m - 2 := by omega
      nlinarith
    have h2 : (m - 1) * (m ^ 2 + m + 1) + (m - 2) * (m + 1) + m ≤
        m ^ 3 + m ^ 2 + m - 3 := by
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega,
        show 3 ≤ m ^ 3 + m ^ 2 + m by nlinarith]
      nlinarith
    omega
  | iBridge1 i hi =>
    unfold layerSize rowSize
    have h1 : i * (m ^ 2 + m + 1) + (m - 1) * (m + 1) + m ≤
        (m - 2) * (m ^ 2 + m + 1) + (m - 1) * (m + 1) + m := by
      have hi' : i ≤ m - 2 := by omega
      nlinarith
    have h2 : (m - 2) * (m ^ 2 + m + 1) + (m - 1) * (m + 1) + m ≤
        m ^ 3 + m ^ 2 + m - 3 := by
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega,
        show 3 ≤ m ^ 3 + m ^ 2 + m by nlinarith]
      nlinarith
    omega
  | iBridge2 i hi =>
    unfold layerSize rowSize
    have h1 : i * (m ^ 2 + m + 1) + (m - 1) * (m + 1) + m + 1 ≤
        (m - 2) * (m ^ 2 + m + 1) + (m - 1) * (m + 1) + m + 1 := by
      have hi' : i ≤ m - 2 := by omega
      nlinarith
    have h2 : (m - 2) * (m ^ 2 + m + 1) + (m - 1) * (m + 1) + m + 1 ≤
        m ^ 3 + m ^ 2 + m - 3 := by
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega,
        show 3 ≤ m ^ 3 + m ^ 2 + m by nlinarith]
      nlinarith
    omega

/-- Uniqueness of the time index `t` for any path triple `(a, b, c)`. -/
private lemma pathKind_unique_time {m : ℕ} (_hm : 6 ≤ m) {a b c t₁ t₂}
    (h₁ : PathKind m a b c t₁) (h₂ : PathKind m a b c t₂) : t₁ = t₂ := by
  cases h₁ with
  | normal i₁ j₁ k₁ hi₁ hj₁ hk₁ ha₁ hbp₁ hbj₁ hcp₁ hcq₁ hck₁ =>
    cases h₂ with
    | normal i₂ j₂ k₂ hi₂ hj₂ hk₂ ha₂ hbp₂ hbj₂ hcp₂ hcq₂ hck₂ =>
      have : i₁ = i₂ := by omega
      have : j₁ = j₂ := by omega
      have : k₁ = k₂ := by omega
      subst_vars; rfl
    | jBridge _ _ _ _ _ _ _ _ _ _ => omega
    | iBridge1 _ _ _ _ _ _ _ _ => omega
    | iBridge2 _ _ _ _ _ _ _ _ => omega
  | jBridge i₁ j₁ hi₁ hj₁ ha₁ hbp₁ hbj₁ hcp₁ hcq₁ hck₁ =>
    cases h₂ with
    | normal _ _ _ _ _ _ _ _ _ _ _ _ => omega
    | jBridge i₂ j₂ hi₂ hj₂ ha₂ hbp₂ hbj₂ hcp₂ hcq₂ hck₂ =>
      have : i₁ = i₂ := by omega
      have : j₁ = j₂ := by omega
      subst_vars; rfl
    | iBridge1 _ _ _ _ _ _ _ _ => omega
    | iBridge2 _ _ _ _ _ _ _ _ => omega
  | iBridge1 i₁ hi₁ ha₁ hbp₁ hbj₁ hcp₁ hcq₁ hck₁ =>
    cases h₂ with
    | normal _ _ _ _ _ _ _ _ _ _ _ _ => omega
    | jBridge _ _ _ _ _ _ _ _ _ _ => omega
    | iBridge1 i₂ hi₂ ha₂ hbp₂ hbj₂ hcp₂ hcq₂ hck₂ =>
      have : i₁ = i₂ := by omega
      subst_vars; rfl
    | iBridge2 _ _ _ _ _ _ _ _ => omega
  | iBridge2 i₁ hi₁ ha₁ hbp₁ hbj₁ hcp₁ hcq₁ hck₁ =>
    cases h₂ with
    | normal _ _ _ _ _ _ _ _ _ _ _ _ => omega
    | jBridge _ _ _ _ _ _ _ _ _ _ => omega
    | iBridge1 _ _ _ _ _ _ _ _ => omega
    | iBridge2 i₂ hi₂ ha₂ hbp₂ hbj₂ hcp₂ hcq₂ hck₂ =>
      have : i₁ = i₂ := by omega
      subst_vars; rfl

private lemma pathKind_cast {m : ℕ} {a b c s t} (h : PathKind m a b c s) (heq : s = t) :
    PathKind m a b c t := heq ▸ h

/-- Existence of a path triple at every time `t ≤ snakeLen m`. -/
private lemma exists_pathKind {m : ℕ} (hm : 6 ≤ m) {t : ℕ} (ht : t ≤ snakeLen m) :
    ∃ T : Tri m, PathKind m T.1 T.2.1 T.2.2 t := by
  have hlayer_pos : 0 < layerSize m := by unfold layerSize; nlinarith
  have hrow_pos : 0 < rowSize m := by unfold rowSize; omega
  have hlayer_eq : layerSize m = (m - 1) * rowSize m + m + 2 := by
    unfold layerSize rowSize; zify [show 1 ≤ m by omega]; ring
  let i := t / layerSize m
  let rem := t % layerSize m
  have ht_eq : i * layerSize m + rem = t := by
    dsimp only [i, rem]; rw [mul_comm]; exact Nat.div_add_mod t (layerSize m)
  have hrem_lt : rem < layerSize m := Nat.mod_lt t hlayer_pos
  have hi_lt : i < m := by
    by_contra hge
    have hi_ge : m ≤ i := by omega
    have : m * layerSize m ≤ t := by nlinarith
    have hlt : snakeLen m < m * layerSize m := by
      unfold snakeLen layerSize
      zify [show 3 ≤ m ^ 3 + m ^ 2 + m by nlinarith]; nlinarith
    omega
  by_cases hblock : rem < (m - 1) * rowSize m
  · let j := rem / rowSize m
    let k := rem % rowSize m
    have hrem_eq : j * rowSize m + k = rem := by
      dsimp only [j, k]; rw [mul_comm]; exact Nat.div_add_mod rem (rowSize m)
    have hk_lt : k < rowSize m := Nat.mod_lt rem hrow_pos
    have hj_lt : j + 1 < m := by
      have : j < m - 1 := Nat.div_lt_of_lt_mul (by nlinarith)
      omega
    by_cases hk : k < m
    · refine ⟨(⟨i, hi_lt⟩, (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨j, by omega⟩),
        (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨j % 3, Nat.mod_lt _ (by omega)⟩, ⟨k, hk⟩)), ?_⟩
      exact pathKind_cast
        (PathKind.normal i j k hi_lt (by omega) hk rfl rfl rfl rfl rfl rfl) (by linarith)
    · have hk_eq : k = m := by unfold rowSize at hk_lt; omega
      refine ⟨(⟨i, hi_lt⟩, (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨j + 1, hj_lt⟩),
        (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨j % 3, Nat.mod_lt _ (by omega)⟩, ⟨m - 1, by omega⟩)), ?_⟩
      exact pathKind_cast
        (PathKind.jBridge i j hi_lt hj_lt rfl rfl rfl rfl rfl rfl) (by linarith)
  · let u := rem - (m - 1) * rowSize m
    have hrem_eq : (m - 1) * rowSize m + u = rem := by omega
    by_cases hu : u < m
    · refine ⟨(⟨i, hi_lt⟩, (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨m - 1, by omega⟩),
        (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨(m - 1) % 3, Nat.mod_lt _ (by omega)⟩, ⟨u, hu⟩)), ?_⟩
      exact pathKind_cast
        (PathKind.normal i (m - 1) u hi_lt (by omega) hu rfl rfl rfl rfl rfl rfl) (by linarith)
    · have hi_next : i + 1 < m := by
        by_contra hge
        have hi_eq : i = m - 1 := by omega
        have hlast : (m - 1) * layerSize m + (m - 1) * rowSize m + m = snakeLen m + 1 := by
          unfold snakeLen layerSize rowSize
          zify [show 1 ≤ m by omega, show 3 ≤ m ^ 3 + m ^ 2 + m by nlinarith]; ring
        have : (m - 1) * layerSize m + (m - 1) * rowSize m + m ≤ t := by nlinarith
        omega
      by_cases hu_eq : u = m
      · refine ⟨(⟨i + 1, hi_next⟩, (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨m - 1, by omega⟩),
          (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨2, by omega⟩, ⟨m - 1, by omega⟩)), ?_⟩
        exact pathKind_cast
          (PathKind.iBridge1 i hi_next rfl rfl rfl rfl rfl rfl) (by linarith)
      · have hu_eq2 : u = m + 1 := by omega
        refine ⟨(⟨i + 1, hi_next⟩, (⟨(i + 1) % 2, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩),
          (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨2, by omega⟩, ⟨m - 1, by omega⟩)), ?_⟩
        exact pathKind_cast
          (PathKind.iBridge2 i hi_next rfl rfl rfl rfl rfl rfl) (by linarith)

/-- The 6 explicit helper-triple predicates for `m = 6 * r` (`r ≥ 1`). -/
private def H_AAB {m : ℕ} (a1 a2 : Fin m) (b : Fin 2 × Fin m) : Prop :=
  (a1.1 + 1 = a2.1 ∨ a2.1 + 1 = a1.1) ∧ b.1.1 = min a1.1 a2.1 % 2 ∧ b.2.1 = m - 1

private def H_AAC {m : ℕ} (a1 a2 : Fin m) (c : Fin 2 × Fin 3 × Fin m) : Prop :=
  (a1.1 + 1 = a2.1 ∨ a2.1 + 1 = a1.1) ∧
    c.1.1 = min a1.1 a2.1 % 2 ∧ c.2.1.1 = 2 ∧ c.2.2.1 = m - 1

private def H_BBA {m : ℕ} (b1 b2 : Fin 2 × Fin m) (a : Fin m) : Prop :=
  (b1.1 = b2.1 ∧ b1.1.1 = a.1 % 2 ∧ (b1.2.1 + 1 = b2.2.1 ∨ b2.2.1 + 1 = b1.2.1)) ∨
  (0 < a.1 ∧
    ((b1.1.1 = (a.1 - 1) % 2 ∧ b1.2.1 = m - 1 ∧ b2.1.1 = a.1 % 2 ∧ b2.2.1 = 0) ∨
     (b2.1.1 = (a.1 - 1) % 2 ∧ b2.2.1 = m - 1 ∧ b1.1.1 = a.1 % 2 ∧ b1.2.1 = 0)))

private def H_BBC {m : ℕ} (b1 b2 : Fin 2 × Fin m) (c : Fin 2 × Fin 3 × Fin m) : Prop :=
  (b1.1 = b2.1 ∧ (b1.2.1 + 1 = b2.2.1 ∨ b2.2.1 + 1 = b1.2.1) ∧
    c.1 = b1.1 ∧ c.2.1.1 = min b1.2.1 b2.2.1 % 3 ∧ c.2.2.1 = m - 1) ∨
  (b1.1 ≠ b2.1 ∧
    ((b1.2.1 = m - 1 ∧ b2.2.1 = 0 ∧ c.1 = b1.1) ∨
     (b2.2.1 = m - 1 ∧ b1.2.1 = 0 ∧ c.1 = b2.1)) ∧
    c.2.1.1 = 2 ∧ c.2.2.1 = m - 1)

private def H_CCA {m : ℕ} (c1 c2 : Fin 2 × Fin 3 × Fin m) (a : Fin m) : Prop :=
  (c1.1 = c2.1 ∧ c1.1.1 = a.1 % 2 ∧ c1.2.1 = c2.2.1 ∧
    (c1.2.2.1 + 1 = c2.2.2.1 ∨ c2.2.2.1 + 1 = c1.2.2.1)) ∨
  (c1.1 = c2.1 ∧ c1.1.1 = a.1 % 2 ∧
    ((c1.2.2.1 = m - 1 ∧ c2.2.2.1 = 0 ∧ c2.2.1.1 = (c1.2.1.1 + 1) % 3) ∨
     (c2.2.2.1 = m - 1 ∧ c1.2.2.1 = 0 ∧ c1.2.1.1 = (c2.2.1.1 + 1) % 3))) ∨
  (0 < a.1 ∧
    ((c1.1.1 = (a.1 - 1) % 2 ∧ c1.2.1.1 = 2 ∧ c1.2.2.1 = m - 1 ∧
      c2.1.1 = a.1 % 2 ∧ c2.2.1.1 = 0 ∧ c2.2.2.1 = 0) ∨
     (c2.1.1 = (a.1 - 1) % 2 ∧ c2.2.1.1 = 2 ∧ c2.2.2.1 = m - 1 ∧
      c1.1.1 = a.1 % 2 ∧ c1.2.1.1 = 0 ∧ c1.2.2.1 = 0)))

private def H_CCB {m : ℕ} (c1 c2 : Fin 2 × Fin 3 × Fin m) (b : Fin 2 × Fin m) : Prop :=
  (c1.1 = c2.1 ∧ c1.1 = b.1 ∧ c1.2.1 = c2.2.1 ∧ c1.2.1.1 = b.2.1 % 3 ∧
    (c1.2.2.1 + 1 = c2.2.2.1 ∨ c2.2.2.1 + 1 = c1.2.2.1)) ∨
  (0 < b.2.1 ∧ c1.1 = c2.1 ∧ c1.1 = b.1 ∧
    ((c1.2.2.1 = m - 1 ∧ c1.2.1.1 = (b.2.1 - 1) % 3 ∧ c2.2.2.1 = 0 ∧ c2.2.1.1 = b.2.1 % 3) ∨
     (c2.2.2.1 = m - 1 ∧ c2.2.1.1 = (b.2.1 - 1) % 3 ∧ c1.2.2.1 = 0 ∧ c1.2.1.1 = b.2.1 % 3))) ∨
  (b.2.1 = 0 ∧
    ((c1.1 ≠ b.1 ∧ c1.2.1.1 = 2 ∧ c1.2.2.1 = m - 1 ∧
      c2.1 = b.1 ∧ c2.2.1.1 = 0 ∧ c2.2.2.1 = 0) ∨
     (c2.1 ≠ b.1 ∧ c2.2.1.1 = 2 ∧ c2.2.2.1 = m - 1 ∧
      c1.1 = b.1 ∧ c1.2.1.1 = 0 ∧ c1.2.2.1 = 0)))

/-- A 3-subset `e ⊆ V m` is a helper triple iff it matches one of the 6 helper families. -/
private def IsHelper {m : ℕ} (e : Finset (V m)) : Prop :=
  (∃ a1 a2 b, H_AAB a1 a2 b ∧ e = {V.A a1, V.A a2, V.B b.1 b.2}) ∨
  (∃ a1 a2 c, H_AAC a1 a2 c ∧ e = {V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2}) ∨
  (∃ b1 b2 a, H_BBA b1 b2 a ∧ e = {V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a}) ∨
  (∃ b1 b2 c, H_BBC b1 b2 c ∧ e = {V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2}) ∨
  (∃ c1 c2 a, H_CCA c1 c2 a ∧ e = {V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a}) ∨
  (∃ c1 c2 b, H_CCB c1 c2 b ∧ e = {V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2})

private lemma isHelper_card {m : ℕ} (hm : 6 ≤ m) {e : Finset (V m)} (h : IsHelper e) :
    e.card = 3 := by
  have hne3 : ∀ {x y z : V m}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (V m)).card = 3 := by
    intro x y z hxy hxz hyz
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
  rcases h with ⟨a1, a2, b, hH, rfl⟩ | ⟨a1, a2, c, hH, rfl⟩ | ⟨b1, b2, a, hH, rfl⟩ |
      ⟨b1, b2, c, hH, rfl⟩ | ⟨c1, c2, a, hH, rfl⟩ | ⟨c1, c2, b, hH, rfl⟩
  · refine hne3 (fun heq => by cases heq; rcases hH with ⟨h1 | h1, _⟩ <;> omega) (by simp) (by simp)
  · refine hne3 (fun heq => by cases heq; rcases hH with ⟨h1 | h1, _⟩ <;> omega) (by simp) (by simp)
  · refine hne3 ?_ (by simp) (by simp)
    intro heq
    have : b1 = b2 := Prod.ext (V.B.inj heq).1 (V.B.inj heq).2
    subst this
    rcases hH with ⟨_, _, h1 | h1⟩ | ⟨_, ⟨_, h1, _, h2⟩ | ⟨_, h1, _, h2⟩⟩ <;> omega
  · refine hne3 ?_ (by simp) (by simp)
    intro heq
    have : b1 = b2 := Prod.ext (V.B.inj heq).1 (V.B.inj heq).2
    subst this
    rcases hH with ⟨_, h1 | h1, _⟩ | ⟨hne, _⟩
    · omega
    · omega
    · exact hne rfl
  · refine hne3 ?_ (by simp) (by simp)
    intro heq
    have hinj := V.C.inj heq
    have : c1 = c2 := Prod.ext hinj.1 (Prod.ext hinj.2.1 hinj.2.2)
    subst this
    rcases hH with ⟨_, _, _, h1 | h1⟩ | ⟨_, _, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩ |
        ⟨_, ⟨_, _, h1, _, _, h2⟩ | ⟨_, _, h1, _, _, h2⟩⟩ <;> omega
  · refine hne3 ?_ (by simp) (by simp)
    intro heq
    have hinj := V.C.inj heq
    have : c1 = c2 := Prod.ext hinj.1 (Prod.ext hinj.2.1 hinj.2.2)
    subst this
    rcases hH with ⟨_, _, _, _, h1 | h1⟩ | ⟨_, _, _, ⟨h1, _, h2, _⟩ | ⟨h1, _, h2, _⟩⟩ |
        ⟨_, ⟨_, _, h1, _, _, h2⟩ | ⟨_, _, h1, _, _, h2⟩⟩ <;> omega

/-- Extracting the exact helper predicate from `IsHelper` on a concrete triple of vertices. -/
private lemma isHelper_AAB_iff {m : ℕ} {a1 a2 : Fin m} {b : Fin 2 × Fin m} (hne : a1 ≠ a2) :
    IsHelper ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) ↔ H_AAB a1 a2 b := by
  constructor
  · intro h
    rcases h with ⟨x1, x2, y, hH, heq⟩ | ⟨x1, x2, c, _, heq⟩ | ⟨y1, y2, x, _, heq⟩ |
        ⟨y1, y2, c, _, heq⟩ | ⟨c1, c2, x, _, heq⟩ | ⟨c1, c2, y, _, heq⟩
    · have hy : V.B y.1 y.2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      have hx1 : V.A x1 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by rw [heq]; simp
      have hx2 : V.A x2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false,
        V.A.injEq, V.B.injEq] at hy hx1 hx2
      have hyb : y = b := Prod.ext hy.1 hy.2
      subst hyb
      have hne_x : x1 ≠ x2 := by intro h; subst h; rcases hH with ⟨h1 | h1, _⟩ <;> omega
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
      · exact absurd rfl hne_x
      · exact hH
      · rcases hH with ⟨h1 | h1, h2, h3⟩
        · exact ⟨Or.inr h1, by rwa [Nat.min_comm], h3⟩
        · exact ⟨Or.inl h1, by rwa [Nat.min_comm], h3⟩
      · exact absurd rfl hne_x
    · have : V.C c.1 c.2.1 c.2.2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have ha1 : V.A a1 ∈ ({V.B y1.1 y1.2, V.B y2.1 y2.2, V.A x} : Finset (V m)) := by
        rw [← heq]; simp
      have ha2 : V.A a2 ∈ ({V.B y1.1 y1.2, V.B y2.1 y2.2, V.A x} : Finset (V m)) := by
        rw [← heq]; simp
      simp at ha1 ha2; exact absurd (ha1.trans ha2.symm) hne
    · have : V.C c.1 c.2.1 c.2.2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.C c1.1 c1.2.1 c1.2.2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.C c1.1 c1.2.1 c1.2.2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
  · intro h; exact Or.inl ⟨a1, a2, b, h, rfl⟩

private lemma isHelper_AAC_iff {m : ℕ} {a1 a2 : Fin m} {c : Fin 2 × Fin 3 × Fin m} (hne : a1 ≠ a2) :
    IsHelper ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) ↔ H_AAC a1 a2 c := by
  constructor
  · intro h
    rcases h with ⟨x1, x2, b, _, heq⟩ | ⟨x1, x2, y, hH, heq⟩ | ⟨b1, b2, x, _, heq⟩ |
        ⟨b1, b2, y, _, heq⟩ | ⟨c1, c2, x, _, heq⟩ | ⟨c1, c2, b, _, heq⟩
    · have : V.B b.1 b.2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have hy : V.C y.1 y.2.1 y.2.2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      have hx1 : V.A x1 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      have hx2 : V.A x2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false,
        V.A.injEq, V.C.injEq] at hy hx1 hx2
      have hyc : y = c := Prod.ext hy.1 (Prod.ext hy.2.1 hy.2.2)
      subst hyc
      have hne_x : x1 ≠ x2 := by intro h; subst h; rcases hH with ⟨h1 | h1, _⟩ <;> omega
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
      · exact absurd rfl hne_x
      · exact hH
      · rcases hH with ⟨h1 | h1, h2, h3, h4⟩
        · exact ⟨Or.inr h1, by rwa [Nat.min_comm], h3, h4⟩
        · exact ⟨Or.inl h1, by rwa [Nat.min_comm], h3, h4⟩
      · exact absurd rfl hne_x
    · have : V.B b1.1 b1.2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.B b1.1 b1.2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have ha1 : V.A a1 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A x} : Finset (V m)) := by
        rw [← heq]; simp
      have ha2 : V.A a2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A x} : Finset (V m)) := by
        rw [← heq]; simp
      simp at ha1 ha2; exact absurd (ha1.trans ha2.symm) hne
    · have : V.B b.1 b.2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
  · intro h; exact Or.inr (Or.inl ⟨a1, a2, c, h, rfl⟩)

private lemma H_BBA_symm {m : ℕ} {b1 b2 : Fin 2 × Fin m} {a : Fin m} :
    H_BBA b1 b2 a → H_BBA b2 b1 a := by
  rintro (⟨h1, h2, h3 | h3⟩ | ⟨h0, h1 | h1⟩)
  · exact Or.inl ⟨h1.symm, by rw [← h1]; exact h2, Or.inr h3⟩
  · exact Or.inl ⟨h1.symm, by rw [← h1]; exact h2, Or.inl h3⟩
  · exact Or.inr ⟨h0, Or.inr h1⟩
  · exact Or.inr ⟨h0, Or.inl h1⟩

private lemma isHelper_BBA_iff {m : ℕ} (hm : 6 ≤ m) {b1 b2 : Fin 2 × Fin m} {a : Fin m}
    (hne : b1 ≠ b2) :
    IsHelper ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) ↔ H_BBA b1 b2 a := by
  constructor
  · intro h
    rcases h with ⟨a1, a2, y, _, heq⟩ | ⟨a1, a2, c, _, heq⟩ | ⟨y1, y2, x, hH, heq⟩ |
        ⟨y1, y2, c, _, heq⟩ | ⟨c1, c2, x, _, heq⟩ | ⟨c1, c2, y, _, heq⟩
    · have hb1 : V.B b1.1 b1.2 ∈ ({V.A a1, V.A a2, V.B y.1 y.2} : Finset (V m)) := by
        rw [← heq]; simp
      have hb2 : V.B b2.1 b2.2 ∈ ({V.A a1, V.A a2, V.B y.1 y.2} : Finset (V m)) := by
        rw [← heq]; simp
      simp at hb1 hb2
      exact absurd (Prod.ext (hb1.1.trans hb2.1.symm) (hb1.2.trans hb2.2.symm)) hne
    · have : V.C c.1 c.2.1 c.2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have hx : V.A x ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by rw [heq]; simp
      have hy1 : V.B y1.1 y1.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      have hy2 : V.B y2.1 y2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false,
        V.A.injEq, V.B.injEq] at hx hy1 hy2
      subst hx
      have hne_y : y1 ≠ y2 := by
        intro h; subst h
        rcases hH with ⟨_, _, h1 | h1⟩ | ⟨_, ⟨_, h1, _, h2⟩ | ⟨_, h1, _, h2⟩⟩ <;> omega
      rcases hy1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hy2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact absurd (Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)) hne_y
      · have e1 : y1 = b1 := Prod.ext h11 h12
        have e2 : y2 = b2 := Prod.ext h21 h22
        subst e1; subst e2; exact hH
      · have e1 : y1 = b2 := Prod.ext h11 h12
        have e2 : y2 = b1 := Prod.ext h21 h22
        subst e1; subst e2; exact H_BBA_symm hH
      · exact absurd (Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)) hne_y
    · have : V.C c.1 c.2.1 c.2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.C c1.1 c1.2.1 c1.2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.C c1.1 c1.2.1 c1.2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨b1, b2, a, h, rfl⟩))

private lemma H_BBC_symm {m : ℕ} {b1 b2 : Fin 2 × Fin m} {c : Fin 2 × Fin 3 × Fin m} :
    H_BBC b1 b2 c → H_BBC b2 b1 c := by
  rintro (⟨h1, h2 | h2, h3, h4, h5⟩ | ⟨hne, h1 | h1, h2, h3⟩)
  · exact Or.inl ⟨h1.symm, Or.inr h2, by rw [← h1]; exact h3, by rwa [Nat.min_comm], h5⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2, by rw [← h1]; exact h3, by rwa [Nat.min_comm], h5⟩
  · exact Or.inr ⟨hne.symm, Or.inr h1, h2, h3⟩
  · exact Or.inr ⟨hne.symm, Or.inl h1, h2, h3⟩

private lemma isHelper_BBC_iff {m : ℕ} {b1 b2 : Fin 2 × Fin m} {c : Fin 2 × Fin 3 × Fin m}
    (hne : b1 ≠ b2) :
    IsHelper ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) ↔ H_BBC b1 b2 c := by
  constructor
  · intro h
    rcases h with ⟨a1, _, _, _, heq⟩ | ⟨a1, _, _, _, heq⟩ | ⟨_, _, a, _, heq⟩ |
        ⟨y1, y2, z, hH, heq⟩ | ⟨_, _, a, _, heq⟩ | ⟨c1, c2, y, _, heq⟩
    · have : V.A a1 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.A a1 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.A a ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have hz : V.C z.1 z.2.1 z.2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      have hy1 : V.B y1.1 y1.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      have hy2 : V.B y2.1 y2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false,
        V.B.injEq, V.C.injEq] at hz hy1 hy2
      have hzc : z = c := Prod.ext hz.1 (Prod.ext hz.2.1 hz.2.2)
      subst hzc
      have hne_y : y1 ≠ y2 := by
        intro h; subst h
        rcases hH with ⟨_, h1 | h1, _⟩ | ⟨hne', _⟩
        · omega
        · omega
        · exact hne' rfl
      rcases hy1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hy2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact absurd (Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)) hne_y
      · have e1 : y1 = b1 := Prod.ext h11 h12
        have e2 : y2 = b2 := Prod.ext h21 h22
        subst e1; subst e2; exact hH
      · have e1 : y1 = b2 := Prod.ext h11 h12
        have e2 : y2 = b1 := Prod.ext h21 h22
        subst e1; subst e2; exact H_BBC_symm hH
      · exact absurd (Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)) hne_y
    · have : V.A a ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have hb1 : V.B b1.1 b1.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B y.1 y.2} : Finset (V m)) := by
        rw [← heq]; simp
      have hb2 : V.B b2.1 b2.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B y.1 y.2} : Finset (V m)) := by
        rw [← heq]; simp
      simp at hb1 hb2
      exact absurd (Prod.ext (hb1.1.trans hb2.1.symm) (hb1.2.trans hb2.2.symm)) hne
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b1, b2, c, h, rfl⟩)))

private lemma H_CCA_symm {m : ℕ} {c1 c2 : Fin 2 × Fin 3 × Fin m} {a : Fin m} :
    H_CCA c1 c2 a → H_CCA c2 c1 a := by
  rintro (⟨h1, h2, h3, h4 | h4⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h0, h1 | h1⟩)
  · exact Or.inl ⟨h1.symm, by rw [← h1]; exact h2, h3.symm, Or.inr h4⟩
  · exact Or.inl ⟨h1.symm, by rw [← h1]; exact h2, h3.symm, Or.inl h4⟩
  · exact Or.inr (Or.inl ⟨h1.symm, by rw [← h1]; exact h2, Or.inr h3⟩)
  · exact Or.inr (Or.inl ⟨h1.symm, by rw [← h1]; exact h2, Or.inl h3⟩)
  · exact Or.inr (Or.inr ⟨h0, Or.inr h1⟩)
  · exact Or.inr (Or.inr ⟨h0, Or.inl h1⟩)

private lemma isHelper_CCA_iff {m : ℕ} (_hm : 6 ≤ m) {c1 c2 : Fin 2 × Fin 3 × Fin m} {a : Fin m}
    (hne : c1 ≠ c2) :
    IsHelper ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) ↔ H_CCA c1 c2 a := by
  constructor
  · intro h
    rcases h with ⟨_, _, b, _, heq⟩ | ⟨a1, a2, z, _, heq⟩ | ⟨b1, _, _, _, heq⟩ |
        ⟨b1, _, _, _, heq⟩ | ⟨z1, z2, x, hH, heq⟩ | ⟨_, _, b, _, heq⟩
    · have : V.B b.1 b.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have hc1 : V.C c1.1 c1.2.1 c1.2.2 ∈ ({V.A a1, V.A a2, V.C z.1 z.2.1 z.2.2} : Finset (V m)) := by
        rw [← heq]; simp
      have hc2 : V.C c2.1 c2.2.1 c2.2.2 ∈ ({V.A a1, V.A a2, V.C z.1 z.2.1 z.2.2} : Finset (V m)) := by
        rw [← heq]; simp
      simp at hc1 hc2
      exact absurd (Prod.ext (hc1.1.trans hc2.1.symm)
        (Prod.ext (hc1.2.1.trans hc2.2.1.symm) (hc1.2.2.trans hc2.2.2.symm))) hne
    · have : V.B b1.1 b1.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.B b1.1 b1.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have hx : V.A x ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      have hz1 : V.C z1.1 z1.2.1 z1.2.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      have hz2 : V.C z2.1 z2.2.1 z2.2.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false,
        V.A.injEq, V.C.injEq] at hx hz1 hz2
      subst hx
      have hne_z : z1 ≠ z2 := by
        intro h; subst h
        rcases hH with ⟨_, _, _, h1 | h1⟩ | ⟨_, _, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩ |
            ⟨_, ⟨_, _, h1, _, _, h2⟩ | ⟨_, _, h1, _, _, h2⟩⟩ <;> omega
      rcases hz1 with ⟨h11, h12, h13⟩ | ⟨h11, h12, h13⟩ <;>
        rcases hz2 with ⟨h21, h22, h23⟩ | ⟨h21, h22, h23⟩
      · exact absurd (Prod.ext (h11.trans h21.symm) (Prod.ext (h12.trans h22.symm) (h13.trans h23.symm))) hne_z
      · have e1 : z1 = c1 := Prod.ext h11 (Prod.ext h12 h13)
        have e2 : z2 = c2 := Prod.ext h21 (Prod.ext h22 h23)
        subst e1; subst e2; exact hH
      · have e1 : z1 = c2 := Prod.ext h11 (Prod.ext h12 h13)
        have e2 : z2 = c1 := Prod.ext h21 (Prod.ext h22 h23)
        subst e1; subst e2; exact H_CCA_symm hH
      · exact absurd (Prod.ext (h11.trans h21.symm) (Prod.ext (h12.trans h22.symm) (h13.trans h23.symm))) hne_z
    · have : V.B b.1 b.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, a, h, rfl⟩))))

private lemma H_CCB_symm {m : ℕ} {c1 c2 : Fin 2 × Fin 3 × Fin m} {b : Fin 2 × Fin m} :
    H_CCB c1 c2 b → H_CCB c2 c1 b := by
  rintro (⟨h1, h2, h3, h4, h5 | h5⟩ | ⟨h0, h1, h2, h3 | h3⟩ | ⟨h0, h1 | h1⟩)
  · exact Or.inl ⟨h1.symm, by rw [← h1]; exact h2, h3.symm, by rw [← h3]; exact h4, Or.inr h5⟩
  · exact Or.inl ⟨h1.symm, by rw [← h1]; exact h2, h3.symm, by rw [← h3]; exact h4, Or.inl h5⟩
  · exact Or.inr (Or.inl ⟨h0, h1.symm, by rw [← h1]; exact h2, Or.inr h3⟩)
  · exact Or.inr (Or.inl ⟨h0, h1.symm, by rw [← h1]; exact h2, Or.inl h3⟩)
  · exact Or.inr (Or.inr ⟨h0, Or.inr h1⟩)
  · exact Or.inr (Or.inr ⟨h0, Or.inl h1⟩)

private lemma isHelper_CCB_iff {m : ℕ} (_hm : 6 ≤ m) {c1 c2 : Fin 2 × Fin 3 × Fin m} {b : Fin 2 × Fin m}
    (hne : c1 ≠ c2) :
    IsHelper ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) ↔ H_CCB c1 c2 b := by
  constructor
  · intro h
    rcases h with ⟨a1, _, _, _, heq⟩ | ⟨a1, _, _, _, heq⟩ | ⟨_, _, a, _, heq⟩ |
        ⟨y1, y2, z, _, heq⟩ | ⟨_, _, a, _, heq⟩ | ⟨z1, z2, y, hH, heq⟩
    · have : V.A a1 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.A a1 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have : V.A a ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have hc1 : V.C c1.1 c1.2.1 c1.2.2 ∈ ({V.B y1.1 y1.2, V.B y2.1 y2.2, V.C z.1 z.2.1 z.2.2} : Finset (V m)) := by
        rw [← heq]; simp
      have hc2 : V.C c2.1 c2.2.1 c2.2.2 ∈ ({V.B y1.1 y1.2, V.B y2.1 y2.2, V.C z.1 z.2.1 z.2.2} : Finset (V m)) := by
        rw [← heq]; simp
      simp at hc1 hc2
      exact absurd (Prod.ext (hc1.1.trans hc2.1.symm)
        (Prod.ext (hc1.2.1.trans hc2.2.1.symm) (hc1.2.2.trans hc2.2.2.symm))) hne
    · have : V.A a ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp at this
    · have hy : V.B y.1 y.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      have hz1 : V.C z1.1 z1.2.1 z1.2.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      have hz2 : V.C z2.1 z2.2.1 z2.2.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false,
        V.B.injEq, V.C.injEq] at hy hz1 hz2
      have hyb : y = b := Prod.ext hy.1 hy.2
      subst hyb
      have hne_z : z1 ≠ z2 := by
        intro h; subst h
        rcases hH with ⟨_, _, _, _, h1 | h1⟩ | ⟨_, _, _, ⟨h1, _, h2, _⟩ | ⟨h1, _, h2, _⟩⟩ |
            ⟨_, ⟨_, _, h1, _, _, h2⟩ | ⟨_, _, h1, _, _, h2⟩⟩ <;> omega
      rcases hz1 with ⟨h11, h12, h13⟩ | ⟨h11, h12, h13⟩ <;>
        rcases hz2 with ⟨h21, h22, h23⟩ | ⟨h21, h22, h23⟩
      · exact absurd (Prod.ext (h11.trans h21.symm) (Prod.ext (h12.trans h22.symm) (h13.trans h23.symm))) hne_z
      · have e1 : z1 = c1 := Prod.ext h11 (Prod.ext h12 h13)
        have e2 : z2 = c2 := Prod.ext h21 (Prod.ext h22 h23)
        subst e1; subst e2; exact hH
      · have e1 : z1 = c2 := Prod.ext h11 (Prod.ext h12 h13)
        have e2 : z2 = c1 := Prod.ext h21 (Prod.ext h22 h23)
        subst e1; subst e2; exact H_CCB_symm hH
      · exact absurd (Prod.ext (h11.trans h21.symm) (Prod.ext (h12.trans h22.symm) (h13.trans h23.symm))) hne_z
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c1, c2, b, h, rfl⟩))))

/-- The state at time `t`: all helper triples plus all path triples of index `≤ t`. -/
private def InState (m : ℕ) (t : ℕ) (e : Finset (V m)) : Prop :=
  IsHelper e ∨ ∃ r ≤ t, ∃ T : Tri m, PathKind m T.1 T.2.1 T.2.2 r ∧ e = triSet T

private noncomputable def stateH (m : ℕ) (t : ℕ) : Finset (Finset (V m)) := by
  classical
  exact Finset.univ.filter (InState m t)

private lemma mem_stateH_iff {m t : ℕ} {e : Finset (V m)} :
    e ∈ stateH m t ↔ InState m t e := by
  classical
  simp [stateH]

private lemma not_isHelper_triSet {m : ℕ} (T : Tri m) : ¬ IsHelper (triSet T) := by
  rintro (⟨a1, a2, b, hH, heq⟩ | ⟨a1, a2, c, hH, heq⟩ | ⟨b1, b2, a, hH, heq⟩ |
      ⟨b1, b2, c, hH, heq⟩ | ⟨c1, c2, a, hH, heq⟩ | ⟨c1, c2, b, hH, heq⟩)
  · have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by
      rw [← heq]; simp [triSet]
    simp at this
  · have : V.B T.2.1.1 T.2.1.2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
      rw [← heq]; simp [triSet]
    simp at this
  · have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
      rw [← heq]; simp [triSet]
    simp at this
  · have : V.A T.1 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
      rw [← heq]; simp [triSet]
    simp at this
  · have : V.B T.2.1.1 T.2.1.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
      rw [← heq]; simp [triSet]
    simp at this
  · have : V.A T.1 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
      rw [← heq]; simp [triSet]
    simp at this

private lemma not_inState_mono3 {m t : ℕ} {x y z : V m}
    (hxy : part x = part y) (hyz : part y = part z) : ¬ InState m t {x, y, z} := by
  have hm1 : ∀ v ∈ ({x, y, z} : Finset (V m)), part v = part x := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rfl
    · exact hxy.symm
    · exact (hxy.trans hyz).symm
  rintro (hH | ⟨_, _, T, _, heq⟩)
  · rcases hH with ⟨a1, a2, b, _, heq⟩ | ⟨a1, a2, c, _, heq⟩ | ⟨b1, b2, a, _, heq⟩ |
        ⟨b1, b2, c, _, heq⟩ | ⟨c1, c2, a, _, heq⟩ | ⟨c1, c2, b, _, heq⟩
    · rw [heq] at hm1
      have h1 := hm1 (V.A a1) (by simp); have h2 := hm1 (V.B b.1 b.2) (by simp)
      simp [part] at h1 h2; have := h1.trans h2.symm; omega
    · rw [heq] at hm1
      have h1 := hm1 (V.A a1) (by simp); have h2 := hm1 (V.C c.1 c.2.1 c.2.2) (by simp)
      simp [part] at h1 h2; have := h1.trans h2.symm; omega
    · rw [heq] at hm1
      have h1 := hm1 (V.B b1.1 b1.2) (by simp); have h2 := hm1 (V.A a) (by simp)
      simp [part] at h1 h2; have := h1.trans h2.symm; omega
    · rw [heq] at hm1
      have h1 := hm1 (V.B b1.1 b1.2) (by simp); have h2 := hm1 (V.C c.1 c.2.1 c.2.2) (by simp)
      simp [part] at h1 h2; have := h1.trans h2.symm; omega
    · rw [heq] at hm1
      have h1 := hm1 (V.C c1.1 c1.2.1 c1.2.2) (by simp); have h2 := hm1 (V.A a) (by simp)
      simp [part] at h1 h2; have := h1.trans h2.symm; omega
    · rw [heq] at hm1
      have h1 := hm1 (V.C c1.1 c1.2.1 c1.2.2) (by simp); have h2 := hm1 (V.B b.1 b.2) (by simp)
      simp [part] at h1 h2; have := h1.trans h2.symm; omega
  · rw [heq] at hm1
    have h1 := hm1 (V.A T.1) (by simp [triSet])
    have h2 := hm1 (V.B T.2.1.1 T.2.1.2) (by simp [triSet])
    simp [part] at h1 h2
    have : (0 : Fin 3) = 1 := h1.trans h2.symm
    omega

private lemma inState_triSet_iff {m t : ℕ} (_hm : 6 ≤ m) {T : Tri m} :
    InState m t (triSet T) ↔ ∃ r ≤ t, PathKind m T.1 T.2.1 T.2.2 r := by
  constructor
  · rintro (hH | ⟨r, hr, T', hP, heq⟩)
    · exact absurd hH (not_isHelper_triSet T)
    · have : T = T' := triSet_injective heq
      subst this
      exact ⟨r, hr, hP⟩
  · rintro ⟨r, hr, hP⟩
    exact Or.inr ⟨r, hr, T, hP, rfl⟩

private lemma inState_not_triSet_imp_helper {m t : ℕ} {e : Finset (V m)}
    (h : InState m t e) (hnot : ∀ T : Tri m, e ≠ triSet T) : IsHelper e := by
  rcases h with hH | ⟨_, _, T, _, heq⟩
  · exact hH
  · exact absurd heq (hnot T)

/-- Bipartiteness of `A`, `B`, `C` moves (for even `m ≥ 6`): kills all `(3, 1, 0)` 4-sets. -/
private lemma H_AAB_parity {m : ℕ} {a1 a2 b} (h : H_AAB (m := m) a1 a2 b) : a1.1 % 2 ≠ a2.1 % 2 := by
  rcases h with ⟨h1 | h1, _⟩ <;> omega

private lemma H_AAC_parity {m : ℕ} {a1 a2 c} (h : H_AAC (m := m) a1 a2 c) : a1.1 % 2 ≠ a2.1 % 2 := by
  rcases h with ⟨h1 | h1, _⟩ <;> omega

private lemma H_BBA_parity {m : ℕ} (hm : 6 ≤ m) (h2 : m % 2 = 0) {b1 b2 a}
    (h : H_BBA (m := m) b1 b2 a) : b1.2.1 % 2 ≠ b2.2.1 % 2 := by
  rcases h with ⟨_, _, h1 | h1⟩ | ⟨_, ⟨_, h1, _, h2'⟩ | ⟨_, h1, _, h2'⟩⟩ <;> omega

private lemma H_BBC_parity {m : ℕ} (hm : 6 ≤ m) (h2 : m % 2 = 0) {b1 b2 c}
    (h : H_BBC (m := m) b1 b2 c) : b1.2.1 % 2 ≠ b2.2.1 % 2 := by
  rcases h with ⟨_, h1 | h1, _⟩ | ⟨_, ⟨h1, h2', _⟩ | ⟨h1, h2', _⟩, _⟩ <;> omega

private lemma H_CCA_parity {m : ℕ} (hm : 6 ≤ m) (h2 : m % 2 = 0) {c1 c2 a}
    (h : H_CCA (m := m) c1 c2 a) : c1.2.2.1 % 2 ≠ c2.2.2.1 % 2 := by
  rcases h with ⟨_, _, _, h1 | h1⟩ | ⟨_, _, ⟨h1, h2', _⟩ | ⟨h1, h2', _⟩⟩ |
      ⟨_, ⟨_, _, h1, _, _, h2'⟩ | ⟨_, _, h1, _, _, h2'⟩⟩ <;> omega

private lemma H_CCB_parity {m : ℕ} (hm : 6 ≤ m) (h2 : m % 2 = 0) {c1 c2 b}
    (h : H_CCB (m := m) c1 c2 b) : c1.2.2.1 % 2 ≠ c2.2.2.1 % 2 := by
  rcases h with ⟨_, _, _, _, h1 | h1⟩ | ⟨_, _, _, ⟨h1, _, h2', _⟩ | ⟨h1, _, h2', _⟩⟩ |
      ⟨_, ⟨_, _, h1, _, _, h2'⟩ | ⟨_, _, h1, _, _, h2'⟩⟩ <;> omega

/-- `(2, 2, 0)`-type obstruction: no 3 of the 4 triples can be helpers. -/
private lemma no_220 {m : ℕ} (hm : 6 ≤ m) {a1 a2 : Fin m} {b1 b2 : Fin 2 × Fin m}
    (_ha : a1 ≠ a2) (hb : b1 ≠ b2) :
    ¬ ((H_AAB a1 a2 b1 ∧ H_AAB a1 a2 b2) ∨
       (H_BBA b1 b2 a1 ∧ H_BBA b1 b2 a2 ∧ (H_AAB a1 a2 b1 ∨ H_AAB a1 a2 b2))) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
  · apply hb
    exact Prod.ext (Fin.ext (h1.2.1.trans h2.2.1.symm)) (Fin.ext (h1.2.2.trans h2.2.2.symm))
  · have hpar : a1.1 % 2 ≠ a2.1 % 2 := by rcases h3 with h3 | h3 <;> exact H_AAB_parity h3
    have hdet : ∀ a, H_BBA b1 b2 a → a.1 % 2 = if b1.1 = b2.1 then b1.1.1 else
        if b1.2.1 = 0 then b1.1.1 else b2.1.1 := by
      intro a h
      rcases h with ⟨heq, hp, _⟩ | ⟨_, ⟨_, h1m, hp2, h2z⟩ | ⟨_, h2m, hp1, h1z⟩⟩
      · rw [if_pos heq, hp]
      · have hne : b1.1 ≠ b2.1 := by intro h; have := congrArg Fin.val h; omega
        have hnz : b1.2.1 ≠ 0 := by omega
        simp [hne, hnz, hp2]
      · have hne : b1.1 ≠ b2.1 := by intro h; have := congrArg Fin.val h; omega
        simp [hne, h1z, hp1]
    exact hpar ((hdet a1 h1).trans (hdet a2 h2).symm)

/-- `(2, 0, 2)`-type obstruction: no 3 of the 4 triples can be helpers. -/
private lemma no_202 {m : ℕ} (hm : 6 ≤ m) {a1 a2 : Fin m} {c1 c2 : Fin 2 × Fin 3 × Fin m}
    (_ha : a1 ≠ a2) (hc : c1 ≠ c2) :
    ¬ ((H_AAC a1 a2 c1 ∧ H_AAC a1 a2 c2) ∨
       (H_CCA c1 c2 a1 ∧ H_CCA c1 c2 a2 ∧ (H_AAC a1 a2 c1 ∨ H_AAC a1 a2 c2))) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
  · apply hc
    exact Prod.ext (Fin.ext (h1.2.1.trans h2.2.1.symm))
      (Prod.ext (Fin.ext (h1.2.2.1.trans h2.2.2.1.symm)) (Fin.ext (h1.2.2.2.trans h2.2.2.2.symm)))
  · have hpar : a1.1 % 2 ≠ a2.1 % 2 := by rcases h3 with h3 | h3 <;> exact H_AAC_parity h3
    have hdet : ∀ a, H_CCA c1 c2 a → a.1 % 2 = if c1.1 = c2.1 then c1.1.1 else
        if c1.2.2.1 = 0 then c1.1.1 else c2.1.1 := by
      intro a h
      rcases h with ⟨heq, hp, _⟩ | ⟨heq, hp, _⟩ |
          ⟨_, ⟨_, _, h1m, hp2, _, h2z⟩ | ⟨_, _, h2m, hp1, _, h1z⟩⟩
      · rw [if_pos heq, hp]
      · rw [if_pos heq, hp]
      · have hne : c1.1 ≠ c2.1 := by intro h; have := congrArg Fin.val h; omega
        have hnz : c1.2.2.1 ≠ 0 := by omega
        simp [hne, hnz, hp2]
      · have hne : c1.1 ≠ c2.1 := by intro h; have := congrArg Fin.val h; omega
        simp [hne, h1z, hp1]
    exact hpar ((hdet a1 h1).trans (hdet a2 h2).symm)

/-- `(0, 2, 2)`-type obstruction: no 3 of the 4 triples can be helpers. -/
private lemma no_022 {m : ℕ} (hm : 6 ≤ m) {b1 b2 : Fin 2 × Fin m} {c1 c2 : Fin 2 × Fin 3 × Fin m}
    (hb : b1 ≠ b2) (hc : c1 ≠ c2) :
    ¬ ((H_BBC b1 b2 c1 ∧ H_BBC b1 b2 c2) ∨
       (H_CCB c1 c2 b1 ∧ H_CCB c1 c2 b2 ∧ (H_BBC b1 b2 c1 ∨ H_BBC b1 b2 c2))) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
  · apply hc
    rcases h1 with ⟨hp1, _, hc1p, hc1q, hc1k⟩ | ⟨hne1, ⟨h1m, h2z, hc1p⟩ | ⟨h2m, h1z, hc1p⟩, hc1q, hc1k⟩
    · rcases h2 with ⟨_, _, hc2p, hc2q, hc2k⟩ | ⟨hne2, _⟩
      · exact Prod.ext (hc1p.trans hc2p.symm)
          (Prod.ext (Fin.ext (hc1q.trans hc2q.symm)) (Fin.ext (hc1k.trans hc2k.symm)))
      · exact absurd hp1 hne2
    · rcases h2 with ⟨hp2, _⟩ | ⟨_, ⟨_, _, hc2p⟩ | ⟨h2m', h1z', hc2p⟩, hc2q, hc2k⟩
      · exact absurd hp2 hne1
      · exact Prod.ext (hc1p.trans hc2p.symm)
          (Prod.ext (Fin.ext (hc1q.trans hc2q.symm)) (Fin.ext (hc1k.trans hc2k.symm)))
      · omega
    · rcases h2 with ⟨hp2, _⟩ | ⟨_, ⟨h1m', h2z', hc2p⟩ | ⟨_, _, hc2p⟩, hc2q, hc2k⟩
      · exact absurd hp2 hne1
      · omega
      · exact Prod.ext (hc1p.trans hc2p.symm)
          (Prod.ext (Fin.ext (hc1q.trans hc2q.symm)) (Fin.ext (hc1k.trans hc2k.symm)))
  · have hsame : ∀ b, H_CCB c1 c2 b →
        (c1.1 = c2.1 ∧ b.1 = c1.1 ∧ b.2.1 % 3 =
          if c1.2.2.1 = 0 then c1.2.1.1 else c2.2.1.1) ∨
        (c1.1 ≠ c2.1 ∧ b.2.1 = 0 ∧ b.1 = if c1.2.2.1 = 0 then c1.1 else c2.1) := by
      intro b h
      rcases h with ⟨hp, hbp, hq, hbq, hk⟩ |
          ⟨_, hp, hbp, ⟨h1m, _, h2z, h2q⟩ | ⟨h2m, _, h1z, h1q⟩⟩ |
          ⟨hbz, ⟨h1ne, _, h1m, h2eq, _, h2z⟩ | ⟨h2ne, _, h2m, h1eq, _, h1z⟩⟩
      · left; refine ⟨hp, hbp.symm, ?_⟩
        split_ifs
        · exact hbq.symm
        · rw [← hq]; exact hbq.symm
      · left; refine ⟨hp, hbp.symm, ?_⟩
        have : c1.2.2.1 ≠ 0 := by omega
        simp [this, h2q]
      · left; refine ⟨hp, hbp.symm, ?_⟩
        simp [h1z, h1q]
      · right
        have hne : c1.1 ≠ c2.1 := by rw [h2eq]; exact h1ne
        have : c1.2.2.1 ≠ 0 := by omega
        exact ⟨hne, hbz, by simp [this, h2eq]⟩
      · right
        have hne : c1.1 ≠ c2.1 := by rw [h1eq]; exact h2ne.symm
        exact ⟨hne, hbz, by simp [h1z, h1eq]⟩
    rcases hsame b1 h1 with ⟨hp, hb1p, hb1q⟩ | ⟨hne, hb1z, hb1p⟩
    · rcases hsame b2 h2 with ⟨_, hb2p, hb2q⟩ | ⟨hne', _⟩
      · have hbp : b1.1 = b2.1 := hb1p.trans hb2p.symm
        have hbq : b1.2.1 % 3 = b2.2.1 % 3 := hb1q.trans hb2q.symm
        rcases h3 with (⟨_, hstep | hstep, _⟩ | ⟨hne', _⟩) | (⟨_, hstep | hstep, _⟩ | ⟨hne', _⟩)
        · omega
        · omega
        · exact absurd hbp hne'
        · omega
        · omega
        · exact absurd hbp hne'
      · exact absurd hp hne'
    · rcases hsame b2 h2 with ⟨hp, _⟩ | ⟨_, hb2z, hb2p⟩
      · exact absurd hp hne
      · exact hb (Prod.ext (hb1p.trans hb2p.symm) (Fin.ext (hb1z.trans hb2z.symm)))

/-- Core jump lemma for `(2, 1, 1)`-type 4-sets: BOTH helper triples force `{P1, P2}` to be
consecutive path triples (indices differing by 1). -/
private lemma jump_A {m : ℕ} (hm : 6 ≤ m) (h3 : m % 3 = 0)
    {a1 a2 : Fin m} {b : Fin 2 × Fin m} {c : Fin 2 × Fin 3 × Fin m}
    (h1 : H_AAB a1 a2 b) (h2 : H_AAC a1 a2 c) :
    ∃ r, (PathKind m a1 b c r ∧ PathKind m a2 b c (r + 1)) ∨
         (PathKind m a2 b c r ∧ PathKind m a1 b c (r + 1)) := by
  rcases h1 with ⟨ha | ha, hbp, hbj⟩
  · have hmin : min a1.1 a2.1 = a1.1 := by omega
    rw [hmin] at hbp
    rcases h2 with ⟨_, hcp, hcq, hck⟩
    rw [hmin] at hcp
    refine ⟨a1.1 * layerSize m + (m - 1) * rowSize m + (m - 1), Or.inl ⟨?_, ?_⟩⟩
    · exact PathKind.normal a1.1 (m - 1) (m - 1) a1.2 (by omega) (by omega)
        rfl hbp hbj hcp (by omega) hck
    · have heq : a1.1 * layerSize m + (m - 1) * rowSize m + (m - 1) + 1 =
          a1.1 * layerSize m + (m - 1) * rowSize m + m := by omega
      rw [heq]
      exact PathKind.iBridge1 a1.1 (by omega) ha.symm hbp hbj hcp hcq hck
  · have hmin : min a1.1 a2.1 = a2.1 := by omega
    rw [hmin] at hbp
    rcases h2 with ⟨_, hcp, hcq, hck⟩
    rw [hmin] at hcp
    refine ⟨a2.1 * layerSize m + (m - 1) * rowSize m + (m - 1), Or.inr ⟨?_, ?_⟩⟩
    · exact PathKind.normal a2.1 (m - 1) (m - 1) a2.2 (by omega) (by omega)
        rfl hbp hbj hcp (by omega) hck
    · have heq : a2.1 * layerSize m + (m - 1) * rowSize m + (m - 1) + 1 =
          a2.1 * layerSize m + (m - 1) * rowSize m + m := by omega
      rw [heq]
      exact PathKind.iBridge1 a2.1 (by omega) ha.symm hbp hbj hcp hcq hck

private lemma jump_B {m : ℕ} (hm : 6 ≤ m)
    {a : Fin m} {b1 b2 : Fin 2 × Fin m} {c : Fin 2 × Fin 3 × Fin m}
    (h1 : H_BBA b1 b2 a) (h2 : H_BBC b1 b2 c) :
    ∃ r, (PathKind m a b1 c r ∧ PathKind m a b2 c (r + 1)) ∨
         (PathKind m a b2 c r ∧ PathKind m a b1 c (r + 1)) := by
  rcases h1 with ⟨hp, hap, hj | hj⟩ | ⟨ha0, ⟨hp1, hj1, hp2, hj2⟩ | ⟨hp2, hj2, hp1, hj1⟩⟩
  · rcases h2 with ⟨_, _, hcp, hcq, hck⟩ | ⟨hne, _⟩
    · have hmin : min b1.2.1 b2.2.1 = b1.2.1 := by omega
      rw [hmin] at hcq
      refine ⟨a.1 * layerSize m + b1.2.1 * rowSize m + (m - 1), Or.inl ⟨?_, ?_⟩⟩
      · exact PathKind.normal a.1 b1.2.1 (m - 1) a.2 b1.2.2 (by omega)
          rfl hap rfl (by rw [hcp]; exact hap) hcq hck
      · have heq : a.1 * layerSize m + b1.2.1 * rowSize m + (m - 1) + 1 =
            a.1 * layerSize m + b1.2.1 * rowSize m + m := by omega
        rw [heq]
        exact PathKind.jBridge a.1 b1.2.1 a.2 (by omega) rfl (by rw [← hp]; exact hap) hj.symm
          (by rw [hcp]; exact hap) hcq hck
    · exact absurd hp hne
  · rcases h2 with ⟨_, _, hcp, hcq, hck⟩ | ⟨hne, _⟩
    · have hmin : min b1.2.1 b2.2.1 = b2.2.1 := by omega
      rw [hmin] at hcq
      refine ⟨a.1 * layerSize m + b2.2.1 * rowSize m + (m - 1), Or.inr ⟨?_, ?_⟩⟩
      · exact PathKind.normal a.1 b2.2.1 (m - 1) a.2 b2.2.2 (by omega)
          rfl (by rw [← hp]; exact hap) rfl (by rw [hcp]; exact hap) hcq hck
      · have heq : a.1 * layerSize m + b2.2.1 * rowSize m + (m - 1) + 1 =
            a.1 * layerSize m + b2.2.1 * rowSize m + m := by omega
        rw [heq]
        exact PathKind.jBridge a.1 b2.2.1 a.2 (by omega) rfl hap hj.symm
          (by rw [hcp]; exact hap) hcq hck
    · exact absurd hp hne
  · rcases h2 with ⟨hp, _⟩ | ⟨_, ⟨_, _, hcp⟩ | ⟨h2m, _, _⟩, hcq, hck⟩
    · have := congrArg Fin.val hp; omega
    · refine ⟨(a.1 - 1) * layerSize m + (m - 1) * rowSize m + m, Or.inl ⟨?_, ?_⟩⟩
      · exact PathKind.iBridge1 (a.1 - 1) (by omega) (by omega) hp1 hj1
          (by rw [hcp]; exact hp1) hcq hck
      · exact PathKind.iBridge2 (a.1 - 1) (by omega) (by omega) (by omega) hj2
          (by rw [hcp]; exact hp1) hcq hck
    · omega
  · rcases h2 with ⟨hp, _⟩ | ⟨_, ⟨h1m, _, _⟩ | ⟨_, _, hcp⟩, hcq, hck⟩
    · have := congrArg Fin.val hp; omega
    · omega
    · refine ⟨(a.1 - 1) * layerSize m + (m - 1) * rowSize m + m, Or.inr ⟨?_, ?_⟩⟩
      · exact PathKind.iBridge1 (a.1 - 1) (by omega) (by omega) hp2 hj2
          (by rw [hcp]; exact hp2) hcq hck
      · exact PathKind.iBridge2 (a.1 - 1) (by omega) (by omega) (by omega) hj1
          (by rw [hcp]; exact hp2) hcq hck

private lemma jump_C {m : ℕ} (hm : 6 ≤ m)
    {a : Fin m} {b : Fin 2 × Fin m} {c1 c2 : Fin 2 × Fin 3 × Fin m}
    (h1 : H_CCA c1 c2 a) (h2 : H_CCB c1 c2 b) :
    ∃ r, (PathKind m a b c1 r ∧ PathKind m a b c2 (r + 1)) ∨
         (PathKind m a b c2 r ∧ PathKind m a b c1 (r + 1)) := by
  have hlayer_eq : layerSize m = (m - 1) * rowSize m + m + 2 := by
    unfold layerSize rowSize; zify [show 1 ≤ m by omega]; ring
  rcases h1 with ⟨hp, hap, hq, hk | hk⟩ | ⟨hp, hap, ⟨h1m, h2z, hq⟩ | ⟨h2m, h1z, hq⟩⟩ |
      ⟨ha0, ⟨hp1, hq1, hk1, hp2, hq2, hk2⟩ | ⟨hp2, hq2, hk2, hp1, hq1, hk1⟩⟩
  · rcases h2 with ⟨_, hbp, _, hbq, _⟩ | ⟨_, _, _, ⟨h1m, _, h2z, _⟩ | ⟨h2m, _, h1z, _⟩⟩ |
        ⟨_, ⟨h1ne, _, _, h2eq, _, _⟩ | ⟨h2ne, _, _, h1eq, _, _⟩⟩
    · refine ⟨a.1 * layerSize m + b.2.1 * rowSize m + c1.2.2.1, Or.inl ⟨?_, ?_⟩⟩
      · exact PathKind.normal a.1 b.2.1 c1.2.2.1 a.2 b.2.2 c1.2.2.2
          rfl (by rw [← hbp]; exact hap) rfl hap hbq rfl
      · have heq : a.1 * layerSize m + b.2.1 * rowSize m + c1.2.2.1 + 1 =
            a.1 * layerSize m + b.2.1 * rowSize m + c2.2.2.1 := by omega
        rw [heq]
        exact PathKind.normal a.1 b.2.1 c2.2.2.1 a.2 b.2.2 c2.2.2.2
          rfl (by rw [← hbp]; exact hap) rfl (by rw [← hp]; exact hap) (by rw [← hq]; exact hbq) rfl
    · omega
    · omega
    · exact absurd (hp.trans h2eq) h1ne
    · exact absurd (hp.symm.trans h1eq) h2ne
  · rcases h2 with ⟨_, hbp, _, hbq, _⟩ | ⟨_, _, _, ⟨h1m, _, h2z, _⟩ | ⟨h2m, _, h1z, _⟩⟩ |
        ⟨_, ⟨h1ne, _, _, h2eq, _, _⟩ | ⟨h2ne, _, _, h1eq, _, _⟩⟩
    · refine ⟨a.1 * layerSize m + b.2.1 * rowSize m + c2.2.2.1, Or.inr ⟨?_, ?_⟩⟩
      · exact PathKind.normal a.1 b.2.1 c2.2.2.1 a.2 b.2.2 c2.2.2.2
          rfl (by rw [← hbp]; exact hap) rfl (by rw [← hp]; exact hap) (by rw [← hq]; exact hbq) rfl
      · have heq : a.1 * layerSize m + b.2.1 * rowSize m + c2.2.2.1 + 1 =
            a.1 * layerSize m + b.2.1 * rowSize m + c1.2.2.1 := by omega
        rw [heq]
        exact PathKind.normal a.1 b.2.1 c1.2.2.1 a.2 b.2.2 c1.2.2.2
          rfl (by rw [← hbp]; exact hap) rfl hap hbq rfl
    · omega
    · omega
    · exact absurd (hp.trans h2eq) h1ne
    · exact absurd (hp.symm.trans h1eq) h2ne
  · rcases h2 with ⟨_, _, _, _, hk | hk⟩ | ⟨hb0, _, hbp, ⟨_, h1q, _, h2q⟩ | ⟨h2m, _⟩⟩ |
        ⟨_, ⟨h1ne, _, _, h2eq, _, _⟩ | ⟨h2ne, _, _, h1eq, _, _⟩⟩
    · omega
    · omega
    · refine ⟨a.1 * layerSize m + (b.2.1 - 1) * rowSize m + m, Or.inl ⟨?_, ?_⟩⟩
      · exact PathKind.jBridge a.1 (b.2.1 - 1) a.2 (by omega)
          rfl (by rw [← hbp]; exact hap) (by omega) hap h1q h1m
      · have heq : a.1 * layerSize m + (b.2.1 - 1) * rowSize m + m + 1 =
            a.1 * layerSize m + b.2.1 * rowSize m + 0 := by
          unfold rowSize
          zify [show 1 ≤ b.2.1 by omega]; ring
        rw [heq]
        exact PathKind.normal a.1 b.2.1 0 a.2 b.2.2 (by omega)
          rfl (by rw [← hbp]; exact hap) rfl (by rw [← hp]; exact hap) h2q h2z
    · omega
    · exact absurd (hp.trans h2eq) h1ne
    · exact absurd (hp.symm.trans h1eq) h2ne
  · rcases h2 with ⟨_, _, _, _, hk | hk⟩ | ⟨hb0, _, hbp, ⟨h1m, _⟩ | ⟨_, h2q, _, h1q⟩⟩ |
        ⟨_, ⟨h1ne, _, _, h2eq, _, _⟩ | ⟨h2ne, _, _, h1eq, _, _⟩⟩
    · omega
    · omega
    · omega
    · refine ⟨a.1 * layerSize m + (b.2.1 - 1) * rowSize m + m, Or.inr ⟨?_, ?_⟩⟩
      · exact PathKind.jBridge a.1 (b.2.1 - 1) a.2 (by omega)
          rfl (by rw [← hbp]; exact hap) (by omega) (by rw [← hp]; exact hap) h2q h2m
      · have heq : a.1 * layerSize m + (b.2.1 - 1) * rowSize m + m + 1 =
            a.1 * layerSize m + b.2.1 * rowSize m + 0 := by
          unfold rowSize
          zify [show 1 ≤ b.2.1 by omega]; ring
        rw [heq]
        exact PathKind.normal a.1 b.2.1 0 a.2 b.2.2 (by omega)
          rfl (by rw [← hbp]; exact hap) rfl hap h1q h1z
    · exact absurd (hp.trans h2eq) h1ne
    · exact absurd (hp.symm.trans h1eq) h2ne
  · rcases h2 with ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨hbz, ⟨_, _, _, h2eq, _, _⟩ | ⟨_, _, h2m, _, _, _⟩⟩
    · have := congrArg Fin.val hp; omega
    · have := congrArg Fin.val hp; omega
    · refine ⟨(a.1 - 1) * layerSize m + (m - 1) * rowSize m + m + 1, Or.inl ⟨?_, ?_⟩⟩
      · exact PathKind.iBridge2 (a.1 - 1) (by omega) (by omega)
          (by rw [← h2eq]; omega) hbz hp1 hq1 hk1
      · have heq : (a.1 - 1) * layerSize m + (m - 1) * rowSize m + m + 1 + 1 =
            a.1 * layerSize m + 0 * rowSize m + 0 := by
          rw [hlayer_eq]
          zify [show 1 ≤ a.1 by omega]; ring
        rw [heq]
        exact PathKind.normal a.1 0 0 a.2 (by omega) (by omega)
          rfl (by rw [← h2eq]; exact hp2) hbz hp2 hq2 hk2
    · omega
  · rcases h2 with ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨hbz, ⟨_, _, h1m, _, _, _⟩ | ⟨_, _, _, h1eq, _, _⟩⟩
    · have := congrArg Fin.val hp; omega
    · have := congrArg Fin.val hp; omega
    · omega
    · refine ⟨(a.1 - 1) * layerSize m + (m - 1) * rowSize m + m + 1, Or.inr ⟨?_, ?_⟩⟩
      · exact PathKind.iBridge2 (a.1 - 1) (by omega) (by omega)
          (by rw [← h1eq]; omega) hbz hp2 hq2 hk2
      · have heq : (a.1 - 1) * layerSize m + (m - 1) * rowSize m + m + 1 + 1 =
            a.1 * layerSize m + 0 * rowSize m + 0 := by
          rw [hlayer_eq]
          zify [show 1 ≤ a.1 by omega]; ring
        rw [heq]
        exact PathKind.normal a.1 0 0 a.2 (by omega) (by omega)
          rfl (by rw [← h1eq]; exact hp1) hbz hp1 hq1 hk1

/-- Chord-freeness: if TWO path triples differ in 1 coordinate and ONE helper triple holds,
then the OTHER helper triple ALREADY holds too! -/
private lemma chord_A {m : ℕ} (_hm : 6 ≤ m) {a1 a2 : Fin m} {b : Fin 2 × Fin m}
    {c : Fin 2 × Fin 3 × Fin m} {r1 r2 : ℕ}
    (hp1 : PathKind m a1 b c r1) (hp2 : PathKind m a2 b c r2)
    (h : H_AAB a1 a2 b ∨ H_AAC a1 a2 c) : H_AAB a1 a2 b ∧ H_AAC a1 a2 c := by
  have ha : a1.1 + 1 = a2.1 ∨ a2.1 + 1 = a1.1 := by rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> exact h'
  have hbc : b.1.1 = min a1.1 a2.1 % 2 ∨ c.1.1 = min a1.1 a2.1 % 2 := by
    rcases h with ⟨_, h', _⟩ | ⟨_, h', _⟩
    · exact Or.inl h'
    · exact Or.inr h'
  rcases ha with ha | ha
  · have hmin : min a1.1 a2.1 = a1.1 := by omega
    rw [hmin] at hbc
    cases hp1 <;> cases hp2 <;>
      first
      | (rcases hbc with hbc | hbc <;> omega)
      | (refine ⟨⟨Or.inl ha, by rw [hmin]; omega, by omega⟩,
          ⟨Or.inl ha, by rw [hmin]; omega, by omega, by omega⟩⟩)
  · have hmin : min a1.1 a2.1 = a2.1 := by omega
    rw [hmin] at hbc
    cases hp1 <;> cases hp2 <;>
      first
      | (rcases hbc with hbc | hbc <;> omega)
      | (refine ⟨⟨Or.inr ha, by rw [hmin]; omega, by omega⟩,
          ⟨Or.inr ha, by rw [hmin]; omega, by omega, by omega⟩⟩)

private lemma chord_B {m : ℕ} (hm : 6 ≤ m) {a : Fin m} {b1 b2 : Fin 2 × Fin m}
    {c : Fin 2 × Fin 3 × Fin m} {r1 r2 : ℕ}
    (hp1 : PathKind m a b1 c r1) (hp2 : PathKind m a b2 c r2)
    (h : H_BBA b1 b2 a ∨ H_BBC b1 b2 c) : H_BBA b1 b2 a ∧ H_BBC b1 b2 c := by
  have hneq : b1 ≠ b2 := by
    intro heq; subst heq
    rcases h with (⟨_, _, h1 | h1⟩ | ⟨_, ⟨_, h1, _, h2⟩ | ⟨_, h1, _, h2⟩⟩) |
        (⟨_, h1 | h1, _⟩ | ⟨hne, _⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact hne rfl
  have h12 : (b1.1 = b2.1 ∧ (b1.2.1 + 1 = b2.2.1 ∨ b2.2.1 + 1 = b1.2.1)) ∨
      (b1.1 ≠ b2.1 ∧ ((b1.2.1 = m - 1 ∧ b2.2.1 = 0) ∨ (b2.2.1 = m - 1 ∧ b1.2.1 = 0))) := by
    rcases h with (⟨h1, _, h2⟩ | ⟨_, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩) |
        (⟨h1, h2, _⟩ | ⟨h1, ⟨h2, h3, _⟩ | ⟨h2, h3, _⟩, _⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inl ⟨h2, h4⟩⟩
    · exact Or.inr ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr ⟨h2, h4⟩⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩
  cases hp1 <;> cases hp2
  all_goals
    rcases h12 with ⟨hp, hj | hj⟩ | ⟨hne, ⟨h1m, h2z⟩ | ⟨h2m, h1z⟩⟩
  all_goals
    try (have := congrArg Fin.val hp; omega)
  all_goals
    try (exfalso; apply hne; apply Fin.ext; omega)
  · -- normal + jBridge, b1.2 + 1 = b2.2
    exact ⟨Or.inl ⟨hp, by omega, Or.inl hj⟩, Or.inl ⟨hp, Or.inl hj, Fin.ext (by omega), by omega, by omega⟩⟩
  · -- jBridge + normal, b2.2 + 1 = b1.2
    exact ⟨Or.inl ⟨hp, by omega, Or.inr hj⟩, Or.inl ⟨hp, Or.inr hj, Fin.ext (by omega), by omega, by omega⟩⟩
  · -- iBridge1 + iBridge2, b1 = m-1, b2 = 0
    exact ⟨Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩,
           Or.inr ⟨hne, Or.inl ⟨by omega, by omega, Fin.ext (by omega)⟩, by omega, by omega⟩⟩
  · -- iBridge2 + iBridge1, b2 = m-1, b1 = 0
    exact ⟨Or.inr ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩,
           Or.inr ⟨hne, Or.inr ⟨by omega, by omega, Fin.ext (by omega)⟩, by omega, by omega⟩⟩

private lemma chord_C {m : ℕ} (hm : 6 ≤ m) {a : Fin m} {b : Fin 2 × Fin m}
    {c1 c2 : Fin 2 × Fin 3 × Fin m} {r1 r2 : ℕ}
    (hp1 : PathKind m a b c1 r1) (hp2 : PathKind m a b c2 r2)
    (h : H_CCA c1 c2 a ∨ H_CCB c1 c2 b) : H_CCA c1 c2 a ∧ H_CCB c1 c2 b := by
  have h12 :
      (c1.1 = c2.1 ∧ c1.2.1 = c2.2.1 ∧ (c1.2.2.1 + 1 = c2.2.2.1 ∨ c2.2.2.1 + 1 = c1.2.2.1)) ∨
      (c1.1 = c2.1 ∧ ((c1.2.2.1 = m - 1 ∧ c2.2.2.1 = 0 ∧ c2.2.1.1 = (c1.2.1.1 + 1) % 3) ∨
                      (c2.2.2.1 = m - 1 ∧ c1.2.2.1 = 0 ∧ c1.2.1.1 = (c2.2.1.1 + 1) % 3))) ∨
      (c1.1 ≠ c2.1 ∧ ((c1.2.1.1 = 2 ∧ c1.2.2.1 = m - 1 ∧ c2.2.1.1 = 0 ∧ c2.2.2.1 = 0) ∨
                      (c2.2.1.1 = 2 ∧ c2.2.2.1 = m - 1 ∧ c1.2.1.1 = 0 ∧ c1.2.2.1 = 0))) := by
    rcases h with
        (⟨h1, _, h2, h3⟩ | ⟨h1, _, h2⟩ | ⟨_, ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩⟩) |
        (⟨h1, _, h2, _, h3⟩ | ⟨hb0, h1, _, ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5⟩⟩ |
         ⟨_, ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩⟩)
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inl ⟨h2, h3, h5, h6⟩⟩)
    · exact Or.inr (Or.inr ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr ⟨h2, h3, h5, h6⟩⟩)
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, Or.inl ⟨h2, h4, by omega⟩⟩)
    · exact Or.inr (Or.inl ⟨h1, Or.inr ⟨h2, h4, by omega⟩⟩)
    · exact Or.inr (Or.inr ⟨by rw [h4]; exact h1, Or.inl ⟨h2, h3, h5, h6⟩⟩)
    · exact Or.inr (Or.inr ⟨by rw [h4]; exact h1.symm, Or.inr ⟨h2, h3, h5, h6⟩⟩)
  cases hp1 <;> cases hp2
  all_goals
    rcases h12 with ⟨hp, hq, hk | hk⟩ | ⟨hp, ⟨h1m, h2z, hq⟩ | ⟨h2m, h1z, hq⟩⟩ |
      ⟨hne, ⟨hq1, hk1, hq2, hk2⟩ | ⟨hq2, hk2, hq1, hk1⟩⟩
  all_goals
    try (have := congrArg Fin.val hp; omega)
  all_goals
    try (exfalso; apply hne; apply Fin.ext; omega)
  · -- normal + normal, k1 + 1 = k2
    exact ⟨Or.inl ⟨hp, by omega, hq, Or.inl hk⟩, Or.inl ⟨hp, Fin.ext (by omega), hq, by omega, Or.inl hk⟩⟩
  · -- normal + normal, k2 + 1 = k1
    exact ⟨Or.inl ⟨hp, by omega, hq, Or.inr hk⟩, Or.inl ⟨hp, Fin.ext (by omega), hq, by omega, Or.inr hk⟩⟩
  · -- normal + jBridge, c2.k = m-1, c1.k = 0
    exact ⟨Or.inr (Or.inl ⟨hp, by omega, Or.inr ⟨h2m, h1z, hq⟩⟩),
           Or.inr (Or.inl ⟨by omega, hp, Fin.ext (by omega), Or.inr ⟨h2m, by omega, h1z, by omega⟩⟩)⟩
  · -- normal + iBridge2, c2 = (2, m-1), c1 = (0, 0)
    exact ⟨Or.inr (Or.inr ⟨by omega, Or.inr ⟨by omega, hq2, hk2, by omega, hq1, hk1⟩⟩),
           Or.inr (Or.inr ⟨by omega, Or.inr ⟨fun heq => by have := congrArg Fin.val heq; omega,
             hq2, hk2, Fin.ext (by omega), hq1, hk1⟩⟩)⟩
  · -- jBridge + normal, c1.k = m-1, c2.k = 0
    exact ⟨Or.inr (Or.inl ⟨hp, by omega, Or.inl ⟨h1m, h2z, hq⟩⟩),
           Or.inr (Or.inl ⟨by omega, hp, Fin.ext (by omega), Or.inl ⟨h1m, by omega, h2z, by omega⟩⟩)⟩
  · -- iBridge2 + normal, c1 = (2, m-1), c2 = (0, 0)
    exact ⟨Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, hq1, hk1, by omega, hq2, hk2⟩⟩),
           Or.inr (Or.inr ⟨by omega, Or.inl ⟨fun heq => by have := congrArg Fin.val heq; omega,
             hq1, hk1, Fin.ext (by omega), hq2, hk2⟩⟩)⟩

private lemma erase_quad_1 {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ({a, b, c, d} : Finset α).erase a = {b, c, d} := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, rfl | h⟩
    · exact absurd rfl hz
    · exact h
  · rintro (rfl | rfl | rfl)
    · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
    · exact ⟨hac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨had.symm, Or.inr (Or.inr (Or.inr rfl))⟩

private lemma erase_quad_2 {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({a, b, c, d} : Finset α).erase b = {a, c, d} := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, rfl | rfl | h⟩
    · exact Or.inl rfl
    · exact absurd rfl hz
    · exact Or.inr h
  · rintro (rfl | rfl | rfl)
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨hbc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨hbd.symm, Or.inr (Or.inr (Or.inr rfl))⟩

private lemma erase_quad_3 {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).erase c = {a, b, d} := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl hz
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨hac, Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
    · exact ⟨hcd.symm, Or.inr (Or.inr (Or.inr rfl))⟩

private lemma erase_quad_4 {α : Type*} [DecidableEq α] {a b c d : α}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).erase d = {a, b, c} := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hz
  · rintro (rfl | rfl | rfl)
    · exact ⟨had, Or.inl rfl⟩
    · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
    · exact ⟨hcd, Or.inr (Or.inr (Or.inl rfl))⟩

private lemma fire_stepOn {m t : ℕ} (u v x y : V m)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (h1 : ({v, x, y} : Finset (V m)) ∈ stateH m t)
    (h2 : ({u, v, x} : Finset (V m)) ∈ stateH m t)
    (h3' : ({u, v, y} : Finset (V m)) ∈ stateH m t) :
    ({u, x, y} : Finset (V m)) ∈ stepOn (stateH m t) := by
  rw [mem_stepOn_iff]
  right
  refine ⟨?_, {u, v, x, y}, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hux, huy, hxy]
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [huv, hux, huy, hvx, hvy, hxy]
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  · intro f hf hfc hne
    rw [Finset.mem_powerset] at hf
    have hcardS : ({u, v, x, y} : Finset (V m)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [huv, hux, huy, hvx, hvy, hxy]
    have hdiff : (({u, v, x, y} : Finset (V m)) \ f).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf, hcardS, hfc]
    rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
    have hwS : w ∈ ({u, v, x, y} : Finset (V m)) := by
      have : w ∈ ({u, v, x, y} : Finset (V m)) \ f := by rw [hw]; simp
      exact (Finset.mem_sdiff.mp this).1
    have hfeq : f = ({u, v, x, y} : Finset (V m)).erase w := by
      ext z
      simp only [Finset.mem_erase]
      constructor
      · intro hz
        refine ⟨?_, hf hz⟩
        intro hzw; subst hzw
        have : z ∈ ({u, v, x, y} : Finset (V m)) \ f := by rw [hw]; simp
        exact (Finset.mem_sdiff.mp this).2 hz
      · rintro ⟨hzw, hzS⟩
        by_contra hzf
        have : z ∈ ({u, v, x, y} : Finset (V m)) \ f := Finset.mem_sdiff.mpr ⟨hzS, hzf⟩
        rw [hw, Finset.mem_singleton] at this
        exact hzw this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with hw1 | hw2 | hw3 | hw4
    · convert h1 using 1; rw [hfeq, hw1, erase_quad_1 huv hux huy]
    · exfalso; apply hne; rw [hfeq, hw2, erase_quad_2 huv hvx hvy]
    · convert h3' using 1; rw [hfeq, hw3, erase_quad_3 hux hvx hxy]
    · convert h2 using 1; rw [hfeq, hw4, erase_quad_4 huy hvy hxy]

private lemma triSet_eq_BAC {m : ℕ} (a : Fin m) (b : Fin 2 × Fin m) (c : Fin 2 × Fin 3 × Fin m) :
    triSet (a, b, c) = {V.B b.1 b.2, V.A a, V.C c.1 c.2.1 c.2.2} := by
  ext z; simp only [triSet, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triSet_eq_CAB {m : ℕ} (a : Fin m) (b : Fin 2 × Fin m) (c : Fin 2 × Fin 3 × Fin m) :
    triSet (a, b, c) = {V.C c.1 c.2.1 c.2.2, V.A a, V.B b.1 b.2} := by
  ext z; simp only [triSet, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Forward step: if `t < snakeLen m`, the `(t + 1)`-th path triple is added by `stepOn (stateH m t)`. -/
private lemma path_next_mem_stepOn {m t : ℕ} (hm : 6 ≤ m) (h3 : m % 3 = 0)
    (_ht : t < snakeLen m) {T : Tri m} (hP : PathKind m T.1 T.2.1 T.2.2 (t + 1)) :
    triSet T ∈ stepOn (stateH m t) := by
  have hlayer_eq : layerSize m = (m - 1) * rowSize m + m + 2 := by
    unfold layerSize rowSize; zify [show 1 ≤ m by omega]; ring
  generalize hs : t + 1 = s at hP
  cases hP with
  | normal i j k hi hj hk ha hbp hbj hcp hcq hck =>
    rcases T with ⟨a, b, c⟩
    dsimp only at ha hbp hbj hcp hcq hck
    by_cases hk0 : 0 < k
    · -- K-step from (i, j, k - 1)
      let c0 : Fin 2 × Fin 3 × Fin m := (c.1, c.2.1, ⟨k - 1, by omega⟩)
      have hP0 : PathKind m a b c0 t :=
        pathKind_cast (PathKind.normal i j (k - 1) hi hj (by omega) ha hbp hbj hcp hcq rfl) (by omega)
      have h1 : triSet (a, b, c0) ∈ stateH m t := mem_stateH_iff.mpr (Or.inr ⟨t, le_rfl, (a, b, c0), hP0, rfl⟩)
      have hH_a : H_CCA c c0 a := Or.inl ⟨rfl, by omega, rfl, Or.inr (by dsimp [c0]; omega)⟩
      have hH_b : H_CCB c c0 b := Or.inl ⟨rfl, Fin.ext (by omega), rfl, by omega, Or.inr (by dsimp [c0]; omega)⟩
      have h2 : ({V.C c.1 c.2.1 c.2.2, V.C c0.1 c0.2.1 c0.2.2, V.A a} : Finset (V m)) ∈ stateH m t :=
        mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c0, a, hH_a, rfl⟩))))))
      have h3' : ({V.C c.1 c.2.1 c.2.2, V.C c0.1 c0.2.1 c0.2.2, V.B b.1 b.2} : Finset (V m)) ∈ stateH m t :=
        mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c0, b, hH_b, rfl⟩))))))
      rw [triSet_eq_CAB]; rw [triSet_eq_CAB] at h1
      exact fire_stepOn _ _ _ _ (by intro h; have := congrArg Fin.val (V.C.inj h).2.2; dsimp [c0] at this; omega)
        (by simp) (by simp) (by simp) (by simp) (by simp) h1 h2 h3'
    · have hk_eq : k = 0 := by omega
      by_cases hj0 : 0 < j
      · -- J2-step from jBridge (i, j - 1)
        let c0 : Fin 2 × Fin 3 × Fin m := (c.1, ⟨(j - 1) % 3, Nat.mod_lt _ (by omega)⟩, ⟨m - 1, by omega⟩)
        have hP0 : PathKind m a b c0 t :=
          pathKind_cast (PathKind.jBridge i (j - 1) hi (by omega) ha hbp (by omega) hcp rfl rfl) (by
            unfold rowSize at *; zify [show 1 ≤ j by omega]; linarith)
        have h1 : triSet (a, b, c0) ∈ stateH m t := mem_stateH_iff.mpr (Or.inr ⟨t, le_rfl, (a, b, c0), hP0, rfl⟩)
        have hH_a : H_CCA c c0 a :=
          Or.inr (Or.inl ⟨rfl, by omega, Or.inr ⟨rfl, by omega, by dsimp [c0]; omega⟩⟩)
        have hH_b : H_CCB c c0 b :=
          Or.inr (Or.inl ⟨by omega, rfl, Fin.ext (by omega),
            Or.inr ⟨rfl, by dsimp [c0]; omega, by omega, by omega⟩⟩)
        have h2 : ({V.C c.1 c.2.1 c.2.2, V.C c0.1 c0.2.1 c0.2.2, V.A a} : Finset (V m)) ∈ stateH m t :=
          mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c0, a, hH_a, rfl⟩))))))
        have h3' : ({V.C c.1 c.2.1 c.2.2, V.C c0.1 c0.2.1 c0.2.2, V.B b.1 b.2} : Finset (V m)) ∈ stateH m t :=
          mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c0, b, hH_b, rfl⟩))))))
        rw [triSet_eq_CAB]; rw [triSet_eq_CAB] at h1
        exact fire_stepOn _ _ _ _ (by intro h; have := congrArg Fin.val (V.C.inj h).2.2; dsimp [c0] at this; omega)
          (by simp) (by simp) (by simp) (by simp) (by simp) h1 h2 h3'
      · have hj_eq : j = 0 := by omega
        have hi0 : 0 < i := by
          by_contra h
          have hi_eq : i = 0 := by omega
          rw [hi_eq, hj_eq, hk_eq] at hs
          simp at hs
        -- I3-step from iBridge2 (i - 1)
        let c0 : Fin 2 × Fin 3 × Fin m :=
          (⟨(i - 1) % 2, Nat.mod_lt _ (by omega)⟩, ⟨2, by omega⟩, ⟨m - 1, by omega⟩)
        have hP0 : PathKind m a b c0 t :=
          pathKind_cast (PathKind.iBridge2 (i - 1) (by omega) (by omega) (by omega) (by omega) rfl rfl rfl) (by
            rw [hj_eq, hk_eq] at hs
            simp only [zero_mul, add_zero] at hs
            rw [hlayer_eq] at hs ⊢
            zify [show 1 ≤ i by omega] at hs ⊢
            linarith)
        have h1 : triSet (a, b, c0) ∈ stateH m t := mem_stateH_iff.mpr (Or.inr ⟨t, le_rfl, (a, b, c0), hP0, rfl⟩)
        have hH_a : H_CCA c c0 a :=
          Or.inr (Or.inr ⟨by omega, Or.inr ⟨by dsimp [c0]; omega, rfl, rfl, by omega, by omega, by omega⟩⟩)
        have hH_b : H_CCB c c0 b :=
          Or.inr (Or.inr ⟨by omega, Or.inr ⟨fun heq => by have := congrArg Fin.val heq; dsimp [c0] at *; omega,
            rfl, rfl, Fin.ext (by omega), by omega, by omega⟩⟩)
        have h2 : ({V.C c.1 c.2.1 c.2.2, V.C c0.1 c0.2.1 c0.2.2, V.A a} : Finset (V m)) ∈ stateH m t :=
          mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c0, a, hH_a, rfl⟩))))))
        have h3' : ({V.C c.1 c.2.1 c.2.2, V.C c0.1 c0.2.1 c0.2.2, V.B b.1 b.2} : Finset (V m)) ∈ stateH m t :=
          mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c0, b, hH_b, rfl⟩))))))
        rw [triSet_eq_CAB]; rw [triSet_eq_CAB] at h1
        exact fire_stepOn _ _ _ _ (by intro h; have := congrArg Fin.val (V.C.inj h).2.2; dsimp [c0] at this; omega)
          (by simp) (by simp) (by simp) (by simp) (by simp) h1 h2 h3'
  | jBridge i j hi hj ha hbp hbj hcp hcq hck =>
    rcases T with ⟨a, b, c⟩
    dsimp only at ha hbp hbj hcp hcq hck
    let b0 : Fin 2 × Fin m := (b.1, ⟨j, by omega⟩)
    have hP0 : PathKind m a b0 c t :=
      pathKind_cast (PathKind.normal i j (m - 1) hi (by omega) (by omega) ha hbp rfl hcp hcq hck) (by omega)
    have h1 : triSet (a, b0, c) ∈ stateH m t := mem_stateH_iff.mpr (Or.inr ⟨t, le_rfl, (a, b0, c), hP0, rfl⟩)
    have hH_a : H_BBA b b0 a := Or.inl ⟨rfl, by omega, Or.inr (by dsimp [b0]; omega)⟩
    have hH_c : H_BBC b b0 c := Or.inl ⟨rfl, Or.inr (by dsimp [b0]; omega), Fin.ext (by omega),
      by dsimp [b0]; omega, hck⟩
    have h2 : ({V.B b.1 b.2, V.B b0.1 b0.2, V.A a} : Finset (V m)) ∈ stateH m t :=
      mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨b, b0, a, hH_a, rfl⟩))))
    have h3' : ({V.B b.1 b.2, V.B b0.1 b0.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) ∈ stateH m t :=
      mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, b0, c, hH_c, rfl⟩)))))
    rw [triSet_eq_BAC]; rw [triSet_eq_BAC] at h1
    exact fire_stepOn _ _ _ _ (by intro h; have := congrArg Fin.val (V.B.inj h).2; dsimp [b0] at this; omega)
      (by simp) (by simp) (by simp) (by simp) (by simp) h1 h2 h3'
  | iBridge1 i hi ha hbp hbj hcp hcq hck =>
    rcases T with ⟨a, b, c⟩
    dsimp only at ha hbp hbj hcp hcq hck
    let a0 : Fin m := ⟨i, by omega⟩
    have hP0 : PathKind m a0 b c t :=
      pathKind_cast (PathKind.normal i (m - 1) (m - 1) (by omega) (by omega) (by omega)
        rfl hbp hbj hcp (by omega) hck) (by omega)
    have h1 : triSet (a0, b, c) ∈ stateH m t := mem_stateH_iff.mpr (Or.inr ⟨t, le_rfl, (a0, b, c), hP0, rfl⟩)
    have hH_b : H_AAB a a0 b := ⟨Or.inr (by dsimp [a0]; omega), by dsimp [a0]; omega, hbj⟩
    have hH_c : H_AAC a a0 c := ⟨Or.inr (by dsimp [a0]; omega), by dsimp [a0]; omega, hcq, hck⟩
    have h2 : ({V.A a, V.A a0, V.B b.1 b.2} : Finset (V m)) ∈ stateH m t :=
      mem_stateH_iff.mpr (Or.inl (Or.inl ⟨a, a0, b, hH_b, rfl⟩))
    have h3' : ({V.A a, V.A a0, V.C c.1 c.2.1 c.2.2} : Finset (V m)) ∈ stateH m t :=
      mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inl ⟨a, a0, c, hH_c, rfl⟩)))
    exact fire_stepOn _ _ _ _ (by intro h; have := congrArg Fin.val (V.A.inj h); dsimp [a0] at this; omega)
      (by simp) (by simp) (by simp) (by simp) (by simp) h1 h2 h3'
  | iBridge2 i hi ha hbp hbj hcp hcq hck =>
    rcases T with ⟨a, b, c⟩
    dsimp only at ha hbp hbj hcp hcq hck
    let b0 : Fin 2 × Fin m := (⟨i % 2, Nat.mod_lt _ (by omega)⟩, ⟨m - 1, by omega⟩)
    have hP0 : PathKind m a b0 c t :=
      pathKind_cast (PathKind.iBridge1 i hi ha rfl rfl hcp hcq hck) (by omega)
    have h1 : triSet (a, b0, c) ∈ stateH m t := mem_stateH_iff.mpr (Or.inr ⟨t, le_rfl, (a, b0, c), hP0, rfl⟩)
    have hH_a : H_BBA b b0 a := Or.inr ⟨by omega, Or.inr ⟨by dsimp [b0]; omega, rfl, by omega, hbj⟩⟩
    have hH_c : H_BBC b b0 c := Or.inr ⟨fun heq => by have := congrArg Fin.val heq; dsimp [b0] at *; omega,
      Or.inr ⟨rfl, hbj, Fin.ext (by dsimp [b0]; omega)⟩, hcq, hck⟩
    have h2 : ({V.B b.1 b.2, V.B b0.1 b0.2, V.A a} : Finset (V m)) ∈ stateH m t :=
      mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨b, b0, a, hH_a, rfl⟩))))
    have h3' : ({V.B b.1 b.2, V.B b0.1 b0.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) ∈ stateH m t :=
      mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, b0, c, hH_c, rfl⟩)))))
    rw [triSet_eq_BAC]; rw [triSet_eq_BAC] at h1
    exact fire_stepOn _ _ _ _ (by intro h; have := congrArg Fin.val (V.B.inj h).2; dsimp [b0] at this; omega)
      (by simp) (by simp) (by simp) (by simp) (by simp) h1 h2 h3'

private lemma quad_split {m t : ℕ} {S e : Finset (V m)} (hSc : S.card = 4) (hec : e.card = 3)
    (heS : e ⊆ S) (hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f)
    {v1 v2 v3 v4 : V m}
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (hSeq : S = {v1, v2, v3, v4}) :
    (e = {v2, v3, v4} ∧ InState m t {v1, v3, v4} ∧ InState m t {v1, v2, v4} ∧ InState m t {v1, v2, v3}) ∨
    (e = {v1, v3, v4} ∧ InState m t {v2, v3, v4} ∧ InState m t {v1, v2, v4} ∧ InState m t {v1, v2, v3}) ∨
    (e = {v1, v2, v4} ∧ InState m t {v2, v3, v4} ∧ InState m t {v1, v3, v4} ∧ InState m t {v1, v2, v3}) ∨
    (e = {v1, v2, v3} ∧ InState m t {v2, v3, v4} ∧ InState m t {v1, v3, v4} ∧ InState m t {v1, v2, v4}) := by
  have hdiff : (S \ e).card = 1 := by rw [Finset.card_sdiff_of_subset heS, hSc, hec]
  rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
  have hwS : w ∈ S := (Finset.mem_sdiff.mp (by rw [hw]; simp)).1
  have he_erase : e = S.erase w := by
    ext z
    simp only [Finset.mem_erase]
    constructor
    · intro hz
      refine ⟨fun hzw => ?_, heS hz⟩
      subst hzw
      exact (Finset.mem_sdiff.mp (by rw [hw]; simp)).2 hz
    · rintro ⟨hzw, hzS⟩
      by_contra hze
      have : z ∈ S \ e := Finset.mem_sdiff.mpr ⟨hzS, hze⟩
      rw [hw, Finset.mem_singleton] at this
      exact hzw this
  have hc3 : ∀ (x y z : V m), x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (V m)).card = 3 := by
    intro x y z hxy hxz hyz
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hxy, hxz, hyz]
  rw [hSeq] at hwS he_erase
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
  rcases hwS with hw1 | hw2 | hw3 | hw4
  · have he1 : e = {v2, v3, v4} := by rw [he_erase, hw1, erase_quad_1 h12 h13 h14]
    refine Or.inl ⟨he1, ?_, ?_, ?_⟩
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h13 h14 h34)
        (by intro h; rw [he1] at h; have : v1 ∈ ({v2, v3, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h12, h13, h14] at this)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h12 h14 h24)
        (by intro h; rw [he1] at h; have : v1 ∈ ({v2, v3, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h12, h13, h14] at this)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h12 h13 h23)
        (by intro h; rw [he1] at h; have : v1 ∈ ({v2, v3, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h12, h13, h14] at this)
  · have he2 : e = {v1, v3, v4} := by rw [he_erase, hw2, erase_quad_2 h12 h23 h24]
    refine Or.inr (Or.inl ⟨he2, ?_, ?_, ?_⟩)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h23 h24 h34)
        (by intro h; rw [he2] at h; have : v2 ∈ ({v1, v3, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h12.symm, h23, h24] at this)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h12 h14 h24)
        (by intro h; rw [he2] at h; have : v2 ∈ ({v1, v3, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h12.symm, h23, h24] at this)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h12 h13 h23)
        (by intro h; rw [he2] at h; have : v2 ∈ ({v1, v3, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h12.symm, h23, h24] at this)
  · have he3 : e = {v1, v2, v4} := by rw [he_erase, hw3, erase_quad_3 h13 h23 h34]
    refine Or.inr (Or.inr (Or.inl ⟨he3, ?_, ?_, ?_⟩))
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h23 h24 h34)
        (by intro h; rw [he3] at h; have : v3 ∈ ({v1, v2, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h13.symm, h23.symm, h34] at this)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h13 h14 h34)
        (by intro h; rw [he3] at h; have : v3 ∈ ({v1, v2, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h13.symm, h23.symm, h34] at this)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h12 h13 h23)
        (by intro h; rw [he3] at h; have : v3 ∈ ({v1, v2, v4} : Finset (V m)) := by rw [← h]; simp
            simp [h13.symm, h23.symm, h34] at this)
  · have he4 : e = {v1, v2, v3} := by rw [he_erase, hw4, erase_quad_4 h14 h24 h34]
    refine Or.inr (Or.inr (Or.inr ⟨he4, ?_, ?_, ?_⟩))
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h23 h24 h34)
        (by intro h; rw [he4] at h; have : v4 ∈ ({v1, v2, v3} : Finset (V m)) := by rw [← h]; simp
            simp [h14.symm, h24.symm, h34.symm] at this)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h13 h14 h34)
        (by intro h; rw [he4] at h; have : v4 ∈ ({v1, v2, v3} : Finset (V m)) := by rw [← h]; simp
            simp [h14.symm, h24.symm, h34.symm] at this)
    · exact hother _ (by rw [hSeq]; intro z hz; simp at hz ⊢; tauto) (hc3 _ _ _ h12 h14 h24)
        (by intro h; rw [he4] at h; have : v4 ∈ ({v1, v2, v3} : Finset (V m)) := by rw [← h]; simp
            simp [h14.symm, h24.symm, h34.symm] at this)

private lemma part_cards_le_two {m t : ℕ} (hm : 6 ≤ m) (h2 : m % 2 = 0)
    {S e : Finset (V m)} (hSc : S.card = 4)
    (hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f) :
    (S.filter (fun v => part v = 0)).card ≤ 2 ∧
    (S.filter (fun v => part v = 1)).card ≤ 2 ∧
    (S.filter (fun v => part v = 2)).card ≤ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hgt
    have hge3 : 3 ≤ (S.filter (fun v => part v = 0)).card := by omega
    rcases Finset.exists_subset_card_eq hge3 with ⟨T3, hT3, hT3c⟩
    have hT3S : T3 ⊆ S := hT3.trans (Finset.filter_subset _ _)
    rcases Finset.card_eq_three.mp hT3c with ⟨v1, v2, v3, h12, h13, h23, rfl⟩
    have hp1 : part v1 = 0 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hp2 : part v2 = 0 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hp3 : part v3 = 0 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hnot3 : ¬ InState m t {v1, v2, v3} := not_inState_mono3 (hp1.trans hp2.symm) (hp2.trans hp3.symm)
    have he_eq : e = {v1, v2, v3} := by
      by_contra hne; exact hnot3 (hother _ hT3S hT3c (Ne.symm hne))
    have hdiff : (S \ {v1, v2, v3}).card = 1 := by rw [Finset.card_sdiff_of_subset hT3S, hSc, hT3c]
    rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
    have hwS : w ∈ S := (Finset.mem_sdiff.mp (by rw [hw]; simp)).1
    have hwn : w ∉ ({v1, v2, v3} : Finset (V m)) := (Finset.mem_sdiff.mp (by rw [hw]; simp)).2
    have hw1 : w ≠ v1 := fun h => hwn (by simp [h])
    have hw2 : w ≠ v2 := fun h => hwn (by simp [h])
    have hw3 : w ≠ v3 := fun h => hwn (by simp [h])
    have hm12 : InState m t {v1, v2, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, hw1.symm, hw2.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    have hm13 : InState m t {v1, v3, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h13, hw1.symm, hw3.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    have hm23 : InState m t {v2, v3, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h23, hw2.symm, hw3.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    cases v1 with
    | B _ _ => simp [part] at hp1
    | C _ _ _ => simp [part] at hp1
    | A a1 =>
      cases v2 with
      | B _ _ => simp [part] at hp2
      | C _ _ _ => simp [part] at hp2
      | A a2 =>
        cases v3 with
        | B _ _ => simp [part] at hp3
        | C _ _ _ => simp [part] at hp3
        | A a3 =>
          have ha12 : a1 ≠ a2 := fun h => h12 (by subst h; rfl)
          have ha13 : a1 ≠ a3 := fun h => h13 (by subst h; rfl)
          have ha23 : a2 ≠ a3 := fun h => h23 (by subst h; rfl)
          cases w with
          | A a4 => exact not_inState_mono3 (m := m) (t := t) (x := V.A a1) (y := V.A a2) (z := V.A a4) rfl rfl hm12
          | B bp bj =>
            have hH12 := (isHelper_AAB_iff (b := (bp, bj)) ha12).mp
              (inState_not_triSet_imp_helper hm12 fun T h => by
                have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.A a1, V.A a2, V.B bp bj} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH13 := (isHelper_AAB_iff (b := (bp, bj)) ha13).mp
              (inState_not_triSet_imp_helper hm13 fun T h => by
                have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.A a1, V.A a3, V.B bp bj} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH23 := (isHelper_AAB_iff (b := (bp, bj)) ha23).mp
              (inState_not_triSet_imp_helper hm23 fun T h => by
                have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.A a2, V.A a3, V.B bp bj} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have p12 := H_AAB_parity hH12; have p13 := H_AAB_parity hH13; have p23 := H_AAB_parity hH23
            omega
          | C cp cq ck =>
            have hH12 := (isHelper_AAC_iff (c := (cp, cq, ck)) ha12).mp
              (inState_not_triSet_imp_helper hm12 fun T h => by
                have : V.B T.2.1.1 T.2.1.2 ∈ ({V.A a1, V.A a2, V.C cp cq ck} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH13 := (isHelper_AAC_iff (c := (cp, cq, ck)) ha13).mp
              (inState_not_triSet_imp_helper hm13 fun T h => by
                have : V.B T.2.1.1 T.2.1.2 ∈ ({V.A a1, V.A a3, V.C cp cq ck} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH23 := (isHelper_AAC_iff (c := (cp, cq, ck)) ha23).mp
              (inState_not_triSet_imp_helper hm23 fun T h => by
                have : V.B T.2.1.1 T.2.1.2 ∈ ({V.A a2, V.A a3, V.C cp cq ck} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have p12 := H_AAC_parity hH12; have p13 := H_AAC_parity hH13; have p23 := H_AAC_parity hH23
            omega
  · by_contra hgt
    have hge3 : 3 ≤ (S.filter (fun v => part v = 1)).card := by omega
    rcases Finset.exists_subset_card_eq hge3 with ⟨T3, hT3, hT3c⟩
    have hT3S : T3 ⊆ S := hT3.trans (Finset.filter_subset _ _)
    rcases Finset.card_eq_three.mp hT3c with ⟨v1, v2, v3, h12, h13, h23, rfl⟩
    have hp1 : part v1 = 1 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hp2 : part v2 = 1 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hp3 : part v3 = 1 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hnot3 : ¬ InState m t {v1, v2, v3} := not_inState_mono3 (hp1.trans hp2.symm) (hp2.trans hp3.symm)
    have he_eq : e = {v1, v2, v3} := by
      by_contra hne; exact hnot3 (hother _ hT3S hT3c (Ne.symm hne))
    have hdiff : (S \ {v1, v2, v3}).card = 1 := by rw [Finset.card_sdiff_of_subset hT3S, hSc, hT3c]
    rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
    have hwS : w ∈ S := (Finset.mem_sdiff.mp (by rw [hw]; simp)).1
    have hwn : w ∉ ({v1, v2, v3} : Finset (V m)) := (Finset.mem_sdiff.mp (by rw [hw]; simp)).2
    have hw1 : w ≠ v1 := fun h => hwn (by simp [h])
    have hw2 : w ≠ v2 := fun h => hwn (by simp [h])
    have hw3 : w ≠ v3 := fun h => hwn (by simp [h])
    have hm12 : InState m t {v1, v2, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, hw1.symm, hw2.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    have hm13 : InState m t {v1, v3, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h13, hw1.symm, hw3.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    have hm23 : InState m t {v2, v3, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h23, hw2.symm, hw3.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    cases v1 with
    | A _ => simp [part] at hp1
    | C _ _ _ => simp [part] at hp1
    | B p1 j1 =>
      cases v2 with
      | A _ => simp [part] at hp2
      | C _ _ _ => simp [part] at hp2
      | B p2 j2 =>
        cases v3 with
        | A _ => simp [part] at hp3
        | C _ _ _ => simp [part] at hp3
        | B p3 j3 =>
          have hb12 : (p1, j1) ≠ (p2, j2) := fun h => h12 (by cases h; rfl)
          have hb13 : (p1, j1) ≠ (p3, j3) := fun h => h13 (by cases h; rfl)
          have hb23 : (p2, j2) ≠ (p3, j3) := fun h => h23 (by cases h; rfl)
          cases w with
          | B p4 j4 => exact not_inState_mono3 (m := m) (t := t) (x := V.B p1 j1) (y := V.B p2 j2) (z := V.B p4 j4) rfl rfl hm12
          | A a =>
            have hH12 := (isHelper_BBA_iff hm hb12).mp
              (inState_not_triSet_imp_helper hm12 fun T h => by
                have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.B p1 j1, V.B p2 j2, V.A a} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH13 := (isHelper_BBA_iff hm hb13).mp
              (inState_not_triSet_imp_helper hm13 fun T h => by
                have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.B p1 j1, V.B p3 j3, V.A a} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH23 := (isHelper_BBA_iff hm hb23).mp
              (inState_not_triSet_imp_helper hm23 fun T h => by
                have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.B p2 j2, V.B p3 j3, V.A a} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have q12 := H_BBA_parity hm h2 hH12; have q13 := H_BBA_parity hm h2 hH13; have q23 := H_BBA_parity hm h2 hH23
            omega
          | C cp cq ck =>
            have hH12 := (isHelper_BBC_iff (c := (cp, cq, ck)) hb12).mp
              (inState_not_triSet_imp_helper hm12 fun T h => by
                have : V.A T.1 ∈ ({V.B p1 j1, V.B p2 j2, V.C cp cq ck} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH13 := (isHelper_BBC_iff (c := (cp, cq, ck)) hb13).mp
              (inState_not_triSet_imp_helper hm13 fun T h => by
                have : V.A T.1 ∈ ({V.B p1 j1, V.B p3 j3, V.C cp cq ck} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH23 := (isHelper_BBC_iff (c := (cp, cq, ck)) hb23).mp
              (inState_not_triSet_imp_helper hm23 fun T h => by
                have : V.A T.1 ∈ ({V.B p2 j2, V.B p3 j3, V.C cp cq ck} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have q12 := H_BBC_parity hm h2 hH12; have q13 := H_BBC_parity hm h2 hH13; have q23 := H_BBC_parity hm h2 hH23
            omega
  · by_contra hgt
    have hge3 : 3 ≤ (S.filter (fun v => part v = 2)).card := by omega
    rcases Finset.exists_subset_card_eq hge3 with ⟨T3, hT3, hT3c⟩
    have hT3S : T3 ⊆ S := hT3.trans (Finset.filter_subset _ _)
    rcases Finset.card_eq_three.mp hT3c with ⟨v1, v2, v3, h12, h13, h23, rfl⟩
    have hp1 : part v1 = 2 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hp2 : part v2 = 2 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hp3 : part v3 = 2 := (Finset.mem_filter.mp (hT3 (by simp))).2
    have hnot3 : ¬ InState m t {v1, v2, v3} := not_inState_mono3 (hp1.trans hp2.symm) (hp2.trans hp3.symm)
    have he_eq : e = {v1, v2, v3} := by
      by_contra hne; exact hnot3 (hother _ hT3S hT3c (Ne.symm hne))
    have hdiff : (S \ {v1, v2, v3}).card = 1 := by rw [Finset.card_sdiff_of_subset hT3S, hSc, hT3c]
    rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
    have hwS : w ∈ S := (Finset.mem_sdiff.mp (by rw [hw]; simp)).1
    have hwn : w ∉ ({v1, v2, v3} : Finset (V m)) := (Finset.mem_sdiff.mp (by rw [hw]; simp)).2
    have hw1 : w ≠ v1 := fun h => hwn (by simp [h])
    have hw2 : w ≠ v2 := fun h => hwn (by simp [h])
    have hw3 : w ≠ v3 := fun h => hwn (by simp [h])
    have hm12 : InState m t {v1, v2, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, hw1.symm, hw2.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    have hm13 : InState m t {v1, v3, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h13, hw1.symm, hw3.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    have hm23 : InState m t {v2, v3, w} := hother _
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hT3S (by simp); exact hT3S (by simp); exact hwS)
      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h23, hw2.symm, hw3.symm])
      (by intro h; rw [he_eq] at h; exact hwn (by rw [← h]; simp))
    cases v1 with
    | A _ => simp [part] at hp1
    | B _ _ => simp [part] at hp1
    | C p1 q1 k1 =>
      cases v2 with
      | A _ => simp [part] at hp2
      | B _ _ => simp [part] at hp2
      | C p2 q2 k2 =>
        cases v3 with
        | A _ => simp [part] at hp3
        | B _ _ => simp [part] at hp3
        | C p3 q3 k3 =>
          have hc12 : (p1, q1, k1) ≠ (p2, q2, k2) := fun h => h12 (by cases h; rfl)
          have hc13 : (p1, q1, k1) ≠ (p3, q3, k3) := fun h => h13 (by cases h; rfl)
          have hc23 : (p2, q2, k2) ≠ (p3, q3, k3) := fun h => h23 (by cases h; rfl)
          cases w with
          | C p4 q4 k4 => exact not_inState_mono3 (m := m) (t := t) (x := V.C p1 q1 k1) (y := V.C p2 q2 k2) (z := V.C p4 q4 k4) rfl rfl hm12
          | A a =>
            have hH12 := (isHelper_CCA_iff hm hc12).mp
              (inState_not_triSet_imp_helper hm12 fun T h => by
                have : V.B T.2.1.1 T.2.1.2 ∈ ({V.C p1 q1 k1, V.C p2 q2 k2, V.A a} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH13 := (isHelper_CCA_iff hm hc13).mp
              (inState_not_triSet_imp_helper hm13 fun T h => by
                have : V.B T.2.1.1 T.2.1.2 ∈ ({V.C p1 q1 k1, V.C p3 q3 k3, V.A a} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH23 := (isHelper_CCA_iff hm hc23).mp
              (inState_not_triSet_imp_helper hm23 fun T h => by
                have : V.B T.2.1.1 T.2.1.2 ∈ ({V.C p2 q2 k2, V.C p3 q3 k3, V.A a} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have q12 := H_CCA_parity hm h2 hH12; have q13 := H_CCA_parity hm h2 hH13; have q23 := H_CCA_parity hm h2 hH23
            omega
          | B bp bj =>
            have hH12 := (isHelper_CCB_iff hm (b := (bp, bj)) hc12).mp
              (inState_not_triSet_imp_helper hm12 fun T h => by
                have : V.A T.1 ∈ ({V.C p1 q1 k1, V.C p2 q2 k2, V.B bp bj} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH13 := (isHelper_CCB_iff hm (b := (bp, bj)) hc13).mp
              (inState_not_triSet_imp_helper hm13 fun T h => by
                have : V.A T.1 ∈ ({V.C p1 q1 k1, V.C p3 q3 k3, V.B bp bj} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have hH23 := (isHelper_CCB_iff hm (b := (bp, bj)) hc23).mp
              (inState_not_triSet_imp_helper hm23 fun T h => by
                have : V.A T.1 ∈ ({V.C p2 q2 k2, V.C p3 q3 k3, V.B bp bj} : Finset (V m)) := by
                  rw [h]; simp [triSet]
                simp at this)
            have q12 := H_CCB_parity hm h2 hH12; have q13 := H_CCB_parity hm h2 hH13; have q23 := H_CCB_parity hm h2 hH23
            omega

private lemma stepOn_case_220 {m t : ℕ} (hm : 6 ≤ m) {S e : Finset (V m)}
    (hSc : S.card = 4) (hec : e.card = 3) (heS : e ⊆ S)
    (hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f)
    {a1 a2 : Fin m} {b1 b2 : Fin 2 × Fin m}
    (hneA : V.A a1 ≠ V.A a2) (hneB : V.B b1.1 b1.2 ≠ V.B b2.1 b2.2)
    (hSeq : S = {V.A a1, V.A a2, V.B b1.1 b1.2, V.B b2.1 b2.2}) : False := by
  have ha : a1 ≠ a2 := fun h => hneA (by subst h; rfl)
  have hb : b1 ≠ b2 := fun h => hneB (by subst h; rfl)
  have hAAB : ∀ b, InState m t {V.A a1, V.A a2, V.B b.1 b.2} → H_AAB a1 a2 b := fun b hm' =>
    (isHelper_AAB_iff ha).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  have hBBA : ∀ a, InState m t {V.A a, V.B b1.1 b1.2, V.B b2.1 b2.2} → H_BBA b1 b2 a := fun a hm' => by
    have heq' : ({V.A a, V.B b1.1 b1.2, V.B b2.1 b2.2} : Finset (V m)) =
        {V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} := by ext z; simp; tauto
    rw [heq'] at hm'
    exact (isHelper_BBA_iff hm hb).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  rcases quad_split hSc hec heS hother hneA (by simp) (by simp) (by simp) (by simp) hneB hSeq with
      ⟨_, _, h2', h3'⟩ | ⟨_, _, h2', h3'⟩ | ⟨_, h1', h2', h3'⟩ | ⟨_, h1', h2', h3'⟩
  · exact no_220 hm ha hb (Or.inl ⟨hAAB b1 h3', hAAB b2 h2'⟩)
  · exact no_220 hm ha hb (Or.inl ⟨hAAB b1 h3', hAAB b2 h2'⟩)
  · exact no_220 hm ha hb (Or.inr ⟨hBBA a1 h2', hBBA a2 h1', Or.inl (hAAB b1 h3')⟩)
  · exact no_220 hm ha hb (Or.inr ⟨hBBA a1 h2', hBBA a2 h1', Or.inr (hAAB b2 h3')⟩)

private lemma stepOn_case_202 {m t : ℕ} (hm : 6 ≤ m) {S e : Finset (V m)}
    (hSc : S.card = 4) (hec : e.card = 3) (heS : e ⊆ S)
    (hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f)
    {a1 a2 : Fin m} {c1 c2 : Fin 2 × Fin 3 × Fin m}
    (hneA : V.A a1 ≠ V.A a2) (hneC : V.C c1.1 c1.2.1 c1.2.2 ≠ V.C c2.1 c2.2.1 c2.2.2)
    (hSeq : S = {V.A a1, V.A a2, V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2}) : False := by
  have ha : a1 ≠ a2 := fun h => hneA (by subst h; rfl)
  have hc : c1 ≠ c2 := fun h => hneC (by subst h; rfl)
  have hAAC : ∀ c, InState m t {V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} → H_AAC a1 a2 c := fun c hm' =>
    (isHelper_AAC_iff ha).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.B T.2.1.1 T.2.1.2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  have hCCA : ∀ a, InState m t {V.A a, V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2} → H_CCA c1 c2 a := fun a hm' => by
    have heq' : ({V.A a, V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2} : Finset (V m)) =
        {V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} := by ext z; simp; tauto
    rw [heq'] at hm'
    exact (isHelper_CCA_iff hm hc).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.B T.2.1.1 T.2.1.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  rcases quad_split hSc hec heS hother hneA (by simp) (by simp) (by simp) (by simp) hneC hSeq with
      ⟨_, _, h2', h3'⟩ | ⟨_, _, h2', h3'⟩ | ⟨_, h1', h2', h3'⟩ | ⟨_, h1', h2', h3'⟩
  · exact no_202 hm ha hc (Or.inl ⟨hAAC c1 h3', hAAC c2 h2'⟩)
  · exact no_202 hm ha hc (Or.inl ⟨hAAC c1 h3', hAAC c2 h2'⟩)
  · exact no_202 hm ha hc (Or.inr ⟨hCCA a1 h2', hCCA a2 h1', Or.inl (hAAC c1 h3')⟩)
  · exact no_202 hm ha hc (Or.inr ⟨hCCA a1 h2', hCCA a2 h1', Or.inr (hAAC c2 h3')⟩)

private lemma stepOn_case_022 {m t : ℕ} (hm : 6 ≤ m) {S e : Finset (V m)}
    (hSc : S.card = 4) (hec : e.card = 3) (heS : e ⊆ S)
    (hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f)
    {b1 b2 : Fin 2 × Fin m} {c1 c2 : Fin 2 × Fin 3 × Fin m}
    (hneB : V.B b1.1 b1.2 ≠ V.B b2.1 b2.2) (hneC : V.C c1.1 c1.2.1 c1.2.2 ≠ V.C c2.1 c2.2.1 c2.2.2)
    (hSeq : S = {V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2}) : False := by
  have hb : b1 ≠ b2 := fun h => hneB (by subst h; rfl)
  have hc : c1 ≠ c2 := fun h => hneC (by subst h; rfl)
  have hBBC : ∀ c, InState m t {V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} → H_BBC b1 b2 c := fun c hm' =>
    (isHelper_BBC_iff hb).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.A T.1 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  have hCCB : ∀ b, InState m t {V.B b.1 b.2, V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2} → H_CCB c1 c2 b := fun b hm' => by
    have heq' : ({V.B b.1 b.2, V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2} : Finset (V m)) =
        {V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} := by ext z; simp; tauto
    rw [heq'] at hm'
    exact (isHelper_CCB_iff hm hc).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.A T.1 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  rcases quad_split hSc hec heS hother hneB (by simp) (by simp) (by simp) (by simp) hneC hSeq with
      ⟨_, _, h2', h3'⟩ | ⟨_, _, h2', h3'⟩ | ⟨_, h1', h2', h3'⟩ | ⟨_, h1', h2', h3'⟩
  · exact no_022 hm hb hc (Or.inl ⟨hBBC c1 h3', hBBC c2 h2'⟩)
  · exact no_022 hm hb hc (Or.inl ⟨hBBC c1 h3', hBBC c2 h2'⟩)
  · exact no_022 hm hb hc (Or.inr ⟨hCCB b1 h2', hCCB b2 h1', Or.inl (hBBC c1 h3')⟩)
  · exact no_022 hm hb hc (Or.inr ⟨hCCB b1 h2', hCCB b2 h1', Or.inr (hBBC c2 h3')⟩)

private lemma stepOn_case_211 {m t : ℕ} (hm : 6 ≤ m) (h3 : m % 3 = 0) {S e : Finset (V m)}
    (hSc : S.card = 4) (hec : e.card = 3) (heS : e ⊆ S) (he_in : e ∉ stateH m t)
    (hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f)
    {a1 a2 : Fin m} {b : Fin 2 × Fin m} {c : Fin 2 × Fin 3 × Fin m}
    (hneA : V.A a1 ≠ V.A a2)
    (hSeq : S = {V.A a1, V.A a2, V.B b.1 b.2, V.C c.1 c.2.1 c.2.2}) :
    e ∈ stateH m (t + 1) := by
  have ha : a1 ≠ a2 := fun h => hneA (by subst h; rfl)
  have hAAB : InState m t {V.A a1, V.A a2, V.B b.1 b.2} → H_AAB a1 a2 b := fun hm' =>
    (isHelper_AAB_iff ha).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.A a1, V.A a2, V.B b.1 b.2} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  have hAAC : InState m t {V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} → H_AAC a1 a2 c := fun hm' =>
    (isHelper_AAC_iff ha).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.B T.2.1.1 T.2.1.2 ∈ ({V.A a1, V.A a2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  rcases quad_split hSc hec heS hother hneA (by simp) (by simp) (by simp) (by simp) (by simp) hSeq with
      ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩
  · rcases (inState_triSet_iff (T := (a1, b, c)) hm).mp h1' with ⟨r1, hr1, hP1⟩
    rcases jump_A hm h3 (hAAB h3') (hAAC h2') with ⟨r, ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩⟩
    · have : r = r1 := pathKind_unique_time hm hp1 hP1
      exact mem_stateH_iff.mpr (Or.inr ⟨r + 1, by omega, (a2, b, c), hp2, rfl⟩)
    · have : r + 1 = r1 := pathKind_unique_time hm hp1 hP1
      exact mem_stateH_iff.mpr (Or.inr ⟨r, by omega, (a2, b, c), hp2, rfl⟩)
  · rcases (inState_triSet_iff (T := (a2, b, c)) hm).mp h1' with ⟨r2, hr2, hP2⟩
    rcases jump_A hm h3 (hAAB h3') (hAAC h2') with ⟨r, ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩⟩
    · have : r + 1 = r2 := pathKind_unique_time hm hp2 hP2
      exact mem_stateH_iff.mpr (Or.inr ⟨r, by omega, (a1, b, c), hp1, rfl⟩)
    · have : r = r2 := pathKind_unique_time hm hp2 hP2
      exact mem_stateH_iff.mpr (Or.inr ⟨r + 1, by omega, (a1, b, c), hp1, rfl⟩)
  · rcases (inState_triSet_iff (T := (a2, b, c)) hm).mp h1' with ⟨r2, _, hP2⟩
    rcases (inState_triSet_iff (T := (a1, b, c)) hm).mp h2' with ⟨r1, _, hP1⟩
    have ⟨_, hc'⟩ := chord_A hm hP1 hP2 (Or.inl (hAAB h3'))
    exact absurd (mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inl ⟨a1, a2, c, hc', rfl⟩)))) he_in
  · rcases (inState_triSet_iff (T := (a2, b, c)) hm).mp h1' with ⟨r2, _, hP2⟩
    rcases (inState_triSet_iff (T := (a1, b, c)) hm).mp h2' with ⟨r1, _, hP1⟩
    have ⟨hb', _⟩ := chord_A hm hP1 hP2 (Or.inr (hAAC h3'))
    exact absurd (mem_stateH_iff.mpr (Or.inl (Or.inl ⟨a1, a2, b, hb', rfl⟩))) he_in

private lemma stepOn_case_121 {m t : ℕ} (hm : 6 ≤ m) {S e : Finset (V m)}
    (hSc : S.card = 4) (hec : e.card = 3) (heS : e ⊆ S) (he_in : e ∉ stateH m t)
    (hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f)
    {a : Fin m} {b1 b2 : Fin 2 × Fin m} {c : Fin 2 × Fin 3 × Fin m}
    (hneB : V.B b1.1 b1.2 ≠ V.B b2.1 b2.2)
    (hSeq : S = {V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a, V.C c.1 c.2.1 c.2.2}) :
    e ∈ stateH m (t + 1) := by
  have hb : b1 ≠ b2 := fun h => hneB (by subst h; rfl)
  have hBBA : InState m t {V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} → H_BBA b1 b2 a := fun hm' =>
    (isHelper_BBA_iff hm hb).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.C T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  have hBBC : InState m t {V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} → H_BBC b1 b2 c := fun hm' =>
    (isHelper_BBC_iff hb).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.A T.1 ∈ ({V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c.1 c.2.1 c.2.2} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  rcases quad_split hSc hec heS hother hneB (by simp) (by simp) (by simp) (by simp) (by simp) hSeq with
      ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩
  · rw [← triSet_eq_BAC a b1 c] at h1'; rw [← triSet_eq_BAC a b2 c]
    rcases (inState_triSet_iff (T := (a, b1, c)) hm).mp h1' with ⟨r1, hr1, hP1⟩
    rcases jump_B hm (hBBA h3') (hBBC h2') with ⟨r, ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩⟩
    · have : r = r1 := pathKind_unique_time hm hp1 hP1
      exact mem_stateH_iff.mpr (Or.inr ⟨r + 1, by omega, (a, b2, c), hp2, rfl⟩)
    · have : r + 1 = r1 := pathKind_unique_time hm hp1 hP1
      exact mem_stateH_iff.mpr (Or.inr ⟨r, by omega, (a, b2, c), hp2, rfl⟩)
  · rw [← triSet_eq_BAC a b2 c] at h1'; rw [← triSet_eq_BAC a b1 c]
    rcases (inState_triSet_iff (T := (a, b2, c)) hm).mp h1' with ⟨r2, hr2, hP2⟩
    rcases jump_B hm (hBBA h3') (hBBC h2') with ⟨r, ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩⟩
    · have : r + 1 = r2 := pathKind_unique_time hm hp2 hP2
      exact mem_stateH_iff.mpr (Or.inr ⟨r, by omega, (a, b1, c), hp1, rfl⟩)
    · have : r = r2 := pathKind_unique_time hm hp2 hP2
      exact mem_stateH_iff.mpr (Or.inr ⟨r + 1, by omega, (a, b1, c), hp1, rfl⟩)
  · rw [← triSet_eq_BAC a b2 c] at h1'; rw [← triSet_eq_BAC a b1 c] at h2'
    rcases (inState_triSet_iff (T := (a, b2, c)) hm).mp h1' with ⟨r2, _, hP2⟩
    rcases (inState_triSet_iff (T := (a, b1, c)) hm).mp h2' with ⟨r1, _, hP1⟩
    have ⟨_, hc'⟩ := chord_B hm hP1 hP2 (Or.inl (hBBA h3'))
    exact absurd (mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨b1, b2, c, hc', rfl⟩)))))) he_in
  · rw [← triSet_eq_BAC a b2 c] at h1'; rw [← triSet_eq_BAC a b1 c] at h2'
    rcases (inState_triSet_iff (T := (a, b2, c)) hm).mp h1' with ⟨r2, _, hP2⟩
    rcases (inState_triSet_iff (T := (a, b1, c)) hm).mp h2' with ⟨r1, _, hP1⟩
    have ⟨ha', _⟩ := chord_B hm hP1 hP2 (Or.inr (hBBC h3'))
    exact absurd (mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨b1, b2, a, ha', rfl⟩))))) he_in

private lemma stepOn_case_112 {m t : ℕ} (hm : 6 ≤ m) {S e : Finset (V m)}
    (hSc : S.card = 4) (hec : e.card = 3) (heS : e ⊆ S) (he_in : e ∉ stateH m t)
    (hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f)
    {a : Fin m} {b : Fin 2 × Fin m} {c1 c2 : Fin 2 × Fin 3 × Fin m}
    (hneC : V.C c1.1 c1.2.1 c1.2.2 ≠ V.C c2.1 c2.2.1 c2.2.2)
    (hSeq : S = {V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a, V.B b.1 b.2}) :
    e ∈ stateH m (t + 1) := by
  have hc : c1 ≠ c2 := fun h => hneC (by subst h; rfl)
  have hCCA : InState m t {V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} → H_CCA c1 c2 a := fun hm' =>
    (isHelper_CCA_iff hm hc).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.B T.2.1.1 T.2.1.2 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  have hCCB : InState m t {V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} → H_CCB c1 c2 b := fun hm' =>
    (isHelper_CCB_iff hm hc).mp (inState_not_triSet_imp_helper hm' fun T h => by
      have : V.A T.1 ∈ ({V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.B b.1 b.2} : Finset (V m)) := by
        rw [h]; simp [triSet]
      simp at this)
  rcases quad_split hSc hec heS hother hneC (by simp) (by simp) (by simp) (by simp) (by simp) hSeq with
      ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩ | ⟨rfl, h1', h2', h3'⟩
  · rw [← triSet_eq_CAB a b c1] at h1'; rw [← triSet_eq_CAB a b c2]
    rcases (inState_triSet_iff (T := (a, b, c1)) hm).mp h1' with ⟨r1, hr1, hP1⟩
    rcases jump_C hm (hCCA h3') (hCCB h2') with ⟨r, ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩⟩
    · have : r = r1 := pathKind_unique_time hm hp1 hP1
      exact mem_stateH_iff.mpr (Or.inr ⟨r + 1, by omega, (a, b, c2), hp2, rfl⟩)
    · have : r + 1 = r1 := pathKind_unique_time hm hp1 hP1
      exact mem_stateH_iff.mpr (Or.inr ⟨r, by omega, (a, b, c2), hp2, rfl⟩)
  · rw [← triSet_eq_CAB a b c2] at h1'; rw [← triSet_eq_CAB a b c1]
    rcases (inState_triSet_iff (T := (a, b, c2)) hm).mp h1' with ⟨r2, hr2, hP2⟩
    rcases jump_C hm (hCCA h3') (hCCB h2') with ⟨r, ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩⟩
    · have : r + 1 = r2 := pathKind_unique_time hm hp2 hP2
      exact mem_stateH_iff.mpr (Or.inr ⟨r, by omega, (a, b, c1), hp1, rfl⟩)
    · have : r = r2 := pathKind_unique_time hm hp2 hP2
      exact mem_stateH_iff.mpr (Or.inr ⟨r + 1, by omega, (a, b, c1), hp1, rfl⟩)
  · rw [← triSet_eq_CAB a b c2] at h1'; rw [← triSet_eq_CAB a b c1] at h2'
    rcases (inState_triSet_iff (T := (a, b, c2)) hm).mp h1' with ⟨r2, _, hP2⟩
    rcases (inState_triSet_iff (T := (a, b, c1)) hm).mp h2' with ⟨r1, _, hP1⟩
    have ⟨_, hb'⟩ := chord_C hm hP1 hP2 (Or.inl (hCCA h3'))
    exact absurd (mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c1, c2, b, hb', rfl⟩))))))) he_in
  · rw [← triSet_eq_CAB a b c2] at h1'; rw [← triSet_eq_CAB a b c1] at h2'
    rcases (inState_triSet_iff (T := (a, b, c2)) hm).mp h1' with ⟨r2, _, hP2⟩
    rcases (inState_triSet_iff (T := (a, b, c1)) hm).mp h2' with ⟨r1, _, hP1⟩
    have ⟨ha', _⟩ := chord_C hm hP1 hP2 (Or.inr (hCCB h3'))
    exact absurd (mem_stateH_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, a, ha', rfl⟩))))))) he_in

/-- Helper lemma: given a 4-element `S : Finset (V m)` and a 3-element `e ⊆ S` with
every other 3-subset of `S` in `stateH m t`, `e` must lie in `stateH m (t + 1)`. -/
private lemma stepOn_stateH_subset {m t : ℕ} (hm : 6 ≤ m) (h2 : m % 2 = 0) (h3 : m % 3 = 0) :
    stepOn (stateH m t) ⊆ stateH m (t + 1) := by
  intro e he
  rw [mem_stepOn_iff] at he
  rcases he with he | ⟨hec, S, hSc, heS, hS⟩
  · rw [mem_stateH_iff] at he ⊢
    rcases he with hH | ⟨r, hr, T, hP, rfl⟩
    · exact Or.inl hH
    · exact Or.inr ⟨r, Nat.le_succ_of_le hr, T, hP, rfl⟩
  · by_cases he_in : e ∈ stateH m t
    · rw [mem_stateH_iff] at he_in ⊢
      rcases he_in with hH | ⟨r, hr, T, hP, rfl⟩
      · exact Or.inl hH
      · exact Or.inr ⟨r, Nat.le_succ_of_le hr, T, hP, rfl⟩
    · let SA := S.filter (fun v => part v = 0)
      let SB := S.filter (fun v => part v = 1)
      let SC := S.filter (fun v => part v = 2)
      have hunionS : SA ∪ SB ∪ SC = S := by
        ext v; simp only [SA, SB, SC, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hv; cases v with
          | A _ => exact Or.inl (Or.inl ⟨hv, rfl⟩)
          | B _ _ => exact Or.inl (Or.inr ⟨hv, rfl⟩)
          | C _ _ _ => exact Or.inr ⟨hv, rfl⟩
      have hsum : SA.card + SB.card + SC.card = 4 := by
        have hd1 : Disjoint SA SB := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
        have hd2 : Disjoint (SA ∪ SB) SC := Finset.disjoint_left.mpr fun v hv1 hv2 => by
          simp only [SA, SB, SC, Finset.mem_union, Finset.mem_filter] at hv1 hv2
          rcases hv1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        rw [← hSc, ← hunionS, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      have hother : ∀ f : Finset (V m), f ⊆ S → f.card = 3 → f ≠ e → InState m t f := fun f hf hfc hne =>
        mem_stateH_iff.mp (hS f (Finset.mem_powerset.mpr hf) hfc hne)
      obtain ⟨hA_le2, hB_le2, hC_le2⟩ := part_cards_le_two hm h2 hSc hother
      change SA.card ≤ 2 at hA_le2
      change SB.card ≤ 2 at hB_le2
      change SC.card ≤ 2 at hC_le2
      have hcases : (SA.card = 2 ∧ SB.card = 2 ∧ SC.card = 0) ∨
          (SA.card = 2 ∧ SB.card = 0 ∧ SC.card = 2) ∨
          (SA.card = 0 ∧ SB.card = 2 ∧ SC.card = 2) ∨
          (SA.card = 2 ∧ SB.card = 1 ∧ SC.card = 1) ∨
          (SA.card = 1 ∧ SB.card = 2 ∧ SC.card = 1) ∨
          (SA.card = 1 ∧ SB.card = 1 ∧ SC.card = 2) := by omega
      have hA_mem : ∀ v ∈ SA, ∃ a, v = V.A a := fun v hv => by
        have hp := (Finset.mem_filter.mp hv).2
        cases v with
        | A a => exact ⟨a, rfl⟩
        | B _ _ => simp [part] at hp
        | C _ _ _ => simp [part] at hp
      have hB_mem : ∀ v ∈ SB, ∃ b : Fin 2 × Fin m, v = V.B b.1 b.2 := fun v hv => by
        have hp := (Finset.mem_filter.mp hv).2
        cases v with
        | B p j => exact ⟨(p, j), rfl⟩
        | A _ => simp [part] at hp
        | C _ _ _ => simp [part] at hp
      have hC_mem : ∀ v ∈ SC, ∃ c : Fin 2 × Fin 3 × Fin m, v = V.C c.1 c.2.1 c.2.2 := fun v hv => by
        have hp := (Finset.mem_filter.mp hv).2
        cases v with
        | C p q k => exact ⟨(p, q, k), rfl⟩
        | A _ => simp [part] at hp
        | B _ _ => simp [part] at hp
      rcases hcases with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ |
          ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
      · -- (2, 2, 0)
        rcases Finset.card_eq_two.mp hA with ⟨va1, va2, hneA, hSA⟩
        rcases Finset.card_eq_two.mp hB with ⟨vb1, vb2, hneB, hSB⟩
        have hSC : SC = ∅ := Finset.card_eq_zero.mp hC
        rcases hA_mem va1 (by rw [hSA]; simp) with ⟨a1, rfl⟩
        rcases hA_mem va2 (by rw [hSA]; simp) with ⟨a2, rfl⟩
        rcases hB_mem vb1 (by rw [hSB]; simp) with ⟨b1, rfl⟩
        rcases hB_mem vb2 (by rw [hSB]; simp) with ⟨b2, rfl⟩
        have hSeq : S = {V.A a1, V.A a2, V.B b1.1 b1.2, V.B b2.1 b2.2} := by
          rw [← hunionS, hSA, hSB, hSC]; ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            or_false]; tauto
        exact (stepOn_case_220 hm hSc hec heS hother hneA hneB hSeq).elim
      · -- (2, 0, 2)
        rcases Finset.card_eq_two.mp hA with ⟨va1, va2, hneA, hSA⟩
        have hSB : SB = ∅ := Finset.card_eq_zero.mp hB
        rcases Finset.card_eq_two.mp hC with ⟨vc1, vc2, hneC, hSC⟩
        rcases hA_mem va1 (by rw [hSA]; simp) with ⟨a1, rfl⟩
        rcases hA_mem va2 (by rw [hSA]; simp) with ⟨a2, rfl⟩
        rcases hC_mem vc1 (by rw [hSC]; simp) with ⟨c1, rfl⟩
        rcases hC_mem vc2 (by rw [hSC]; simp) with ⟨c2, rfl⟩
        have hSeq : S = {V.A a1, V.A a2, V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2} := by
          rw [← hunionS, hSA, hSB, hSC]; ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            or_false]; tauto
        exact (stepOn_case_202 hm hSc hec heS hother hneA hneC hSeq).elim
      · -- (0, 2, 2)
        have hSA : SA = ∅ := Finset.card_eq_zero.mp hA
        rcases Finset.card_eq_two.mp hB with ⟨vb1, vb2, hneB, hSB⟩
        rcases Finset.card_eq_two.mp hC with ⟨vc1, vc2, hneC, hSC⟩
        rcases hB_mem vb1 (by rw [hSB]; simp) with ⟨b1, rfl⟩
        rcases hB_mem vb2 (by rw [hSB]; simp) with ⟨b2, rfl⟩
        rcases hC_mem vc1 (by rw [hSC]; simp) with ⟨c1, rfl⟩
        rcases hC_mem vc2 (by rw [hSC]; simp) with ⟨c2, rfl⟩
        have hSeq : S = {V.B b1.1 b1.2, V.B b2.1 b2.2, V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2} := by
          rw [← hunionS, hSA, hSB, hSC]; ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            false_or]; tauto
        exact (stepOn_case_022 hm hSc hec heS hother hneB hneC hSeq).elim
      · -- (2, 1, 1)
        rcases Finset.card_eq_two.mp hA with ⟨va1, va2, hneA, hSA⟩
        rcases Finset.card_eq_one.mp hB with ⟨vb, hSB⟩
        rcases Finset.card_eq_one.mp hC with ⟨vc, hSC⟩
        rcases hA_mem va1 (by rw [hSA]; simp) with ⟨a1, rfl⟩
        rcases hA_mem va2 (by rw [hSA]; simp) with ⟨a2, rfl⟩
        rcases hB_mem vb (by rw [hSB]; simp) with ⟨b, rfl⟩
        rcases hC_mem vc (by rw [hSC]; simp) with ⟨c, rfl⟩
        have hSeq : S = {V.A a1, V.A a2, V.B b.1 b.2, V.C c.1 c.2.1 c.2.2} := by
          rw [← hunionS, hSA, hSB, hSC]; ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        exact stepOn_case_211 hm h3 hSc hec heS he_in hother hneA hSeq
      · -- (1, 2, 1)
        rcases Finset.card_eq_one.mp hA with ⟨va, hSA⟩
        rcases Finset.card_eq_two.mp hB with ⟨vb1, vb2, hneB, hSB⟩
        rcases Finset.card_eq_one.mp hC with ⟨vc, hSC⟩
        rcases hA_mem va (by rw [hSA]; simp) with ⟨a, rfl⟩
        rcases hB_mem vb1 (by rw [hSB]; simp) with ⟨b1, rfl⟩
        rcases hB_mem vb2 (by rw [hSB]; simp) with ⟨b2, rfl⟩
        rcases hC_mem vc (by rw [hSC]; simp) with ⟨c, rfl⟩
        have hSeq : S = {V.B b1.1 b1.2, V.B b2.1 b2.2, V.A a, V.C c.1 c.2.1 c.2.2} := by
          rw [← hunionS, hSA, hSB, hSC]; ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        exact stepOn_case_121 hm hSc hec heS he_in hother hneB hSeq
      · -- (1, 1, 2)
        rcases Finset.card_eq_one.mp hA with ⟨va, hSA⟩
        rcases Finset.card_eq_one.mp hB with ⟨vb, hSB⟩
        rcases Finset.card_eq_two.mp hC with ⟨vc1, vc2, hneC, hSC⟩
        rcases hA_mem va (by rw [hSA]; simp) with ⟨a, rfl⟩
        rcases hB_mem vb (by rw [hSB]; simp) with ⟨b, rfl⟩
        rcases hC_mem vc1 (by rw [hSC]; simp) with ⟨c1, rfl⟩
        rcases hC_mem vc2 (by rw [hSC]; simp) with ⟨c2, rfl⟩
        have hSeq : S = {V.C c1.1 c1.2.1 c1.2.2, V.C c2.1 c2.2.1 c2.2.2, V.A a, V.B b.1 b.2} := by
          rw [← hunionS, hSA, hSB, hSC]; ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        exact stepOn_case_112 hm hSc hec heS he_in hother hneC hSeq

private lemma stepOn_stateH_eq {m t : ℕ} (hm : 6 ≤ m) (h2 : m % 2 = 0) (h3 : m % 3 = 0)
    (ht : t < snakeLen m) : stepOn (stateH m t) = stateH m (t + 1) := by
  apply Finset.Subset.antisymm (stepOn_stateH_subset hm h2 h3)
  intro e he
  rw [mem_stateH_iff] at he
  rcases he with hH | ⟨r, hr, T, hP, rfl⟩
  · exact mem_stepOn_iff.mpr (Or.inl (mem_stateH_iff.mpr (Or.inl hH)))
  · by_cases hrt : r ≤ t
    · exact mem_stepOn_iff.mpr (Or.inl (mem_stateH_iff.mpr (Or.inr ⟨r, hrt, T, hP, rfl⟩)))
    · have hreq : r = t + 1 := by omega
      subst hreq
      exact path_next_mem_stepOn hm h3 ht hP

private lemma stepOn_iterate_stateH {m t : ℕ} (hm : 6 ≤ m) (h2 : m % 2 = 0) (h3 : m % 3 = 0)
    (ht : t ≤ snakeLen m) : stepOn^[t] (stateH m 0) = stateH m t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht),
      stepOn_stateH_eq hm h2 h3 (Nat.lt_of_succ_le ht)]

end SnakeConstruction

theorem disproof : ¬ (∃ C : ℕ, ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = 3) → runTime H ≤ C * n ^ 2) := by
  rintro ⟨C, hC⟩
  let m : ℕ := 6 * (15 * C + 1)
  have hm : 6 ≤ m := by omega
  have h2 : m % 2 = 0 := by omega
  have h3 : m % 3 = 0 := by omega
  let H : Finset (Finset (Fin (9 * m))) := mapHyper (vEquiv m) (stateH m 0)
  have h3unif : ∀ e ∈ H, e.card = 3 := by
    intro e he
    rw [mem_mapHyper_iff, mem_stateH_iff] at he
    have hcard : (e.map (vEquiv m).symm.toEmbedding).card = 3 := by
      rcases he with hH | ⟨_, _, T, _, heq⟩
      · exact isHelper_card hm hH
      · rw [heq]; exact triSet_card T
    simpa using hcard
  have hbound : runTime H ≤ C * (9 * m) ^ 2 := hC (9 * m) H h3unif
  have hge : snakeLen m ≤ runTime H := by
    unfold runTime
    refine le_csInf (exists_fixed_point H) ?_
    intro t ht
    by_contra hlt
    have ht_lt : t < snakeLen m := by omega
    have hst : step^[t] H = mapHyper (vEquiv m) (stateH m t) := by
      rw [step_iterate_mapHyper, stepOn_iterate_stateH hm h2 h3 (le_of_lt ht_lt)]
    have hst1 : step^[t + 1] H = mapHyper (vEquiv m) (stateH m (t + 1)) := by
      rw [step_iterate_mapHyper, stepOn_iterate_stateH hm h2 h3 ht_lt]
    change step^[t + 1] H = step^[t] H at ht
    rw [hst, hst1] at ht
    have hseq : stateH m (t + 1) = stateH m t := (mapHyper (vEquiv m)).injective ht
    rcases exists_pathKind hm ht_lt with ⟨T, hP⟩
    have hin : triSet T ∈ stateH m t := by
      rw [← hseq, mem_stateH_iff]
      exact Or.inr ⟨t + 1, le_rfl, T, hP, rfl⟩
    rw [mem_stateH_iff, inState_triSet_iff hm] at hin
    rcases hin with ⟨r, hr, hPr⟩
    have := pathKind_unique_time hm hP hPr
    omega
  have hbig : C * (9 * m) ^ 2 < snakeLen m := by
    unfold snakeLen
    have h1 : 81 * C < m := by dsimp [m]; omega
    have h2' : C * (9 * m) ^ 2 = (81 * C) * m ^ 2 := by ring
    have h3' : (81 * C) * m ^ 2 + m ^ 2 ≤ m ^ 3 := by nlinarith
    have h4' : 3 < m ^ 2 + m := by nlinarith
    omega
  omega

end OMA.P_arxiv_2206_02940

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_02940.main) :=
  OMA.P_arxiv_2206_02940.disproof
