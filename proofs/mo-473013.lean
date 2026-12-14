import OMAStatements.S_mo_473013
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace OMA.P_mo_473013
open Hex473013

-- ============================================================================
-- Section 1: Geometry of hexagons, opposite directions, and oriented gates
-- ============================================================================

private def opp : Dir → Dir
  | .e => .w | .ne => .sw | .nw => .se
  | .w => .e | .sw => .ne | .se => .nw

private def gateL0 : Dir → Grid
  | .e => (2, 2) | .ne => (-2, 4) | .nw => (-4, 2)
  | .w => (-2, -2) | .sw => (2, -4) | .se => (4, -2)

private def gateR0 : Dir → Grid
  | .e => (4, -2) | .ne => (2, 2) | .nw => (-2, 4)
  | .w => (-4, 2) | .sw => (-2, -2) | .se => (2, -4)

private def gateL (c : Grid) (d : Dir) : Grid :=
  (6 * c.1 + (gateL0 d).1, 6 * c.2 + (gateL0 d).2)

private def gateR (c : Grid) (d : Dir) : Grid :=
  (6 * c.1 + (gateR0 d).1, 6 * c.2 + (gateR0 d).2)

private def endCell (c : Grid) : List Dir → Grid
  | [] => c
  | d :: ds => endCell (next c d) ds

private def cells (c : Grid) : List Dir → List Grid
  | [] => [c]
  | d :: ds => c :: cells (next c d) ds

private def normalVec (d : Dir) : ℝ × ℝ :=
  let u := step d
  (2 * (u.1 : ℝ) + (u.2 : ℝ), (u.1 : ℝ) + 2 * (u.2 : ℝ))

private def dotPt (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

private lemma level_eq_dot (c : Grid) (d : Dir) (p : Point) :
    level c d p = dotPt (normalVec d) (p.1 - 6 * (c.1 : ℝ), p.2 - 6 * (c.2 : ℝ)) := by
  rfl

private lemma level_atTime (c : Grid) (d : Dir) (p q : Point) (t : ℝ) :
    level c d (atTime p q t) = (1 - t) * level c d p + t * level c d q := by
  unfold level atTime; ring

private lemma level_add_shift (c : Grid) (d : Dir) (p v : Point) (s : ℝ) :
    level c d (p.1 + s * v.1, p.2 + s * v.2) = level c d p + s * dotPt (normalVec d) v := by
  unfold level dotPt normalVec; ring

private lemma level_sub_level (c : Grid) (d : Dir) (p q : Point) :
    level c d q - level c d p = dotPt (normalVec d) (q.1 - p.1, q.2 - p.2) := by
  unfold level dotPt normalVec; ring

private lemma mirror_self (c : Grid) (d : Dir) : mirror c d c = next c d := by
  cases d <;> simp [mirror, next, step]

private lemma transport_fst (c : Grid) (g : Element) (ds : List Dir) (h : g.1 = c) :
    (transport c g ds).1 = endCell c ds := by
  induction ds generalizing c g with
  | nil => exact h
  | cons d ds ih =>
    simp only [transport, endCell]
    apply ih
    simp only [applyMirror, h, mirror_self]

private lemma gate_diff_dot (c : Grid) (d : Dir) (α β γ : ℝ) :
    (α * ((gateL c d).1 : ℝ) + β * ((gateL c d).2 : ℝ) + γ) -
      (α * ((gateR c d).1 : ℝ) + β * ((gateR c d).2 : ℝ) + γ) =
    2 * dotPt (normalVec d) (β, -α) := by
  cases d <;>
    simp only [gateL, gateR, gateL0, gateR0, normalVec, step, dotPt,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
    ring

private lemma openGate_iff_convex (c : Grid) (d : Dir) (r : Point) :
    OpenGate c d r ↔ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      r.1 = (1 - lam) * ((gateL c d).1 : ℝ) + lam * ((gateR c d).1 : ℝ) ∧
      r.2 = (1 - lam) * ((gateL c d).2 : ℝ) + lam * ((gateR c d).2 : ℝ) := by
  constructor
  · rintro ⟨hd, hother⟩
    cases d
    · refine ⟨(6 - level c .ne r) / 6, ?_, ?_, ?_, ?_⟩
      · have := hother .ne (by decide); linarith
      · have hse := hother .se (by decide)
        simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at hd hse ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
    · refine ⟨(6 - level c .nw r) / 6, ?_, ?_, ?_, ?_⟩
      · have := hother .nw (by decide); linarith
      · have he := hother .e (by decide)
        simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at hd he ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
    · refine ⟨(6 - level c .w r) / 6, ?_, ?_, ?_, ?_⟩
      · have := hother .w (by decide); linarith
      · have hne := hother .ne (by decide)
        simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at hd hne ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
    · refine ⟨(6 - level c .sw r) / 6, ?_, ?_, ?_, ?_⟩
      · have := hother .sw (by decide); linarith
      · have hnw := hother .nw (by decide)
        simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at hd hnw ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
    · refine ⟨(6 - level c .se r) / 6, ?_, ?_, ?_, ?_⟩
      · have := hother .se (by decide); linarith
      · have hw := hother .w (by decide)
        simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at hd hw ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
    · refine ⟨(6 - level c .e r) / 6, ?_, ?_, ?_, ?_⟩
      · have := hother .e (by decide); linarith
      · have hsw := hother .sw (by decide)
        simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at hd hsw ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
      · simp only [level, step, gateL, gateR, gateL0, gateR0, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at hd ⊢; linarith
  · rintro ⟨lam, h0, h1, hr1, hr2⟩
    constructor
    · cases d <;>
        simp only [level, step, hr1, hr2, gateL, gateR, gateL0, gateR0,
          Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
        ring
    · intro d' hed
      cases d <;> cases d' <;> try exact absurd rfl hed
      all_goals
        simp only [level, step, hr1, hr2, gateL, gateR, gateL0, gateR0,
          Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
        linarith

private lemma openGate_next_opp (c : Grid) (d : Dir) (r : Point) (h : OpenGate c d r) :
    OpenGate (next c d) (opp d) r := by
  rcases (openGate_iff_convex c d r).mp h with ⟨lam, h0, h1, hr1, hr2⟩
  rw [openGate_iff_convex]
  refine ⟨1 - lam, by linarith, by linarith, ?_, ?_⟩
  · cases d <;>
      simp only [opp, next, step, hr1, gateL, gateR, gateL0, gateR0,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
      ring
  · cases d <;>
      simp only [opp, next, step, hr2, gateL, gateR, gateL0, gateR0,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
      ring

private lemma normalVec_opp (d : Dir) (v : Point) :
    dotPt (normalVec (opp d)) v = -dotPt (normalVec d) v := by
  cases d <;> simp only [opp, normalVec, step, dotPt, Int.cast_neg, Int.cast_one, Int.cast_zero] <;> ring

-- ============================================================================
-- Section 2: Bounding box and simplicity (Nodup) of any Trace
-- ============================================================================

private lemma level_le_six_of_openGate {c : Grid} {d : Dir} {r : Point} (h : OpenGate c d r)
    (d' : Dir) : level c d' r ≤ 6 := by
  by_cases hed : d' = d
  · subst hed; exact h.1.le
  · exact (h.2 d' hed).le

-- Refine trace_cells_pt to give STRICT inequality lo < t when lo < 1!
private lemma trace_cells_pt_strict {p q : Point} {c : Grid} {lo : ℝ} {ds : List Dir}
    (hlo0 : 0 ≤ lo) (hlo1 : lo < 1) (htr : Trace p q c lo ds) :
    ∀ c' ∈ cells c ds, ∃ t : ℝ, lo < t ∧ t ≤ 1 ∧ ∀ d' : Dir, level c' d' (atTime p q t) ≤ 6 := by
  induction ds generalizing c lo with
  | nil =>
    intro c' hc'
    simp only [cells, List.mem_singleton] at hc'
    subst hc'
    refine ⟨1, hlo1, le_rfl, fun d' => ?_⟩
    have h1 : atTime p q 1 = q := by unfold atTime; ext <;> ring
    rw [h1]
    exact (htr d').le
  | cons d ds ih =>
    rcases htr with ⟨t, hlt, ht1, hgate, _, hrest⟩
    intro c' hc'
    simp only [cells, List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact ⟨t, hlt, ht1.le, fun d' => level_le_six_of_openGate hgate d'⟩
    · obtain ⟨t', ht'1, ht'2, hle⟩ := ih (le_trans hlo0 hlt.le) ht1 hrest c' hc'
      exact ⟨t', lt_trans hlt ht'1, ht'2, hle⟩

private lemma trace_cells_nodup' {p q : Point} {c : Grid} {lo : ℝ} {ds : List Dir}
    (hlo0 : 0 ≤ lo) (hlo1 : lo < 1) (htr : Trace p q c lo ds) :
    (cells c ds).Nodup := by
  induction ds generalizing c lo with
  | nil => simp [cells]
  | cons d ds ih =>
    rcases htr with ⟨t, hlt, ht1, hgate, hinc, hrest⟩
    rw [cells, List.nodup_cons]
    refine ⟨?_, ih (le_trans hlo0 hlt.le) ht1 hrest⟩
    intro hmem
    obtain ⟨t', ht'1, _, hle⟩ := trace_cells_pt_strict (le_trans hlo0 hlt.le) ht1 hrest c hmem
    have hle_d : level c d (atTime p q t') ≤ 6 := hle d
    have heq : level c d (atTime p q t') =
        level c d (atTime p q t) + (t' - t) * (level c d q - level c d p) := by
      rw [level_atTime, level_atTime]; ring
    rw [heq, hgate.1] at hle_d
    nlinarith

private def boxBound (c : Grid) : ℕ := 2 * (c.1.natAbs + c.2.natAbs + 1)

private def inBox (B : ℕ) (c : Grid) : Bool :=
  decide (c.1.natAbs ≤ B) && decide (c.2.natAbs ≤ B)

private lemma trace_cells_inBox {p q : Point} {w : Element} {ds : List Dir}
    (hp : Inside (0, 0) p) (hq : Inside w.1 q) (htr : Trace p q (0, 0) 0 ds) :
    ∀ c' ∈ cells (0, 0) ds, inBox (boxBound w.1) c' = true := by
  intro c' hc'
  obtain ⟨t, ht0, ht1, hle⟩ := trace_cells_pt_strict le_rfl (by norm_num) htr c' hc'
  have hp_e : |2 * p.1 + p.2| < 6 := by
    have h1 := hp .e; have h2 := hp .w
    simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at h1 h2; rw [abs_lt]; constructor <;> linarith
  have hp_ne : |p.1 + 2 * p.2| < 6 := by
    have h1 := hp .ne; have h2 := hp .sw
    simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at h1 h2; rw [abs_lt]; constructor <;> linarith
  have hq_e : |2 * q.1 + q.2 - 6 * (2 * (w.1.1 : ℝ) + (w.1.2 : ℝ))| < 6 := by
    have h1 := hq .e; have h2 := hq .w
    simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at h1 h2; rw [abs_lt]; constructor <;> linarith
  have hq_ne : |q.1 + 2 * q.2 - 6 * ((w.1.1 : ℝ) + 2 * (w.1.2 : ℝ))| < 6 := by
    have h1 := hq .ne; have h2 := hq .sw
    simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at h1 h2; rw [abs_lt]; constructor <;> linarith
  set r := atTime p q t
  have hr_e : |2 * r.1 + r.2 - 6 * (2 * (c'.1 : ℝ) + (c'.2 : ℝ))| ≤ 6 := by
    have h1 := hle .e; have h2 := hle .w
    simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at h1 h2; rw [abs_le]; constructor <;> linarith
  have hr_ne : |r.1 + 2 * r.2 - 6 * ((c'.1 : ℝ) + 2 * (c'.2 : ℝ))| ≤ 6 := by
    have h1 := hle .ne; have h2 := hle .sw
    simp only [level, step, Int.cast_zero, Int.cast_one, Int.cast_neg] at h1 h2; rw [abs_le]; constructor <;> linarith
  have hlin_e : 2 * r.1 + r.2 = (1 - t) * (2 * p.1 + p.2) + t * (2 * q.1 + q.2) := by
    dsimp [r, atTime]; ring
  have hlin_ne : r.1 + 2 * r.2 = (1 - t) * (p.1 + 2 * p.2) + t * (q.1 + 2 * q.2) := by
    dsimp [r, atTime]; ring
  have hWe_abs : |2 * (w.1.1 : ℝ) + (w.1.2 : ℝ)| ≤ 2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) := by
    have h1 : |(w.1.1 : ℝ)| = (w.1.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h2 : |(w.1.2 : ℝ)| = (w.1.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc |2 * (w.1.1 : ℝ) + (w.1.2 : ℝ)|
        ≤ |2 * (w.1.1 : ℝ)| + |(w.1.2 : ℝ)| := abs_add_le _ _
      _ = 2 * |(w.1.1 : ℝ)| + |(w.1.2 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = 2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) := by rw [h1, h2]
  have hWne_abs : |(w.1.1 : ℝ) + 2 * (w.1.2 : ℝ)| ≤ (w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) := by
    have h1 : |(w.1.1 : ℝ)| = (w.1.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h2 : |(w.1.2 : ℝ)| = (w.1.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc |(w.1.1 : ℝ) + 2 * (w.1.2 : ℝ)|
        ≤ |(w.1.1 : ℝ)| + |2 * (w.1.2 : ℝ)| := abs_add_le _ _
      _ = |(w.1.1 : ℝ)| + 2 * |(w.1.2 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = (w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) := by rw [h1, h2]
  have hq_e_bound : |2 * q.1 + q.2| < 6 * (2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) + 1) := by
    rw [abs_lt] at hq_e ⊢; rw [abs_le] at hWe_abs; constructor <;> linarith
  have hq_ne_bound : |q.1 + 2 * q.2| < 6 * ((w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) + 1) := by
    rw [abs_lt] at hq_ne ⊢; rw [abs_le] at hWne_abs; constructor <;> linarith
  have hr_e_bound : |2 * r.1 + r.2| < 6 * (2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) + 1) := by
    rw [hlin_e]
    calc |(1 - t) * (2 * p.1 + p.2) + t * (2 * q.1 + q.2)|
        ≤ |(1 - t) * (2 * p.1 + p.2)| + |t * (2 * q.1 + q.2)| := abs_add_le _ _
      _ = (1 - t) * |2 * p.1 + p.2| + t * |2 * q.1 + q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0.le]
      _ < (1 - t) * (6 * (2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) + 1)) +
          t * (6 * (2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) + 1)) := by
          have hp_lt : |2 * p.1 + p.2| < 6 * (2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) + 1) := by
            have : (0 : ℝ) ≤ (w.1.1.natAbs : ℝ) := Nat.cast_nonneg _
            have : (0 : ℝ) ≤ (w.1.2.natAbs : ℝ) := Nat.cast_nonneg _
            linarith
          nlinarith
      _ = 6 * (2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) + 1) := by ring
  have hr_ne_bound : |r.1 + 2 * r.2| < 6 * ((w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) + 1) := by
    rw [hlin_ne]
    calc |(1 - t) * (p.1 + 2 * p.2) + t * (q.1 + 2 * q.2)|
        ≤ |(1 - t) * (p.1 + 2 * p.2)| + |t * (q.1 + 2 * q.2)| := abs_add_le _ _
      _ = (1 - t) * |p.1 + 2 * p.2| + t * |q.1 + 2 * q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0.le]
      _ < (1 - t) * (6 * ((w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) + 1)) +
          t * (6 * ((w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) + 1)) := by
          have hp_lt : |p.1 + 2 * p.2| < 6 * ((w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) + 1) := by
            have : (0 : ℝ) ≤ (w.1.1.natAbs : ℝ) := Nat.cast_nonneg _
            have : (0 : ℝ) ≤ (w.1.2.natAbs : ℝ) := Nat.cast_nonneg _
            linarith
          nlinarith
      _ = 6 * ((w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) + 1) := by ring
  have hc_e : |2 * (c'.1 : ℝ) + (c'.2 : ℝ)| < 2 * (w.1.1.natAbs : ℝ) + (w.1.2.natAbs : ℝ) + 2 := by
    rw [abs_le] at hr_e; rw [abs_lt] at hr_e_bound ⊢; constructor <;> linarith
  have hc_ne : |(c'.1 : ℝ) + 2 * (c'.2 : ℝ)| < (w.1.1.natAbs : ℝ) + 2 * (w.1.2.natAbs : ℝ) + 2 := by
    rw [abs_le] at hr_ne; rw [abs_lt] at hr_ne_bound ⊢; constructor <;> linarith
  have hc1_real : |(c'.1 : ℝ)| < (boxBound w.1 : ℝ) + 1 := by
    rw [abs_lt] at hc_e hc_ne ⊢
    simp only [boxBound, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    constructor <;> linarith
  have hc2_real : |(c'.2 : ℝ)| < (boxBound w.1 : ℝ) + 1 := by
    rw [abs_lt] at hc_e hc_ne ⊢
    simp only [boxBound, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    constructor <;> linarith
  have hc1_nat : c'.1.natAbs ≤ boxBound w.1 := by
    have h1 : (c'.1.natAbs : ℝ) < (boxBound w.1 : ℝ) + 1 := by
      rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hc1_real
    have h2 : c'.1.natAbs < boxBound w.1 + 1 := by exact_mod_cast h1
    omega
  have hc2_nat : c'.2.natAbs ≤ boxBound w.1 := by
    have h1 : (c'.2.natAbs : ℝ) < (boxBound w.1 : ℝ) + 1 := by
      rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hc2_real
    have h2 : c'.2.natAbs < boxBound w.1 + 1 := by exact_mod_cast h1
    omega
  simp [inBox, hc1_nat, hc2_nat]

private lemma nodup_inBox_length_le (B : ℕ) (L : List Grid)
    (hnodup : L.Nodup) (hin : ∀ c ∈ L, inBox B c = true) :
    L.length ≤ (2 * B + 1) ^ 2 := by
  let S : Finset (Fin (2 * B + 1) × Fin (2 * B + 1)) := Finset.univ
  let f : Grid → Fin (2 * B + 1) × Fin (2 * B + 1) := fun c =>
    (⟨(c.1 + (B : ℤ)).toNat % (2 * B + 1), Nat.mod_lt _ (by omega)⟩,
     ⟨(c.2 + (B : ℤ)).toNat % (2 * B + 1), Nat.mod_lt _ (by omega)⟩)
  have hinj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, f c₁ = f c₂ → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ heq
    have hb1 := hin c₁ h₁
    have hb2 := hin c₂ h₂
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
    have h1a : (c₁.1 + (B : ℤ)).toNat < 2 * B + 1 := by omega
    have h1b : (c₁.2 + (B : ℤ)).toNat < 2 * B + 1 := by omega
    have h2a : (c₂.1 + (B : ℤ)).toNat < 2 * B + 1 := by omega
    have h2b : (c₂.2 + (B : ℤ)).toNat < 2 * B + 1 := by omega
    have hf1 := congrArg (fun p : Fin (2 * B + 1) × Fin (2 * B + 1) => p.1.val) heq
    have hf2 := congrArg (fun p : Fin (2 * B + 1) × Fin (2 * B + 1) => p.2.val) heq
    dsimp only [f] at hf1 hf2
    rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h2a] at hf1
    rw [Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2b] at hf2
    exact Prod.ext (by omega) (by omega)
  have hnodup_map : (L.map f).Nodup := List.Nodup.map_on hinj hnodup
  have hlen : (L.map f).length ≤ S.card := by
    rw [← List.toFinset_card_of_nodup hnodup_map]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [List.length_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hlen
  exact hlen

-- ============================================================================
-- Section 3: Exact equivalence between Trace and 3-var strict linear system
-- ============================================================================

private def gateIneqs (c : Grid) : List Dir → List (ℤ × ℤ × ℤ)
  | [] => []
  | d :: ds =>
    let A := gateL c d
    let B := gateR c d
    (A.1, A.2, 1) :: (-B.1, -B.2, -1) :: gateIneqs (next c d) ds

private def Sat3 (L : List (ℤ × ℤ × ℤ)) : Prop :=
  ∃ α β γ : ℝ, ∀ t ∈ L, (t.1 : ℝ) * α + (t.2.1 : ℝ) * β + (t.2.2 : ℝ) * γ > 0

private lemma trace_imp_sat3 {p q : Point} {c : Grid} {lo : ℝ} {ds : List Dir}
    (htr : Trace p q c lo ds) :
    let α := -(q.2 - p.2)
    let β := q.1 - p.1
    let γ := -(α * p.1 + β * p.2)
    ∀ t ∈ gateIneqs c ds, (t.1 : ℝ) * α + (t.2.1 : ℝ) * β + (t.2.2 : ℝ) * γ > 0 := by
  dsimp only
  induction ds generalizing c lo with
  | nil => intro t ht; simp [gateIneqs] at ht
  | cons d ds ih =>
    rcases htr with ⟨s, _, _, hgate, hinc, hrest⟩
    intro t ht
    simp only [gateIneqs, List.mem_cons] at ht
    let α := -(q.2 - p.2)
    let β := q.1 - p.1
    let γ := -(α * p.1 + β * p.2)
    have hφ_line : α * (atTime p q s).1 + β * (atTime p q s).2 + γ = 0 := by
      dsimp only [α, β, γ, atTime]; ring
    obtain ⟨lam, hlam0, hlam1, hr1, hr2⟩ := (openGate_iff_convex c d (atTime p q s)).mp hgate
    let φA := α * ((gateL c d).1 : ℝ) + β * ((gateL c d).2 : ℝ) + γ
    let φB := α * ((gateR c d).1 : ℝ) + β * ((gateR c d).2 : ℝ) + γ
    have hcomb : (1 - lam) * φA + lam * φB = 0 := by
      have : (1 - lam) * φA + lam * φB = α * (atTime p q s).1 + β * (atTime p q s).2 + γ := by
        dsimp only [φA, φB]; rw [hr1, hr2]; ring
      rw [this, hφ_line]
    have hdiff : φA - φB > 0 := by
      dsimp only [φA, φB]
      rw [gate_diff_dot]
      have hv : (β, -α) = (q.1 - p.1, q.2 - p.2) := by
        dsimp only [α, β]; ext <;> ring
      rw [hv, ← level_sub_level c d p q]
      linarith
    have hφA_pos : 0 < φA := by nlinarith
    have hφB_neg : φB < 0 := by nlinarith
    rcases ht with rfl | rfl | ht_rest
    · change ((gateL c d).1 : ℝ) * α + ((gateL c d).2 : ℝ) * β + (1 : ℤ) * γ > 0
      dsimp only [φA] at hφA_pos; push_cast; linarith
    · change (-(gateR c d).1 : ℤ) * α + (-(gateR c d).2 : ℤ) * β + (-1 : ℤ) * γ > 0
      dsimp only [φB] at hφB_neg; push_cast; linarith
    · exact ih hrest t ht_rest

private lemma sat3_imp_trace {c : Grid} {ds : List Dir} (hds : ds ≠ [])
    (hsat : Sat3 (gateIneqs c ds)) :
    ∃ p q : Point, Inside c p ∧ Inside (endCell c ds) q ∧ Trace p q c 0 ds := by
  rcases hsat with ⟨α, β, γ, hsat⟩
  let v : Point := (β, -α)
  -- For any step (c', d') whose two inequalities hold, get crossing point r on φ = 0 with ⟨n_d', v⟩ > 0
  have hstep_pt : ∀ (c' : Grid) (d' : Dir),
      ((gateL c' d').1 : ℝ) * α + ((gateL c' d').2 : ℝ) * β + γ > 0 →
      ((gateR c' d').1 : ℝ) * α + ((gateR c' d').2 : ℝ) * β + γ < 0 →
      ∃ r : Point, OpenGate c' d' r ∧ α * r.1 + β * r.2 + γ = 0 ∧ 0 < dotPt (normalVec d') v := by
    intro c' d' hA hB
    have hdiff_pos : 0 < (α * ((gateL c' d').1 : ℝ) + β * ((gateL c' d').2 : ℝ) + γ) -
        (α * ((gateR c' d').1 : ℝ) + β * ((gateR c' d').2 : ℝ) + γ) := by linarith
    have hdot_pos : 0 < dotPt (normalVec d') v := by
      have := gate_diff_dot c' d' α β γ
      dsimp only [v]; linarith
    let φA := α * ((gateL c' d').1 : ℝ) + β * ((gateL c' d').2 : ℝ) + γ
    let φB := α * ((gateR c' d').1 : ℝ) + β * ((gateR c' d').2 : ℝ) + γ
    let lam : ℝ := φA / (φA - φB)
    have hlam0 : 0 < lam := div_pos (by dsimp [φA]; linarith) hdiff_pos
    have hlam1 : lam < 1 := by
      rw [div_lt_one hdiff_pos]; dsimp [φA, φB]; linarith
    let r : Point :=
      ((1 - lam) * ((gateL c' d').1 : ℝ) + lam * ((gateR c' d').1 : ℝ),
       (1 - lam) * ((gateL c' d').2 : ℝ) + lam * ((gateR c' d').2 : ℝ))
    have hgate : OpenGate c' d' r := (openGate_iff_convex c' d' r).mpr ⟨lam, hlam0, hlam1, rfl, rfl⟩
    have hφr : α * r.1 + β * r.2 + γ = 0 := by
      have h1 : α * r.1 + β * r.2 + γ = (1 - lam) * φA + lam * φB := by
        dsimp only [r, φA, φB]; ring
      rw [h1]
      have hdiff_ne : φA - φB ≠ 0 := hdiff_pos.ne'
      dsimp only [lam]
      field_simp [hdiff_ne]
      ring
    exact ⟨r, hgate, hφr, hdot_pos⟩
  -- Pick basepoint r₀ from the first gate
  cases ds with
  | nil => exact absurd rfl hds
  | cons d₀ ds' =>
    have hA0 : ((gateL c d₀).1 : ℝ) * α + ((gateL c d₀).2 : ℝ) * β + γ > 0 := by
      have := hsat ((gateL c d₀).1, (gateL c d₀).2, 1) (by simp [gateIneqs])
      simpa using this
    have hB0 : ((gateR c d₀).1 : ℝ) * α + ((gateR c d₀).2 : ℝ) * β + γ < 0 := by
      have := hsat (-(gateR c d₀).1, -(gateR c d₀).2, -1) (by simp [gateIneqs])
      push_cast at this; linarith
    obtain ⟨r₀, hgate₀, hφ₀, hdot₀⟩ := hstep_pt c d₀ hA0 hB0
    have hv_ne : β ^ 2 + α ^ 2 ≠ 0 := by
      intro h0
      have hα0 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      have hβ0 : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      rw [hα0, hβ0] at hA0 hB0
      linarith
    have hline_param : ∀ r : Point, α * r.1 + β * r.2 + γ = 0 →
        ∃ s : ℝ, r = (r₀.1 + s * v.1, r₀.2 + s * v.2) := by
      intro r hφr
      refine ⟨((r.1 - r₀.1) * β + (r.2 - r₀.2) * (-α)) / (β ^ 2 + α ^ 2), ?_⟩
      have hperp : α * (r.1 - r₀.1) + β * (r.2 - r₀.2) = 0 := by linarith
      dsimp only [v]
      apply Prod.ext
      · field_simp [hv_ne]; linear_combination α * hperp
      · field_simp [hv_ne]; linear_combination β * hperp
    -- Build increasing crossing parameters along the line r₀ + s • v
    have hchain : ∀ (c' : Grid) (l : List Dir) (s_prev : ℝ) (d_prev : Dir),
        OpenGate c' (opp d_prev) (r₀.1 + s_prev * v.1, r₀.2 + s_prev * v.2) →
        0 < dotPt (normalVec d_prev) v →
        (∀ t ∈ gateIneqs c' l, (t.1 : ℝ) * α + (t.2.1 : ℝ) * β + (t.2.2 : ℝ) * γ > 0) →
        ∃ s_end : ℝ, s_prev < s_end ∧ Inside (endCell c' l) (r₀.1 + s_end * v.1, r₀.2 + s_end * v.2) ∧
          ∀ s_lo : ℝ, s_lo < s_prev →
            let p := (r₀.1 + s_lo * v.1, r₀.2 + s_lo * v.2)
            let q := (r₀.1 + s_end * v.1, r₀.2 + s_end * v.2)
            Trace p q c' ((s_prev - s_lo) / (s_end - s_lo)) l := by
      intro c' l
      induction l generalizing c' with
      | nil =>
        intro s_prev d_prev hgate_prev hdot_prev _
        -- Move slightly past s_prev along v into c'
        have hgap : ∀ d' : Dir, d' ≠ opp d_prev →
            0 < 6 - level c' d' (r₀.1 + s_prev * v.1, r₀.2 + s_prev * v.2) := fun d' hd' => by
          have := hgate_prev.2 d' hd'; linarith
        let M : ℝ := 1 + |dotPt (normalVec .e) v| + |dotPt (normalVec .ne) v| +
          |dotPt (normalVec .nw) v| + |dotPt (normalVec .w) v| +
          |dotPt (normalVec .sw) v| + |dotPt (normalVec .se) v|
        have hM_pos : 0 < M := by
          dsimp [M]; positivity
        have hM_ge : ∀ d' : Dir, dotPt (normalVec d') v ≤ M := fun d' => by
          cases d' <;> dsimp [M] <;> linarith [le_abs_self (dotPt (normalVec .e) v),
            le_abs_self (dotPt (normalVec .ne) v), le_abs_self (dotPt (normalVec .nw) v),
            le_abs_self (dotPt (normalVec .w) v), le_abs_self (dotPt (normalVec .sw) v),
            le_abs_self (dotPt (normalVec .se) v), abs_nonneg (dotPt (normalVec .e) v),
            abs_nonneg (dotPt (normalVec .ne) v), abs_nonneg (dotPt (normalVec .nw) v),
            abs_nonneg (dotPt (normalVec .w) v), abs_nonneg (dotPt (normalVec .sw) v),
            abs_nonneg (dotPt (normalVec .se) v)]
        let gap (d' : Dir) : ℝ := if d' = opp d_prev then 1 else 6 - level c' d' (r₀.1 + s_prev * v.1, r₀.2 + s_prev * v.2)
        have hgap_pos : ∀ d' : Dir, 0 < gap d' := fun d' => by
          dsimp [gap]; split_ifs with h
          · norm_num
          · exact hgap d' h
        let δ : ℝ := min (min (gap .e) (gap .ne)) (min (min (gap .nw) (gap .w)) (min (gap .sw) (gap .se)))
        have hδ_pos : 0 < δ := by
          dsimp [δ]; exact lt_min (lt_min (hgap_pos _) (hgap_pos _))
            (lt_min (lt_min (hgap_pos _) (hgap_pos _)) (lt_min (hgap_pos _) (hgap_pos _)))
        have hδ_le : ∀ d' : Dir, δ ≤ gap d' := fun d' => by
          cases d' <;> dsimp [δ]
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
          · exact le_trans (min_le_left _ _) (min_le_right _ _)
          · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        let ε : ℝ := δ / (2 * M)
        have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
        have hq_in : Inside c' (r₀.1 + (s_prev + ε) * v.1, r₀.2 + (s_prev + ε) * v.2) := by
          intro d'
          let p0 : Point := (r₀.1 + s_prev * v.1, r₀.2 + s_prev * v.2)
          have hpt_eq : (r₀.1 + (s_prev + ε) * v.1, r₀.2 + (s_prev + ε) * v.2) =
              (p0.1 + ε * v.1, p0.2 + ε * v.2) := by
            dsimp only [p0]; ext <;> ring
          rw [hpt_eq, level_add_shift]
          by_cases hd' : d' = opp d_prev
          · subst hd'; rw [hgate_prev.1, normalVec_opp]; nlinarith
          · have hge : δ ≤ 6 - level c' d' p0 := by
              have := hδ_le d'; simpa [gap, hd', p0] using this
            have hMe := hM_ge d'
            have hεM : ε * M = δ / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
            have hmul : ε * dotPt (normalVec d') v ≤ ε * M := mul_le_mul_of_nonneg_left hMe hε_pos.le
            linarith
        exact ⟨s_prev + ε, by linarith, hq_in, fun _ _ => hq_in⟩
      | cons d_cur l' ih =>
        intro s_prev d_prev hgate_prev hdot_prev hsat_l
        have hA_cur : ((gateL c' d_cur).1 : ℝ) * α + ((gateL c' d_cur).2 : ℝ) * β + γ > 0 := by
          have := hsat_l ((gateL c' d_cur).1, (gateL c' d_cur).2, 1) (by simp [gateIneqs])
          simpa using this
        have hB_cur : ((gateR c' d_cur).1 : ℝ) * α + ((gateR c' d_cur).2 : ℝ) * β + γ < 0 := by
          have := hsat_l (-(gateR c' d_cur).1, -(gateR c' d_cur).2, -1) (by simp [gateIneqs])
          push_cast at this; linarith
        obtain ⟨r_cur, hgate_cur, hφ_cur, hdot_cur⟩ := hstep_pt c' d_cur hA_cur hB_cur
        obtain ⟨s_cur, hr_eq⟩ := hline_param r_cur hφ_cur
        have hne_opp : d_cur ≠ opp d_prev := by
          intro heq
          rw [heq, normalVec_opp] at hdot_cur
          linarith
        have hs_lt : s_prev < s_cur := by
          have hlt6 : level c' d_cur (r₀.1 + s_prev * v.1, r₀.2 + s_prev * v.2) < 6 :=
            hgate_prev.2 d_cur hne_opp
          have heq6 : level c' d_cur (r₀.1 + s_cur * v.1, r₀.2 + s_cur * v.2) = 6 := by
            rw [← hr_eq]; exact hgate_cur.1
          rw [level_add_shift] at hlt6 heq6
          nlinarith
        have hgate_next : OpenGate (next c' d_cur) (opp d_cur) (r₀.1 + s_cur * v.1, r₀.2 + s_cur * v.2) := by
          rw [← hr_eq]; exact openGate_next_opp c' d_cur r_cur hgate_cur
        have hsat_tail : ∀ t ∈ gateIneqs (next c' d_cur) l',
            (t.1 : ℝ) * α + (t.2.1 : ℝ) * β + (t.2.2 : ℝ) * γ > 0 := fun t ht =>
          hsat_l t (by simp [gateIneqs, ht])
        obtain ⟨s_end, hs_end_gt, hEnd_in, hTrace_tail⟩ := ih (next c' d_cur) s_cur d_cur hgate_next hdot_cur hsat_tail
        refine ⟨s_end, lt_trans hs_lt hs_end_gt, hEnd_in, fun s_lo hs_lo_lt => ?_⟩
        have hden_pos : 0 < s_end - s_lo := by linarith
        let t_cur : ℝ := (s_cur - s_lo) / (s_end - s_lo)
        have ht_gt : (s_prev - s_lo) / (s_end - s_lo) < t_cur :=
          div_lt_div_of_pos_right (by linarith) hden_pos
        have ht_lt1 : t_cur < 1 := by
          rw [div_lt_one hden_pos]; linarith
        have hat_eq : atTime (r₀.1 + s_lo * v.1, r₀.2 + s_lo * v.2)
            (r₀.1 + s_end * v.1, r₀.2 + s_end * v.2) t_cur = r_cur := by
          rw [hr_eq]
          dsimp only [atTime, t_cur]
          apply Prod.ext <;> (field_simp [hden_pos.ne']; ring)
        have hinc : level c' d_cur (r₀.1 + s_lo * v.1, r₀.2 + s_lo * v.2) <
            level c' d_cur (r₀.1 + s_end * v.1, r₀.2 + s_end * v.2) := by
          rw [level_add_shift, level_add_shift]
          nlinarith
        exact ⟨t_cur, ht_gt, ht_lt1, hat_eq ▸ hgate_cur, hinc, hTrace_tail s_lo (lt_trans hs_lo_lt hs_lt)⟩
    -- Apply hchain starting at s_prev = 0, d_prev = d₀, c' = next c d₀
    have hgate_next0 : OpenGate (next c d₀) (opp d₀) (r₀.1 + (0 : ℝ) * v.1, r₀.2 + (0 : ℝ) * v.2) := by
      have : (r₀.1 + (0 : ℝ) * v.1, r₀.2 + (0 : ℝ) * v.2) = r₀ := by ext <;> ring
      rw [this]; exact openGate_next_opp c d₀ r₀ hgate₀
    have hsat_tail0 : ∀ t ∈ gateIneqs (next c d₀) ds',
        (t.1 : ℝ) * α + (t.2.1 : ℝ) * β + (t.2.2 : ℝ) * γ > 0 := fun t ht =>
      hsat t (by simp [gateIneqs, ht])
    obtain ⟨s_end, hs_end_pos, hEnd_in, hTrace_tail0⟩ :=
      hchain (next c d₀) ds' 0 d₀ hgate_next0 hdot₀ hsat_tail0
    -- Choose ε > 0 small enough so p = r₀ - ε • v ∈ Inside c
    let M : ℝ := 1 + |dotPt (normalVec .e) v| + |dotPt (normalVec .ne) v| +
      |dotPt (normalVec .nw) v| + |dotPt (normalVec .w) v| +
      |dotPt (normalVec .sw) v| + |dotPt (normalVec .se) v|
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hM_ge : ∀ d' : Dir, -dotPt (normalVec d') v ≤ M := fun d' => by
      cases d' <;> dsimp [M] <;> linarith [neg_le_abs (dotPt (normalVec .e) v),
        neg_le_abs (dotPt (normalVec .ne) v), neg_le_abs (dotPt (normalVec .nw) v),
        neg_le_abs (dotPt (normalVec .w) v), neg_le_abs (dotPt (normalVec .sw) v),
        neg_le_abs (dotPt (normalVec .se) v), abs_nonneg (dotPt (normalVec .e) v),
        abs_nonneg (dotPt (normalVec .ne) v), abs_nonneg (dotPt (normalVec .nw) v),
        abs_nonneg (dotPt (normalVec .w) v), abs_nonneg (dotPt (normalVec .sw) v),
        abs_nonneg (dotPt (normalVec .se) v)]
    let gap (d' : Dir) : ℝ := if d' = d₀ then 1 else 6 - level c d' r₀
    have hgap_pos : ∀ d' : Dir, 0 < gap d' := fun d' => by
      dsimp [gap]; split_ifs with h
      · norm_num
      · have := hgate₀.2 d' h; linarith
    let δ : ℝ := min (min (gap .e) (gap .ne)) (min (min (gap .nw) (gap .w)) (min (gap .sw) (gap .se)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]; exact lt_min (lt_min (hgap_pos _) (hgap_pos _))
        (lt_min (lt_min (hgap_pos _) (hgap_pos _)) (lt_min (hgap_pos _) (hgap_pos _)))
    have hδ_le : ∀ d' : Dir, δ ≤ gap d' := fun d' => by
      cases d' <;> dsimp [δ]
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    let ε : ℝ := δ / (2 * M)
    have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
    let p : Point := (r₀.1 + (-ε) * v.1, r₀.2 + (-ε) * v.2)
    let q : Point := (r₀.1 + s_end * v.1, r₀.2 + s_end * v.2)
    have hp_in : Inside c p := by
      intro d'
      dsimp only [p]
      rw [level_add_shift]
      by_cases hd' : d' = d₀
      · subst hd'; rw [hgate₀.1]; nlinarith
      · have hge : δ ≤ 6 - level c d' r₀ := by
          have := hδ_le d'; simpa [gap, hd'] using this
        have hMe := hM_ge d'
        have hεM : ε * M = δ / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
        have hmul : ε * (-dotPt (normalVec d') v) ≤ ε * M := mul_le_mul_of_nonneg_left hMe hε_pos.le
        linarith
    have hden_pos : 0 < s_end - (-ε) := by linarith
    let t₀ : ℝ := (0 - (-ε)) / (s_end - (-ε))
    have ht₀_pos : 0 < t₀ := div_pos (by linarith) hden_pos
    have ht₀_lt1 : t₀ < 1 := by rw [div_lt_one hden_pos]; linarith
    have hat₀ : atTime p q t₀ = r₀ := by
      dsimp only [atTime, p, q, t₀]
      apply Prod.ext <;> (field_simp [hden_pos.ne']; ring)
    have hinc₀ : level c d₀ p < level c d₀ q := by
      dsimp only [p, q]; rw [level_add_shift, level_add_shift]; nlinarith
    refine ⟨p, q, hp_in, hEnd_in, t₀, ht₀_pos, ht₀_lt1, hat₀ ▸ hgate₀, hinc₀, ?_⟩
    exact hTrace_tail0 (-ε) (by linarith)

-- ============================================================================
-- Section 4: Exact 3-variable homogeneous Fourier–Motzkin elimination
-- ============================================================================

private def Sat2 (L : List (ℤ × ℤ)) : Prop :=
  ∃ α β : ℝ, ∀ t ∈ L, (t.1 : ℝ) * α + (t.2 : ℝ) * β > 0

private def Sat1 (L : List ℤ) : Prop :=
  ∃ α : ℝ, ∀ a ∈ L, (a : ℝ) * α > 0

private def fmStep32 (L : List (ℤ × ℤ × ℤ)) : List (ℤ × ℤ) :=
  let zero := (L.filter (fun t => decide (t.2.2 = 0))).map (fun t => (t.1, t.2.1))
  let pos := L.filter (fun t => decide (0 < t.2.2))
  let neg := L.filter (fun t => decide (t.2.2 < 0))
  let pairs := pos.flatMap (fun p => neg.map (fun q =>
    (p.2.2 * q.1 - q.2.2 * p.1, p.2.2 * q.2.1 - q.2.2 * p.2.1)))
  zero ++ pairs

private def fmStep21 (L : List (ℤ × ℤ)) : List ℤ :=
  let zero := (L.filter (fun t => decide (t.2 = 0))).map (fun t => t.1)
  let pos := L.filter (fun t => decide (0 < t.2))
  let neg := L.filter (fun t => decide (t.2 < 0))
  let pairs := pos.flatMap (fun p => neg.map (fun q => p.2 * q.1 - q.2 * p.1))
  zero ++ pairs

private def fmDec1 (L : List ℤ) : Bool :=
  L.all (fun a => decide (0 < a)) || L.all (fun a => decide (a < 0))

private def fmDec3 (L : List (ℤ × ℤ × ℤ)) : Bool :=
  fmDec1 (fmStep21 (fmStep32 L))

private lemma exists_between_lists (lo hi : List ℝ) (h : ∀ x ∈ lo, ∀ y ∈ hi, x < y) :
    ∃ z : ℝ, (∀ x ∈ lo, x < z) ∧ (∀ y ∈ hi, z < y) := by
  have hmax : ∀ L : List ℝ, L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, x ≤ m := by
    intro L
    induction L with
    | nil => intro h0; exact absurd rfl h0
    | cons a l ih =>
      intro _
      cases l with
      | nil => exact ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact le_rfl⟩
      | cons b l' =>
        obtain ⟨m, hm, hle⟩ := ih (by simp)
        rcases le_total a m with ham | hma
        · exact ⟨m, List.mem_cons_of_mem a hm, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'; exact ham; exact hle x hx'⟩
        · exact ⟨a, List.mem_cons_self, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'; exact le_rfl; exact le_trans (hle x hx') hma⟩
  have hmin : ∀ L : List ℝ, L ≠ [] → ∃ m ∈ L, ∀ y ∈ L, m ≤ y := by
    intro L
    induction L with
    | nil => intro h0; exact absurd rfl h0
    | cons a l ih =>
      intro _
      cases l with
      | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact le_rfl⟩
      | cons b l' =>
        obtain ⟨m, hm, hle⟩ := ih (by simp)
        rcases le_total a m with ham | hma
        · exact ⟨a, List.mem_cons_self, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'; exact le_rfl; exact le_trans ham (hle y hy')⟩
        · exact ⟨m, List.mem_cons_of_mem a hm, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'; exact hma; exact hle y hy'⟩
  by_cases hlo : lo = []
  · subst hlo
    by_cases hhi : hi = []
    · subst hhi; exact ⟨0, by simp, by simp⟩
    · obtain ⟨M, _, hM⟩ := hmin hi hhi
      exact ⟨M - 1, by simp, fun y hy => by linarith [hM y hy]⟩
  · obtain ⟨m, hm, hmle⟩ := hmax lo hlo
    by_cases hhi : hi = []
    · subst hhi; exact ⟨m + 1, fun x hx => by linarith [hmle x hx], by simp⟩
    · obtain ⟨M, hM_mem, hMle⟩ := hmin hi hhi
      have hlt : m < M := h m hm M hM_mem
      exact ⟨(m + M) / 2, fun x hx => by linarith [hmle x hx], fun y hy => by linarith [hMle y hy]⟩

private lemma sat3_iff_sat2 (L : List (ℤ × ℤ × ℤ)) : Sat3 L ↔ Sat2 (fmStep32 L) := by
  constructor
  · rintro ⟨α, β, γ, hL⟩
    refine ⟨α, β, fun t ht => ?_⟩
    simp only [fmStep32, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      decide_eq_true_eq] at ht
    rcases ht with ⟨s, ⟨hs, hs0⟩, rfl⟩ | ⟨p, ⟨hp, hp_pos⟩, q, ⟨hq, hq_neg⟩, rfl⟩
    · have := hL s hs; rw [hs0, Int.cast_zero, zero_mul, add_zero] at this; exact this
    · have hp_ineq := hL p hp
      have hq_ineq := hL q hq
      have hpR : (0 : ℝ) < (p.2.2 : ℝ) := Int.cast_pos.mpr hp_pos
      have hqR : (q.2.2 : ℝ) < 0 := Int.cast_lt_zero.mpr hq_neg
      have hcomb : (-q.2.2 : ℝ) * ((p.1 : ℝ) * α + (p.2.1 : ℝ) * β + (p.2.2 : ℝ) * γ) +
          (p.2.2 : ℝ) * ((q.1 : ℝ) * α + (q.2.1 : ℝ) * β + (q.2.2 : ℝ) * γ) > 0 := by
        nlinarith
      push_cast
      linarith
  · rintro ⟨α, β, h2⟩
    let pos := L.filter (fun t => decide (0 < t.2.2))
    let neg := L.filter (fun t => decide (t.2.2 < 0))
    let lo : List ℝ := pos.map (fun p => -((p.1 : ℝ) * α + (p.2.1 : ℝ) * β) / (p.2.2 : ℝ))
    let hi : List ℝ := neg.map (fun q => -((q.1 : ℝ) * α + (q.2.1 : ℝ) * β) / (q.2.2 : ℝ))
    have hsep : ∀ x ∈ lo, ∀ y ∈ hi, x < y := by
      intro x hx y hy
      simp only [lo, hi, pos, neg, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx hy
      rcases hx with ⟨p, ⟨hp, hp_pos⟩, rfl⟩
      rcases hy with ⟨q, ⟨hq, hq_neg⟩, rfl⟩
      have hmem : (p.2.2 * q.1 - q.2.2 * p.1, p.2.2 * q.2.1 - q.2.2 * p.2.1) ∈ fmStep32 L := by
        simp only [fmStep32, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        right; exact ⟨p, ⟨hp, hp_pos⟩, q, ⟨hq, hq_neg⟩, rfl⟩
      have hineq := h2 _ hmem
      push_cast at hineq
      have hpR : (0 : ℝ) < (p.2.2 : ℝ) := Int.cast_pos.mpr hp_pos
      have hqR : (0 : ℝ) < -(q.2.2 : ℝ) := by have : (q.2.2 : ℝ) < 0 := Int.cast_lt_zero.mpr hq_neg; linarith
      have hq_eq : -((q.1 : ℝ) * α + (q.2.1 : ℝ) * β) / (q.2.2 : ℝ) =
          ((q.1 : ℝ) * α + (q.2.1 : ℝ) * β) / (-(q.2.2 : ℝ)) := by
        field_simp [hqR.ne', (show (q.2.2 : ℝ) ≠ 0 by linarith)]
      rw [hq_eq, div_lt_div_iff₀ hpR hqR]
      linarith
    obtain ⟨γ, hγ_lo, hγ_hi⟩ := exists_between_lists lo hi hsep
    refine ⟨α, β, γ, fun t ht => ?_⟩
    rcases lt_trichotomy t.2.2 0 with ht_neg | ht_zero | ht_pos
    · have hy : -((t.1 : ℝ) * α + (t.2.1 : ℝ) * β) / (t.2.2 : ℝ) ∈ hi := by
        simp only [hi, neg, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨t, ⟨ht, ht_neg⟩, rfl⟩
      have hlt := hγ_hi _ hy
      have htR : (0 : ℝ) < -(t.2.2 : ℝ) := by have : (t.2.2 : ℝ) < 0 := Int.cast_lt_zero.mpr ht_neg; linarith
      have heq : -((t.1 : ℝ) * α + (t.2.1 : ℝ) * β) / (t.2.2 : ℝ) =
          ((t.1 : ℝ) * α + (t.2.1 : ℝ) * β) / (-(t.2.2 : ℝ)) := by
        field_simp [htR.ne', (show (t.2.2 : ℝ) ≠ 0 by linarith)]
      rw [heq, lt_div_iff₀ htR] at hlt
      linarith
    · have hmem : (t.1, t.2.1) ∈ fmStep32 L := by
        simp only [fmStep32, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
        left; exact ⟨t, ⟨ht, ht_zero⟩, rfl⟩
      have := h2 _ hmem
      rw [ht_zero, Int.cast_zero, zero_mul, add_zero]
      exact this
    · have hx : -((t.1 : ℝ) * α + (t.2.1 : ℝ) * β) / (t.2.2 : ℝ) ∈ lo := by
        simp only [lo, pos, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨t, ⟨ht, ht_pos⟩, rfl⟩
      have hlt := hγ_lo _ hx
      have htR : (0 : ℝ) < (t.2.2 : ℝ) := Int.cast_pos.mpr ht_pos
      rw [div_lt_iff₀ htR] at hlt
      linarith

private lemma sat2_iff_sat1 (L : List (ℤ × ℤ)) : Sat2 L ↔ Sat1 (fmStep21 L) := by
  constructor
  · rintro ⟨α, β, hL⟩
    refine ⟨α, fun a ha => ?_⟩
    simp only [fmStep21, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      decide_eq_true_eq] at ha
    rcases ha with ⟨s, ⟨hs, hs0⟩, rfl⟩ | ⟨p, ⟨hp, hp_pos⟩, q, ⟨hq, hq_neg⟩, rfl⟩
    · have := hL s hs; rw [hs0, Int.cast_zero, zero_mul, add_zero] at this; exact this
    · have hp_ineq := hL p hp
      have hq_ineq := hL q hq
      have hpR : (0 : ℝ) < (p.2 : ℝ) := Int.cast_pos.mpr hp_pos
      have hqR : (q.2 : ℝ) < 0 := Int.cast_lt_zero.mpr hq_neg
      have hcomb : (-q.2 : ℝ) * ((p.1 : ℝ) * α + (p.2 : ℝ) * β) +
          (p.2 : ℝ) * ((q.1 : ℝ) * α + (q.2 : ℝ) * β) > 0 := by nlinarith
      push_cast; linarith
  · rintro ⟨α, h1⟩
    let pos := L.filter (fun t => decide (0 < t.2))
    let neg := L.filter (fun t => decide (t.2 < 0))
    let lo : List ℝ := pos.map (fun p => -((p.1 : ℝ) * α) / (p.2 : ℝ))
    let hi : List ℝ := neg.map (fun q => -((q.1 : ℝ) * α) / (q.2 : ℝ))
    have hsep : ∀ x ∈ lo, ∀ y ∈ hi, x < y := by
      intro x hx y hy
      simp only [lo, hi, pos, neg, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx hy
      rcases hx with ⟨p, ⟨hp, hp_pos⟩, rfl⟩
      rcases hy with ⟨q, ⟨hq, hq_neg⟩, rfl⟩
      have hmem : p.2 * q.1 - q.2 * p.1 ∈ fmStep21 L := by
        simp only [fmStep21, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        right; exact ⟨p, ⟨hp, hp_pos⟩, q, ⟨hq, hq_neg⟩, rfl⟩
      have hineq := h1 _ hmem
      push_cast at hineq
      have hpR : (0 : ℝ) < (p.2 : ℝ) := Int.cast_pos.mpr hp_pos
      have hqR : (0 : ℝ) < -(q.2 : ℝ) := by have : (q.2 : ℝ) < 0 := Int.cast_lt_zero.mpr hq_neg; linarith
      have hq_eq : -((q.1 : ℝ) * α) / (q.2 : ℝ) = ((q.1 : ℝ) * α) / (-(q.2 : ℝ)) := by
        field_simp [hqR.ne', (show (q.2 : ℝ) ≠ 0 by linarith)]
      rw [hq_eq, div_lt_div_iff₀ hpR hqR]
      linarith
    obtain ⟨β, hβ_lo, hβ_hi⟩ := exists_between_lists lo hi hsep
    refine ⟨α, β, fun t ht => ?_⟩
    rcases lt_trichotomy t.2 0 with ht_neg | ht_zero | ht_pos
    · have hy : -((t.1 : ℝ) * α) / (t.2 : ℝ) ∈ hi := by
        simp only [hi, neg, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨t, ⟨ht, ht_neg⟩, rfl⟩
      have hlt := hβ_hi _ hy
      have htR : (0 : ℝ) < -(t.2 : ℝ) := by have : (t.2 : ℝ) < 0 := Int.cast_lt_zero.mpr ht_neg; linarith
      have heq : -((t.1 : ℝ) * α) / (t.2 : ℝ) = ((t.1 : ℝ) * α) / (-(t.2 : ℝ)) := by
        field_simp [htR.ne', (show (t.2 : ℝ) ≠ 0 by linarith)]
      rw [heq, lt_div_iff₀ htR] at hlt
      linarith
    · have hmem : t.1 ∈ fmStep21 L := by
        simp only [fmStep21, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
        left; exact ⟨t, ⟨ht, ht_zero⟩, rfl⟩
      have := h1 _ hmem
      rw [ht_zero, Int.cast_zero, zero_mul, add_zero]
      exact this
    · have hx : -((t.1 : ℝ) * α) / (t.2 : ℝ) ∈ lo := by
        simp only [lo, pos, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨t, ⟨ht, ht_pos⟩, rfl⟩
      have hlt := hβ_lo _ hx
      have htR : (0 : ℝ) < (t.2 : ℝ) := Int.cast_pos.mpr ht_pos
      rw [div_lt_iff₀ htR] at hlt
      linarith

private lemma fmDec1_eq_true_iff (L : List ℤ) : fmDec1 L = true ↔ Sat1 L := by
  simp only [fmDec1, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, Sat1]
  constructor
  · rintro (hpos | hneg)
    · exact ⟨1, fun a ha => by have := Int.cast_pos (R := ℝ).mpr (hpos a ha); linarith⟩
    · exact ⟨-1, fun a ha => by have := Int.cast_lt_zero (R := ℝ).mpr (hneg a ha); linarith⟩
  · rintro ⟨α, hα⟩
    rcases lt_trichotomy α 0 with hlt | rfl | hgt
    · right; intro a ha; have := hα a ha
      have : (a : ℝ) < 0 := by nlinarith
      exact_mod_cast this
    · left; intro a ha; have := hα a ha; linarith
    · left; intro a ha; have := hα a ha
      have : (0 : ℝ) < (a : ℝ) := by nlinarith
      exact_mod_cast this

private lemma fmDec3_eq_true_iff (L : List (ℤ × ℤ × ℤ)) : fmDec3 L = true ↔ Sat3 L := by
  rw [fmDec3, fmDec1_eq_true_iff, ← sat2_iff_sat1, ← sat3_iff_sat2]

-- ============================================================================
-- Section 5: Bounded simple-path enumeration and Primrec computability
-- ============================================================================

private def natToDir : ℕ → Dir
  | 0 => .e | 1 => .ne | 2 => .nw
  | 3 => .w | 4 => .sw | _ => .se

private def dirToNat : Dir → ℕ
  | .e => 0 | .ne => 1 | .nw => 2
  | .w => 3 | .sw => 4 | .se => 5

private lemma natToDir_dirToNat (d : Dir) : natToDir (dirToNat d) = d := by
  cases d <;> rfl

private lemma dirToNat_lt6 (d : Dir) : dirToNat d < 6 := by
  cases d <;> decide

private def stepN (d : ℕ) : Grid := step (natToDir d)
private def nextN (c : Grid) (d : ℕ) : Grid := next c (natToDir d)
private def mirrorN (c : Grid) (d : ℕ) (p : Grid) : Grid := mirror c (natToDir d) p
private def applyMirrorN (c : Grid) (d : ℕ) (g : Element) : Element := applyMirror c (natToDir d) g
private def gateLN (c : Grid) (d : ℕ) : Grid := gateL c (natToDir d)
private def gateRN (c : Grid) (d : ℕ) : Grid := gateR c (natToDir d)

-- State of a simple path: (curCell, curElement, visitedCells, gateIneqs)
private abbrev PathState := Grid × Element × List Grid × List (ℤ × ℤ × ℤ)

private def stepState (B : ℕ) (st : PathState) (d : ℕ) : List PathState :=
  let c := st.1
  let g := st.2.1
  let vis := st.2.2.1
  let ineqs := st.2.2.2
  let c' := nextN c d
  if inBox B c' && !(vis.contains c') then
    let A := gateLN c d
    let R := gateRN c d
    [(c', applyMirrorN c d g, c' :: vis, (A.1, A.2, 1) :: (-R.1, -R.2, -1) :: ineqs)]
  else []

private def expandLayer (B : ℕ) (layer : List PathState) : List PathState :=
  layer.flatMap (fun st => ([0, 1, 2, 3, 4, 5] : List ℕ).flatMap (fun d => stepState B st d))

private def initState : PathState := ((0, 0), ident, [(0, 0)], [])

private def collectStates (B : ℕ) : ℕ → List PathState × List PathState
  | 0 => ([], [initState])
  | n + 1 =>
    let prev := collectStates B n
    let nxt := expandLayer B prev.2
    (nxt ++ prev.1, nxt)

private def decideElement (w : Element) : Bool :=
  decide (w = ident) ||
    let B := boxBound w.1
    let res := (collectStates B ((2 * B + 1) ^ 2)).1
    res.any (fun st => decide (st.2.1 = w) && fmDec3 st.2.2.2)

private lemma collectStates_sound (B : ℕ) (n : ℕ) :
    (∀ st ∈ (collectStates B n).2,
      ∃ ds : List Dir, ds.length = n ∧
        st.1 = endCell (0, 0) ds ∧
        st.2.1 = transport (0, 0) ident ds ∧
        st.2.2.1 = (cells (0, 0) ds).reverse ∧
        (∀ t, t ∈ st.2.2.2 ↔ t ∈ gateIneqs (0, 0) ds)) ∧
    (∀ st ∈ (collectStates B n).1,
      ∃ ds : List Dir, ds ≠ [] ∧
        st.2.1 = transport (0, 0) ident ds ∧
        (∀ t, t ∈ st.2.2.2 ↔ t ∈ gateIneqs (0, 0) ds)) := by
  induction n with
  | zero =>
    constructor
    · intro st hst
      simp only [collectStates, List.mem_singleton] at hst
      subst hst
      exact ⟨[], rfl, rfl, rfl, rfl, fun t => by simp [initState, gateIneqs]⟩
    · intro st hst; simp [collectStates] at hst
  | succ n ih =>
    have hlayer : ∀ st ∈ expandLayer B (collectStates B n).2,
        ∃ ds : List Dir, ds.length = n + 1 ∧
          st.1 = endCell (0, 0) ds ∧
          st.2.1 = transport (0, 0) ident ds ∧
          st.2.2.1 = (cells (0, 0) ds).reverse ∧
          (∀ t, t ∈ st.2.2.2 ↔ t ∈ gateIneqs (0, 0) ds) := by
      intro st hst
      simp only [expandLayer, List.mem_flatMap] at hst
      rcases hst with ⟨st₀, hst₀, d, _, hstep⟩
      obtain ⟨ds₀, hlen₀, hc₀, hg₀, hvis₀, hineq₀⟩ := ih.1 st₀ hst₀
      simp only [stepState] at hstep
      split_ifs at hstep with _
      · simp only [List.mem_singleton] at hstep
        let d' := natToDir d
        have hend : endCell (0, 0) (ds₀ ++ [d']) = next (endCell (0, 0) ds₀) d' := by
          clear hstep hst₀ ih hlen₀ hc₀ hg₀ hvis₀ hineq₀
          generalize ((0, 0) : Grid) = c0
          induction ds₀ generalizing c0 with
          | nil => rfl
          | cons a l ihl => simp [endCell, ihl]
        have htr : transport (0, 0) ident (ds₀ ++ [d']) =
            applyMirror (endCell (0, 0) ds₀) d' (transport (0, 0) ident ds₀) := by
          clear hstep hst₀ ih hlen₀ hc₀ hg₀ hvis₀ hineq₀ hend
          generalize ((0, 0) : Grid) = c0; generalize ident = g0
          induction ds₀ generalizing c0 g0 with
          | nil => rfl
          | cons a l ihl => simp [transport, endCell, ihl]
        have hcells : cells (0, 0) (ds₀ ++ [d']) = cells (0, 0) ds₀ ++ [next (endCell (0, 0) ds₀) d'] := by
          clear hstep hst₀ ih hlen₀ hc₀ hg₀ hvis₀ hineq₀ hend htr
          generalize ((0, 0) : Grid) = c0
          induction ds₀ generalizing c0 with
          | nil => rfl
          | cons a l ihl => simp [cells, endCell, ihl]
        have hgq : gateIneqs (0, 0) (ds₀ ++ [d']) =
            gateIneqs (0, 0) ds₀ ++
              [((gateL (endCell (0, 0) ds₀) d').1, (gateL (endCell (0, 0) ds₀) d').2, 1),
               (-(gateR (endCell (0, 0) ds₀) d').1, -(gateR (endCell (0, 0) ds₀) d').2, -1)] := by
          clear hstep hst₀ ih hlen₀ hc₀ hg₀ hvis₀ hineq₀ hend htr hcells
          generalize ((0, 0) : Grid) = c0
          induction ds₀ generalizing c0 with
          | nil => rfl
          | cons a l ihl => simp [gateIneqs, endCell, ihl]
        refine ⟨ds₀ ++ [d'], by simp [hlen₀], by rw [hend, hstep, ← hc₀]; rfl,
          by rw [htr, hstep, ← hc₀, ← hg₀]; rfl,
          by rw [hcells, List.reverse_append, List.reverse_singleton, List.singleton_append,
            hstep, ← hc₀, ← hvis₀]; rfl,
          fun t => ?_⟩
        rw [hstep, hgq, ← hc₀]
        simp only [List.mem_cons, List.mem_append, hineq₀]
        change (t = ((gateL st₀.1 d').1, (gateL st₀.1 d').2, 1) ∨
          t = (-(gateR st₀.1 d').1, -(gateR st₀.1 d').2, -1) ∨ t ∈ gateIneqs (0, 0) ds₀) ↔ _
        tauto
      · simp at hstep
    refine ⟨hlayer, fun st hst => ?_⟩
    simp only [collectStates, List.mem_append] at hst
    rcases hst with hnew | hold
    · obtain ⟨ds, hlen, _, hg, _, hineq⟩ := hlayer st hnew
      exact ⟨ds, fun h0 => by simp [h0] at hlen, hg, hineq⟩
    · exact ih.2 st hold

private lemma collectStates_complete (B : ℕ) (ds : List Dir)
    (hnodup : (cells (0, 0) ds).Nodup) (hin : ∀ c ∈ cells (0, 0) ds, inBox B c = true) :
    ∃ st ∈ (collectStates B ds.length).2,
      st.1 = endCell (0, 0) ds ∧
      st.2.1 = transport (0, 0) ident ds ∧
      st.2.2.1 = (cells (0, 0) ds).reverse ∧
      (∀ t, t ∈ st.2.2.2 ↔ t ∈ gateIneqs (0, 0) ds) := by
  induction ds using List.reverseRecOn with
  | nil =>
    exact ⟨initState, by simp [collectStates], rfl, rfl, rfl, fun t => by simp [initState, gateIneqs]⟩
  | append_singleton ds₀ d ih =>
    have hcells : cells (0, 0) (ds₀ ++ [d]) = cells (0, 0) ds₀ ++ [next (endCell (0, 0) ds₀) d] := by
      clear hnodup hin ih
      generalize ((0, 0) : Grid) = c0
      induction ds₀ generalizing c0 with
      | nil => rfl
      | cons a l ihl => simp [cells, endCell, ihl]
    have hend : endCell (0, 0) (ds₀ ++ [d]) = next (endCell (0, 0) ds₀) d := by
      clear hnodup hin ih hcells
      generalize ((0, 0) : Grid) = c0
      induction ds₀ generalizing c0 with
      | nil => rfl
      | cons a l ihl => simp [endCell, ihl]
    have htr : transport (0, 0) ident (ds₀ ++ [d]) =
        applyMirror (endCell (0, 0) ds₀) d (transport (0, 0) ident ds₀) := by
      clear hnodup hin ih hcells hend
      generalize ((0, 0) : Grid) = c0; generalize ident = g0
      induction ds₀ generalizing c0 g0 with
      | nil => rfl
      | cons a l ihl => simp [transport, endCell, ihl]
    have hgq : gateIneqs (0, 0) (ds₀ ++ [d]) =
        gateIneqs (0, 0) ds₀ ++
          [((gateL (endCell (0, 0) ds₀) d).1, (gateL (endCell (0, 0) ds₀) d).2, 1),
           (-(gateR (endCell (0, 0) ds₀) d).1, -(gateR (endCell (0, 0) ds₀) d).2, -1)] := by
      clear hnodup hin ih hcells hend htr
      generalize ((0, 0) : Grid) = c0
      induction ds₀ generalizing c0 with
      | nil => rfl
      | cons a l ihl => simp [gateIneqs, endCell, ihl]
    rw [hcells, List.nodup_append] at hnodup
    have hin₀ : ∀ c ∈ cells (0, 0) ds₀, inBox B c = true := fun c hc =>
      hin c (by rw [hcells]; exact List.mem_append_left _ hc)
    obtain ⟨st₀, hst₀, hc₀, hg₀, hvis₀, hineq₀⟩ := ih hnodup.1 hin₀
    have hnot_vis : next (endCell (0, 0) ds₀) d ∉ st₀.2.2.1 := by
      rw [hvis₀, List.mem_reverse]
      intro hmem
      exact hnodup.2.2 _ hmem _ (List.mem_singleton_self _) rfl
    have hin_next : inBox B (next (endCell (0, 0) ds₀) d) = true :=
      hin _ (by rw [hcells]; simp)
    let st₁ : PathState :=
      (nextN st₀.1 (dirToNat d), applyMirrorN st₀.1 (dirToNat d) st₀.2.1,
        nextN st₀.1 (dirToNat d) :: st₀.2.2.1,
        ((gateLN st₀.1 (dirToNat d)).1, (gateLN st₀.1 (dirToNat d)).2, 1) ::
        (-(gateRN st₀.1 (dirToNat d)).1, -(gateRN st₀.1 (dirToNat d)).2, -1) :: st₀.2.2.2)
    have hmem_step : st₁ ∈ stepState B st₀ (dirToNat d) := by
      have hnot_c : st₀.2.2.1.contains (next (endCell (0, 0) ds₀) d) = false := by
        simp [hnot_vis]
      simp only [stepState, nextN, natToDir_dirToNat, hc₀, hin_next, hnot_c, Bool.not_false,
        Bool.and_self, ↓reduceIte]
      simp [st₁, nextN, applyMirrorN, gateLN, gateRN, natToDir_dirToNat, hc₀]
    have hmem_layer : st₁ ∈ (collectStates B (ds₀ ++ [d]).length).2 := by
      rw [List.length_append, List.length_singleton]
      simp only [collectStates, expandLayer, List.mem_flatMap]
      refine ⟨st₀, hst₀, dirToNat d, ?_, hmem_step⟩
      cases d <;> simp [dirToNat]
    refine ⟨st₁, hmem_layer, ?_, ?_, ?_, ?_⟩
    · simp only [st₁, nextN, natToDir_dirToNat, hc₀, hend]
    · simp only [st₁, applyMirrorN, natToDir_dirToNat, hc₀, hg₀, htr]
    · simp only [st₁, nextN, natToDir_dirToNat, hc₀, hvis₀, hcells,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    · intro t
      simp only [st₁, gateLN, gateRN, natToDir_dirToNat, hc₀, hgq,
        List.mem_cons, List.mem_append, hineq₀]
      tauto

private lemma collectStates_mono_fst (B : ℕ) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {st : PathState} (hst : st ∈ (collectStates B k).2) :
    st ∈ (collectStates B n).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [collectStates, List.mem_append]
    by_cases heq : k = n + 1
    · left; subst heq; exact hst
    · right; exact ih (by omega)

private lemma decideElement_correct (w : Element) :
    decideElement w = true ↔ Realized w := by
  simp only [decideElement, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro (rfl | ⟨st, hst, hgw, hfm⟩)
    · refine ⟨(0, 0), (0, 0), [], ?_, ?_, ?_, rfl⟩
      · intro d; cases d <;> simp [level, step]
      · intro d; cases d <;> simp [level, step, ident]
      · intro d; cases d <;> simp [level, step]
    · obtain ⟨ds, hds_ne, htr_eq, hineq_iff⟩ := (collectStates_sound (boxBound w.1) _).2 st hst
      have hsat_st : Sat3 st.2.2.2 := (fmDec3_eq_true_iff _).mp hfm
      have hsat_ds : Sat3 (gateIneqs (0, 0) ds) := by
        rcases hsat_st with ⟨α, β, γ, h⟩
        exact ⟨α, β, γ, fun t ht => h t ((hineq_iff t).mpr ht)⟩
      obtain ⟨p, q, hp, hq, htrace⟩ := sat3_imp_trace hds_ne hsat_ds
      have hw1 : w.1 = endCell (0, 0) ds := by
        rw [← hgw, htr_eq]
        exact transport_fst (0, 0) ident ds rfl
      refine ⟨p, q, ds, hp, hw1 ▸ hq, htrace, htr_eq.symm.trans hgw⟩
  · rintro ⟨p, q, ds, hp, hq, htrace, htr_eq⟩
    cases ds with
    | nil =>
      left; simp [transport] at htr_eq; exact htr_eq.symm
    | cons d₀ ds' =>
      right
      let ds := d₀ :: ds'
      have hnodup := trace_cells_nodup' le_rfl (by norm_num) htrace
      have hin := trace_cells_inBox hp hq htrace
      have hlen_cells : (cells (0, 0) ds).length ≤ (2 * boxBound w.1 + 1) ^ 2 :=
        nodup_inBox_length_le (boxBound w.1) (cells (0, 0) ds) hnodup hin
      have hcells_len : (cells (0, 0) ds).length = ds.length + 1 := by
        clear hnodup hin hlen_cells htrace htr_eq hp hq
        generalize ((0, 0) : Grid) = c0
        induction ds generalizing c0 with
        | nil => rfl
        | cons a l ihl => simp [cells, ihl]
      have hds_le : ds.length ≤ (2 * boxBound w.1 + 1) ^ 2 := by omega
      have hds_ge1 : 1 ≤ ds.length := by simp [ds]
      obtain ⟨st, hst, _, hst_g, _, hineq_iff⟩ := collectStates_complete (boxBound w.1) ds hnodup hin
      have hst_in : st ∈ (collectStates (boxBound w.1) ((2 * boxBound w.1 + 1) ^ 2)).1 :=
        collectStates_mono_fst (boxBound w.1) hds_ge1 hds_le hst
      have hsat_ds : Sat3 (gateIneqs (0, 0) ds) :=
        ⟨-(q.2 - p.2), q.1 - p.1, -(-(q.2 - p.2) * p.1 + (q.1 - p.1) * p.2), trace_imp_sat3 htrace⟩
      have hsat_st : Sat3 st.2.2.2 := by
        rcases hsat_ds with ⟨α, β, γ, h⟩
        exact ⟨α, β, γ, fun t ht => h t ((hineq_iff t).mp ht)⟩
      exact ⟨st, hst_in, hst_g.trans htr_eq, (fmDec3_eq_true_iff _).mpr hsat_st⟩

-- ============================================================================
-- Section 6: Primrec proof of decideElement → Computable test
-- ============================================================================

private local instance : Primcodable ℤ where
  toEncodable := Int.encodable
  prim := Nat.Primrec.succ.of_eq fun n => by
    have h : Encodable.decode (α := ℤ) n = some (Equiv.intEquivNat.symm n) := rfl
    rw [h]
    change n + 1 = Equiv.intEquivNat (Equiv.intEquivNat.symm n) + 1
    rw [Equiv.apply_symm_apply]

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Nat.bit false n = 2 * n
  rw [Nat.bit_val]
  simp

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Nat.bit true n = 2 * n + 1
  rw [Nat.bit_val]
  simp

private lemma primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) :=
  Primrec.encode_iff.mp (Primrec.nat_double.of_eq fun n => (encode_int_ofNat n).symm)

private lemma primrec_int_negSucc : Primrec (Int.negSucc : ℕ → ℤ) :=
  Primrec.encode_iff.mp (Primrec.nat_double_succ.of_eq fun n => (encode_int_negSucc n).symm)

private lemma primrec_int_cases {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℤ} {g h : α → ℕ → σ} (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec fun a => match f a with | Int.ofNat n => g a n | Int.negSucc n => h a n := by
  have henc : Primrec (fun a => Encodable.encode (f a)) := Primrec.encode.comp hf
  have h1 : Primrec fun a =>
      cond (Nat.bodd (Encodable.encode (f a)))
        (h a (Nat.div2 (Encodable.encode (f a))))
        (g a (Nat.div2 (Encodable.encode (f a)))) :=
    Primrec.cond (Primrec.nat_bodd.comp henc)
      (hh.comp Primrec.id (Primrec.nat_div2.comp henc))
      (hg.comp Primrec.id (Primrec.nat_div2.comp henc))
  refine h1.of_eq fun a => ?_
  cases hfa : f a with
  | ofNat n =>
    rw [encode_int_ofNat]
    have hb : Nat.bodd (2 * n) = false := by simp [Nat.bodd_mul]
    have hd : Nat.div2 (2 * n) = n := by rw [Nat.div2_val]; omega
    simp [hb, hd]
  | negSucc n =>
    rw [encode_int_negSucc]
    have hb : Nat.bodd (2 * n + 1) = true := by simp [Nat.bodd_mul]
    have hd : Nat.div2 (2 * n + 1) = n := by rw [Nat.div2_val]; omega
    rw [hb, hd]; rfl

private lemma primrec_int_natAbs : Primrec Int.natAbs := by
  refine (primrec_int_cases Primrec.id Primrec₂.right (Primrec.succ.comp Primrec.snd).to₂).of_eq fun z => ?_
  cases z <;> rfl

private lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  refine (primrec_int_cases Primrec.id
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const (0 : ℤ))
      (primrec_int_negSucc.comp (Primrec.pred.comp Primrec.snd))).to₂
    (primrec_int_ofNat.comp (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m => rfl
  | negSucc n => rfl

private lemma primrec_int_subNatNat : Primrec₂ (Int.subNatNat : ℕ → ℕ → ℤ) := by
  refine (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (primrec_int_negSucc.comp (Primrec.pred.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))).to₂.of_eq ?_
  intro m n
  by_cases h : n ≤ m
  · simp [h, Int.subNatNat, Nat.sub_eq_zero_of_le h]
  · simp only [h, ↓reduceIte, Int.subNatNat]
    have hpos : 0 < n - m := by omega
    cases hd : n - m with
    | zero => omega
    | succ k => simp

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_int_cases Primrec.fst
    (primrec_int_cases (Primrec.snd.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
      (primrec_int_subNatNat.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)).to₂).to₂
    (primrec_int_cases (Primrec.snd.comp Primrec.fst)
      (primrec_int_subNatNat.comp Primrec.snd (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).to₂
      (primrec_int_negSucc.comp (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂).to₂.of_eq ?_
  intro a b
  cases a <;> cases b <;> rfl

private lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).to₂.of_eq fun _ _ => rfl

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 : Primrec (fun q : ℤ × ℤ =>
      let p := Int.ofNat (q.1.natAbs * q.2.natAbs)
      cond (Bool.xor (Nat.bodd (Encodable.encode q.1)) (Nat.bodd (Encodable.encode q.2))) (-p) p) := by
    let p_fn : ℤ × ℤ → ℤ := fun q => Int.ofNat (q.1.natAbs * q.2.natAbs)
    have hp : Primrec p_fn :=
      primrec_int_ofNat.comp (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst) (primrec_int_natAbs.comp Primrec.snd))
    have hxor : Primrec (fun q : ℤ × ℤ => Bool.xor (Nat.bodd (Encodable.encode q.1)) (Nat.bodd (Encodable.encode q.2))) := by
      have ha : Primrec (fun q : ℤ × ℤ => Nat.bodd (Encodable.encode q.1)) :=
        Primrec.nat_bodd.comp (Primrec.encode.comp Primrec.fst)
      have hb : Primrec (fun q : ℤ × ℤ => Nat.bodd (Encodable.encode q.2)) :=
        Primrec.nat_bodd.comp (Primrec.encode.comp Primrec.snd)
      exact (Primrec.cond ha (Primrec.not.comp hb) hb).of_eq fun q => by
        cases Nat.bodd (Encodable.encode q.1) <;> cases Nat.bodd (Encodable.encode q.2) <;> rfl
    exact Primrec.cond hxor (primrec_int_neg.comp hp) hp
  refine h1.to₂.of_eq ?_
  intro a b
  cases a with
  | ofNat m =>
    have ha : Nat.bodd (Encodable.encode (Int.ofNat m)) = false := by
      rw [encode_int_ofNat]; simp [Nat.bodd_mul]
    cases b with
    | ofNat n =>
      have hb : Nat.bodd (Encodable.encode (Int.ofNat n)) = false := by
        rw [encode_int_ofNat]; simp [Nat.bodd_mul]
      dsimp only
      rw [ha, hb]; simp
    | negSucc n =>
      have hb : Nat.bodd (Encodable.encode (Int.negSucc n)) = true := by
        rw [encode_int_negSucc]; simp [Nat.bodd_mul]
      dsimp only
      rw [ha, hb]
      simp only [Bool.false_xor, cond_true, Int.natAbs_negSucc]
      change -(↑(m * (n + 1)) : ℤ) = (m : ℤ) * (-(n + 1 : ℤ))
      push_cast; ring
  | negSucc m =>
    have ha : Nat.bodd (Encodable.encode (Int.negSucc m)) = true := by
      rw [encode_int_negSucc]; simp [Nat.bodd_mul]
    cases b with
    | ofNat n =>
      have hb : Nat.bodd (Encodable.encode (Int.ofNat n)) = false := by
        rw [encode_int_ofNat]; simp [Nat.bodd_mul]
      dsimp only
      rw [ha, hb]
      simp only [Bool.true_xor, Bool.not_false, cond_true, Int.natAbs_negSucc]
      change -(↑((m + 1) * n) : ℤ) = (-(m + 1 : ℤ)) * (n : ℤ)
      push_cast; ring
    | negSucc n =>
      have hb : Nat.bodd (Encodable.encode (Int.negSucc n)) = true := by
        rw [encode_int_negSucc]; simp [Nat.bodd_mul]
      dsimp only
      rw [ha, hb]
      simp only [Bool.true_xor, Bool.not_true, cond_false, Int.natAbs_negSucc]
      change (↑((m + 1) * (n + 1)) : ℤ) = (-(m + 1 : ℤ)) * (-(n + 1 : ℤ))
      push_cast; ring

private lemma primrec_int_lt_zero : Primrec (fun z : ℤ => decide (z < 0)) := by
  refine (Primrec.nat_bodd.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat]; simp [Nat.bodd_mul]
  | negSucc n =>
    rw [encode_int_negSucc]; simp [Nat.bodd_mul]

private lemma primrec_int_zero_lt : Primrec (fun z : ℤ => decide (0 < z)) :=
  (primrec_int_lt_zero.comp primrec_int_neg).of_eq fun z => by
    by_cases h : 0 < z <;> simp [h]

private lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const [])
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons, List.filter_cons]
    cases p a x <;> simp [ih]

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x l ih => simp [List.foldr_cons, ih]

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x l ih => simp [List.foldr_cons, ih]

private lemma primrec_fmDec3 : Primrec fmDec3 := by
  have hstep32 : Primrec fmStep32 := by
    have hzero : Primrec (fun L : List (ℤ × ℤ × ℤ) =>
        (L.filter (fun t => decide (t.2.2 = 0))).map (fun t => (t.1, t.2.1))) :=
      Primrec.list_map
        (primrec_list_filter Primrec.id
          ((Primrec.beq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const (0 : ℤ))).to₂.of_eq
            fun (_ : List (ℤ × ℤ × ℤ)) (t : ℤ × ℤ × ℤ) => by apply Bool.eq_iff_iff.mpr; simp))
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to₂
    have hpos : Primrec (fun L : List (ℤ × ℤ × ℤ) => L.filter (fun t => decide (0 < t.2.2))) :=
      primrec_list_filter Primrec.id (primrec_int_zero_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
    have hneg : Primrec (fun L : List (ℤ × ℤ × ℤ) => L.filter (fun t => decide (t.2.2 < 0))) :=
      primrec_list_filter Primrec.id (primrec_int_lt_zero.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
    have hpairs : Primrec (fun L : List (ℤ × ℤ × ℤ) =>
        (L.filter (fun t => decide (0 < t.2.2))).flatMap fun p =>
          (L.filter (fun t => decide (t.2.2 < 0))).map fun q =>
            (p.2.2 * q.1 - q.2.2 * p.1, p.2.2 * q.2.1 - q.2.2 * p.2.1)) := by
      refine Primrec.list_flatMap hpos ?_
      refine Primrec.list_map (hneg.comp Primrec.fst) ?_
      let getP : ((List (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) × (ℤ × ℤ × ℤ)) → (ℤ × ℤ × ℤ) := fun x => x.1.2
      let getQ : ((List (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) × (ℤ × ℤ × ℤ)) → (ℤ × ℤ × ℤ) := fun x => x.2
      have hP : Primrec getP := Primrec.snd.comp Primrec.fst
      have hQ : Primrec getQ := Primrec.snd
      exact (Primrec.pair
        (primrec_int_sub.comp
          (primrec_int_mul.comp (Primrec.snd.comp (Primrec.snd.comp hP)) (Primrec.fst.comp hQ))
          (primrec_int_mul.comp (Primrec.snd.comp (Primrec.snd.comp hQ)) (Primrec.fst.comp hP)))
        (primrec_int_sub.comp
          (primrec_int_mul.comp (Primrec.snd.comp (Primrec.snd.comp hP)) (Primrec.fst.comp (Primrec.snd.comp hQ)))
          (primrec_int_mul.comp (Primrec.snd.comp (Primrec.snd.comp hQ)) (Primrec.fst.comp (Primrec.snd.comp hP))))).to₂
    exact Primrec.list_append.comp hzero hpairs
  have hstep21 : Primrec fmStep21 := by
    have hzero : Primrec (fun L : List (ℤ × ℤ) =>
        (L.filter (fun t => decide (t.2 = 0))).map (fun t => t.1)) :=
      Primrec.list_map
        (primrec_list_filter Primrec.id
          ((Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ))).to₂.of_eq
            fun (_ : List (ℤ × ℤ)) (t : ℤ × ℤ) => by apply Bool.eq_iff_iff.mpr; simp))
        (Primrec.fst.comp Primrec.snd).to₂
    have hpos : Primrec (fun L : List (ℤ × ℤ) => L.filter (fun t => decide (0 < t.2))) :=
      primrec_list_filter Primrec.id (primrec_int_zero_lt.comp (Primrec.snd.comp Primrec.snd)).to₂
    have hneg : Primrec (fun L : List (ℤ × ℤ) => L.filter (fun t => decide (t.2 < 0))) :=
      primrec_list_filter Primrec.id (primrec_int_lt_zero.comp (Primrec.snd.comp Primrec.snd)).to₂
    have hpairs : Primrec (fun L : List (ℤ × ℤ) =>
        (L.filter (fun t => decide (0 < t.2))).flatMap fun p =>
          (L.filter (fun t => decide (t.2 < 0))).map fun q => p.2 * q.1 - q.2 * p.1) := by
      refine Primrec.list_flatMap hpos ?_
      refine Primrec.list_map (hneg.comp Primrec.fst) ?_
      have hP : Primrec (fun x : (List (ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) => x.1.2) := Primrec.snd.comp Primrec.fst
      have hQ : Primrec (fun x : (List (ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) => x.2) := Primrec.snd
      exact (primrec_int_sub.comp
        (primrec_int_mul.comp (Primrec.snd.comp hP) (Primrec.fst.comp hQ))
        (primrec_int_mul.comp (Primrec.snd.comp hQ) (Primrec.fst.comp hP))).to₂
    exact Primrec.list_append.comp hzero hpairs
  have hdec1 : Primrec fmDec1 :=
    Primrec.or.comp
      (primrec_list_all Primrec.id (primrec_int_zero_lt.comp Primrec.snd).to₂)
      (primrec_list_all Primrec.id (primrec_int_lt_zero.comp Primrec.snd).to₂)
  exact hdec1.comp (hstep21.comp hstep32)

private lemma primrec_dirTable {α : Type*} [Primcodable α] (f : ℕ → α)
    (hconst : ∀ d ≥ 5, f d = f 5) : Primrec f := by
  have h : Primrec (fun d : ℕ =>
      if d = 0 then f 0 else if d = 1 then f 1 else if d = 2 then f 2
      else if d = 3 then f 3 else if d = 4 then f 4 else f 5) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (f 0)) <|
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const (f 1)) <|
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const (f 2)) <|
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3)) (Primrec.const (f 3)) <|
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4)) (Primrec.const (f 4)) <|
    Primrec.const (f 5)
  refine h.of_eq fun d => ?_
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | d + 5 => simp [hconst (d + 5) (by omega)]

private lemma primrec_nat_le_bool : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) (Primrec.const true) (Primrec.const false)).to₂.of_eq
    fun a b => by by_cases h : a ≤ b <;> simp [h]

private lemma primrec_inBox : Primrec₂ inBox :=
  (Primrec.and.comp
    (primrec_nat_le_bool.comp (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
    (primrec_nat_le_bool.comp (primrec_int_natAbs.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)).to₂

private lemma primrec_grid_beq : Primrec₂ (fun a b : Grid => a == b) := by
  have h : Primrec (fun p : Grid × Grid => (p.1.1 == p.2.1) && (p.1.2 == p.2.2)) :=
    Primrec.and.comp
      (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact h.to₂.of_eq fun a b => by apply Bool.eq_iff_iff.mpr; simp [Prod.ext_iff]

private lemma primrec_elem_beq : Primrec₂ (fun a b : Element => decide (a = b)) := by
  have p1 : Primrec (fun e : Element => e.1) := Primrec.fst
  have p2 : Primrec (fun e : Element => e.2.1) := Primrec.fst.comp Primrec.snd
  have p3 : Primrec (fun e : Element => e.2.2) := Primrec.snd.comp Primrec.snd
  have h1 : Primrec (fun q : Element × Element => q.1.1 == q.2.1) :=
    primrec_grid_beq.comp (p1.comp Primrec.fst) (p1.comp Primrec.snd)
  have h2 : Primrec (fun q : Element × Element => q.1.2.1 == q.2.2.1) :=
    primrec_grid_beq.comp (p2.comp Primrec.fst) (p2.comp Primrec.snd)
  have h3 : Primrec (fun q : Element × Element => q.1.2.2 == q.2.2.2) :=
    primrec_grid_beq.comp (p3.comp Primrec.fst) (p3.comp Primrec.snd)
  exact (Primrec.and.comp h1 (Primrec.and.comp h2 h3)).to₂.of_eq fun a b => by
    apply Bool.eq_iff_iff.mpr; simp [Prod.ext_iff]

private lemma primrec_stepN : Primrec stepN := primrec_dirTable stepN (fun d hd => by
  simp only [stepN, natToDir]; cases d with | zero => omega | succ d =>
  cases d with | zero => omega | succ d =>
  cases d with | zero => omega | succ d =>
  cases d with | zero => omega | succ d =>
  cases d with | zero => omega | succ _ => rfl)

private lemma primrec_nextN : Primrec₂ nextN :=
  (Primrec.pair
    (primrec_int_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (primrec_stepN.comp Primrec.snd)))
    (primrec_int_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp (primrec_stepN.comp Primrec.snd)))).to₂

private lemma primrec_mirrorN : Primrec (fun x : (Grid × ℕ) × Grid => mirrorN x.1.1 x.1.2 x.2) := by
  have hc : Primrec (fun x : (Grid × ℕ) × Grid => x.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun x : (Grid × ℕ) × Grid => x.1.2) := Primrec.snd.comp Primrec.fst
  have hp : Primrec (fun x : (Grid × ℕ) × Grid => x.2) := Primrec.snd
  have hu1 : Primrec (fun x : (Grid × ℕ) × Grid => (stepN x.1.2).1) := Primrec.fst.comp (primrec_stepN.comp hd)
  have hu2 : Primrec (fun x : (Grid × ℕ) × Grid => (stepN x.1.2).2) := Primrec.snd.comp (primrec_stepN.comp hd)
  have hdx : Primrec (fun x : (Grid × ℕ) × Grid => x.2.1 - x.1.1.1) :=
    primrec_int_sub.comp (Primrec.fst.comp hp) (Primrec.fst.comp hc)
  have hdy : Primrec (fun x : (Grid × ℕ) × Grid => x.2.2 - x.1.1.2) :=
    primrec_int_sub.comp (Primrec.snd.comp hp) (Primrec.snd.comp hc)
  have hc1 : Primrec (fun x : (Grid × ℕ) × Grid => 2 * (stepN x.1.2).1 + (stepN x.1.2).2) :=
    primrec_int_add.comp (primrec_int_mul.comp (Primrec.const 2) hu1) hu2
  have hc2 : Primrec (fun x : (Grid × ℕ) × Grid => (stepN x.1.2).1 + 2 * (stepN x.1.2).2) :=
    primrec_int_add.comp hu1 (primrec_int_mul.comp (Primrec.const 2) hu2)
  have hk : Primrec (fun x : (Grid × ℕ) × Grid =>
      1 - ((2 * (stepN x.1.2).1 + (stepN x.1.2).2) * (x.2.1 - x.1.1.1) +
        ((stepN x.1.2).1 + 2 * (stepN x.1.2).2) * (x.2.2 - x.1.1.2))) :=
    primrec_int_sub.comp (Primrec.const 1)
      (primrec_int_add.comp (primrec_int_mul.comp hc1 hdx) (primrec_int_mul.comp hc2 hdy))
  exact Primrec.pair
    (primrec_int_add.comp (Primrec.fst.comp hp) (primrec_int_mul.comp hk hu1))
    (primrec_int_add.comp (Primrec.snd.comp hp) (primrec_int_mul.comp hk hu2))

private lemma primrec_applyMirrorN : Primrec (fun x : (Grid × ℕ) × Element => applyMirrorN x.1.1 x.1.2 x.2) :=
  Primrec.pair
    (primrec_mirrorN.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
    (Primrec.pair
      (primrec_mirrorN.comp (Primrec.pair Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (primrec_mirrorN.comp (Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

private lemma primrec_gateLN : Primrec₂ gateLN := by
  have hgateL0N : Primrec (fun d => gateL0 (natToDir d)) := primrec_dirTable _ (fun d hd => by
    cases d with | zero => omega | succ d =>
    cases d with | zero => omega | succ d =>
    cases d with | zero => omega | succ d =>
    cases d with | zero => omega | succ d =>
    cases d with | zero => omega | succ _ => rfl)
  exact (Primrec.pair
    (primrec_int_add.comp (primrec_int_mul.comp (Primrec.const 6) (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (hgateL0N.comp Primrec.snd)))
    (primrec_int_add.comp (primrec_int_mul.comp (Primrec.const 6) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (hgateL0N.comp Primrec.snd)))).to₂

private lemma primrec_gateRN : Primrec₂ gateRN := by
  have hgateR0N : Primrec (fun d => gateR0 (natToDir d)) := primrec_dirTable _ (fun d hd => by
    cases d with | zero => omega | succ d =>
    cases d with | zero => omega | succ d =>
    cases d with | zero => omega | succ d =>
    cases d with | zero => omega | succ d =>
    cases d with | zero => omega | succ _ => rfl)
  exact (Primrec.pair
    (primrec_int_add.comp (primrec_int_mul.comp (Primrec.const 6) (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (hgateR0N.comp Primrec.snd)))
    (primrec_int_add.comp (primrec_int_mul.comp (Primrec.const 6) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (hgateR0N.comp Primrec.snd)))).to₂

private lemma primrec_stepState_cond : Primrec (fun x : (ℕ × PathState) × ℕ =>
    inBox x.1.1 (nextN x.1.2.1 x.2) && !(x.1.2.2.2.1.contains (nextN x.1.2.1 x.2))) := by
  have hB : Primrec (fun x : (ℕ × PathState) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have hst : Primrec (fun x : (ℕ × PathState) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hd : Primrec (fun x : (ℕ × PathState) × ℕ => x.2) := Primrec.snd
  have hc : Primrec (fun x : (ℕ × PathState) × ℕ => x.1.2.1) := Primrec.fst.comp hst
  have hvis : Primrec (fun x : (ℕ × PathState) × ℕ => x.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hst))
  have hc' : Primrec (fun x : (ℕ × PathState) × ℕ => nextN x.1.2.1 x.2) := primrec_nextN.comp hc hd
  have hcontains : Primrec (fun x : (ℕ × PathState) × ℕ => x.1.2.2.2.1.contains (nextN x.1.2.1 x.2)) :=
    (primrec_list_any hvis (primrec_grid_beq.comp Primrec.snd (hc'.comp Primrec.fst)).to₂).of_eq fun x => by
      apply Bool.eq_iff_iff.mpr; simp
  exact Primrec.and.comp (primrec_inBox.comp hB hc') (Primrec.not.comp hcontains)

private lemma primrec_stepState_c' : Primrec (fun x : (ℕ × PathState) × ℕ => nextN x.1.2.1 x.2) :=
  primrec_nextN.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

private lemma primrec_stepState_cd : Primrec (fun x : (ℕ × PathState) × ℕ => (x.1.2.1, x.2)) :=
  Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

private lemma primrec_stepState_g : Primrec (fun x : (ℕ × PathState) × ℕ => x.1.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))

private lemma primrec_stepState_g' : Primrec (fun x : (ℕ × PathState) × ℕ => applyMirrorN x.1.2.1 x.2 x.1.2.2.1) :=
  (primrec_applyMirrorN.to₂.comp primrec_stepState_cd primrec_stepState_g).of_eq fun _ => rfl

private lemma primrec_stepState_vis' : Primrec (fun x : (ℕ × PathState) × ℕ => nextN x.1.2.1 x.2 :: x.1.2.2.2.1) :=
  Primrec.list_cons.comp primrec_stepState_c'
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))

private lemma primrec_stepState_ineqs' : Primrec (fun x : (ℕ × PathState) × ℕ =>
    ((gateLN x.1.2.1 x.2).1, (gateLN x.1.2.1 x.2).2, (1 : ℤ)) ::
    (-(gateRN x.1.2.1 x.2).1, -(gateRN x.1.2.1 x.2).2, (-1 : ℤ)) :: x.1.2.2.2.2) := by
  have hc : Primrec (fun x : (ℕ × PathState) × ℕ => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hineqs : Primrec (fun x : (ℕ × PathState) × ℕ => x.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hA : Primrec (fun x : (ℕ × PathState) × ℕ => gateLN x.1.2.1 x.2) := primrec_gateLN.comp hc Primrec.snd
  have hR : Primrec (fun x : (ℕ × PathState) × ℕ => gateRN x.1.2.1 x.2) := primrec_gateRN.comp hc Primrec.snd
  have hpair1 : Primrec (fun x : (ℕ × PathState) × ℕ =>
      ((gateLN x.1.2.1 x.2).1, (gateLN x.1.2.1 x.2).2, (1 : ℤ))) :=
    Primrec.pair (Primrec.fst.comp hA) (Primrec.pair (Primrec.snd.comp hA) (Primrec.const 1))
  have hpair2 : Primrec (fun x : (ℕ × PathState) × ℕ =>
      (-(gateRN x.1.2.1 x.2).1, -(gateRN x.1.2.1 x.2).2, (-1 : ℤ))) :=
    Primrec.pair (primrec_int_neg.comp (Primrec.fst.comp hR))
      (Primrec.pair (primrec_int_neg.comp (Primrec.snd.comp hR)) (Primrec.const (-1)))
  exact Primrec.list_cons.comp hpair1 (Primrec.list_cons.comp hpair2 hineqs)

private lemma primrec_stepState_newSt : Primrec (fun x : (ℕ × PathState) × ℕ =>
    (nextN x.1.2.1 x.2, applyMirrorN x.1.2.1 x.2 x.1.2.2.1,
      nextN x.1.2.1 x.2 :: x.1.2.2.2.1,
      ((gateLN x.1.2.1 x.2).1, (gateLN x.1.2.1 x.2).2, (1 : ℤ)) ::
      (-(gateRN x.1.2.1 x.2).1, -(gateRN x.1.2.1 x.2).2, (-1 : ℤ)) :: x.1.2.2.2.2)) :=
  Primrec.pair primrec_stepState_c'
    (Primrec.pair primrec_stepState_g'
      (Primrec.pair primrec_stepState_vis' primrec_stepState_ineqs'))

private lemma primrec_stepState : Primrec (fun x : (ℕ × PathState) × ℕ => stepState x.1.1 x.1.2 x.2) := by
  exact (Primrec.cond primrec_stepState_cond
    (Primrec.list_cons.comp primrec_stepState_newSt (Primrec.const []))
    (Primrec.const [])).of_eq fun x => by
    simp only [stepState]
    cases inBox x.1.1 (nextN x.1.2.1 x.2) && !x.1.2.2.2.1.contains (nextN x.1.2.1 x.2) <;> rfl

private lemma primrec_decideElement : Primrec decideElement := by
  have hexpand : Primrec₂ expandLayer := by
    have hinner : Primrec₂ (fun (p : ℕ × PathState) (d : ℕ) => stepState p.1 p.2 d) :=
      primrec_stepState.to₂
    have hmap6 : Primrec₂ (fun (B : ℕ) (st : PathState) =>
        ([0, 1, 2, 3, 4, 5] : List ℕ).flatMap (fun d => stepState B st d)) :=
      (Primrec.list_flatMap (Primrec.const ([0, 1, 2, 3, 4, 5] : List ℕ)) hinner).to₂
    exact (Primrec.list_flatMap (Primrec.snd : Primrec (fun p : ℕ × List PathState => p.2))
      (hmap6.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hcollect : Primrec₂ collectStates := by
    have hstep : Primrec₂ (fun (p : ℕ × ℕ) (prev : List PathState × List PathState) =>
        let nxt := expandLayer p.1 prev.2
        (nxt ++ prev.1, nxt)) := by
      have hnxt : Primrec (fun x : (ℕ × ℕ) × (List PathState × List PathState) =>
          expandLayer x.1.1 x.2.2) :=
        hexpand.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
      exact (Primrec.pair (Primrec.list_append.comp hnxt (Primrec.fst.comp Primrec.snd)) hnxt).to₂
    refine (Primrec.nat_iterate (Primrec.snd : Primrec (fun p : ℕ × ℕ => p.2))
      (Primrec.const ([], [initState])) hstep).to₂.of_eq ?_
    intro B n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  have hbox : Primrec (fun w : Element => boxBound w.1) :=
    Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.fst))
          (primrec_int_natAbs.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const 1))
  have hbound : Primrec (fun w : Element => (2 * boxBound w.1 + 1) ^ 2) := by
    have hs : Primrec (fun w : Element => 2 * boxBound w.1 + 1) :=
      Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hbox)
    exact (Primrec.nat_mul.comp hs hs).of_eq fun w => by simp [sq]
  have hres : Primrec (fun w : Element => (collectStates (boxBound w.1) ((2 * boxBound w.1 + 1) ^ 2)).1) :=
    Primrec.fst.comp (hcollect.comp hbox hbound)
  have hany : Primrec (fun w : Element =>
      (collectStates (boxBound w.1) ((2 * boxBound w.1 + 1) ^ 2)).1.any
        (fun st => decide (st.2.1 = w) && fmDec3 st.2.2.2)) :=
    primrec_list_any hres
      (Primrec.and.comp
        (primrec_elem_beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
        (primrec_fmDec3.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  have heq_id : Primrec (fun w : Element => decide (w = ident)) :=
    primrec_elem_beq.comp Primrec.id (Primrec.const ident)
  exact Primrec.or.comp heq_id hany

private def testFun (n : ℕ) : Bool :=
  match Encodable.decode (α := Element) n with
  | some g => decideElement g
  | none => false

private lemma testFun_computable : Computable testFun := by
  have hp : Primrec testFun :=
    (Primrec.option_getD.comp
      ((Primrec.option_map₁ primrec_decideElement).comp (Primrec.decode (α := Element)))
      (Primrec.const false)).of_eq fun n => by
      dsimp only [testFun]
      cases Encodable.decode (α := Element) n <;> rfl
  exact hp.to_comp

theorem solution : Nonempty Hex473013.Solution :=
  ⟨{ test := testFun
     effective := testFun_computable
     correct := fun g _ => by
       dsimp only [testFun]
       rw [Encodable.encodek g]
       exact decideElement_correct g }⟩

end OMA.P_mo_473013

theorem OMA.solution : type_of% @OMA.S_mo_473013.main := OMA.P_mo_473013.solution
