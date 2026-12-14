import OMAStatements.S_mo_206473
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace OMA.P_mo_206473

open Polynomial MvPolynomial OMA.S_mo_206473

/-! ### Section 1: Explicit normal form `QuadPoly f ≃ₐ[k] HyperellipticCoordRing f` -/

section QuadPoly

variable {k : Type*} [Field k]

/-- Elements of `k[x, y]/(y^2 - f(x))` represented uniquely as `p(x) + q(x) y`. -/
structure QuadPoly (f : Polynomial k) where
  p : Polynomial k
  q : Polynomial k

namespace QuadPoly

variable {f : Polynomial k}

lemma ext {a b : QuadPoly f} (hp : a.p = b.p) (hq : a.q = b.q) : a = b := by
  cases a; cases b; congr

instance : Zero (QuadPoly f) := ⟨⟨0, 0⟩⟩
instance : One (QuadPoly f) := ⟨⟨1, 0⟩⟩
instance : Add (QuadPoly f) := ⟨fun a b => ⟨a.p + b.p, a.q + b.q⟩⟩
instance : Neg (QuadPoly f) := ⟨fun a => ⟨-a.p, -a.q⟩⟩
instance : Sub (QuadPoly f) := ⟨fun a b => ⟨a.p - b.p, a.q - b.q⟩⟩
instance : Mul (QuadPoly f) :=
  ⟨fun a b => ⟨a.p * b.p + f * a.q * b.q, a.p * b.q + a.q * b.p⟩⟩

@[simp] lemma zero_p : (0 : QuadPoly f).p = 0 := rfl
@[simp] lemma zero_q : (0 : QuadPoly f).q = 0 := rfl
@[simp] lemma one_p : (1 : QuadPoly f).p = 1 := rfl
@[simp] lemma one_q : (1 : QuadPoly f).q = 0 := rfl
@[simp] lemma add_p (a b : QuadPoly f) : (a + b).p = a.p + b.p := rfl
@[simp] lemma add_q (a b : QuadPoly f) : (a + b).q = a.q + b.q := rfl
@[simp] lemma neg_p (a : QuadPoly f) : (-a).p = -a.p := rfl
@[simp] lemma neg_q (a : QuadPoly f) : (-a).q = -a.q := rfl
@[simp] lemma sub_p (a b : QuadPoly f) : (a - b).p = a.p - b.p := rfl
@[simp] lemma sub_q (a b : QuadPoly f) : (a - b).q = a.q - b.q := rfl
@[simp] lemma mul_p (a b : QuadPoly f) : (a * b).p = a.p * b.p + f * a.q * b.q := rfl
@[simp] lemma mul_q (a b : QuadPoly f) : (a * b).q = a.p * b.q + a.q * b.p := rfl

instance : CommRing (QuadPoly f) where
  add_assoc a b c := by apply QuadPoly.ext <;> simp [add_assoc]
  zero_add a := by apply QuadPoly.ext <;> simp
  add_zero a := by apply QuadPoly.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply QuadPoly.ext <;> simp
  add_comm a b := by apply QuadPoly.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply QuadPoly.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply QuadPoly.ext <;> simp <;> ring
  left_distrib a b c := by apply QuadPoly.ext <;> simp <;> ring
  right_distrib a b c := by apply QuadPoly.ext <;> simp <;> ring
  zero_mul a := by apply QuadPoly.ext <;> simp
  mul_zero a := by apply QuadPoly.ext <;> simp
  one_mul a := by apply QuadPoly.ext <;> simp
  mul_one a := by apply QuadPoly.ext <;> simp
  mul_comm a b := by apply QuadPoly.ext <;> simp <;> ring

instance : Algebra k (QuadPoly f) :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨Polynomial.C c, 0⟩
      map_one' := by apply QuadPoly.ext <;> simp
      map_mul' := fun x y => by apply QuadPoly.ext <;> simp
      map_zero' := by apply QuadPoly.ext <;> simp
      map_add' := fun x y => by apply QuadPoly.ext <;> simp }

@[simp] lemma algebraMap_p (c : k) : (algebraMap k (QuadPoly f) c).p = Polynomial.C c := rfl
@[simp] lemma algebraMap_q (c : k) : (algebraMap k (QuadPoly f) c).q = 0 := rfl

@[simp] lemma smul_p (c : k) (a : QuadPoly f) : (c • a).p = c • a.p := by
  change (algebraMap k (QuadPoly f) c * a).p = _
  simp [Polynomial.smul_eq_C_mul]

@[simp] lemma smul_q (c : k) (a : QuadPoly f) : (c • a).q = c • a.q := by
  change (algebraMap k (QuadPoly f) c * a).q = _
  simp [Polynomial.smul_eq_C_mul]

lemma aeval_X (P : Polynomial k) :
    Polynomial.aeval (⟨Polynomial.X, 0⟩ : QuadPoly f) P = ⟨P, 0⟩ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    apply QuadPoly.ext <;> simp
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    have hpow : (⟨Polynomial.X, 0⟩ : QuadPoly f) ^ n = ⟨Polynomial.X ^ n, 0⟩ := by
      induction n with
      | zero => apply QuadPoly.ext <;> simp
      | succ m hm => rw [pow_succ, pow_succ, hm]; apply QuadPoly.ext <;> simp
    rw [hpow]
    apply QuadPoly.ext
    · simp [Polynomial.C_mul_X_pow_eq_monomial]
    · simp

end QuadPoly

/-- The `k`-algebra map `k[x, y]/(y^2 - f(x)) → QuadPoly f`. -/
def toQuadPoly (f : Polynomial k) :
    HyperellipticCoordRing f →ₐ[k] QuadPoly f :=
  Ideal.Quotient.liftₐ
    (Ideal.span ({MvPolynomial.X 1 ^ 2 -
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k)))
    (MvPolynomial.aeval ![⟨Polynomial.X, 0⟩, ⟨0, 1⟩])
    (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨q, rfl⟩
      rw [map_mul]
      have hrel : MvPolynomial.aeval (![⟨Polynomial.X, 0⟩, ⟨0, 1⟩] : Fin 2 → QuadPoly f)
          (MvPolynomial.X 1 ^ 2 -
            Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
        rw [map_sub, map_pow, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
          MvPolynomial.aeval_X]
        change (⟨0, 1⟩ : QuadPoly f) ^ 2 - Polynomial.aeval (⟨Polynomial.X, 0⟩ : QuadPoly f) f = 0
        rw [QuadPoly.aeval_X, sq]
        apply QuadPoly.ext <;> simp
      rw [hrel, zero_mul])

lemma coordY_sq (f : Polynomial k) :
    coordY f ^ 2 = Polynomial.aeval (coordX f) f := by
  have hmem :
      MvPolynomial.X 1 ^ 2 -
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f ∈
      Ideal.span
        ({MvPolynomial.X 1 ^ 2 -
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
          Set (MvPolynomial (Fin 2) k)) :=
    Ideal.subset_span rfl
  have h0 : Ideal.Quotient.mk _
      (MvPolynomial.X 1 ^ 2 -
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) =
      (0 : HyperellipticCoordRing f) :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hmk : Ideal.Quotient.mk _
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (coordX f) f := by
    change Ideal.Quotient.mkₐ k _ (Polynomial.aeval (MvPolynomial.X 0) f) = _
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  rw [map_sub, map_pow, hmk] at h0
  exact sub_eq_zero.mp h0

/-- The inverse `k`-algebra map `QuadPoly f → HyperellipticCoordRing f`. -/
def ofQuadPoly (f : Polynomial k) :
    QuadPoly f →ₐ[k] HyperellipticCoordRing f where
  toFun z := Polynomial.aeval (coordX f) z.p + Polynomial.aeval (coordX f) z.q * coordY f
  map_one' := by simp
  map_mul' a b := by
    simp only [QuadPoly.mul_p, QuadPoly.mul_q, map_add, map_mul]
    have hsq := coordY_sq f
    calc
      Polynomial.aeval (coordX f) a.p * Polynomial.aeval (coordX f) b.p +
          Polynomial.aeval (coordX f) f * Polynomial.aeval (coordX f) a.q *
            Polynomial.aeval (coordX f) b.q +
          (Polynomial.aeval (coordX f) a.p * Polynomial.aeval (coordX f) b.q +
            Polynomial.aeval (coordX f) a.q * Polynomial.aeval (coordX f) b.p) * coordY f
        = Polynomial.aeval (coordX f) a.p * Polynomial.aeval (coordX f) b.p +
          coordY f ^ 2 * Polynomial.aeval (coordX f) a.q * Polynomial.aeval (coordX f) b.q +
          (Polynomial.aeval (coordX f) a.p * Polynomial.aeval (coordX f) b.q +
            Polynomial.aeval (coordX f) a.q * Polynomial.aeval (coordX f) b.p) * coordY f := by
          rw [hsq]
      _ = (Polynomial.aeval (coordX f) a.p + Polynomial.aeval (coordX f) a.q * coordY f) *
          (Polynomial.aeval (coordX f) b.p + Polynomial.aeval (coordX f) b.q * coordY f) := by
          ring
  map_zero' := by simp
  map_add' a b := by simp only [QuadPoly.add_p, QuadPoly.add_q, map_add]; ring
  commutes' c := by simp

@[simp] lemma toQuadPoly_coordX (f : Polynomial k) :
    toQuadPoly f (coordX f) = ⟨Polynomial.X, 0⟩ := by
  change (MvPolynomial.aeval ![⟨Polynomial.X, 0⟩, ⟨0, 1⟩] :
    MvPolynomial (Fin 2) k →ₐ[k] QuadPoly f) (MvPolynomial.X 0) = _
  simp

@[simp] lemma toQuadPoly_coordY (f : Polynomial k) :
    toQuadPoly f (coordY f) = ⟨0, 1⟩ := by
  change (MvPolynomial.aeval ![⟨Polynomial.X, 0⟩, ⟨0, 1⟩] :
    MvPolynomial (Fin 2) k →ₐ[k] QuadPoly f) (MvPolynomial.X 1) = _
  simp

@[simp] lemma toQuadPoly_aeval_coordX (f P : Polynomial k) :
    toQuadPoly f (Polynomial.aeval (coordX f) P) = ⟨P, 0⟩ := by
  rw [← Polynomial.aeval_algHom_apply, toQuadPoly_coordX, QuadPoly.aeval_X]

/-- Explicit `k`-algebra isomorphism `HyperellipticCoordRing f ≃ₐ[k] QuadPoly f`. -/
def coordRingEquiv (f : Polynomial k) :
    HyperellipticCoordRing f ≃ₐ[k] QuadPoly f :=
  AlgEquiv.ofAlgHom (toQuadPoly f) (ofQuadPoly f)
    (by
      ext z : 1
      change toQuadPoly f (ofQuadPoly f z) = z
      simp only [ofQuadPoly, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        map_add, map_mul, toQuadPoly_aeval_coordX, toQuadPoly_coordY]
      apply QuadPoly.ext <;> simp)
    (by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change ofQuadPoly f (toQuadPoly f (coordX f)) = coordX f
        simp [ofQuadPoly]
      · change ofQuadPoly f (toQuadPoly f (coordY f)) = coordY f
        simp [ofQuadPoly])

@[simp] lemma coordRingEquiv_apply (f : Polynomial k) (g : HyperellipticCoordRing f) :
    coordRingEquiv f g = toQuadPoly f g := rfl

lemma aeval_coordX_add_mul_coordY_inj (f : Polynomial k) {P₁ Q₁ P₂ Q₂ : Polynomial k}
    (h : Polynomial.aeval (coordX f) P₁ + Polynomial.aeval (coordX f) Q₁ * coordY f =
         Polynomial.aeval (coordX f) P₂ + Polynomial.aeval (coordX f) Q₂ * coordY f) :
    P₁ = P₂ ∧ Q₁ = Q₂ := by
  have h' := congrArg (toQuadPoly f) h
  simp only [map_add, map_mul, toQuadPoly_aeval_coordX, toQuadPoly_coordY] at h'
  have hp := congrArg QuadPoly.p h'
  have hq := congrArg QuadPoly.q h'
  simp at hp hq
  exact ⟨hp, hq⟩

lemma smul_coordRing (f : Polynomial k) (c : k) (x : HyperellipticCoordRing f) :
    c • x = algebraMap k (HyperellipticCoordRing f) c * x :=
  Algebra.smul_def c x

lemma algebraMap_coordRing_inj (f : Polynomial k) :
    Function.Injective (algebraMap k (HyperellipticCoordRing f)) := by
  intro c₁ c₂ h
  have h' := congrArg (fun g => (toQuadPoly f g).p) h
  simp only [AlgHom.commutes, QuadPoly.algebraMap_p] at h'
  exact Polynomial.C_injective h'

lemma aeval_coordX_mul_cancel (f : Polynomial k) {P : Polynomial k} (hP : P ≠ 0)
    {g : HyperellipticCoordRing f} (h : Polynomial.aeval (coordX f) P * g = 0) :
    g = 0 := by
  have h' := congrArg (toQuadPoly f) h
  rw [map_mul, map_zero, toQuadPoly_aeval_coordX] at h'
  have hp : P * (toQuadPoly f g).p = 0 := by
    have := congrArg QuadPoly.p h'
    simpa using this
  have hq : P * (toQuadPoly f g).q = 0 := by
    have := congrArg QuadPoly.q h'
    simpa using this
  have hp0 : (toQuadPoly f g).p = 0 := (mul_eq_zero.mp hp).resolve_left hP
  have hq0 : (toQuadPoly f g).q = 0 := (mul_eq_zero.mp hq).resolve_left hP
  apply (coordRingEquiv f).injective
  rw [map_zero]
  exact QuadPoly.ext hp0 hq0

lemma mem_degBound_iff (f : Polynomial k) (m : ℕ) (g : HyperellipticCoordRing f) :
    g ∈ degBound f m ↔
      (toQuadPoly f g).p.natDegree ≤ m ∧
      (m < 3 → (toQuadPoly f g).q = 0) ∧
      (3 ≤ m → (toQuadPoly f g).q.natDegree ≤ m - 3) := by
  constructor
  · rintro ⟨P, Q, rfl, hP, hQ0, hQ⟩
    have hp : (toQuadPoly f (Polynomial.aeval (coordX f) P +
        Polynomial.aeval (coordX f) Q * coordY f)).p = P := by
      simp
    have hq : (toQuadPoly f (Polynomial.aeval (coordX f) P +
        Polynomial.aeval (coordX f) Q * coordY f)).q = Q := by
      simp
    rw [hp, hq]
    exact ⟨hP, hQ0, hQ⟩
  · rintro ⟨hP, hQ0, hQ⟩
    refine ⟨(toQuadPoly f g).p, (toQuadPoly f g).q, ?_, hP, hQ0, hQ⟩
    have := (coordRingEquiv f).symm_apply_apply g
    exact this.symm

lemma degBound_zero_iff (f : Polynomial k) (g : HyperellipticCoordRing f) :
    g ∈ degBound f 0 ↔ ∃ c : k, g = algebraMap k _ c := by
  rw [mem_degBound_iff]
  constructor
  · rintro ⟨hp, hq, _⟩
    have hq0 : (toQuadPoly f g).q = 0 := hq (by omega)
    have hp0 : (toQuadPoly f g).p.degree ≤ 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp (Nat.le_zero.mp hp)
    refine ⟨(toQuadPoly f g).p.coeff 0, ?_⟩
    apply (coordRingEquiv f).injective
    apply QuadPoly.ext
    · simpa using Polynomial.eq_C_of_degree_le_zero hp0
    · simpa using hq0
  · rintro ⟨c, rfl⟩
    simp

lemma degBound_mul_mem {f : Polynomial k} (hf : f.natDegree ≤ 6)
    {m₁ m₂ : ℕ} {g₁ g₂ : HyperellipticCoordRing f}
    (hg₁ : g₁ ∈ degBound f m₁) (hg₂ : g₂ ∈ degBound f m₂) :
    g₁ * g₂ ∈ degBound f (m₁ + m₂) := by
  rw [mem_degBound_iff] at hg₁ hg₂ ⊢
  rcases hg₁ with ⟨hP₁, hQ₁0, hQ₁⟩
  rcases hg₂ with ⟨hP₂, hQ₂0, hQ₂⟩
  simp only [map_mul, QuadPoly.mul_p, QuadPoly.mul_q]
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add hP₁ hP₂)
    · by_cases h1 : m₁ < 3
      · simp [hQ₁0 h1]
      · by_cases h2 : m₂ < 3
        · simp [hQ₂0 h2]
        · push Not at h1 h2
          have := le_trans Polynomial.natDegree_mul_le
            (Nat.add_le_add (le_trans Polynomial.natDegree_mul_le
              (Nat.add_le_add hf (hQ₁ h1))) (hQ₂ h2))
          omega
  · intro hm
    have h1 : m₁ < 3 := by omega
    have h2 : m₂ < 3 := by omega
    simp [hQ₁0 h1, hQ₂0 h2]
  · intro hm
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · by_cases h2 : m₂ < 3
      · simp [hQ₂0 h2]
      · push Not at h2
        have := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hP₁ (hQ₂ h2))
        omega
    · by_cases h1 : m₁ < 3
      · simp [hQ₁0 h1]
      · push Not at h1
        have := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hQ₁ h1) hP₂)
        omega

lemma one_mem_degBound (f : Polynomial k) (m : ℕ) : (1 : HyperellipticCoordRing f) ∈ degBound f m := by
  rw [mem_degBound_iff]
  simp

lemma coeff_sum_C_mul_X_pow {n : ℕ} (a : Fin n → k) (d : ℕ) :
    (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.1).coeff d =
      if h : d < n then a ⟨d, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨d, h⟩ : Fin n)]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro b _ hb
      have hne : d ≠ b.1 := fun heq => hb (Fin.ext heq.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : d ≠ b.1 := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

/-- Explicit `k`-linear equivalence `(Fin (2 * m - 1) → k) ≃ₗ[k] degBound f m` for `m ≥ 3`. -/
def degBoundEquiv (f : Polynomial k) (m : ℕ) (hm : 3 ≤ m) :
    (Fin (2 * m - 1) → k) ≃ₗ[k] degBound f m :=
  { toFun := fun c =>
      ⟨Polynomial.aeval (coordX f)
          (∑ i : Fin (m + 1), Polynomial.C (c ⟨i.1, by omega⟩) * Polynomial.X ^ i.1) +
        Polynomial.aeval (coordX f)
          (∑ j : Fin (m - 2), Polynomial.C (c ⟨m + 1 + j.1, by omega⟩) * Polynomial.X ^ j.1) *
          coordY f,
        by
          refine ⟨_, _, rfl, ?_, fun h => by omega, fun _ => ?_⟩
          · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le _, fun i _ => ?_⟩
            exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
          · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le _, fun j _ => ?_⟩
            exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)⟩
    map_add' := fun c₁ c₂ => by
      apply Subtype.ext
      simp only [Submodule.coe_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      ring
    map_smul' := fun r c => by
      apply Subtype.ext
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h1 : (∑ i : Fin (m + 1), Polynomial.C (r * c ⟨i.1, by omega⟩) * Polynomial.X ^ i.1) =
          r • ∑ i : Fin (m + 1), Polynomial.C (c ⟨i.1, by omega⟩) * Polynomial.X ^ i.1 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_assoc, Polynomial.smul_eq_C_mul]
      have h2 : (∑ j : Fin (m - 2), Polynomial.C (r * c ⟨m + 1 + j.1, by omega⟩) * Polynomial.X ^ j.1) =
          r • ∑ j : Fin (m - 2), Polynomial.C (c ⟨m + 1 + j.1, by omega⟩) * Polynomial.X ^ j.1 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, mul_assoc, Polynomial.smul_eq_C_mul]
      rw [h1, h2, map_smul, map_smul, smul_mul_assoc, smul_add]
    invFun := fun g idx =>
      if idx.1 < m + 1 then (toQuadPoly f g.1).p.coeff idx.1
      else (toQuadPoly f g.1).q.coeff (idx.1 - (m + 1))
    left_inv := fun c => by
      funext idx
      simp only [map_add, map_mul, toQuadPoly_aeval_coordX, toQuadPoly_coordY, QuadPoly.add_p,
        QuadPoly.add_q, QuadPoly.mul_p, QuadPoly.mul_q, mul_zero, add_zero, zero_add, mul_one]
      split_ifs with h
      · rw [coeff_sum_C_mul_X_pow, dif_pos h]
      · have hlt : idx.1 - (m + 1) < m - 2 := by omega
        rw [coeff_sum_C_mul_X_pow, dif_pos hlt]
        congr 1; apply Fin.ext; dsimp only; omega
    right_inv := fun g => by
      apply Subtype.ext
      apply (coordRingEquiv f).injective
      have hg := (mem_degBound_iff f m g.1).mp g.2
      simp only [coordRingEquiv_apply, map_add, map_mul, toQuadPoly_aeval_coordX,
        toQuadPoly_coordY]
      apply QuadPoly.ext
      · simp only [QuadPoly.add_p, QuadPoly.mul_p, mul_zero, zero_mul, add_zero]
        ext d
        rw [coeff_sum_C_mul_X_pow]
        by_cases hd : d < m + 1
        · rw [dif_pos hd]; dsimp only; rw [if_pos hd]
        · rw [dif_neg hd]; symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · simp only [QuadPoly.add_q, QuadPoly.mul_q, mul_one, zero_mul, add_zero, zero_add]
        ext d
        rw [coeff_sum_C_mul_X_pow]
        by_cases hd : d < m - 2
        · rw [dif_pos hd]; dsimp only
          have hnot : ¬ (m + 1 + d < m + 1) := by omega
          have hsub : m + 1 + d - (m + 1) = d := by omega
          rw [if_neg hnot, hsub]
        · rw [dif_neg hd]; symm
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hg.2.2 hm; omega) }

lemma degBound_mono (f : Polynomial k) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    degBound f m₁ ≤ degBound f m₂ := by
  intro g hg
  rw [mem_degBound_iff] at hg ⊢
  refine ⟨le_trans hg.1 h, fun hm₂ => hg.2.1 (by omega), fun hm₂ => ?_⟩
  by_cases hm₁ : m₁ < 3
  · rw [hg.2.1 hm₁]; simp
  · exact le_trans (hg.2.2 (by omega)) (by omega)

lemma finite_degBound_of_ge3 (f : Polynomial k) (m : ℕ) (hm : 3 ≤ m) :
    Module.Finite k (degBound f m) :=
  Module.Finite.equiv (degBoundEquiv f m hm)

lemma finite_of_le_degBound (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n)
    {W : Submodule k (HyperellipticCoordRing f)} (hW : W ≤ degBound f (3 * n)) :
    Module.Finite k W := by
  let _ : Module.Finite k (degBound f (3 * n)) := finite_degBound_of_ge3 f (3 * n) (by omega)
  let sub : Submodule k (degBound f (3 * n)) := W.comap (degBound f (3 * n)).subtype
  have hmap : sub.map (degBound f (3 * n)).subtype = W :=
    Submodule.map_comap_eq_of_le (by simpa using hW)
  let e : sub ≃ₗ[k] W :=
    (LinearEquiv.ofInjective ((degBound f (3 * n)).subtype.comp sub.subtype)
      (Subtype.val_injective.comp Subtype.val_injective)).trans
      (LinearEquiv.ofEq _ _ (by
        rw [LinearMap.range_comp, Submodule.range_subtype, hmap]))
  exact Module.Finite.equiv e

end QuadPoly

/-! ### Section 2: Master Theorem for Weighted Graded Section Rings -/

section GradedFramework

variable {k : Type*} [Field k]

/-- Weighted degree of a monomial `m : Fin d →₀ ℕ` with respect to weights `w : Fin d → ℕ`. -/
def wdeg {d : ℕ} (w : Fin d → ℕ) (m : Fin d →₀ ℕ) : ℕ :=
  ∑ i : Fin d, m i * w i

lemma wdeg_zero {d : ℕ} (w : Fin d → ℕ) : wdeg w 0 = 0 := by
  simp [wdeg]

lemma wdeg_add {d : ℕ} (w : Fin d → ℕ) (m₁ m₂ : Fin d →₀ ℕ) :
    wdeg w (m₁ + m₂) = wdeg w m₁ + wdeg w m₂ := by
  simp only [wdeg, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

lemma wdeg_single {d : ℕ} (w : Fin d → ℕ) (i : Fin d) (r : ℕ) :
    wdeg w (Finsupp.single i r) = r * w i := by
  unfold wdeg
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma wdeg_eq_zero_iff {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (m : Fin d →₀ ℕ) :
    wdeg w m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    have hi : m i * w i = 0 :=
      (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi).resolve_right (Nat.pos_iff_ne_zero.mp (hw i))
  · rintro rfl; exact wdeg_zero w

/-- Evaluation of a monomial `m` at generators `a : Fin d → A`. -/
def evalMon {A : Type*} [CommSemiring A] {d : ℕ} (a : Fin d → A) (m : Fin d →₀ ℕ) : A :=
  ∏ i : Fin d, a i ^ m i

lemma evalMon_zero {A : Type*} [CommSemiring A] {d : ℕ} (a : Fin d → A) :
    evalMon a 0 = 1 := by
  simp [evalMon]

lemma evalMon_add {A : Type*} [CommSemiring A] {d : ℕ} (a : Fin d → A) (m₁ m₂ : Fin d →₀ ℕ) :
    evalMon a (m₁ + m₂) = evalMon a m₁ * evalMon a m₂ := by
  simp only [evalMon, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

lemma evalMon_single {A : Type*} [CommSemiring A] {d : ℕ} (a : Fin d → A) (i : Fin d) (r : ℕ) :
    evalMon a (Finsupp.single i r) = a i ^ r := by
  unfold evalMon
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma evalMon_mem {A : Type*} [CommRing A] [Algebra k A] {d : ℕ}
    {w : Fin d → ℕ} {a : Fin d → A} {H : ℕ → Submodule k A}
    (h1 : (1 : A) ∈ H 0)
    (hmul : ∀ m n x y, x ∈ H m → y ∈ H n → x * y ∈ H (m + n))
    (ha : ∀ i, a i ∈ H (w i))
    (m : Fin d →₀ ℕ) :
    evalMon a m ∈ H (wdeg w m) := by
  have hpow : ∀ i (r : ℕ), a i ^ r ∈ H (r * w i) := by
    intro i r
    induction r with
    | zero => simpa using h1
    | succ r ih =>
      rw [pow_succ, Nat.succ_mul]
      exact hmul _ _ _ _ ih (ha i)
  unfold evalMon wdeg
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa using h1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hmul _ _ _ _ (hpow i (m i)) ih

lemma graded_aeval_monomial {A : Type*} [CommRing A] [Algebra k A] {d : ℕ}
    (w : Fin d → ℕ) (a : Fin d → A) (m : Fin d →₀ ℕ) (c : k) :
    MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X ^ w i)
      (MvPolynomial.monomial m c) =
      Polynomial.C (c • evalMon a m) * Polynomial.X ^ wdeg w m := by
  rw [MvPolynomial.aeval_monomial]
  have hprod : (m.prod fun i e => (Polynomial.C (a i) * Polynomial.X ^ w i) ^ e) =
      Polynomial.C (evalMon a m) * Polynomial.X ^ wdeg w m := by
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => mul_comm (w i) (m i)
  rw [hprod]
  change Polynomial.C (algebraMap k A c) * _ = _
  rw [← mul_assoc, ← map_mul, Algebra.smul_def]

lemma graded_aeval_coeff {A : Type*} [CommRing A] [Algebra k A] {d : ℕ}
    (w : Fin d → ℕ) (a : Fin d → A) (p : MvPolynomial (Fin d) k) (n : ℕ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X ^ w i) p).coeff n =
      ∑ m ∈ p.support with wdeg w m = n, p.coeff m • evalMon a m := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [graded_aeval_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : wdeg w m = n
  · simp [h]
  · have h' : n ≠ wdeg w m := Ne.symm h
    simp [h, h']

lemma gradedSectionCarrier_mem_of_aeval {f : Polynomial k} {d : ℕ}
    (w : Fin d → ℕ) (a : Fin d → HyperellipticCoordRing f)
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (h1 : (1 : HyperellipticCoordRing f) ∈ H 0)
    (hmul : ∀ m n x y, x ∈ H m → y ∈ H n → x * y ∈ H (m + n))
    (ha : ∀ i, a i ∈ H (w i))
    (p : MvPolynomial (Fin d) k) :
    MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X ^ w i) p ∈
      gradedSectionCarrier f H := by
  intro n
  rw [graded_aeval_coeff]
  refine Submodule.sum_mem (H n) fun m hm => ?_
  rw [Finset.mem_filter] at hm
  refine Submodule.smul_mem (H n) _ ?_
  rw [← hm.2]
  exact evalMon_mem h1 hmul ha m

/-- Linear map evaluating a vector of coefficients on a family of basis monomials in degree `n`. -/
def evalBasisMap {f : Polynomial k} {d : ℕ} {w : Fin d → ℕ}
    {a : Fin d → HyperellipticCoordRing f}
    {H : ℕ → Submodule k (HyperellipticCoordRing f)}
    (h1 : (1 : HyperellipticCoordRing f) ∈ H 0)
    (hmul : ∀ m n x y, x ∈ H m → y ∈ H n → x * y ∈ H (m + n))
    (ha : ∀ i, a i ∈ H (w i))
    (n : ℕ) {N : ℕ} (B : Fin N → (Fin d →₀ ℕ)) (hB : ∀ j, wdeg w (B j) = n) :
    (Fin N → k) →ₗ[k] H n where
  toFun c :=
    ⟨∑ j : Fin N, c j • evalMon a (B j),
      Submodule.sum_mem (H n) fun j _ =>
        Submodule.smul_mem (H n) _ (by rw [← hB j]; exact evalMon_mem h1 hmul ha (B j))⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_smul]

/-- Master theorem: normal form reduction + bijective basis images simultaneously determine
the kernel, range, and graded dimensions of a weighted graded section ring map. -/
theorem graded_presentation {f : Polynomial k} {d : ℕ}
    (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (a : Fin d → HyperellipticCoordRing f)
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (h1 : (1 : HyperellipticCoordRing f) ∈ H 0)
    (hmul : ∀ m n x y, x ∈ H m → y ∈ H n → x * y ∈ H (m + n))
    (ha : ∀ i, a i ∈ H (w i))
    (h0 : ∀ g ∈ H 0, ∃ c : k, g = algebraMap k _ c)
    (I : Ideal (MvPolynomial (Fin d) k))
    (hI_le : I ≤ RingHom.ker
      (MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X ^ w i)).toRingHom)
    (B : ∀ n : ℕ, Fin (4 * n - 1) → (Fin d →₀ ℕ))
    (hBw : ∀ n, 1 ≤ n → ∀ j, wdeg w (B n j) = n)
    (hred : ∀ m : Fin d →₀ ℕ, 1 ≤ wdeg w m →
      ∃ c : Fin (4 * wdeg w m - 1) → k,
        MvPolynomial.monomial m (1 : k) -
          ∑ j : Fin (4 * wdeg w m - 1),
            MvPolynomial.C (c j) * MvPolynomial.monomial (B (wdeg w m) j) (1 : k) ∈ I)
    (hbij : ∀ n (hn : 1 ≤ n),
      Function.Bijective (evalBasisMap h1 hmul ha n (B n) (hBw n hn))) :
    let φ := MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X ^ w i)
    RingHom.ker φ.toRingHom = I ∧
    Set.range φ = gradedSectionCarrier f H ∧
    (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n)) := by
  intro φ
  refine ⟨?_, ?_, fun n hn => ⟨LinearEquiv.ofBijective _ (hbij n hn)⟩⟩
  · -- Kernel equality
    apply le_antisymm _ hI_le
    intro p hp
    rw [RingHom.mem_ker] at hp
    change φ p = 0 at hp
    have hp_sum : p = ∑ n ∈ p.support.image (wdeg w),
        ∑ m ∈ p.support with wdeg w m = n, MvPolynomial.monomial m (p.coeff m) := by
      conv_lhs => rw [p.as_sum]
      exact (Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem (wdeg w) hm) _).symm
    rw [hp_sum]
    refine Submodule.sum_mem I fun n _ => ?_
    by_cases hn : n = 0
    · subst hn
      have hzero : ∀ m ∈ p.support.filter (fun m => wdeg w m = 0), m = 0 := fun m hm =>
        (wdeg_eq_zero_iff hw m).mp (Finset.mem_filter.mp hm).2
      have hcoeff0 : (φ p).coeff 0 = 0 := by rw [hp, Polynomial.coeff_zero]
      rw [graded_aeval_coeff] at hcoeff0
      have hpc0 : p.coeff 0 = 0 := by
        by_cases h0m : (0 : Fin d →₀ ℕ) ∈ p.support
        · have hfilt : p.support.filter (fun m => wdeg w m = 0) = {0} := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun hm => (wdeg_eq_zero_iff hw m).mp hm.2,
              fun hm => hm ▸ ⟨h0m, wdeg_zero w⟩⟩
          rw [hfilt, Finset.sum_singleton, evalMon_zero, Algebra.smul_def, mul_one] at hcoeff0
          exact algebraMap_coordRing_inj f (by simpa using hcoeff0)
        · exact MvPolynomial.notMem_support_iff.mp h0m
      refine Submodule.sum_mem I fun m hm => ?_
      rw [hzero m hm, hpc0, map_zero]
      exact I.zero_mem
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hred_n : ∀ m ∈ p.support.filter (fun m => wdeg w m = n),
          ∃ c : Fin (4 * n - 1) → k,
            MvPolynomial.monomial m (p.coeff m) -
              ∑ j : Fin (4 * n - 1),
                MvPolynomial.C (c j) * MvPolynomial.monomial (B n j) (1 : k) ∈ I := by
        intro m hm
        have hwm : wdeg w m = n := (Finset.mem_filter.mp hm).2
        have hwm1 : 1 ≤ wdeg w m := hwm ▸ hn1
        rcases hred m hwm1 with ⟨c₀, hc₀⟩
        subst hwm
        refine ⟨fun j => p.coeff m * c₀ j, ?_⟩
        have hmulI := I.mul_mem_left (MvPolynomial.C (p.coeff m)) hc₀
        convert hmulI using 1
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · rw [MvPolynomial.C_mul_monomial, mul_one]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ← map_mul]
      choose c hc using hred_n
      let cTot : Fin (4 * n - 1) → k :=
        fun j => ∑ m ∈ (p.support.filter (fun m => wdeg w m = n)).attach, c m.1 m.2 j
      have hdiff : (∑ m ∈ p.support with wdeg w m = n, MvPolynomial.monomial m (p.coeff m)) -
          ∑ j : Fin (4 * n - 1),
            MvPolynomial.C (cTot j) * MvPolynomial.monomial (B n j) (1 : k) ∈ I := by
        have hsumI : ∑ m ∈ (p.support.filter (fun m => wdeg w m = n)).attach,
            (MvPolynomial.monomial m.1 (p.coeff m.1) -
              ∑ j : Fin (4 * n - 1),
                MvPolynomial.C (c m.1 m.2 j) * MvPolynomial.monomial (B n j) (1 : k)) ∈ I :=
          Submodule.sum_mem I fun m _ => hc m.1 m.2
        convert hsumI using 1
        rw [Finset.sum_sub_distrib, Finset.sum_attach (p.support.filter (fun m => wdeg w m = n))
          (fun m => MvPolynomial.monomial m (p.coeff m))]
        congr 1
        simp only [cTot, map_sum, Finset.sum_mul]
        exact Finset.sum_comm
      have hker_diff : φ ((∑ m ∈ p.support with wdeg w m = n, MvPolynomial.monomial m (p.coeff m)) -
          ∑ j : Fin (4 * n - 1),
            MvPolynomial.C (cTot j) * MvPolynomial.monomial (B n j) (1 : k)) = 0 :=
        hI_le hdiff
      have hcoeff_n : (φ (∑ m ∈ p.support with wdeg w m = n, MvPolynomial.monomial m (p.coeff m))).coeff n = 0 := by
        have h1' : (φ p).coeff n = 0 := by rw [hp, Polynomial.coeff_zero]
        rw [graded_aeval_coeff] at h1'
        rw [map_sum, Polynomial.finsetSum_coeff]
        rw [← h1']
        refine Finset.sum_congr rfl fun m hm => ?_
        have hwm : wdeg w m = n := (Finset.mem_filter.mp hm).2
        rw [graded_aeval_monomial, hwm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      have hbasis_zero : evalBasisMap h1 hmul ha n (B n) (hBw n hn1) cTot = 0 := by
        apply Subtype.ext
        have h0' := congrArg (fun q : Polynomial (HyperellipticCoordRing f) => q.coeff n) hker_diff
        rw [map_sub, Polynomial.coeff_sub, hcoeff_n, zero_sub, Polynomial.coeff_zero,
          neg_eq_zero] at h0'
        rw [map_sum, Polynomial.finsetSum_coeff] at h0'
        change ∑ j : Fin (4 * n - 1), cTot j • evalMon a (B n j) = 0
        rw [← h0']
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, graded_aeval_monomial, hBw n hn1, one_smul]
        change _ = (Polynomial.C (algebraMap k _ (cTot j)) *
          (Polynomial.C (evalMon a (B n j)) * Polynomial.X ^ n)).coeff n
        rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
          smul_coordRing]
      have hcTot0 : cTot = 0 := (hbij n hn1).1 (by rw [hbasis_zero, map_zero])
      have hsum0 : (∑ j : Fin (4 * n - 1),
          MvPolynomial.C (cTot j) * MvPolynomial.monomial (B n j) (1 : k)) = 0 := by
        simp [hcTot0]
      rw [hsum0, sub_zero] at hdiff
      exact hdiff
  · -- Range equality
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact gradedSectionCarrier_mem_of_aeval w a H h1 hmul ha p
    · intro hq
      have hpiece : ∀ n ∈ q.support,
          ∃ p : MvPolynomial (Fin d) k, φ p = Polynomial.C (q.coeff n) * Polynomial.X ^ n := by
        intro n _
        by_cases hn : n = 0
        · subst hn
          rcases h0 (q.coeff 0) (hq 0) with ⟨c, hc⟩
          refine ⟨MvPolynomial.C c, ?_⟩
          simp [φ, hc]
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
          rcases (hbij n hn1).2 ⟨q.coeff n, hq n⟩ with ⟨c, hc⟩
          refine ⟨∑ j : Fin (4 * n - 1),
            MvPolynomial.C (c j) * MvPolynomial.monomial (B n j) (1 : k), ?_⟩
          rw [map_sum]
          have hterm : ∀ j : Fin (4 * n - 1),
              φ (MvPolynomial.C (c j) * MvPolynomial.monomial (B n j) (1 : k)) =
                Polynomial.C (c j • evalMon a (B n j)) * Polynomial.X ^ n := by
            intro j
            rw [map_mul, MvPolynomial.aeval_C, graded_aeval_monomial, hBw n hn1, one_smul]
            change Polynomial.C (algebraMap k _ (c j)) *
              (Polynomial.C (evalMon a (B n j)) * Polynomial.X ^ n) = _
            rw [← mul_assoc, ← map_mul, ← Algebra.smul_def]
          simp_rw [hterm, ← Finset.sum_mul, ← map_sum]
          have hc' := congrArg Subtype.val hc
          dsimp [evalBasisMap] at hc'
          rw [hc']
      choose p hp using hpiece
      refine ⟨∑ n ∈ q.support.attach, p n.1 n.2, ?_⟩
      rw [map_sum]
      conv_rhs => rw [q.as_sum_support]
      rw [← Finset.sum_attach q.support (fun n => Polynomial.monomial n (q.coeff n))]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hp n.1 n.2, Polynomial.C_mul_X_pow_eq_monomial]

end GradedFramework

/-! ### Section 3: Case 1 (`D = 2K`) -/

section Case1

variable {k : Type*} [Field k]

/-- Weight vector `(1, 1, 1, 2, 2)` for `k[u, v, w, a, b]`. -/
def case1Weights : Fin 5 → ℕ := ![1, 1, 1, 2, 2]

/-- Generator images `(1, x, x^2, y, x y)` in `HyperellipticCoordRing f`. -/
def case1Gens (f : Polynomial k) : Fin 5 → HyperellipticCoordRing f :=
  ![1, coordX f, coordX f ^ 2, coordY f, coordX f * coordY f]

lemma case1Map_eq (f : Polynomial k) :
    case1Map f = MvPolynomial.aeval (fun i : Fin 5 =>
      Polynomial.C (case1Gens f i) * Polynomial.X ^ case1Weights i) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [case1Map, case1Gens, case1Weights]

lemma case1Cubic_eval (f : Polynomial k) (hmon : f.Monic) (hdeg : f.natDegree = 6) :
    case1Map f (case1Cubic f) = Polynomial.C (coordY f ^ 2) * Polynomial.X ^ 3 := by
  have hf : f = Polynomial.X ^ 6 +
      Polynomial.C (f.coeff 5) * Polynomial.X ^ 5 +
      Polynomial.C (f.coeff 4) * Polynomial.X ^ 4 +
      Polynomial.C (f.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 0) := by
    ext d
    rcases d with _ | _ | _ | _ | _ | _ | _ | d
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · have h6 : f.coeff 6 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      simp [Polynomial.coeff_X_pow, h6]
    · have hlt : f.natDegree < d + 7 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [Polynomial.coeff_X_pow]
  have hy2 : coordY f ^ 2 = coordX f ^ 6 +
      algebraMap k _ (f.coeff 5) * coordX f ^ 5 +
      algebraMap k _ (f.coeff 4) * coordX f ^ 4 +
      algebraMap k _ (f.coeff 3) * coordX f ^ 3 +
      algebraMap k _ (f.coeff 2) * coordX f ^ 2 +
      algebraMap k _ (f.coeff 1) * coordX f +
      algebraMap k _ (f.coeff 0) := by
    rw [coordY_sq, hf]
    simp [map_add, map_mul, map_pow]
  have hX0 : case1Map f (MvPolynomial.X 0) = Polynomial.X := by simp [case1Map]
  have hX1 : case1Map f (MvPolynomial.X 1) = Polynomial.C (coordX f) * Polynomial.X := by
    simp [case1Map]
  have hX2 : case1Map f (MvPolynomial.X 2) = Polynomial.C (coordX f ^ 2) * Polynomial.X := by
    simp [case1Map]
  have hC : ∀ c : k, case1Map f (MvPolynomial.C c) = Polynomial.C (algebraMap k _ c) := fun c => by
    rw [case1Map, MvPolynomial.aeval_C]; rfl
  rw [hy2]
  unfold case1Cubic
  simp only [map_add, map_mul, map_pow, hX0, hX1, hX2, hC]
  ring

lemma case1Ideal_le_ker (f : Polynomial k) (hmon : f.Monic) (hdeg : f.natDegree = 6) :
    case1Ideal f ≤ RingHom.ker (case1Map f).toRingHom := by
  have hX0 : case1Map f (MvPolynomial.X 0) = Polynomial.X := by simp [case1Map]
  have hX1 : case1Map f (MvPolynomial.X 1) = Polynomial.C (coordX f) * Polynomial.X := by
    simp [case1Map]
  have hX2 : case1Map f (MvPolynomial.X 2) = Polynomial.C (coordX f ^ 2) * Polynomial.X := by
    simp [case1Map]
  have hX3 : case1Map f (MvPolynomial.X 3) = Polynomial.C (coordY f) * Polynomial.X ^ 2 := by
    simp [case1Map]
  have hX4 : case1Map f (MvPolynomial.X 4) = Polynomial.C (coordX f * coordY f) * Polynomial.X ^ 2 := by
    simp [case1Map]
  rw [case1Ideal, Ideal.span_le]
  intro p hp
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change case1Map f p = 0
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_sub, map_mul, map_pow, hX0, hX1, hX2]; ring
  · simp only [map_sub, map_mul, hX0, hX1, hX3, hX4]; ring
  · simp only [map_sub, map_mul, hX1, hX2, hX3, hX4, map_pow]; ring
  · rw [map_sub, map_pow, map_mul, case1Cubic_eval f hmon hdeg, hX0, hX3]
    simp only [map_pow]; ring
  · rw [map_sub, map_mul, map_mul, case1Cubic_eval f hmon hdeg, hX1, hX3, hX4]
    simp only [map_mul, map_pow]; ring
  · rw [map_sub, map_pow, map_mul, case1Cubic_eval f hmon hdeg, hX2, hX4]
    simp only [map_mul, map_pow]; ring

/-- Canonical basis monomials of weighted degree `n ≥ 1` for Case 1 (`D = 2K`). -/
def case1Basis (n : ℕ) (idx : Fin (4 * n - 1)) : Fin 5 →₀ ℕ :=
  if idx.1 < 2 * n + 1 then
    Finsupp.single 0 (n - (idx.1 + 1) / 2) +
      Finsupp.single 1 (idx.1 % 2) +
      Finsupp.single 2 (idx.1 / 2)
  else if idx.1 = 2 * n + 1 then
    Finsupp.single 0 (n - 2) + Finsupp.single 3 1
  else
    let s := idx.1 - (2 * n + 1)
    Finsupp.single 0 (n - 2 - s / 2) +
      Finsupp.single 1 ((s - 1) % 2) +
      Finsupp.single 2 ((s - 1) / 2) +
      Finsupp.single 4 1

lemma case1Basis_wdeg (n : ℕ) (_hn : 1 ≤ n) (idx : Fin (4 * n - 1)) :
    wdeg case1Weights (case1Basis n idx) = n := by
  unfold case1Basis
  split_ifs with h1 h2
  · simp only [wdeg_add, wdeg_single, case1Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one]
    omega
  · simp only [wdeg_add, wdeg_single, case1Weights, Matrix.cons_val_zero, Matrix.cons_val, mul_one]
    omega
  · simp only [wdeg_add, wdeg_single, case1Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one]
    omega

lemma case1Basis_evalMon (f : Polynomial k) (n : ℕ) (idx : Fin (4 * n - 1)) :
    evalMon (case1Gens f) (case1Basis n idx) =
      if idx.1 < 2 * n + 1 then coordX f ^ idx.1
      else coordX f ^ (idx.1 - (2 * n + 1)) * coordY f := by
  unfold case1Basis
  split_ifs with h1 h2
  · simp only [evalMon_add, evalMon_single]
    change (1 : HyperellipticCoordRing f) ^ _ * coordX f ^ (idx.1 % 2) *
      (coordX f ^ 2) ^ (idx.1 / 2) = coordX f ^ idx.1
    rw [one_pow, one_mul, ← pow_mul, ← pow_add]
    congr 1; omega
  · simp only [evalMon_add, evalMon_single]
    change (1 : HyperellipticCoordRing f) ^ _ * coordY f ^ 1 = _
    rw [one_pow, one_mul, pow_one, h2, Nat.sub_self, pow_zero, one_mul]
  · simp only [evalMon_add, evalMon_single]
    change (1 : HyperellipticCoordRing f) ^ _ *
      coordX f ^ ((idx.1 - (2 * n + 1) - 1) % 2) *
      (coordX f ^ 2) ^ ((idx.1 - (2 * n + 1) - 1) / 2) *
      (coordX f * coordY f) ^ 1 = _
    rw [one_pow, one_mul, pow_one, ← pow_mul]
    have hexp : (idx.1 - (2 * n + 1) - 1) % 2 + 2 * ((idx.1 - (2 * n + 1) - 1) / 2) + 1 =
        idx.1 - (2 * n + 1) := by omega
    calc
      coordX f ^ ((idx.1 - (2 * n + 1) - 1) % 2) *
          coordX f ^ (2 * ((idx.1 - (2 * n + 1) - 1) / 2)) * (coordX f * coordY f)
        = (coordX f ^ ((idx.1 - (2 * n + 1) - 1) % 2) *
          coordX f ^ (2 * ((idx.1 - (2 * n + 1) - 1) / 2)) * coordX f ^ 1) * coordY f := by ring
      _ = coordX f ^ ((idx.1 - (2 * n + 1) - 1) % 2 +
            2 * ((idx.1 - (2 * n + 1) - 1) / 2) + 1) * coordY f := by simp only [pow_add]
      _ = coordX f ^ (idx.1 - (2 * n + 1)) * coordY f := by rw [hexp]

lemma case1Gens_mem (f : Polynomial k) (i : Fin 5) :
    case1Gens f i ∈ H0_2K f (case1Weights i) := by
  fin_cases i
  · exact one_mem_degBound f 2
  · rw [H0_2K, mem_degBound_iff]
    simp [case1Gens, case1Weights]
  · rw [H0_2K, mem_degBound_iff]
    change (toQuadPoly f (coordX f ^ 2)).p.natDegree ≤ 2 * 1 ∧
      (2 * 1 < 3 → (toQuadPoly f (coordX f ^ 2)).q = 0) ∧
      (3 ≤ 2 * 1 → (toQuadPoly f (coordX f ^ 2)).q.natDegree ≤ 2 * 1 - 3)
    have hpow : toQuadPoly f (coordX f ^ 2) = ⟨Polynomial.X ^ 2, 0⟩ := by
      rw [map_pow, toQuadPoly_coordX, sq]
      apply QuadPoly.ext <;> simp [sq]
    rw [hpow]
    simp
  · rw [H0_2K, mem_degBound_iff]
    simp [case1Gens, case1Weights]
  · rw [H0_2K, mem_degBound_iff]
    simp [case1Gens, case1Weights]

lemma case1_evalBasis_bijective (f : Polynomial k) (hf : f.natDegree ≤ 6) (n : ℕ) (hn : 1 ≤ n) :
    Function.Bijective
      (evalBasisMap (H := H0_2K f) (one_mem_degBound f 0)
        (fun _ _ _ _ hx hy => by
          simpa [H0_2K, Nat.mul_add] using degBound_mul_mem hf hx hy)
        (case1Gens_mem f) n (case1Basis n) (case1Basis_wdeg n hn)) := by
  have h1 : (1 : HyperellipticCoordRing f) ∈ H0_2K f 0 := one_mem_degBound f 0
  have hmul : ∀ m₁ m₂ x y, x ∈ H0_2K f m₁ → y ∈ H0_2K f m₂ → x * y ∈ H0_2K f (m₁ + m₂) :=
    fun _ _ _ _ hx hy => by simpa [H0_2K, Nat.mul_add] using degBound_mul_mem hf hx hy
  have htoQ : ∀ c : Fin (4 * n - 1) → k,
      toQuadPoly f (evalBasisMap h1 hmul (case1Gens_mem f) n (case1Basis n)
        (case1Basis_wdeg n hn) c).1 =
      ⟨∑ t : Fin (2 * n + 1), Polynomial.C (c ⟨t.1, by omega⟩) * Polynomial.X ^ t.1,
       ∑ s : Fin (2 * n - 2), Polynomial.C (c ⟨2 * n + 1 + s.1, by omega⟩) * Polynomial.X ^ s.1⟩ := by
    intro c
    dsimp [evalBasisMap]
    simp_rw [case1Basis_evalMon f n]
    have hsplit : (∑ idx : Fin (4 * n - 1),
        c idx • (if idx.1 < 2 * n + 1 then coordX f ^ idx.1
          else coordX f ^ (idx.1 - (2 * n + 1)) * coordY f)) =
        (∑ t : Fin (2 * n + 1), c ⟨t.1, by omega⟩ • coordX f ^ t.1) +
        (∑ s : Fin (2 * n - 2), c ⟨2 * n + 1 + s.1, by omega⟩ •
          (coordX f ^ s.1 * coordY f)) := by
      have hcard : 4 * n - 1 = (2 * n + 1) + (2 * n - 2) := by omega
      rw [← Equiv.sum_comp (finCongr hcard.symm)]
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_castAdd, t.2, ↓reduceIte]
        rfl
      · refine Finset.sum_congr rfl fun s _ => ?_
        have hnot : ¬ (2 * n + 1 + s.1 < 2 * n + 1) := by omega
        have hsub : 2 * n + 1 + s.1 - (2 * n + 1) = s.1 := by omega
        simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_natAdd, hnot, ↓reduceIte, hsub]
        rfl
    rw [hsplit]
    have hP : (∑ t : Fin (2 * n + 1), c ⟨t.1, by omega⟩ • coordX f ^ t.1) =
        Polynomial.aeval (coordX f)
          (∑ t : Fin (2 * n + 1), Polynomial.C (c ⟨t.1, by omega⟩) * Polynomial.X ^ t.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, smul_coordRing]
    have hQ : (∑ s : Fin (2 * n - 2), c ⟨2 * n + 1 + s.1, by omega⟩ •
          (coordX f ^ s.1 * coordY f)) =
        Polynomial.aeval (coordX f)
          (∑ s : Fin (2 * n - 2), Polynomial.C (c ⟨2 * n + 1 + s.1, by omega⟩) * Polynomial.X ^ s.1) *
          coordY f := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, smul_coordRing, mul_assoc]
    rw [hP, hQ, map_add, map_mul, toQuadPoly_aeval_coordX, toQuadPoly_aeval_coordX, toQuadPoly_coordY]
    apply QuadPoly.ext <;> simp
  constructor
  · intro c₁ c₂ heq
    have hQeq : toQuadPoly f (evalBasisMap h1 hmul (case1Gens_mem f) n (case1Basis n)
          (case1Basis_wdeg n hn) c₁).1 =
        toQuadPoly f (evalBasisMap h1 hmul (case1Gens_mem f) n (case1Basis n)
          (case1Basis_wdeg n hn) c₂).1 := congrArg (fun x => toQuadPoly f x.1) heq
    rw [htoQ c₁, htoQ c₂] at hQeq
    have hp := congrArg QuadPoly.p hQeq
    have hq := congrArg QuadPoly.q hQeq
    funext idx
    by_cases h : idx.1 < 2 * n + 1
    · have hc := congrArg (fun P : Polynomial k => P.coeff idx.1) hp
      rw [coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow, dif_pos h, dif_pos h] at hc
      exact hc
    · have hlt : idx.1 - (2 * n + 1) < 2 * n - 2 := by omega
      have hc := congrArg (fun P : Polynomial k => P.coeff (idx.1 - (2 * n + 1))) hq
      rw [coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow, dif_pos hlt, dif_pos hlt] at hc
      have hidx : (⟨2 * n + 1 + (idx.1 - (2 * n + 1)), by omega⟩ : Fin (4 * n - 1)) = idx := by
        apply Fin.ext; dsimp only; omega
      simpa [hidx] using hc
  · intro g
    refine ⟨fun idx =>
      if idx.1 < 2 * n + 1 then (toQuadPoly f g.1).p.coeff idx.1
      else (toQuadPoly f g.1).q.coeff (idx.1 - (2 * n + 1)), ?_⟩
    apply Subtype.ext
    apply (coordRingEquiv f).injective
    change toQuadPoly f _ = toQuadPoly f g.1
    rw [htoQ]
    have hg := (mem_degBound_iff f (2 * n) g.1).mp g.2
    apply QuadPoly.ext
    · ext d
      rw [coeff_sum_C_mul_X_pow]
      by_cases hd : d < 2 * n + 1
      · rw [dif_pos hd]; dsimp only; rw [if_pos hd]
      · rw [dif_neg hd]; symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · ext d
      rw [coeff_sum_C_mul_X_pow]
      by_cases hd : d < 2 * n - 2
      · rw [dif_pos hd]; dsimp only
        have hnot : ¬ (2 * n + 1 + d < 2 * n + 1) := by omega
        have hsub : 2 * n + 1 + d - (2 * n + 1) = d := by omega
        rw [if_neg hnot, hsub]
      · rw [dif_neg hd]; symm
        by_cases hn2 : 2 * n < 3
        · rw [hg.2.1 hn2, Polynomial.coeff_zero]
        · have hqdeg := hg.2.2 (by omega)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Reduction of a monomial in `k[u, v, w, a, b]` modulo `case1Ideal f` to `case1Basis`. -/
lemma case1_reduce_v (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n) (m : Fin 5 →₀ ℕ)
    (hw : wdeg case1Weights m = n) (ha0 : m 3 = 0) (hb1 : m 4 ≤ 1) :
    ∃ c : Fin (4 * n - 1) → k,
      MvPolynomial.monomial m (1 : k) -
        ∑ j : Fin (4 * n - 1),
          MvPolynomial.C (c j) * MvPolynomial.monomial (case1Basis n j) (1 : k) ∈
        case1Ideal f := by
  suffices ∀ r (m : Fin 5 →₀ ℕ), m 1 = r → wdeg case1Weights m = n → m 3 = 0 → m 4 ≤ 1 →
      ∃ c : Fin (4 * n - 1) → k,
        MvPolynomial.monomial m (1 : k) -
          ∑ j : Fin (4 * n - 1),
            MvPolynomial.C (c j) * MvPolynomial.monomial (case1Basis n j) (1 : k) ∈
          case1Ideal f from this (m 1) m rfl hw ha0 hb1
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro m hr hw ha0 hb1
    by_cases hv : 2 ≤ m 1
    · let m' : Fin 5 →₀ ℕ :=
        m - Finsupp.single 1 2 + Finsupp.single 0 1 + Finsupp.single 2 1
      have hdecomp : m = (m - Finsupp.single 1 2) + Finsupp.single 1 2 := by
        ext i; fin_cases i <;> (simp; try omega)
      have hw' : wdeg case1Weights m' = n := by
        calc
          wdeg case1Weights m'
            = wdeg case1Weights (m - Finsupp.single 1 2) + 1 + 1 := by
              simp [m', wdeg_add, wdeg_single, case1Weights]
          _ = wdeg case1Weights ((m - Finsupp.single 1 2) + Finsupp.single 1 2) := by
              simp [wdeg_add, wdeg_single, case1Weights]
          _ = n := by rw [← hdecomp, hw]
      have hm'1 : m' 1 < r := by simp [m']; omega
      have hm'3 : m' 3 = 0 := by simp [m', ha0]
      have hm'4 : m' 4 ≤ 1 := by simp [m', hb1]
      rcases ih (m' 1) hm'1 m' rfl hw' hm'3 hm'4 with ⟨c', hc'⟩
      have hstep : MvPolynomial.monomial m (1 : k) - MvPolynomial.monomial m' (1 : k) ∈
          case1Ideal f := by
        have hgen : MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 ∈ case1Ideal f :=
          Ideal.subset_span (by simp)
        have hmul := (case1Ideal f).mul_mem_left
          (-MvPolynomial.monomial (m - Finsupp.single 1 2) (1 : k)) hgen
        convert hmul using 1
        have hX02 : (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 5) k) =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        have hX12 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 5) k) =
            MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
            mul_one]
        rw [hX02, hX12, neg_mul, mul_sub, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
          one_mul, ← hdecomp, ← add_assoc]
        ring
      have hadd := (case1Ideal f).add_mem hstep hc'
      refine ⟨c', ?_⟩
      convert hadd using 1; ring
    · have hn_eq : n = m 0 + m 1 + m 2 + 2 * m 4 := by
        rw [← hw]
        change ∑ i : Fin 5, m i * case1Weights i = _
        rw [Fin.sum_univ_five]
        simp [case1Weights, ha0]
        ring
      by_cases hb : m 4 = 0
      · let t := 2 * m 2 + m 1
        have ht : t < 2 * n + 1 := by omega
        let idx : Fin (4 * n - 1) := ⟨t, by omega⟩
        have hm_eq : m = case1Basis n idx := by
          ext i
          unfold case1Basis
          simp only [idx, ht, ↓reduceIte]
          fin_cases i
          · simp; omega
          · simp; omega
          · simp; omega
          · simp [ha0]
          · simp [hb]
        refine ⟨fun j => if j = idx then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single idx]
        · simp [hm_eq]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hb_eq : m 4 = 1 := by omega
        let s := 2 * m 2 + m 1 + 1
        have hs_lt : 2 * n + 1 + s < 4 * n - 1 := by omega
        let idx : Fin (4 * n - 1) := ⟨2 * n + 1 + s, hs_lt⟩
        have hm_eq : m = case1Basis n idx := by
          ext i
          unfold case1Basis
          have h1 : ¬ (idx.1 < 2 * n + 1) := by dsimp [idx]; omega
          have h2 : ¬ (idx.1 = 2 * n + 1) := by dsimp [idx]; omega
          simp only [h1, h2, ↓reduceIte]
          have hsub : idx.1 - (2 * n + 1) = s := by dsimp [idx]; omega
          rw [hsub]
          fin_cases i
          · simp; omega
          · simp; omega
          · simp; omega
          · simp [ha0]
          · simp [hb_eq]
        refine ⟨fun j => if j = idx then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single idx]
        · simp [hm_eq]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h

lemma case1_reduce_a (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n) (m : Fin 5 →₀ ℕ)
    (hw : wdeg case1Weights m = n) (hab : m 3 + m 4 ≤ 1) :
    ∃ c : Fin (4 * n - 1) → k,
      MvPolynomial.monomial m (1 : k) -
        ∑ j : Fin (4 * n - 1),
          MvPolynomial.C (c j) * MvPolynomial.monomial (case1Basis n j) (1 : k) ∈
        case1Ideal f := by
  by_cases ha0 : m 3 = 0
  · exact case1_reduce_v f n hn m hw ha0 (by omega)
  · have ha_eq : m 3 = 1 := by omega
    have hb_eq : m 4 = 0 := by omega
    by_cases hv : 1 ≤ m 1
    · let m' : Fin 5 →₀ ℕ :=
        m - Finsupp.single 1 1 - Finsupp.single 3 1 + Finsupp.single 0 1 + Finsupp.single 4 1
      have hdecomp : m = (m - Finsupp.single 1 1 - Finsupp.single 3 1) +
          (Finsupp.single 1 1 + Finsupp.single 3 1) := by
        ext i; fin_cases i <;> simp <;> omega
      have hw' : wdeg case1Weights m' = n := by
        calc
          wdeg case1Weights m'
            = wdeg case1Weights (m - Finsupp.single 1 1 - Finsupp.single 3 1) + 1 + 2 := by
              simp [m', wdeg_add, wdeg_single, case1Weights]
          _ = wdeg case1Weights ((m - Finsupp.single 1 1 - Finsupp.single 3 1) +
              (Finsupp.single 1 1 + Finsupp.single 3 1)) := by
              simp [wdeg_add, wdeg_single, case1Weights]
          _ = n := by rw [← hdecomp, hw]
      have hm'3 : m' 3 = 0 := by simp [m', ha_eq]
      have hm'4 : m' 4 ≤ 1 := by simp [m', hb_eq]
      rcases case1_reduce_v f n hn m' hw' hm'3 hm'4 with ⟨c', hc'⟩
      have hstep : MvPolynomial.monomial m (1 : k) - MvPolynomial.monomial m' (1 : k) ∈
          case1Ideal f := by
        have hgen : MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 4 ∈
            case1Ideal f := Ideal.subset_span (by simp)
        have hmul := (case1Ideal f).mul_mem_left
          (MvPolynomial.monomial (m - Finsupp.single 1 1 - Finsupp.single 3 1) (1 : k)) hgen
        convert hmul using 1
        have h13 : (MvPolynomial.X 1 * MvPolynomial.X 3 : MvPolynomial (Fin 5) k) =
            MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) 1 := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        have h04 : (MvPolynomial.X 0 * MvPolynomial.X 4 : MvPolynomial (Fin 5) k) =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 4 1) 1 := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        rw [h13, h04, mul_sub, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul,
          ← hdecomp, ← add_assoc]
      have hadd := (case1Ideal f).add_mem hstep hc'
      refine ⟨c', ?_⟩
      convert hadd using 1; ring
    · by_cases hw2 : 1 ≤ m 2
      · let m' : Fin 5 →₀ ℕ :=
          m - Finsupp.single 2 1 - Finsupp.single 3 1 + Finsupp.single 1 1 + Finsupp.single 4 1
        have hdecomp : m = (m - Finsupp.single 2 1 - Finsupp.single 3 1) +
            (Finsupp.single 2 1 + Finsupp.single 3 1) := by
          ext i; fin_cases i <;> simp <;> omega
        have hw' : wdeg case1Weights m' = n := by
          calc
            wdeg case1Weights m'
              = wdeg case1Weights (m - Finsupp.single 2 1 - Finsupp.single 3 1) + 1 + 2 := by
                simp [m', wdeg_add, wdeg_single, case1Weights]
            _ = wdeg case1Weights ((m - Finsupp.single 2 1 - Finsupp.single 3 1) +
                (Finsupp.single 2 1 + Finsupp.single 3 1)) := by
                simp [wdeg_add, wdeg_single, case1Weights]
            _ = n := by rw [← hdecomp, hw]
        have hm'3 : m' 3 = 0 := by simp [m', ha_eq]
        have hm'4 : m' 4 ≤ 1 := by simp [m', hb_eq]
        rcases case1_reduce_v f n hn m' hw' hm'3 hm'4 with ⟨c', hc'⟩
        have hstep : MvPolynomial.monomial m (1 : k) - MvPolynomial.monomial m' (1 : k) ∈
            case1Ideal f := by
          have hgen : MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 4 ∈
              case1Ideal f := Ideal.subset_span (by simp)
          have hmul := (case1Ideal f).mul_mem_left
            (MvPolynomial.monomial (m - Finsupp.single 2 1 - Finsupp.single 3 1) (1 : k)) hgen
          convert hmul using 1
          have h23 : (MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 5) k) =
              MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 1 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          have h14 : (MvPolynomial.X 1 * MvPolynomial.X 4 : MvPolynomial (Fin 5) k) =
              MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 4 1) 1 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          rw [h23, h14, mul_sub, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul,
            ← hdecomp, ← add_assoc]
        have hadd := (case1Ideal f).add_mem hstep hc'
        refine ⟨c', ?_⟩
        convert hadd using 1; ring
      · have hn_eq : n = m 0 + 2 := by
          rw [← hw]
          change ∑ i : Fin 5, m i * case1Weights i = _
          rw [Fin.sum_univ_five]
          simp [case1Weights, ha_eq, hb_eq]
          omega
        have hlt : 2 * n + 1 < 4 * n - 1 := by omega
        let idx : Fin (4 * n - 1) := ⟨2 * n + 1, hlt⟩
        have hm_eq : m = case1Basis n idx := by
          ext i
          unfold case1Basis
          have h1 : ¬ (idx.1 < 2 * n + 1) := by dsimp [idx]; omega
          simp only [h1, ↓reduceIte, idx]
          fin_cases i
          · simp; omega
          · simp; omega
          · simp; omega
          · simp [ha_eq]
          · simp [hb_eq]
        refine ⟨fun j => if j = idx then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single idx]
        · simp [hm_eq]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h

lemma case1Cubic_support_wdeg (f : Polynomial k) (m : Fin 5 →₀ ℕ)
    (hm : m ∈ (case1Cubic f).support) :
    wdeg case1Weights m = 3 ∧ m 3 = 0 ∧ m 4 = 0 := by
  have h1 : ∀ p q : MvPolynomial (Fin 5) k,
      (∀ s ∈ p.support, wdeg case1Weights s = 3 ∧ s 3 = 0 ∧ s 4 = 0) →
      (∀ s ∈ q.support, wdeg case1Weights s = 3 ∧ s 3 = 0 ∧ s 4 = 0) →
      ∀ s ∈ (p + q).support, wdeg case1Weights s = 3 ∧ s 3 = 0 ∧ s 4 = 0 := by
    intro p q hp hq s hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · exact hp s h
    · exact hq s h
  have hterm : ∀ (c : k) (a b d : ℕ), a + b + d = 3 →
      ∀ s ∈ (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
          MvPolynomial.X 2 ^ d : MvPolynomial (Fin 5) k).support,
        wdeg case1Weights s = 3 ∧ s 3 = 0 ∧ s 4 = 0 := by
    intro c a b d habd s hs
    have heq : (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
        MvPolynomial.X 2 ^ d : MvPolynomial (Fin 5) k) =
        MvPolynomial.monomial
          (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d) c := by
      simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul]
    rw [heq] at hs
    have hs_eq : s = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
    subst hs_eq
    refine ⟨?_, ?_, ?_⟩
    · simp only [wdeg_add, wdeg_single, case1Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one]
      omega
    · simp
    · simp
  have hcf : case1Cubic f =
      (MvPolynomial.C 1 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 3) +
      (MvPolynomial.C (f.coeff 5) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 2) +
      (MvPolynomial.C (f.coeff 4) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 2) +
      (MvPolynomial.C (f.coeff 3) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 1) +
      (MvPolynomial.C (f.coeff 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1) +
      (MvPolynomial.C (f.coeff 1) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 0) +
      (MvPolynomial.C (f.coeff 0) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0) := by
    unfold case1Cubic; simp only [map_one, pow_zero, pow_one, one_mul, mul_one]
  rw [hcf] at hm
  exact h1 _ _
    (h1 _ _
      (h1 _ _
        (h1 _ _
          (h1 _ _
            (h1 _ _
              (hterm _ 0 0 3 rfl)
              (hterm _ 0 1 2 rfl))
            (hterm _ 1 0 2 rfl))
          (hterm _ 1 1 1 rfl))
        (hterm _ 2 0 1 rfl))
      (hterm _ 2 1 0 rfl))
    (hterm _ 3 0 0 rfl)
    m hm

lemma case1_reduce_deg (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n) (m : Fin 5 →₀ ℕ)
    (hw : wdeg case1Weights m = n) :
    ∃ c : Fin (4 * n - 1) → k,
      MvPolynomial.monomial m (1 : k) -
        ∑ j : Fin (4 * n - 1),
          MvPolynomial.C (c j) * MvPolynomial.monomial (case1Basis n j) (1 : k) ∈
        case1Ideal f := by
  suffices ∀ d (m : Fin 5 →₀ ℕ), m 3 + m 4 = d → wdeg case1Weights m = n →
      ∃ c : Fin (4 * n - 1) → k,
        MvPolynomial.monomial m (1 : k) -
          ∑ j : Fin (4 * n - 1),
            MvPolynomial.C (c j) * MvPolynomial.monomial (case1Basis n j) (1 : k) ∈
          case1Ideal f from this (m 3 + m 4) m rfl hw
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m hd hw
    by_cases hab : m 3 + m 4 ≤ 1
    · exact case1_reduce_a f n hn m hw hab
    · have hpoly : ∀ (q : MvPolynomial (Fin 5) k),
          (∀ s ∈ q.support, wdeg case1Weights s = n ∧ s 3 + s 4 < d) →
          MvPolynomial.monomial m (1 : k) - q ∈ case1Ideal f →
          ∃ c : Fin (4 * n - 1) → k,
            MvPolynomial.monomial m (1 : k) -
              ∑ j : Fin (4 * n - 1),
                MvPolynomial.C (c j) * MvPolynomial.monomial (case1Basis n j) (1 : k) ∈
              case1Ideal f := by
        intro q hq hmq
        have hred_s : ∀ s ∈ q.support,
            ∃ cs : Fin (4 * n - 1) → k,
              MvPolynomial.monomial s (q.coeff s) -
                ∑ j : Fin (4 * n - 1),
                  MvPolynomial.C (cs j) * MvPolynomial.monomial (case1Basis n j) (1 : k) ∈
                case1Ideal f := by
          intro s hs
          rcases hq s hs with ⟨hws, hds⟩
          rcases ih (s 3 + s 4) hds s rfl hws with ⟨c₀, hc₀⟩
          refine ⟨fun j => q.coeff s * c₀ j, ?_⟩
          have hmul := (case1Ideal f).mul_mem_left (MvPolynomial.C (q.coeff s)) hc₀
          convert hmul using 1
          rw [mul_sub, Finset.mul_sum]
          congr 1
          · rw [MvPolynomial.C_mul_monomial, mul_one]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, ← map_mul]
        choose cs hcs using hred_s
        refine ⟨fun j => ∑ s ∈ q.support.attach, cs s.1 s.2 j, ?_⟩
        have hsumI : q - ∑ j : Fin (4 * n - 1),
            MvPolynomial.C (∑ s ∈ q.support.attach, cs s.1 s.2 j) *
              MvPolynomial.monomial (case1Basis n j) (1 : k) ∈
            case1Ideal f := by
          have hsub := Submodule.sum_mem (case1Ideal f) fun s (_ : s ∈ q.support.attach) =>
            hcs s.1 s.2
          convert hsub using 1
          rw [Finset.sum_sub_distrib, Finset.sum_attach q.support (fun s => MvPolynomial.monomial s (q.coeff s)),
            ← q.as_sum]
          congr 1
          simp only [map_sum, Finset.sum_mul]
          exact Finset.sum_comm
        have hadd := (case1Ideal f).add_mem hmq hsumI
        convert hadd using 1; ring
      by_cases ha2 : 2 ≤ m 3
      · let m₀ := m - Finsupp.single 3 2
        have hdecomp : m = m₀ + Finsupp.single 3 2 := by
          ext i; fin_cases i <;> (simp [m₀]; try omega)
        refine hpoly (MvPolynomial.monomial (m₀ + Finsupp.single 0 1) 1 * case1Cubic f) ?_ ?_
        · intro s hs
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
          have hs₁_eq : s₁ = m₀ + Finsupp.single 0 1 :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs₁)
          subst hs₁_eq
          rcases case1Cubic_support_wdeg f s₂ hs₂ with ⟨hw2, hs₂3, hs₂4⟩
          refine ⟨?_, ?_⟩
          · rw [← hw, hdecomp, wdeg_add, wdeg_add, wdeg_add, wdeg_single, wdeg_single, hw2]
            simp [case1Weights]
          · simp [m₀, hs₂3, hs₂4]; omega
        · have hgen : MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * case1Cubic f ∈ case1Ideal f :=
            Ideal.subset_span (by simp)
          have hmul := (case1Ideal f).mul_mem_left (MvPolynomial.monomial m₀ 1) hgen
          convert hmul using 1
          have hX32 : (MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin 5) k) =
              MvPolynomial.monomial (Finsupp.single 3 2) 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
              smul_eq_mul, mul_one]
          rw [mul_sub, hX32, MvPolynomial.monomial_mul, one_mul, ← hdecomp, ← mul_assoc]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      · by_cases hb2 : 2 ≤ m 4
        · let m₀ := m - Finsupp.single 4 2
          have hdecomp : m = m₀ + Finsupp.single 4 2 := by
            ext i; fin_cases i <;> (simp [m₀]; try omega)
          refine hpoly (MvPolynomial.monomial (m₀ + Finsupp.single 2 1) 1 * case1Cubic f) ?_ ?_
          · intro s hs
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
            have hs₁_eq : s₁ = m₀ + Finsupp.single 2 1 :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs₁)
            subst hs₁_eq
            rcases case1Cubic_support_wdeg f s₂ hs₂ with ⟨hw2, hs₂3, hs₂4⟩
            refine ⟨?_, ?_⟩
            · rw [← hw, hdecomp, wdeg_add, wdeg_add, wdeg_add, wdeg_single, wdeg_single, hw2]
              simp [case1Weights]
            · simp [m₀, hs₂3, hs₂4]; omega
          · have hgen : MvPolynomial.X 4 ^ 2 - MvPolynomial.X 2 * case1Cubic f ∈ case1Ideal f :=
              Ideal.subset_span (by simp)
            have hmul := (case1Ideal f).mul_mem_left (MvPolynomial.monomial m₀ 1) hgen
            convert hmul using 1
            have hX42 : (MvPolynomial.X 4 ^ 2 : MvPolynomial (Fin 5) k) =
                MvPolynomial.monomial (Finsupp.single 4 2) 1 := by
              rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
                smul_eq_mul, mul_one]
            rw [mul_sub, hX42, MvPolynomial.monomial_mul, one_mul, ← hdecomp, ← mul_assoc]
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        · have ha1 : 1 ≤ m 3 := by omega
          have hb1 : 1 ≤ m 4 := by omega
          let m₀ := m - Finsupp.single 3 1 - Finsupp.single 4 1
          have hdecomp : m = m₀ + (Finsupp.single 3 1 + Finsupp.single 4 1) := by
            ext i; fin_cases i <;> simp [m₀] <;> omega
          refine hpoly (MvPolynomial.monomial (m₀ + Finsupp.single 1 1) 1 * case1Cubic f) ?_ ?_
          · intro s hs
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
            have hs₁_eq : s₁ = m₀ + Finsupp.single 1 1 :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs₁)
            subst hs₁_eq
            rcases case1Cubic_support_wdeg f s₂ hs₂ with ⟨hw2, hs₂3, hs₂4⟩
            refine ⟨?_, ?_⟩
            · rw [← hw, hdecomp, wdeg_add, wdeg_add, wdeg_add, wdeg_add, wdeg_single, wdeg_single,
                wdeg_single, hw2]
              simp [case1Weights]
            · simp [m₀, hs₂3, hs₂4]; omega
          · have hgen : MvPolynomial.X 3 * MvPolynomial.X 4 - MvPolynomial.X 1 * case1Cubic f ∈
                case1Ideal f := Ideal.subset_span (by simp)
            have hmul := (case1Ideal f).mul_mem_left (MvPolynomial.monomial m₀ 1) hgen
            convert hmul using 1
            have hX34 : (MvPolynomial.X 3 * MvPolynomial.X 4 : MvPolynomial (Fin 5) k) =
                MvPolynomial.monomial (Finsupp.single 3 1 + Finsupp.single 4 1) 1 := by
              rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            rw [mul_sub, hX34, MvPolynomial.monomial_mul, one_mul, ← hdecomp, ← mul_assoc]
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]

lemma case1_reduce (f : Polynomial k) (m : Fin 5 →₀ ℕ) (hm1 : 1 ≤ wdeg case1Weights m) :
    ∃ c : Fin (4 * wdeg case1Weights m - 1) → k,
      MvPolynomial.monomial m (1 : k) -
        ∑ j : Fin (4 * wdeg case1Weights m - 1),
          MvPolynomial.C (c j) *
            MvPolynomial.monomial (case1Basis (wdeg case1Weights m) j) (1 : k) ∈
        case1Ideal f :=
  case1_reduce_deg f (wdeg case1Weights m) hm1 m rfl

/-- Complete proof of Case 1 (`D = 2K`). -/
theorem case1_main (f : Polynomial k) (hmon : f.Monic) (hdeg : f.natDegree = 6) :
    RingHom.ker (case1Map f).toRingHom = case1Ideal f ∧
    Set.range (case1Map f) = gradedSectionCarrier f (H0_2K f) ∧
    (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_2K f n)) ∧
    case1Map f (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) = 0 := by
  have hker := case1Ideal_le_ker f hmon hdeg
  have hpres := graded_presentation case1Weights
    (fun i => by fin_cases i <;> simp [case1Weights])
    (case1Gens f) (H0_2K f)
    (one_mem_degBound f 0)
    (fun _ _ _ _ hx hy => by simpa [H0_2K, Nat.mul_add] using degBound_mul_mem (by omega) hx hy)
    (case1Gens_mem f)
    (fun g hg => (degBound_zero_iff f g).mp hg)
    (case1Ideal f)
    (by rw [← case1Map_eq]; exact hker)
    case1Basis case1Basis_wdeg (case1_reduce f) (case1_evalBasis_bijective f (by omega))
  rw [← case1Map_eq] at hpres
  refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_⟩
  have hmem : MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 ∈ case1Ideal f :=
    Ideal.subset_span (by simp)
  exact hker hmem

end Case1

/-! ### Section 4: Truncated Power Series (Hensel Lifting) and Dimension Upper Bounds -/

section HenselAndFinrank

variable {k : Type*} [Field k]

lemma surjective_of_triangular {V : Type*} [AddCommGroup V] [Module k V]
    {N : ℕ} (L : V →ₗ[k] (Fin N → k))
    (v : Fin N → V)
    (hzero : ∀ j i : Fin N, i.1 < j.1 → L (v j) i = 0)
    (hdiag : ∀ j : Fin N, L (v j) j ≠ 0) :
    Function.Surjective L := by
  have hstep : ∀ d : ℕ, d ≤ N → ∀ y : Fin N → k, (∀ i : Fin N, i.1 < N - d → y i = 0) →
      y ∈ LinearMap.range L := by
    intro d
    induction d with
    | zero =>
      intro _ y hy
      have hy0 : y = 0 := by funext i; exact hy i (by omega)
      rw [hy0]; exact (LinearMap.range L).zero_mem
    | succ d ih =>
      intro hd y hy
      let j : Fin N := ⟨N - 1 - d, by omega⟩
      let c : k := y j / L (v j) j
      let y' : Fin N → k := y - c • L (v j)
      have hy' : ∀ i : Fin N, i.1 < N - d → y' i = 0 := by
        intro i hi
        dsimp [y']
        by_cases hlt : i.1 < N - 1 - d
        · have hyi : y i = 0 := hy i (by omega)
          have hvi : L (v j) i = 0 := hzero j i hlt
          simp [hyi, hvi]
        · have hij : i = j := Fin.ext (by dsimp [j]; omega)
          subst hij
          change y j - c * L (v j) j = 0
          dsimp [c]
          rw [div_mul_cancel₀ _ (hdiag j), sub_self]
      have hmem' : y' ∈ LinearMap.range L := ih (by omega) y' hy'
      have hmemv : c • L (v j) ∈ LinearMap.range L :=
        Submodule.smul_mem _ c (LinearMap.mem_range_self L (v j))
      have hadd := (LinearMap.range L).add_mem hmem' hmemv
      convert hadd using 1
      dsimp [y']; abel
  intro y
  have := hstep N le_rfl y (fun i hi => by omega)
  exact LinearMap.mem_range.mp this

lemma surjective_prod_of_triangular {V : Type*} [AddCommGroup V] [Module k V]
    {N : ℕ} (L0 L1 : V →ₗ[k] (Fin N → k))
    (v w : Fin N → V)
    (hL1v : ∀ j, L1 (v j) = 0)
    (hv0 : ∀ j i : Fin N, i.1 < j.1 → L0 (v j) i = 0)
    (hvd : ∀ j : Fin N, L0 (v j) j ≠ 0)
    (hL0w : ∀ j, L0 (w j) = 0)
    (hw0 : ∀ j i : Fin N, i.1 < j.1 → L1 (w j) i = 0)
    (hwd : ∀ j : Fin N, L1 (w j) j ≠ 0) :
    Function.Surjective (L0.prod L1) := by
  let V0 : Submodule k V := LinearMap.ker L1
  let V1 : Submodule k V := LinearMap.ker L0
  have hsurj0 : Function.Surjective (L0.comp V0.subtype) :=
    surjective_of_triangular (L0.comp V0.subtype) (fun j => ⟨v j, hL1v j⟩) hv0 hvd
  have hsurj1 : Function.Surjective (L1.comp V1.subtype) :=
    surjective_of_triangular (L1.comp V1.subtype) (fun j => ⟨w j, hL0w j⟩) hw0 hwd
  rintro ⟨y0, y1⟩
  rcases hsurj0 y0 with ⟨⟨x0, hx0⟩, hL0x0⟩
  rcases hsurj1 y1 with ⟨⟨x1, hx1⟩, hL1x1⟩
  refine ⟨x0 + x1, ?_⟩
  apply Prod.ext
  · change L0 (x0 + x1) = y0
    rw [map_add, LinearMap.mem_ker.mp hx1, add_zero]
    exact hL0x0
  · change L1 (x0 + x1) = y1
    rw [map_add, LinearMap.mem_ker.mp hx0, zero_add]
    exact hL1x1

lemma bijective_of_injective_of_finrank_le {W : Type*} [AddCommGroup W] [Module k W]
    [Module.Finite k W] {N : ℕ} (L : (Fin N → k) →ₗ[k] W)
    (hinj : Function.Injective L) (hdim : Module.finrank k W ≤ N) :
    Function.Bijective L := by
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have h1 : Module.finrank k (LinearMap.range L) = N := by
    rw [← (LinearEquiv.ofInjective L hinj).finrank_eq, Module.finrank_fin_fun]
  have hq := (LinearMap.range L).finrank_quotient_add_finrank
  have hq0 : Module.finrank k (W ⧸ LinearMap.range L) = 0 := by omega
  have ⟨x, hx⟩ : ∃ x : W, x ∉ LinearMap.range L := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun x _ => hall x)
  have hnt : Nontrivial (W ⧸ LinearMap.range L) :=
    ⟨⟨Submodule.Quotient.mk x, 0, by rwa [ne_eq, Submodule.Quotient.mk_eq_zero]⟩⟩
  have hpos : 0 < Module.finrank k (W ⧸ LinearMap.range L) := Module.finrank_pos
  omega

/-- Truncated polynomial ring `k[t] / (t^N)`. -/
abbrev TruncPoly (k : Type*) [Field k] (N : ℕ) :=
  Polynomial k ⧸ Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k))

/-- Coefficient extraction `k[t] / (t^N) →ₗ[k] (Fin N → k)`. -/
def truncCoeff (N : ℕ) : TruncPoly k N →ₗ[k] (Fin N → k) where
  toFun := Quotient.lift (fun P (i : Fin N) => P.coeff i.1) (by
    intro P Q hPQ
    have hmk : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k))) P =
        Ideal.Quotient.mk _ Q := Quotient.sound hPQ
    have hmem : P - Q ∈ Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k)) :=
      Ideal.Quotient.eq.mp hmk
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨R, hR⟩
    funext i
    have h0 : (P - Q).coeff i.1 = 0 := by
      rw [hR, Polynomial.coeff_X_pow_mul']
      rw [if_neg (by omega)]
    exact sub_eq_zero.mp (by rwa [← Polynomial.coeff_sub]))
  map_add' x y := by
    refine Quotient.inductionOn₂' x y fun P Q => ?_
    funext i
    change (P + Q).coeff i.1 = P.coeff i.1 + Q.coeff i.1
    exact Polynomial.coeff_add P Q i.1
  map_smul' c x := by
    refine Quotient.inductionOn' x fun P => ?_
    funext i
    change (c • P).coeff i.1 = c * P.coeff i.1
    exact Polynomial.coeff_smul c P i.1

@[simp] lemma truncCoeff_mk (N : ℕ) (P : Polynomial k) (i : Fin N) :
    truncCoeff N (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k))) P) i =
      P.coeff i.1 := rfl

lemma aeval_mk_trunc (f P : Polynomial k) (N : ℕ) :
    Polynomial.aeval
      (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k))) P) f =
      Ideal.Quotient.mk _ (f.comp P) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Polynomial.add_comp, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
    rfl

lemma truncPoly_vanish_pointIdeal_pow {f : Polynomial k} {a b : k} {N : ℕ}
    (φ : HyperellipticCoordRing f →ₐ[k] TruncPoly k N)
    (hx : φ (coordX f - algebraMap k _ a) ∈
      Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k N)))
    (hy : φ (coordY f - algebraMap k _ b) ∈
      Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k N))) :
    ∀ g ∈ pointIdeal f a b ^ N, φ g = 0 := by
  have hmap : Ideal.map φ.toRingHom (pointIdeal f a b) ≤
      Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k N)) := by
    rw [pointIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  intro g hg
  have hmem : φ g ∈ Ideal.map φ.toRingHom (pointIdeal f a b ^ N) :=
    Ideal.mem_map_of_mem φ.toRingHom hg
  rw [Ideal.map_pow] at hmem
  have hle : Ideal.map φ.toRingHom (pointIdeal f a b) ^ N ≤
      Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k N)) ^ N :=
    Ideal.pow_right_mono hmap N
  have hspan : Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k N)) ^ N =
      (⊥ : Ideal (TruncPoly k N)) := by
    rw [Ideal.span_singleton_pow, ← map_pow]
    have h0 : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k)))
        (Polynomial.X ^ N) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0, Ideal.span_singleton_eq_bot]
  exact Ideal.mem_bot.mp (hspan ▸ hle hmem)

/-- Recursive Hensel lifting of `y(t)` for `y(t)^2 ≡ f(a + t) (mod t^{m+1})` when `b ≠ 0`. -/
def henselY (f : Polynomial k) (a b : k) : ℕ → Polynomial k
  | 0 => Polynomial.C b
  | m + 1 =>
    let y := henselY f a b m
    let fs := f.comp (Polynomial.C a + Polynomial.X)
    y - Polynomial.C (((y ^ 2 - fs).coeff (m + 1)) / (2 * b)) * Polynomial.X ^ (m + 1)

lemma henselY_spec (f : Polynomial k) (h2 : (2 : k) ≠ 0) (a b : k) (hb : b ≠ 0)
    (hfa : f.eval a = b ^ 2) (m : ℕ) :
    (henselY f a b m).coeff 0 = b ∧
    ∀ d ≤ m, ((henselY f a b m) ^ 2 - f.comp (Polynomial.C a + Polynomial.X)).coeff d = 0 := by
  let fs := f.comp (Polynomial.C a + Polynomial.X)
  induction m with
  | zero =>
    refine ⟨by simp [henselY], fun d hd => ?_⟩
    have hd0 : d = 0 := by omega
    subst hd0
    have hfs0 : fs.coeff 0 = b ^ 2 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simpa using hfa
    change ((Polynomial.C b) ^ 2 - fs).coeff 0 = 0
    rw [Polynomial.coeff_sub, ← map_pow, Polynomial.coeff_C_zero, hfs0, sub_self]
  | succ m ih =>
    rcases ih with ⟨h0, hvan⟩
    set y := henselY f a b m
    set r := (y ^ 2 - fs).coeff (m + 1)
    set c := r / (2 * b)
    have hy' : henselY f a b (m + 1) = y - Polynomial.C c * Polynomial.X ^ (m + 1) := rfl
    rw [hy']
    refine ⟨?_, ?_⟩
    · simp [Polynomial.coeff_X_pow, h0]
    · intro d hd
      have hexp : (y - Polynomial.C c * Polynomial.X ^ (m + 1)) ^ 2 - fs =
          (y ^ 2 - fs) - (2 * y * Polynomial.C c) * Polynomial.X ^ (m + 1) +
            Polynomial.C (c ^ 2) * Polynomial.X ^ (2 * (m + 1)) := by
        rw [map_pow]; ring
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub]
      by_cases hlt : d ≤ m
      · have h1 : (y ^ 2 - fs).coeff d = 0 := hvan d hlt
        have h2' : ((2 * y * Polynomial.C c) * Polynomial.X ^ (m + 1)).coeff d = 0 := by
          rw [mul_comm, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
        have h3 : (Polynomial.C (c ^ 2) * Polynomial.X ^ (2 * (m + 1))).coeff d = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
        rw [h1, h2', h3]; ring
      · have hd_eq : d = m + 1 := by omega
        subst hd_eq
        have h2' : ((2 * y * Polynomial.C c) * Polynomial.X ^ (m + 1)).coeff (m + 1) = r := by
          rw [mul_comm, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
            Polynomial.coeff_mul_C, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero,
            Finset.sum_singleton]
          simp only [Polynomial.coeff_ofNat_zero, h0, c]
          have h2b : (2 : k) * b ≠ 0 := mul_ne_zero h2 hb
          field_simp
        have h3 : (Polynomial.C (c ^ 2) * Polynomial.X ^ (2 * (m + 1))).coeff (m + 1) = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
        rw [h2', h3]
        change r - r + 0 = 0
        ring

/-- Evaluation `A(f) →ₐ[k] k[t]/(t^N)` at a non-Weierstrass smooth point `(a, b)` (`b ≠ 0`). -/
def evNonWeierstrass (f : Polynomial k) (h2 : (2 : k) ≠ 0) (a b : k) (hb : b ≠ 0)
    (hfa : f.eval a = b ^ 2) (N : ℕ) (hN : 1 ≤ N) :
    HyperellipticCoordRing f →ₐ[k] TruncPoly k N :=
  Ideal.Quotient.liftₐ
    (Ideal.span ({MvPolynomial.X 1 ^ 2 -
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k)))
    (MvPolynomial.aeval
      ![Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.X),
        Ideal.Quotient.mk _ (henselY f a b (N - 1))])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hrel : MvPolynomial.aeval
          (![Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k)))
              (Polynomial.C a + Polynomial.X),
            Ideal.Quotient.mk _ (henselY f a b (N - 1))] : Fin 2 → TruncPoly k N)
          (MvPolynomial.X 1 ^ 2 -
            Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
        rw [map_sub, map_pow, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
          MvPolynomial.aeval_X]
        change Ideal.Quotient.mk _ (henselY f a b (N - 1)) ^ 2 -
          Polynomial.aeval (Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.X)) f = 0
        rw [aeval_mk_trunc, ← map_pow, ← map_sub]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
        intro d hd
        exact (henselY_spec f h2 a b hb hfa (N - 1)).2 d (by omega)
      rw [hrel, zero_mul])

lemma evNonWeierstrass_coordX (f : Polynomial k) (h2 : (2 : k) ≠ 0) (a b : k) (hb : b ≠ 0)
    (hfa : f.eval a = b ^ 2) (N : ℕ) (hN : 1 ≤ N) :
    evNonWeierstrass f h2 a b hb hfa N hN (coordX f) =
      Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.X) := by
  change (MvPolynomial.aeval _ : MvPolynomial (Fin 2) k →ₐ[k] TruncPoly k N)
    (MvPolynomial.X 0) = _
  simp

lemma evNonWeierstrass_coordY (f : Polynomial k) (h2 : (2 : k) ≠ 0) (a b : k) (hb : b ≠ 0)
    (hfa : f.eval a = b ^ 2) (N : ℕ) (hN : 1 ≤ N) :
    evNonWeierstrass f h2 a b hb hfa N hN (coordY f) =
      Ideal.Quotient.mk _ (henselY f a b (N - 1)) := by
  change (MvPolynomial.aeval _ : MvPolynomial (Fin 2) k →ₐ[k] TruncPoly k N)
    (MvPolynomial.X 1) = _
  simp

lemma evNonWeierstrass_vanish (f : Polynomial k) (h2 : (2 : k) ≠ 0) (a b : k) (hb : b ≠ 0)
    (hfa : f.eval a = b ^ 2) (N : ℕ) (hN : 1 ≤ N) :
    ∀ g ∈ pointIdeal f a b ^ N, evNonWeierstrass f h2 a b hb hfa N hN g = 0 := by
  apply truncPoly_vanish_pointIdeal_pow
  · rw [map_sub, evNonWeierstrass_coordX, AlgHom.commutes]
    have hsub : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k)))
        (Polynomial.C a + Polynomial.X) - algebraMap k (TruncPoly k N) a =
        Ideal.Quotient.mk _ Polynomial.X := by
      change Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.X) -
        Ideal.Quotient.mk _ (Polynomial.C a) = _
      rw [← map_sub]; simp
    rw [hsub]; exact Ideal.subset_span rfl
  · rw [map_sub, evNonWeierstrass_coordY, AlgHom.commutes]
    change Ideal.Quotient.mk _ (henselY f a b (N - 1)) - Ideal.Quotient.mk _ (Polynomial.C b) ∈ _
    rw [← map_sub]
    have hdvd : Polynomial.X ∣ henselY f a b (N - 1) - Polynomial.C b := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        (henselY_spec f h2 a b hb hfa (N - 1)).1, sub_self]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- Recursive Hensel lifting of `u(t)` for `f(a + u(t)) ≡ t^2 (mod t^{m+2})` when `f(a) = 0, f'(a) ≠ 0`. -/
def henselU (f : Polynomial k) (a : k) : ℕ → Polynomial k
  | 0 => 0
  | m + 1 =>
    let u := henselU f a m
    let fs := f.comp (Polynomial.C a + Polynomial.X)
    let f1 := fs.coeff 1
    u - Polynomial.C (((fs.comp u - Polynomial.X ^ 2).coeff (m + 2)) / f1) * Polynomial.X ^ (m + 2)

lemma comp_sub_dvd_of_dvd (h u v : Polynomial k) :
    v ∣ h.comp (u + v) - h.comp u := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.add_comp]
    have : p.comp (u + v) + q.comp (u + v) - (p.comp u + q.comp u) =
        (p.comp (u + v) - p.comp u) + (q.comp (u + v) - q.comp u) := by ring
    rw [this]
    exact dvd_add hp hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.X_comp, ← mul_sub]
    apply dvd_mul_of_dvd_right
    have hd := sub_dvd_pow_sub_pow (u + v) u n
    simpa [add_sub_cancel_left] using hd

lemma henselU_spec (f : Polynomial k) (a : k) (hfa : f.eval a = 0)
    (hf1 : (f.comp (Polynomial.C a + Polynomial.X)).coeff 1 ≠ 0) (m : ℕ) :
    Polynomial.X ^ 2 ∣ henselU f a m ∧
    (∀ d ≤ m + 1, ((f.comp (Polynomial.C a + Polynomial.X)).comp (henselU f a m) -
      Polynomial.X ^ 2).coeff d = 0) ∧
    (1 ≤ m → (henselU f a m).coeff 2 = ((f.comp (Polynomial.C a + Polynomial.X)).coeff 1)⁻¹) := by
  let fs := f.comp (Polynomial.C a + Polynomial.X)
  have hfs0 : fs.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simpa using hfa
  set f1 := fs.coeff 1
  have hfs_decomp : ∃ hrem : Polynomial k, fs = Polynomial.C f1 * Polynomial.X + Polynomial.X ^ 2 * hrem := by
    have hdvd : Polynomial.X ^ 2 ∣ fs - Polynomial.C f1 * Polynomial.X := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rcases d with _ | _ | d
      · simp [hfs0]
      · simp [f1]
      · omega
    rcases hdvd with ⟨hrem, hhrem⟩
    exact ⟨hrem, eq_add_of_sub_eq' hhrem⟩
  rcases hfs_decomp with ⟨hrem, hhrem⟩
  induction m with
  | zero =>
    refine ⟨dvd_zero _, fun d hd => ?_, fun h => by omega⟩
    have hcomp0 : fs.comp 0 = 0 := by
      rw [Polynomial.comp_zero, ← Polynomial.coeff_zero_eq_eval_zero, hfs0, map_zero]
    rw [henselU, hcomp0, zero_sub, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
      if_neg (by omega), neg_zero]
  | succ m ih =>
    rcases ih with ⟨hu_dvd, hvan, hcoeff2⟩
    set u := henselU f a m
    set r := (fs.comp u - Polynomial.X ^ 2).coeff (m + 2)
    set c := r / f1
    set v := -Polynomial.C c * Polynomial.X ^ (m + 2)
    have hu' : henselU f a (m + 1) = u + v := by
      change u - Polynomial.C c * Polynomial.X ^ (m + 2) = u + (-Polynomial.C c * Polynomial.X ^ (m + 2))
      ring
    rw [hu']
    have hv_dvd : Polynomial.X ^ (m + 2) ∣ v := ⟨-Polynomial.C c, by dsimp [v]; ring⟩
    refine ⟨?_, ?_, ?_⟩
    · refine dvd_add hu_dvd ?_
      exact dvd_trans (pow_dvd_pow Polynomial.X (by omega)) hv_dvd
    · intro d hd
      have hdiff_eq : fs.comp (u + v) - fs.comp u =
          Polynomial.C f1 * v +
            (((u + v) ^ 2 - u ^ 2) * hrem.comp (u + v) + u ^ 2 * (hrem.comp (u + v) - hrem.comp u)) := by
        conv_lhs => rw [hhrem]
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.X_comp]
        ring
      have hdvd_rem : Polynomial.X ^ (m + 3) ∣
          ((u + v) ^ 2 - u ^ 2) * hrem.comp (u + v) + u ^ 2 * (hrem.comp (u + v) - hrem.comp u) := by
        apply dvd_add
        · apply dvd_mul_of_dvd_left
          have hsq : (u + v) ^ 2 - u ^ 2 = 2 * u * v + v ^ 2 := by ring
          rw [hsq]
          apply dvd_add
          · have h1 : Polynomial.X ^ 2 * Polynomial.X ^ (m + 2) ∣ u * v := mul_dvd_mul hu_dvd hv_dvd
            rw [← pow_add] at h1
            have h2' : Polynomial.X ^ (m + 3) ∣ u * v :=
              dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h1
            rw [mul_assoc]
            exact dvd_mul_of_dvd_right h2' 2
          · rw [sq]
            have h1 : Polynomial.X ^ (m + 2) * Polynomial.X ^ (m + 2) ∣ v * v := mul_dvd_mul hv_dvd hv_dvd
            rw [← pow_add] at h1
            exact dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h1
        · have h1 : Polynomial.X ^ 2 * Polynomial.X ^ 2 ∣ u ^ 2 := by
            rw [sq u]; exact mul_dvd_mul hu_dvd hu_dvd
          have h2 : Polynomial.X ^ (m + 2) ∣ hrem.comp (u + v) - hrem.comp u :=
            dvd_trans hv_dvd (comp_sub_dvd_of_dvd hrem u v)
          have h3 := mul_dvd_mul h1 h2
          rw [← pow_add, ← pow_add] at h3
          exact dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h3
      have hrewrite : fs.comp (u + v) - Polynomial.X ^ 2 =
          (fs.comp u - Polynomial.X ^ 2) + Polynomial.C f1 * v +
            (((u + v) ^ 2 - u ^ 2) * hrem.comp (u + v) + u ^ 2 * (hrem.comp (u + v) - hrem.comp u)) := by
        calc
          fs.comp (u + v) - Polynomial.X ^ 2
            = (fs.comp u - Polynomial.X ^ 2) + (fs.comp (u + v) - fs.comp u) := by ring
          _ = _ := by rw [hdiff_eq]; ring
      change (fs.comp (u + v) - Polynomial.X ^ 2).coeff d = 0
      rw [hrewrite, Polynomial.coeff_add, Polynomial.coeff_add]
      have hrem0 : (((u + v) ^ 2 - u ^ 2) * hrem.comp (u + v) +
          u ^ 2 * (hrem.comp (u + v) - hrem.comp u)).coeff d = 0 :=
        Polynomial.X_pow_dvd_iff.mp hdvd_rem d (by omega)
      rw [hrem0, add_zero]
      have hfv : Polynomial.C f1 * v = -Polynomial.C r * Polynomial.X ^ (m + 2) := by
        dsimp [v, c]
        rw [neg_mul, mul_neg, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hf1, neg_mul]
      rw [hfv, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hlt : d ≤ m + 1
      · rw [hvan d hlt, if_neg (by omega), mul_zero, neg_zero, add_zero]
      · have hdeq : d = m + 2 := by omega
        subst hdeq
        rw [if_pos rfl, mul_one]
        change r + -r = 0
        ring
    · intro _
      by_cases hm0 : m = 0
      · subst hm0
        have hu0 : u = 0 := rfl
        have hr0 : r = -1 := by
          dsimp [r]
          rw [hu0, Polynomial.comp_zero, ← Polynomial.coeff_zero_eq_eval_zero, hfs0, map_zero,
            zero_sub, Polynomial.coeff_neg, Polynomial.coeff_X_pow_self]
        dsimp [v, c]
        rw [hu0, zero_add, hr0, neg_div, one_div, map_neg, neg_neg, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_self, mul_one]
      · have hm1 : 1 ≤ m := by omega
        rw [Polynomial.coeff_add, hcoeff2 hm1]
        dsimp [v]
        rw [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (by omega), mul_zero, neg_zero, add_zero]

/-- Evaluation `A(f) →ₐ[k] k[t]/(t^N)` at a smooth Weierstrass point `(a, 0)`. -/
def evWeierstrass (f : Polynomial k) (a : k) (hfa : f.eval a = 0)
    (hf1 : (f.comp (Polynomial.C a + Polynomial.X)).coeff 1 ≠ 0) (N : ℕ) :
    HyperellipticCoordRing f →ₐ[k] TruncPoly k N :=
  Ideal.Quotient.liftₐ
    (Ideal.span ({MvPolynomial.X 1 ^ 2 -
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k)))
    (MvPolynomial.aeval
      ![Ideal.Quotient.mk _ (Polynomial.C a + henselU f a N),
        Ideal.Quotient.mk _ Polynomial.X])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hrel : MvPolynomial.aeval
          (![Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k)))
              (Polynomial.C a + henselU f a N),
            Ideal.Quotient.mk _ Polynomial.X] : Fin 2 → TruncPoly k N)
          (MvPolynomial.X 1 ^ 2 -
            Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
        rw [map_sub, map_pow, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
          MvPolynomial.aeval_X]
        change Ideal.Quotient.mk _ Polynomial.X ^ 2 -
          Polynomial.aeval (Ideal.Quotient.mk _ (Polynomial.C a + henselU f a N)) f = 0
        rw [aeval_mk_trunc, ← map_pow, ← map_sub]
        have hcomp : f.comp (Polynomial.C a + henselU f a N) =
            (f.comp (Polynomial.C a + Polynomial.X)).comp (henselU f a N) := by
          rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
        rw [hcomp]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
        intro d hd
        have h0 := (henselU_spec f a hfa hf1 N).2.1 d (by omega)
        have : (Polynomial.X ^ 2 - (f.comp (Polynomial.C a + Polynomial.X)).comp (henselU f a N)) =
            -((f.comp (Polynomial.C a + Polynomial.X)).comp (henselU f a N) - Polynomial.X ^ 2) := by
          ring
        rw [this, Polynomial.coeff_neg, h0, neg_zero]
      rw [hrel, zero_mul])

lemma evWeierstrass_coordX (f : Polynomial k) (a : k) (hfa : f.eval a = 0)
    (hf1 : (f.comp (Polynomial.C a + Polynomial.X)).coeff 1 ≠ 0) (N : ℕ) :
    evWeierstrass f a hfa hf1 N (coordX f) =
      Ideal.Quotient.mk _ (Polynomial.C a + henselU f a N) := by
  change (MvPolynomial.aeval _ : MvPolynomial (Fin 2) k →ₐ[k] TruncPoly k N)
    (MvPolynomial.X 0) = _
  simp

lemma evWeierstrass_coordY (f : Polynomial k) (a : k) (hfa : f.eval a = 0)
    (hf1 : (f.comp (Polynomial.C a + Polynomial.X)).coeff 1 ≠ 0) (N : ℕ) :
    evWeierstrass f a hfa hf1 N (coordY f) = Ideal.Quotient.mk _ Polynomial.X := by
  change (MvPolynomial.aeval _ : MvPolynomial (Fin 2) k →ₐ[k] TruncPoly k N)
    (MvPolynomial.X 1) = _
  simp

lemma evWeierstrass_vanish (f : Polynomial k) (a : k) (hfa : f.eval a = 0)
    (hf1 : (f.comp (Polynomial.C a + Polynomial.X)).coeff 1 ≠ 0) (N : ℕ) :
    ∀ g ∈ pointIdeal f a 0 ^ N, evWeierstrass f a hfa hf1 N g = 0 := by
  apply truncPoly_vanish_pointIdeal_pow
  · rw [map_sub, evWeierstrass_coordX, AlgHom.commutes]
    change Ideal.Quotient.mk _ (Polynomial.C a + henselU f a N) -
      Ideal.Quotient.mk _ (Polynomial.C a) ∈ _
    rw [← map_sub, add_sub_cancel_left]
    rcases dvd_trans (dvd_pow_self Polynomial.X (by decide)) (henselU_spec f a hfa hf1 N).1 with
      ⟨q, hq⟩
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · rw [map_sub, evWeierstrass_coordY, map_zero, map_zero, sub_zero]
    exact Ideal.subset_span rfl

lemma shifted_coeff_one_ne_zero (f : Polynomial k) (a : k) (hfa : f.eval a = 0)
    (hns : ¬ ((Polynomial.X - Polynomial.C a) ^ 2 ∣ f)) :
    (f.comp (Polynomial.C a + Polynomial.X)).coeff 1 ≠ 0 := by
  intro h1
  apply hns
  have hdvd : Polynomial.X ^ 2 ∣ f.comp (Polynomial.C a + Polynomial.X) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rcases d with _ | _ | d
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simpa using hfa
    · exact h1
    · omega
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q.comp (Polynomial.X - Polynomial.C a), ?_⟩
  have hcomp := congrArg (fun p : Polynomial k => p.comp (Polynomial.X - Polynomial.C a)) hq
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
    add_sub_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp] at hcomp
  exact hcomp

/-- Helper: lowest nonzero coefficient of `(C u₀ + X * r) * (X^s * (C v₀ + X * t))`. -/
lemma coeff_mul_shift_pow {P Q : Polynomial k} {m : ℕ}
    (hP : ∀ i < m, P.coeff i = 0) :
    (∀ i < m, (Q * P).coeff i = 0) ∧ (Q * P).coeff m = Q.coeff 0 * P.coeff m := by
  constructor
  · intro i hi
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxi : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
    rw [hP x.2 (by omega), mul_zero]
  · rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (0, m)]
    · intro x hx hne
      have hxm : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 < m := by
        by_contra hge
        have : x.2 = m := by omega
        have : x.1 = 0 := by omega
        exact hne (Prod.ext ‹x.1 = 0› ‹x.2 = m›)
      rw [hP x.2 hx2, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr (zero_add m)))

lemma coeff_pow_shift {P : Polynomial k} {d : ℕ}
    (hP : ∀ i < d, P.coeff i = 0) (r : ℕ) :
    (∀ i < r * d, (P ^ r).coeff i = 0) ∧ (P ^ r).coeff (r * d) = (P.coeff d) ^ r := by
  induction r with
  | zero =>
    refine ⟨fun i hi => by omega, by simp⟩
  | succ r ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    constructor
    · intro i hi
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxi : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 < r * d
      · rw [ih.1 x.1 h1, zero_mul]
      · rw [hP x.2 (by omega), mul_zero]
    · rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (r * d, d)]
      · rw [ih.2]
      · intro x hx hne
        have hxi : x.1 + x.2 = r * d + d := Finset.mem_antidiagonal.mp hx
        by_cases h1 : x.1 < r * d
        · rw [ih.1 x.1 h1, zero_mul]
        · have h2 : x.2 < d := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [hP x.2 h2, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

lemma finrank_ker_of_surjective {V W : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W]
    (Φ : V →ₗ[k] W) (hsurj : Function.Surjective Φ) :
    Module.finrank k W + Module.finrank k (LinearMap.ker Φ) = Module.finrank k V := by
  have hrt := (LinearMap.ker Φ).finrank_quotient_add_finrank
  rw [Φ.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrt
  exact hrt

/-- Upper bound `finrank_k (H0_cusp f α n) ≤ 4 * n - 1` for `n ≥ 1`. -/
lemma finrank_H0_cusp_le (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α : k)
    (hf0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank k (H0_cusp f α n) ≤ 4 * n - 1 := by
  let _ : Module.Finite k (degBound f (3 * n)) := finite_degBound_of_ge3 f (3 * n) (by omega)
  have hdim_deg : Module.finrank k (degBound f (3 * n)) = 6 * n - 1 := by
    rw [← (degBoundEquiv f (3 * n) (by omega)).finrank_eq, Module.finrank_fin_fun]
    omega
  have hnegα : -α ≠ 0 := neg_ne_zero.mpr hα
  have hfa : f.eval 0 = (-α) ^ 2 := by rw [neg_sq]; exact hf0
  let ev := evNonWeierstrass f h2 0 (-α) hnegα hfa (2 * n) (by omega)
  let Φ : degBound f (3 * n) →ₗ[k] (Fin (2 * n) → k) :=
    (truncCoeff (2 * n)).comp (ev.toLinearMap.comp (degBound f (3 * n)).subtype)
  have hsurj : Function.Surjective Φ := by
    refine surjective_of_triangular Φ
      (fun j => ⟨coordX f ^ j.1, by
        rw [mem_degBound_iff]
        have hxpow : toQuadPoly f (coordX f ^ j.1) = ⟨Polynomial.X ^ j.1, 0⟩ := by
          have : coordX f ^ j.1 =
              Polynomial.aeval (coordX f) (Polynomial.X ^ j.1 : Polynomial k) := by simp
          rw [this, toQuadPoly_aeval_coordX]
        rw [hxpow]
        simp only [Polynomial.natDegree_X_pow]
        exact ⟨by omega, fun h => by omega, fun _ => by simp⟩⟩)
      (fun j i hij => ?_)
      (fun j => ?_)
    · change truncCoeff (2 * n) (ev (coordX f ^ j.1)) i = 0
      dsimp only [ev]
      rw [map_pow, evNonWeierstrass_coordX, map_zero, zero_add, ← map_pow, truncCoeff_mk,
        Polynomial.coeff_X_pow, if_neg (by omega)]
    · change truncCoeff (2 * n) (ev (coordX f ^ j.1)) j ≠ 0
      dsimp only [ev]
      rw [map_pow, evNonWeierstrass_coordX, map_zero, zero_add, ← map_pow, truncCoeff_mk,
        Polynomial.coeff_X_pow_self]
      exact one_ne_zero
  have hker_dim : Module.finrank k (LinearMap.ker Φ) = 4 * n - 1 := by
    have hrt := finrank_ker_of_surjective Φ hsurj
    rw [Module.finrank_fin_fun, hdim_deg] at hrt
    omega
  let sub : Submodule k (degBound f (3 * n)) :=
    (H0_cusp f α n).comap (degBound f (3 * n)).subtype
  have hle : sub ≤ LinearMap.ker Φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    have hx_ideal : x.1 ∈ pointIdeal f 0 (-α) ^ (2 * n) := hx.2
    change truncCoeff (2 * n) (ev x.1) = 0
    rw [evNonWeierstrass_vanish f h2 0 (-α) hnegα hfa (2 * n) (by omega) x.1 hx_ideal, map_zero]
  have hfin_eq : Module.finrank k (H0_cusp f α n) = Module.finrank k sub := by
    have hle_deg : H0_cusp f α n ≤ degBound f (3 * n) := inf_le_left
    have hmap : sub.map (degBound f (3 * n)).subtype = H0_cusp f α n :=
      Submodule.map_comap_eq_of_le (by simpa using hle_deg)
    let e : sub ≃ₗ[k] H0_cusp f α n :=
      (LinearEquiv.ofInjective ((degBound f (3 * n)).subtype.comp sub.subtype)
        (Subtype.val_injective.comp Subtype.val_injective)).trans
        (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype, hmap]))
    exact e.finrank_eq.symm
  calc
    Module.finrank k (H0_cusp f α n) = Module.finrank k sub := hfin_eq
    _ ≤ Module.finrank k (LinearMap.ker Φ) := Submodule.finrank_mono hle
    _ = 4 * n - 1 := hker_dim

lemma natDegree_X_sub_one_pow_le (r : ℕ) :
    ((Polynomial.X - 1 : Polynomial k) ^ r).natDegree ≤ r := by
  refine le_trans Polynomial.natDegree_pow_le ?_
  have h1 : (Polynomial.X - 1 : Polynomial k).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  exact le_trans (Nat.mul_le_mul_left r h1) (by omega)

lemma exists_ev_at_zero (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α : k)
    (hf0 : f.eval 0 = α ^ 2) (hns0 : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ev0 : HyperellipticCoordRing f →ₐ[k] TruncPoly k n),
      (∀ g ∈ pointIdeal f 0 (-α) ^ n, ev0 g = 0) ∧
      ev0 (coordX f ^ n) = 0 ∧
      ∃ (v : Fin n → degBound f (3 * n)),
        (∀ j, ∃ r : HyperellipticCoordRing f, (v j).1 = (coordX f - 1) ^ n * r) ∧
        (∀ j i : Fin n, i.1 < j.1 → truncCoeff n (ev0 (v j).1) i = 0) ∧
        (∀ j : Fin n, truncCoeff n (ev0 (v j).1) j ≠ 0) := by
  by_cases hα : α = 0
  · subst hα
    have hf0' : f.eval 0 = 0 := by simpa using hf0
    have hns0' : ¬ ((Polynomial.X - Polynomial.C (0 : k)) ^ 2 ∣ f) := by
      simpa using hns0 rfl
    have hcoeff1 : (f.comp (Polynomial.C (0 : k) + Polynomial.X)).coeff 1 ≠ 0 :=
      shifted_coeff_one_ne_zero f 0 hf0' hns0'
    let ev0 := evWeierstrass f 0 hf0' hcoeff1 n
    let u := henselU f 0 n
    have huspec := henselU_spec f 0 hf0' hcoeff1 n
    have hu_lt : ∀ i < 2, u.coeff i = 0 := Polynomial.X_pow_dvd_iff.mp huspec.1
    have hu2 : u.coeff 2 ≠ 0 := by rw [huspec.2.2 hn]; exact inv_ne_zero hcoeff1
    refine ⟨ev0, ?_, ?_, ?_⟩
    · simpa using evWeierstrass_vanish f 0 hf0' hcoeff1 n
    · dsimp only [ev0]
      rw [map_pow, evWeierstrass_coordX, map_zero, zero_add, ← map_pow]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Ideal.mem_span_singleton]
      have h1 : (Polynomial.X : Polynomial k) ^ n ∣ ((Polynomial.X : Polynomial k) ^ 2) ^ n := by
        rw [← pow_mul]; exact pow_dvd_pow Polynomial.X (by omega)
      exact dvd_trans h1 (pow_dvd_pow_of_dvd huspec.1 n)
    · let v : Fin n → degBound f (3 * n) := fun j =>
        if hpar : j.1 % 2 = 0 then
          ⟨(coordX f - 1) ^ n * coordX f ^ (j.1 / 2), by
            have heq : (coordX f - 1) ^ n * coordX f ^ (j.1 / 2) =
                Polynomial.aeval (coordX f)
                  (((Polynomial.X - 1 : Polynomial k) ^ n) * Polynomial.X ^ (j.1 / 2)) := by
              simp
            rw [heq, mem_degBound_iff, toQuadPoly_aeval_coordX]
            refine ⟨?_, fun h => by omega, fun _ => by simp⟩
            dsimp only
            have h2' := le_trans Polynomial.natDegree_mul_le
              (Nat.add_le_add (natDegree_X_sub_one_pow_le (k := k) n)
                (le_of_eq (Polynomial.natDegree_X_pow (j.1 / 2))))
            omega⟩
        else
          ⟨(coordX f - 1) ^ n * coordX f ^ (j.1 / 2) * coordY f, by
            have heq : (coordX f - 1) ^ n * coordX f ^ (j.1 / 2) * coordY f =
                Polynomial.aeval (coordX f)
                  (((Polynomial.X - 1 : Polynomial k) ^ n) * Polynomial.X ^ (j.1 / 2)) *
                  coordY f := by simp
            rw [heq, mem_degBound_iff, map_mul, toQuadPoly_aeval_coordX, toQuadPoly_coordY]
            simp only [QuadPoly.mul_p, QuadPoly.mul_q, mul_zero, add_zero, mul_one]
            refine ⟨by simp, fun h => by omega, fun _ => ?_⟩
            have h2' := le_trans Polynomial.natDegree_mul_le
              (Nat.add_le_add (natDegree_X_sub_one_pow_le (k := k) n)
                (le_of_eq (Polynomial.natDegree_X_pow (j.1 / 2))))
            omega⟩
      have hQ0 : ((u - 1) ^ n).coeff 0 = (-1 : k) ^ n := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, ← Polynomial.coeff_zero_eq_eval_zero, hu_lt 0 (by omega), zero_sub]
      refine ⟨v, fun j => ?_, fun j i hij => ?_, fun j => ?_⟩
      · dsimp [v]; split_ifs
        · exact ⟨coordX f ^ (j.1 / 2), rfl⟩
        · exact ⟨coordX f ^ (j.1 / 2) * coordY f, by ring⟩
      · dsimp [v]
        split_ifs with hpar
        · have hev : ev0 ((coordX f - 1) ^ n * coordX f ^ (j.1 / 2)) =
              Ideal.Quotient.mk _ ((u - 1) ^ n * u ^ (j.1 / 2)) := by
            simp only [ev0, map_mul, map_pow, map_sub, map_one, evWeierstrass_coordX, map_zero,
              zero_add]
            rfl
          rw [hev, truncCoeff_mk]
          have hpow := coeff_pow_shift hu_lt (j.1 / 2)
          have hmul := coeff_mul_shift_pow (Q := (u - 1) ^ n) hpow.1
          exact hmul.1 i.1 (by omega)
        · have hev : ev0 ((coordX f - 1) ^ n * coordX f ^ (j.1 / 2) * coordY f) =
              Ideal.Quotient.mk _ ((u - 1) ^ n * (u ^ (j.1 / 2) * Polynomial.X)) := by
            simp only [ev0, map_mul, map_pow, map_sub, map_one, evWeierstrass_coordX,
              evWeierstrass_coordY, map_zero, zero_add]
            rw [mul_assoc]
          rw [hev, truncCoeff_mk]
          have hpow := coeff_pow_shift hu_lt (j.1 / 2)
          have hux : ∀ d < 2 * (j.1 / 2) + 1, (u ^ (j.1 / 2) * Polynomial.X).coeff d = 0 := by
            intro d hd
            rcases d with _ | d
            · simp
            · rw [Polynomial.coeff_mul_X]; exact hpow.1 d (by omega)
          have hmul := coeff_mul_shift_pow (Q := (u - 1) ^ n) hux
          exact hmul.1 i.1 (by omega)
      · dsimp [v]
        split_ifs with hpar
        · have hev : ev0 ((coordX f - 1) ^ n * coordX f ^ (j.1 / 2)) =
              Ideal.Quotient.mk _ ((u - 1) ^ n * u ^ (j.1 / 2)) := by
            simp only [ev0, map_mul, map_pow, map_sub, map_one, evWeierstrass_coordX, map_zero,
              zero_add]
            rfl
          rw [hev, truncCoeff_mk]
          set q := j.1 / 2
          have hpow := coeff_pow_shift hu_lt q
          have hmul := coeff_mul_shift_pow (Q := (u - 1) ^ n) hpow.1
          have hj_eq : j.1 = q * 2 := by omega
          rw [hj_eq, hmul.2, hQ0, hpow.2]
          exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hu2)
        · have hev : ev0 ((coordX f - 1) ^ n * coordX f ^ (j.1 / 2) * coordY f) =
              Ideal.Quotient.mk _ ((u - 1) ^ n * (u ^ (j.1 / 2) * Polynomial.X)) := by
            simp only [ev0, map_mul, map_pow, map_sub, map_one, evWeierstrass_coordX,
              evWeierstrass_coordY, map_zero, zero_add]
            rw [mul_assoc]
          rw [hev, truncCoeff_mk]
          set q := j.1 / 2
          have hpow := coeff_pow_shift hu_lt q
          have hux : ∀ d < 2 * q + 1, (u ^ q * Polynomial.X).coeff d = 0 := by
            intro d hd
            rcases d with _ | d
            · simp
            · rw [Polynomial.coeff_mul_X]; exact hpow.1 d (by omega)
          have hmul := coeff_mul_shift_pow (Q := (u - 1) ^ n) hux
          have hj_eq : j.1 = 2 * q + 1 := by omega
          rw [hj_eq, hmul.2, hQ0, Polynomial.coeff_mul_X, mul_comm 2 q, hpow.2]
          exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hu2)
  · have hnegα : -α ≠ 0 := neg_ne_zero.mpr hα
    have hf0' : f.eval 0 = (-α) ^ 2 := by rw [neg_sq]; exact hf0
    let ev0 := evNonWeierstrass f h2 0 (-α) hnegα hf0' n hn
    refine ⟨ev0, evNonWeierstrass_vanish f h2 0 (-α) hnegα hf0' n hn, ?_, ?_⟩
    · dsimp only [ev0]
      rw [map_pow, evNonWeierstrass_coordX, map_zero, zero_add, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    · let v : Fin n → degBound f (3 * n) := fun j =>
        ⟨(coordX f - 1) ^ n * coordX f ^ j.1, by
          have heq : (coordX f - 1) ^ n * coordX f ^ j.1 =
              Polynomial.aeval (coordX f)
                (((Polynomial.X - 1 : Polynomial k) ^ n) * Polynomial.X ^ j.1) := by
            simp
          rw [heq, mem_degBound_iff, toQuadPoly_aeval_coordX]
          refine ⟨?_, fun h => by omega, fun _ => by simp⟩
          dsimp only
          have h2' := le_trans Polynomial.natDegree_mul_le
            (Nat.add_le_add (natDegree_X_sub_one_pow_le (k := k) n)
              (le_of_eq (Polynomial.natDegree_X_pow j.1)))
          omega⟩
      have hQ0 : ((Polynomial.X - 1 : Polynomial k) ^ n).coeff 0 = (-1 : k) ^ n := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one, zero_sub]
      refine ⟨v, fun j => ⟨coordX f ^ j.1, rfl⟩, fun j i hij => ?_, fun j => ?_⟩
      · have hev : ev0 (v j).1 = Ideal.Quotient.mk _ ((Polynomial.X - 1) ^ n * Polynomial.X ^ j.1) := by
          simp only [ev0, v, map_mul, map_pow, map_sub, map_one, evNonWeierstrass_coordX,
            map_zero, zero_add]
        rw [hev, truncCoeff_mk, mul_comm, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      · have hev : ev0 (v j).1 = Ideal.Quotient.mk _ ((Polynomial.X - 1) ^ n * Polynomial.X ^ j.1) := by
          simp only [ev0, v, map_mul, map_pow, map_sub, map_one, evNonWeierstrass_coordX,
            map_zero, zero_add]
        rw [hev, truncCoeff_mk, mul_comm, Polynomial.coeff_X_pow_mul', if_pos le_rfl,
          Nat.sub_self, hQ0]
        exact pow_ne_zero _ (by norm_num)

lemma exists_ev_at_one (f : Polynomial k) (h2 : (2 : k) ≠ 0) (β : k)
    (hf1 : f.eval 1 = β ^ 2) (hns1 : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ev1 : HyperellipticCoordRing f →ₐ[k] TruncPoly k n),
      (∀ g ∈ pointIdeal f 1 (-β) ^ n, ev1 g = 0) ∧
      ev1 ((coordX f - 1) ^ n) = 0 ∧
      ∃ (w : Fin n → degBound f (3 * n)),
        (∀ j, ∃ r : HyperellipticCoordRing f, (w j).1 = coordX f ^ n * r) ∧
        (∀ j i : Fin n, i.1 < j.1 → truncCoeff n (ev1 (w j).1) i = 0) ∧
        (∀ j : Fin n, truncCoeff n (ev1 (w j).1) j ≠ 0) := by
  by_cases hβ : β = 0
  · subst hβ
    have hf1' : f.eval 1 = 0 := by simpa using hf1
    have hns1' : ¬ ((Polynomial.X - Polynomial.C (1 : k)) ^ 2 ∣ f) := by
      simpa using hns1 rfl
    have hcoeff1 : (f.comp (Polynomial.C (1 : k) + Polynomial.X)).coeff 1 ≠ 0 :=
      shifted_coeff_one_ne_zero f 1 hf1' hns1'
    let ev1 := evWeierstrass f 1 hf1' hcoeff1 n
    let u := henselU f 1 n
    have huspec := henselU_spec f 1 hf1' hcoeff1 n
    have hu_lt : ∀ i < 2, u.coeff i = 0 := Polynomial.X_pow_dvd_iff.mp huspec.1
    have hu2 : u.coeff 2 ≠ 0 := by rw [huspec.2.2 hn]; exact inv_ne_zero hcoeff1
    refine ⟨ev1, ?_, ?_, ?_⟩
    · simpa using evWeierstrass_vanish f 1 hf1' hcoeff1 n
    · dsimp only [ev1]
      rw [map_pow, map_sub, map_one, evWeierstrass_coordX]
      change (Ideal.Quotient.mk _ (1 + u) - Ideal.Quotient.mk _ 1) ^ n = 0
      rw [← map_sub, add_sub_cancel_left, ← map_pow]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Ideal.mem_span_singleton]
      have h1 : (Polynomial.X : Polynomial k) ^ n ∣ ((Polynomial.X : Polynomial k) ^ 2) ^ n := by
        rw [← pow_mul]; exact pow_dvd_pow Polynomial.X (by omega)
      exact dvd_trans h1 (pow_dvd_pow_of_dvd huspec.1 n)
    · let w : Fin n → degBound f (3 * n) := fun j =>
        if hpar : j.1 % 2 = 0 then
          ⟨coordX f ^ n * (coordX f - 1) ^ (j.1 / 2), by
            have heq : coordX f ^ n * (coordX f - 1) ^ (j.1 / 2) =
                Polynomial.aeval (coordX f)
                  (Polynomial.X ^ n * ((Polynomial.X - 1 : Polynomial k) ^ (j.1 / 2))) := by
              simp
            rw [heq, mem_degBound_iff, toQuadPoly_aeval_coordX]
            refine ⟨?_, fun h => by omega, fun _ => by simp⟩
            dsimp only
            have h2' := le_trans Polynomial.natDegree_mul_le
              (Nat.add_le_add (le_of_eq (Polynomial.natDegree_X_pow n))
                (natDegree_X_sub_one_pow_le (k := k) (j.1 / 2)))
            omega⟩
        else
          ⟨coordX f ^ n * (coordX f - 1) ^ (j.1 / 2) * coordY f, by
            have heq : coordX f ^ n * (coordX f - 1) ^ (j.1 / 2) * coordY f =
                Polynomial.aeval (coordX f)
                  (Polynomial.X ^ n * ((Polynomial.X - 1 : Polynomial k) ^ (j.1 / 2))) *
                  coordY f := by simp
            rw [heq, mem_degBound_iff, map_mul, toQuadPoly_aeval_coordX, toQuadPoly_coordY]
            simp only [QuadPoly.mul_p, QuadPoly.mul_q, mul_zero, add_zero, mul_one]
            refine ⟨by simp, fun h => by omega, fun _ => ?_⟩
            have h2' := le_trans Polynomial.natDegree_mul_le
              (Nat.add_le_add (le_of_eq (Polynomial.natDegree_X_pow n))
                (natDegree_X_sub_one_pow_le (k := k) (j.1 / 2)))
            omega⟩
      have hQ0 : ((1 + u) ^ n).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_one, ← Polynomial.coeff_zero_eq_eval_zero, hu_lt 0 (by omega),
          add_zero, one_pow]
      have hev_sub : ev1 (coordX f - 1) = Ideal.Quotient.mk _ u := by
        dsimp only [ev1]
        rw [map_sub, map_one, evWeierstrass_coordX]
        change Ideal.Quotient.mk _ (1 + u) - Ideal.Quotient.mk _ 1 = _
        rw [← map_sub, add_sub_cancel_left]
      refine ⟨w, fun j => ?_, fun j i hij => ?_, fun j => ?_⟩
      · dsimp [w]; split_ifs
        · exact ⟨(coordX f - 1) ^ (j.1 / 2), rfl⟩
        · exact ⟨(coordX f - 1) ^ (j.1 / 2) * coordY f, by ring⟩
      · dsimp [w]
        split_ifs with hpar
        · have hev : ev1 (coordX f ^ n * (coordX f - 1) ^ (j.1 / 2)) =
              Ideal.Quotient.mk _ ((1 + u) ^ n * u ^ (j.1 / 2)) := by
            rw [map_mul, map_pow, map_pow, hev_sub]
            dsimp only [ev1]
            rw [evWeierstrass_coordX, map_one]
            rfl
          rw [hev, truncCoeff_mk]
          have hpow := coeff_pow_shift hu_lt (j.1 / 2)
          have hmul := coeff_mul_shift_pow (Q := (1 + u) ^ n) hpow.1
          exact hmul.1 i.1 (by omega)
        · have hev : ev1 (coordX f ^ n * (coordX f - 1) ^ (j.1 / 2) * coordY f) =
              Ideal.Quotient.mk _ ((1 + u) ^ n * (u ^ (j.1 / 2) * Polynomial.X)) := by
            rw [map_mul, map_mul, map_pow, map_pow, hev_sub]
            dsimp only [ev1]
            rw [evWeierstrass_coordX, evWeierstrass_coordY, map_one, mul_assoc]
            rfl
          rw [hev, truncCoeff_mk]
          have hpow := coeff_pow_shift hu_lt (j.1 / 2)
          have hux : ∀ d < 2 * (j.1 / 2) + 1, (u ^ (j.1 / 2) * Polynomial.X).coeff d = 0 := by
            intro d hd
            rcases d with _ | d
            · simp
            · rw [Polynomial.coeff_mul_X]; exact hpow.1 d (by omega)
          have hmul := coeff_mul_shift_pow (Q := (1 + u) ^ n) hux
          exact hmul.1 i.1 (by omega)
      · dsimp [w]
        split_ifs with hpar
        · have hev : ev1 (coordX f ^ n * (coordX f - 1) ^ (j.1 / 2)) =
              Ideal.Quotient.mk _ ((1 + u) ^ n * u ^ (j.1 / 2)) := by
            rw [map_mul, map_pow, map_pow, hev_sub]
            dsimp only [ev1]
            rw [evWeierstrass_coordX, map_one]
            rfl
          rw [hev, truncCoeff_mk]
          set q := j.1 / 2
          have hpow := coeff_pow_shift hu_lt q
          have hmul := coeff_mul_shift_pow (Q := (1 + u) ^ n) hpow.1
          have hj_eq : j.1 = q * 2 := by omega
          rw [hj_eq, hmul.2, hQ0, one_mul, hpow.2]
          exact pow_ne_zero _ hu2
        · have hev : ev1 (coordX f ^ n * (coordX f - 1) ^ (j.1 / 2) * coordY f) =
              Ideal.Quotient.mk _ ((1 + u) ^ n * (u ^ (j.1 / 2) * Polynomial.X)) := by
            rw [map_mul, map_mul, map_pow, map_pow, hev_sub]
            dsimp only [ev1]
            rw [evWeierstrass_coordX, evWeierstrass_coordY, map_one, mul_assoc]
            rfl
          rw [hev, truncCoeff_mk]
          set q := j.1 / 2
          have hpow := coeff_pow_shift hu_lt q
          have hux : ∀ d < 2 * q + 1, (u ^ q * Polynomial.X).coeff d = 0 := by
            intro d hd
            rcases d with _ | d
            · simp
            · rw [Polynomial.coeff_mul_X]; exact hpow.1 d (by omega)
          have hmul := coeff_mul_shift_pow (Q := (1 + u) ^ n) hux
          have hj_eq : j.1 = 2 * q + 1 := by omega
          rw [hj_eq, hmul.2, hQ0, one_mul, Polynomial.coeff_mul_X, mul_comm 2 q, hpow.2]
          exact pow_ne_zero _ hu2
  · have hnegβ : -β ≠ 0 := neg_ne_zero.mpr hβ
    have hf1' : f.eval 1 = (-β) ^ 2 := by rw [neg_sq]; exact hf1
    let ev1 := evNonWeierstrass f h2 1 (-β) hnegβ hf1' n hn
    have hev_sub : ev1 (coordX f - 1) = Ideal.Quotient.mk _ Polynomial.X := by
      dsimp only [ev1]
      rw [map_sub, map_one, evNonWeierstrass_coordX]
      change Ideal.Quotient.mk _ (1 + Polynomial.X) - Ideal.Quotient.mk _ 1 = _
      rw [← map_sub, add_sub_cancel_left]
    refine ⟨ev1, evNonWeierstrass_vanish f h2 1 (-β) hnegβ hf1' n hn, ?_, ?_⟩
    · rw [map_pow, hev_sub, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    · let w : Fin n → degBound f (3 * n) := fun j =>
        ⟨coordX f ^ n * (coordX f - 1) ^ j.1, by
          have heq : coordX f ^ n * (coordX f - 1) ^ j.1 =
              Polynomial.aeval (coordX f)
                (Polynomial.X ^ n * ((Polynomial.X - 1 : Polynomial k) ^ j.1)) := by
            simp
          rw [heq, mem_degBound_iff, toQuadPoly_aeval_coordX]
          refine ⟨?_, fun h => by omega, fun _ => by simp⟩
          dsimp only
          have h2' := le_trans Polynomial.natDegree_mul_le
            (Nat.add_le_add (le_of_eq (Polynomial.natDegree_X_pow n))
              (natDegree_X_sub_one_pow_le (k := k) j.1))
          omega⟩
      have hQ0 : ((1 + Polynomial.X : Polynomial k) ^ n).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow]
      refine ⟨w, fun j => ⟨(coordX f - 1) ^ j.1, rfl⟩, fun j i hij => ?_, fun j => ?_⟩
      · have hev : ev1 (w j).1 = Ideal.Quotient.mk _ ((1 + Polynomial.X) ^ n * Polynomial.X ^ j.1) := by
          dsimp only [w]
          rw [map_mul, map_pow, map_pow, hev_sub]
          dsimp only [ev1]
          rw [evNonWeierstrass_coordX, map_one]
          rfl
        rw [hev, truncCoeff_mk, mul_comm, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      · have hev : ev1 (w j).1 = Ideal.Quotient.mk _ ((1 + Polynomial.X) ^ n * Polynomial.X ^ j.1) := by
          dsimp only [w]
          rw [map_mul, map_pow, map_pow, hev_sub]
          dsimp only [ev1]
          rw [evNonWeierstrass_coordX, map_one]
          rfl
        rw [hev, truncCoeff_mk, mul_comm, Polynomial.coeff_X_pow_mul', if_pos le_rfl,
          Nat.sub_self, hQ0]
        exact one_ne_zero

/-- Upper bound `finrank_k (H0_node f α β n) ≤ 4 * n - 1` for `n ≥ 1`. -/
lemma finrank_H0_node_le (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α β : k)
    (hf0 : f.eval 0 = α ^ 2) (hf1 : f.eval 1 = β ^ 2)
    (hns0 : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f))
    (hns1 : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f))
    (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank k (H0_node f α β n) ≤ 4 * n - 1 := by
  let _ : Module.Finite k (degBound f (3 * n)) := finite_degBound_of_ge3 f (3 * n) (by omega)
  have hdim_deg : Module.finrank k (degBound f (3 * n)) = 6 * n - 1 := by
    rw [← (degBoundEquiv f (3 * n) (by omega)).finrank_eq, Module.finrank_fin_fun]
    omega
  rcases exists_ev_at_zero f h2 α hf0 hns0 n hn with
    ⟨ev0, hev0_van, hev0_xn, v, hv_fac, hv_zero, hv_diag⟩
  rcases exists_ev_at_one f h2 β hf1 hns1 n hn with
    ⟨ev1, hev1_van, hev1_x1n, w, hw_fac, hw_zero, hw_diag⟩
  let L0 : degBound f (3 * n) →ₗ[k] (Fin n → k) :=
    (truncCoeff n).comp (ev0.toLinearMap.comp (degBound f (3 * n)).subtype)
  let L1 : degBound f (3 * n) →ₗ[k] (Fin n → k) :=
    (truncCoeff n).comp (ev1.toLinearMap.comp (degBound f (3 * n)).subtype)
  let Φ : degBound f (3 * n) →ₗ[k] (Fin n → k) × (Fin n → k) := L0.prod L1
  have hsurj : Function.Surjective Φ := by
    have hL1v : ∀ j, L1 (v j) = 0 := by
      intro j
      rcases hv_fac j with ⟨r, hr⟩
      change truncCoeff n (ev1 (v j).1) = 0
      rw [hr, map_mul, hev1_x1n, zero_mul, map_zero]
    have hL0w : ∀ j, L0 (w j) = 0 := by
      intro j
      rcases hw_fac j with ⟨r, hr⟩
      change truncCoeff n (ev0 (w j).1) = 0
      rw [hr, map_mul, hev0_xn, zero_mul, map_zero]
    exact surjective_prod_of_triangular L0 L1 v w hL1v hv_zero hv_diag hL0w hw_zero hw_diag
  have hker_dim : Module.finrank k (LinearMap.ker Φ) = 4 * n - 1 := by
    have hrt := finrank_ker_of_surjective Φ hsurj
    rw [Module.finrank_prod, Module.finrank_fin_fun, hdim_deg] at hrt
    omega
  let sub : Submodule k (degBound f (3 * n)) :=
    (H0_node f α β n).comap (degBound f (3 * n)).subtype
  have hle : sub ≤ LinearMap.ker Φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    apply Prod.ext
    · change truncCoeff n (ev0 x.1) = 0
      rw [hev0_van x.1 hx.2.1, map_zero]
    · change truncCoeff n (ev1 x.1) = 0
      rw [hev1_van x.1 hx.2.2, map_zero]
  have hfin_eq : Module.finrank k (H0_node f α β n) = Module.finrank k sub := by
    have hle_deg : H0_node f α β n ≤ degBound f (3 * n) := inf_le_left
    have hmap : sub.map (degBound f (3 * n)).subtype = H0_node f α β n :=
      Submodule.map_comap_eq_of_le (by simpa using hle_deg)
    let e : sub ≃ₗ[k] H0_node f α β n :=
      (LinearEquiv.ofInjective ((degBound f (3 * n)).subtype.comp sub.subtype)
        (Subtype.val_injective.comp Subtype.val_injective)).trans
        (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype, hmap]))
    exact e.finrank_eq.symm
  calc
    Module.finrank k (H0_node f α β n) = Module.finrank k sub := hfin_eq
    _ ≤ Module.finrank k (LinearMap.ker Φ) := Submodule.finrank_mono hle
    _ = 4 * n - 1 := hker_dim

end HenselAndFinrank

/-! ### Section 5: Unified Cases 2 (`δ = 1`, nodal) and 3 (`δ = 0`, cuspidal) -/

section Deg4Unified

variable {k : Type*} [Field k]

/-- Existence of the monic quartic `g` with `f = L^2 + D₀ * g` whenever `D₀ ∣ f - L^2`. -/
lemma exists_quartic_of_dvd (f : Polynomial k) (hmon : f.Monic) (hdeg : f.natDegree = 6)
    (δ l₀ l₁ : k)
    (hdvd : Polynomial.X * (Polynomial.X - Polynomial.C δ) ∣
      f - (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2) :
    ∃ g₀ g₁ g₂ g₃ : k,
      f = (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
        Polynomial.X * (Polynomial.X - Polynomial.C δ) *
          (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 +
            Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X +
            Polynomial.C g₀) := by
  let L : Polynomial k := Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X
  let D₀ : Polynomial k := Polynomial.X * (Polynomial.X - Polynomial.C δ)
  rcases hdvd with ⟨g, hg⟩
  have hL_deg : L.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hL2_deg : (L ^ 2).natDegree ≤ 2 := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    exact le_trans (Nat.mul_le_mul_left 2 hL_deg) (by omega)
  have hdiff_deg : (f - L ^ 2).natDegree = 6 := by
    have hlt : (L ^ 2).natDegree < f.natDegree := by omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg]
  have hdiff_mon : (f - L ^ 2).Monic := by
    apply Polynomial.Monic.sub_of_left hmon
    exact Polynomial.degree_lt_degree (by omega)
  have hD₀_mon : D₀.Monic := Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ)
  have hD₀_deg : D₀.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero δ),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, mul_zero] at hg
    have : (f - L ^ 2).natDegree = 0 := by rw [hg]; simp
    omega
  have hg_mon : g.Monic := by
    have h1 : (D₀ * g).Monic := hg ▸ hdiff_mon
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hD₀_mon.leadingCoeff, one_mul] at h1
    exact h1
  have hg_deg : g.natDegree = 4 := by
    have h1 : (D₀ * g).natDegree = 6 := hg ▸ hdiff_deg
    rw [Polynomial.natDegree_mul hD₀_mon.ne_zero hg_ne, hD₀_deg] at h1
    omega
  have hg_eq : g = Polynomial.X ^ 4 + Polynomial.C (g.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (g.coeff 1) * Polynomial.X +
      Polynomial.C (g.coeff 0) := by
    ext d
    rcases d with _ | _ | _ | _ | _ | d
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · have h4 : g.coeff 4 = 1 := by rw [← hg_deg]; exact hg_mon.leadingCoeff
      simp [Polynomial.coeff_X_pow, h4]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X_pow]
  refine ⟨g.coeff 0, g.coeff 1, g.coeff 2, g.coeff 3, ?_⟩
  rw [← hg_eq, ← hg]; ring

lemma dvd_node (f : Polynomial k) (α β : k) (hf0 : f.eval 0 = α ^ 2) (hf1 : f.eval 1 = β ^ 2) :
    Polynomial.X * (Polynomial.X - Polynomial.C (1 : k)) ∣
      f - (Polynomial.C α + Polynomial.C (β - α) * Polynomial.X) ^ 2 := by
  let L : Polynomial k := Polynomial.C α + Polynomial.C (β - α) * Polynomial.X
  have hdvd0 : Polynomial.X ∣ f - L ^ 2 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub,
      Polynomial.eval_pow]
    simp [L, hf0]
  rcases hdvd0 with ⟨q, hq⟩
  have hq1 : q.eval 1 = 0 := by
    have h1 := congrArg (Polynomial.eval (1 : k)) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      one_mul] at h1
    have hL1 : L.eval 1 = β := by simp [L]
    rw [hf1, hL1, sub_self] at h1
    exact h1.symm
  have hdvd1 : Polynomial.X - Polynomial.C (1 : k) ∣ q :=
    Polynomial.dvd_iff_isRoot.mpr hq1
  rcases hdvd1 with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  rw [hq, hg, mul_assoc]

lemma dvd_cusp (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α : k)
    (hf0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) :
    Polynomial.X * (Polynomial.X - Polynomial.C (0 : k)) ∣
      f - (Polynomial.C α + Polynomial.C (f.coeff 1 / (2 * α)) * Polynomial.X) ^ 2 := by
  have hD : Polynomial.X * (Polynomial.X - Polynomial.C (0 : k)) = Polynomial.X ^ 2 := by
    simp [sq]
  rw [hD, Polynomial.X_pow_dvd_iff]
  intro d hd
  have hsq : (Polynomial.C α + Polynomial.C (f.coeff 1 / (2 * α)) * Polynomial.X) ^ 2 =
      Polynomial.C (α ^ 2) + Polynomial.C (f.coeff 1) * Polynomial.X +
        Polynomial.C ((f.coeff 1 / (2 * α)) ^ 2) * Polynomial.X ^ 2 := by
    have h2α : (2 : k) * α ≠ 0 := mul_ne_zero h2 hα
    have hmid : (2 : k) * α * (f.coeff 1 / (2 * α)) = f.coeff 1 := mul_div_cancel₀ _ h2α
    calc
      (Polynomial.C α + Polynomial.C (f.coeff 1 / (2 * α)) * Polynomial.X) ^ 2
        = Polynomial.C (α ^ 2) +
          Polynomial.C (2 * α * (f.coeff 1 / (2 * α))) * Polynomial.X +
          Polynomial.C ((f.coeff 1 / (2 * α)) ^ 2) * Polynomial.X ^ 2 := by
          simp only [map_mul, map_pow, map_ofNat]; ring
      _ = _ := by rw [hmid]
  rw [hsq]
  rcases d with _ | _ | d
  · rw [Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero, hf0]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  · omega

/-- Weight vector `(1, 1, 1, 2)` for `k[X₀, X₁, X₂, T]`. -/
def deg4Weights : Fin 4 → ℕ := ![1, 1, 1, 2]

/-- Generator images `(D₀, x D₀, L + y, x ((L + y)^2 - x^2 D₀^2))` in `HyperellipticCoordRing f`. -/
def deg4Gens (f : Polynomial k) (δ l₀ l₁ : k) : Fin 4 → HyperellipticCoordRing f :=
  let D₀ : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ δ)
  let L : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f
  ![D₀, coordX f * D₀, L + coordY f, coordX f * ((L + coordY f) ^ 2 - coordX f ^ 2 * D₀ ^ 2)]

lemma deg4Map_eq (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ = MvPolynomial.aeval (fun i : Fin 4 =>
      Polynomial.C (deg4Gens f δ l₀ l₁ i) * Polynomial.X ^ deg4Weights i) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [deg4Map, deg4Gens, deg4Weights]

lemma deg4_elim (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) * deg4Rel1 -
      MvPolynomial.X 0 * deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ =
      -embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) := by
  have h0 : embed3to4 (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) = MvPolynomial.X 0 := by
    simp [embed3to4]
  have h1 : embed3to4 (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) = MvPolynomial.X 1 := by
    simp [embed3to4]
  have h2 : embed3to4 (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = MvPolynomial.X 2 := by
    simp [embed3to4]
  have hC : ∀ c : k, embed3to4 (MvPolynomial.C c : MvPolynomial (Fin 3) k) = MvPolynomial.C c := by
    intro c; rw [embed3to4, MvPolynomial.aeval_C]; rfl
  unfold deg4Rel1 deg4Rel2 deg4Quartic
  simp only [map_sub, map_add, map_mul, map_pow, h0, h1, h2, hC]
  ring

lemma deg4Ideal_le_ker (f : Polynomial k) (δ l₀ l₁ g₀ g₁ g₂ g₃ : k)
    (hf : f = (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
      Polynomial.X * (Polynomial.X - Polynomial.C δ) *
        (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X +
          Polynomial.C g₀)) :
    deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom := by
  set x := coordX f
  set y := coordY f
  set D₀ : HyperellipticCoordRing f := x * (x - algebraMap k _ δ)
  set L : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * x
  set x₀ := D₀
  set x₁ := x * D₀
  set x₂ := L + y
  set S := x₂ ^ 2 - x ^ 2 * D₀ ^ 2
  set t := x * S
  have hy2 : y ^ 2 = L ^ 2 + D₀ * (x ^ 4 + algebraMap k _ g₃ * x ^ 3 +
      algebraMap k _ g₂ * x ^ 2 + algebraMap k _ g₁ * x + algebraMap k _ g₀) := by
    rw [coordY_sq]
    conv_lhs => arg 2; rw [hf]
    simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rfl
  have hS : S = 2 * L * x₂ + D₀ * (algebraMap k _ (g₃ + δ) * x ^ 3 +
      algebraMap k _ g₂ * x ^ 2 + algebraMap k _ g₁ * x + algebraMap k _ g₀) := by
    have h1 : x₂ ^ 2 = 2 * L * x₂ + D₀ * (x ^ 4 + algebraMap k _ g₃ * x ^ 3 +
        algebraMap k _ g₂ * x ^ 2 + algebraMap k _ g₁ * x + algebraMap k _ g₀) := by
      calc
        x₂ ^ 2 = L ^ 2 + 2 * L * y + y ^ 2 := by dsimp [x₂]; ring
        _ = L ^ 2 + 2 * L * y + (L ^ 2 + D₀ * (x ^ 4 + algebraMap k _ g₃ * x ^ 3 +
            algebraMap k _ g₂ * x ^ 2 + algebraMap k _ g₁ * x + algebraMap k _ g₀)) := by rw [hy2]
        _ = 2 * L * (L + y) + D₀ * (x ^ 4 + algebraMap k _ g₃ * x ^ 3 +
            algebraMap k _ g₂ * x ^ 2 + algebraMap k _ g₁ * x + algebraMap k _ g₀) := by ring
    dsimp [S]
    rw [h1, map_add]
    have hD : x ^ 2 * D₀ ^ 2 = D₀ * (x ^ 4 - algebraMap k _ δ * x ^ 3) := by dsimp [D₀]; ring
    rw [hD]
    ring
  have hR1 : x₀ * t - (x₁ * x₂ ^ 2 - x₁ ^ 3) = 0 := by
    dsimp [x₀, x₁, t, S]; ring
  have hR2 : (x₁ - algebraMap k _ δ * x₀) * t -
      (2 * (algebraMap k _ l₁ * x₁ + algebraMap k _ l₀ * x₀) * x₀ * x₂ +
        algebraMap k _ (g₃ + δ) * x₁ ^ 3 +
        algebraMap k _ g₂ * x₁ ^ 2 * x₀ +
        algebraMap k _ g₁ * x₁ * x₀ ^ 2 +
        algebraMap k _ g₀ * x₀ ^ 3) = 0 := by
    have hfac : (x₁ - algebraMap k _ δ * x₀) * t = D₀ ^ 2 * S := by
      dsimp [x₀, x₁, D₀, t]; ring
    rw [hfac, hS]
    dsimp [x₀, x₁, L]
    ring
  have hR3 : t ^ 2 -
      (algebraMap k _ δ * t * x₂ ^ 2 +
        2 * (algebraMap k _ l₁ * x₁ + algebraMap k _ l₀ * x₀) * x₂ ^ 3 +
        algebraMap k _ g₃ * x₁ ^ 2 * t +
        algebraMap k _ g₂ * x₁ * x₀ * t +
        algebraMap k _ g₁ * x₀ ^ 2 * t +
        algebraMap k _ g₀ * x₀ ^ 2 * x₂ ^ 2 -
        2 * x₁ ^ 2 * (algebraMap k _ l₁ * x₁ + algebraMap k _ l₀ * x₀) * x₂ -
        algebraMap k _ g₀ * x₁ ^ 2 * x₀ ^ 2) = 0 := by
    have ht2 : t ^ 2 = D₀ * S ^ 2 + algebraMap k _ δ * t * S := by
      have hx2 : x ^ 2 = D₀ + algebraMap k _ δ * x := by dsimp [D₀]; ring
      calc
        t ^ 2 = x ^ 2 * S ^ 2 := by dsimp [t]; ring
        _ = (D₀ + algebraMap k _ δ * x) * S ^ 2 := by rw [hx2]
        _ = D₀ * S ^ 2 + algebraMap k _ δ * (x * S) * S := by ring
    have hS' : S = 2 * L * x₂ + algebraMap k _ δ * D₀ * x ^ 3 +
        D₀ * (algebraMap k _ g₃ * x ^ 3 + algebraMap k _ g₂ * x ^ 2 +
          algebraMap k _ g₁ * x + algebraMap k _ g₀) := by
      rw [hS, map_add]; ring
    have hstep : D₀ * S ^ 2 + algebraMap k _ δ * t * S =
        2 * L * D₀ * x₂ * S + algebraMap k _ δ * t * (S + D₀ ^ 2 * x ^ 2) +
        D₀ ^ 2 * (algebraMap k _ g₃ * x ^ 2 + algebraMap k _ g₂ * x + algebraMap k _ g₁) * t +
        algebraMap k _ g₀ * D₀ ^ 2 * S := by
      calc
        D₀ * S ^ 2 + algebraMap k _ δ * t * S
          = D₀ * S * S + algebraMap k _ δ * t * S := by ring
        _ = D₀ * S * (2 * L * x₂ + algebraMap k _ δ * D₀ * x ^ 3 +
            D₀ * (algebraMap k _ g₃ * x ^ 3 + algebraMap k _ g₂ * x ^ 2 +
              algebraMap k _ g₁ * x + algebraMap k _ g₀)) + algebraMap k _ δ * t * S := by
            conv_lhs => enter [1, 2]; rw [hS']
        _ = _ := by dsimp [t]; ring
    rw [ht2, hstep]
    have hS_add : S + D₀ ^ 2 * x ^ 2 = x₂ ^ 2 := by dsimp [S]; ring
    rw [hS_add]
    dsimp [x₀, x₁, L, S]
    ring
  have hX0 : deg4Map f δ l₀ l₁ (MvPolynomial.X 0) = Polynomial.C x₀ * Polynomial.X := by
    simp [deg4Map, x₀, D₀, x]
  have hX1 : deg4Map f δ l₀ l₁ (MvPolynomial.X 1) = Polynomial.C x₁ * Polynomial.X := by
    simp [deg4Map, x₁, D₀, x]
  have hX2 : deg4Map f δ l₀ l₁ (MvPolynomial.X 2) = Polynomial.C x₂ * Polynomial.X := by
    simp [deg4Map, x₂, L, x, y]
  have hX3 : deg4Map f δ l₀ l₁ (MvPolynomial.X 3) = Polynomial.C t * Polynomial.X ^ 2 := by
    simp [deg4Map, t, S, x₂, L, D₀, x, y]
  have hC : ∀ c : k, deg4Map f δ l₀ l₁ (MvPolynomial.C c) = Polynomial.C (algebraMap k _ c) := by
    intro c; rw [deg4Map, MvPolynomial.aeval_C]; rfl
  rw [deg4Ideal, Ideal.span_le]
  intro p hp
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change deg4Map f δ l₀ l₁ p = 0
  rcases hp with rfl | rfl | rfl
  · unfold deg4Rel1
    simp only [map_sub, map_mul, map_pow, hX0, hX1, hX2, hX3]
    calc
      Polynomial.C x₀ * Polynomial.X * (Polynomial.C t * Polynomial.X ^ 2) -
          (Polynomial.C x₁ * Polynomial.X * (Polynomial.C x₂ * Polynomial.X) ^ 2 -
            (Polynomial.C x₁ * Polynomial.X) ^ 3)
        = Polynomial.C (x₀ * t - (x₁ * x₂ ^ 2 - x₁ ^ 3)) * Polynomial.X ^ 3 := by
          simp only [map_sub, map_mul, map_pow]; ring
      _ = 0 := by rw [hR1, map_zero, zero_mul]
  · unfold deg4Rel2
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hX0, hX1, hX2, hX3, hC]
    trans Polynomial.C ((x₁ - algebraMap k _ δ * x₀) * t -
        (2 * (algebraMap k _ l₁ * x₁ + algebraMap k _ l₀ * x₀) * x₀ * x₂ +
          algebraMap k _ (g₃ + δ) * x₁ ^ 3 +
          algebraMap k _ g₂ * x₁ ^ 2 * x₀ +
          algebraMap k _ g₁ * x₁ * x₀ ^ 2 +
          algebraMap k _ g₀ * x₀ ^ 3)) * Polynomial.X ^ 3
    · simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; ring
    · rw [hR2, map_zero, zero_mul]
  · unfold deg4Rel3
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hX0, hX1, hX2, hX3, hC]
    trans Polynomial.C (t ^ 2 -
        (algebraMap k _ δ * t * x₂ ^ 2 +
          2 * (algebraMap k _ l₁ * x₁ + algebraMap k _ l₀ * x₀) * x₂ ^ 3 +
          algebraMap k _ g₃ * x₁ ^ 2 * t +
          algebraMap k _ g₂ * x₁ * x₀ * t +
          algebraMap k _ g₁ * x₀ ^ 2 * t +
          algebraMap k _ g₀ * x₀ ^ 2 * x₂ ^ 2 -
          2 * x₁ ^ 2 * (algebraMap k _ l₁ * x₁ + algebraMap k _ l₀ * x₀) * x₂ -
          algebraMap k _ g₀ * x₁ ^ 2 * x₀ ^ 2)) * Polynomial.X ^ 4
    · simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; ring
    · rw [hR3, map_zero, zero_mul]

lemma deg4Gens_mem_degBound (f : Polynomial k) (δ l₀ l₁ g₀ g₁ g₂ g₃ : k)
    (hf : f = (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
      Polynomial.X * (Polynomial.X - Polynomial.C δ) *
        (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X +
          Polynomial.C g₀))
    (i : Fin 4) :
    deg4Gens f δ l₀ l₁ i ∈ degBound f (3 * deg4Weights i) := by
  let Dp : Polynomial k := Polynomial.X * (Polynomial.X - Polynomial.C δ)
  let Lp : Polynomial k := Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X
  have hDp_deg : Dp.natDegree ≤ 2 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have hLp_deg : Lp.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  fin_cases i
  · change coordX f * (coordX f - algebraMap k _ δ) ∈ degBound f 3
    have heq : coordX f * (coordX f - algebraMap k _ δ) = Polynomial.aeval (coordX f) Dp := by
      simp [Dp]
    rw [heq, mem_degBound_iff, toQuadPoly_aeval_coordX]
    dsimp only
    exact ⟨by omega, fun h => by omega, fun _ => by simp⟩
  · change coordX f * (coordX f * (coordX f - algebraMap k _ δ)) ∈ degBound f 3
    have heq : coordX f * (coordX f * (coordX f - algebraMap k _ δ)) =
        Polynomial.aeval (coordX f) (Polynomial.X * Dp) := by simp [Dp]
    rw [heq, mem_degBound_iff, toQuadPoly_aeval_coordX]
    have hdeg : (Polynomial.X * Dp).natDegree ≤ 3 :=
      le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X]; omega)
    exact ⟨hdeg, fun h => by omega, fun _ => by simp⟩
  · change (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) + coordY f ∈ degBound f 3
    have heq : (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) + coordY f =
        Polynomial.aeval (coordX f) Lp + Polynomial.aeval (coordX f) (1 : Polynomial k) * coordY f := by
      simp [Lp]
    rw [heq]
    exact ⟨Lp, 1, rfl, by omega, fun h => by omega, fun _ => by simp⟩
  · change coordX f *
        ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
          coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2) ∈ degBound f 6
    let R : Polynomial k :=
      Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀
    have hR_deg : R.natDegree ≤ 3 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact Polynomial.natDegree_C_mul_X_pow_le _ _
        · exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hP_eq : coordX f *
        ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
          coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2) =
        Polynomial.aeval (coordX f) (Polynomial.X * (2 * Lp ^ 2 + Dp * R)) +
          Polynomial.aeval (coordX f) (Polynomial.X * (2 * Lp)) * coordY f := by
      have hsub : f - Polynomial.X ^ 2 * Dp ^ 2 = Lp ^ 2 + Dp * R := by
        rw [hf]
        dsimp [Lp, Dp, R]
        rw [map_add]; ring
      have hsq : (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
          coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 =
          Polynomial.aeval (coordX f) (2 * Lp ^ 2 + Dp * R) +
            Polynomial.aeval (coordX f) (2 * Lp) * coordY f := by
        have h1 : (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 =
            Polynomial.aeval (coordX f) (Lp ^ 2) + Polynomial.aeval (coordX f) (2 * Lp) * coordY f +
              Polynomial.aeval (coordX f) f := by
          rw [← coordY_sq]
          simp only [Lp, map_pow, map_mul, map_add, map_ofNat, Polynomial.aeval_C, Polynomial.aeval_X]
          ring
        have h2 : coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 =
            Polynomial.aeval (coordX f) (Polynomial.X ^ 2 * Dp ^ 2) := by
          simp [Dp]
        rw [h1, h2]
        have h3 := congrArg (Polynomial.aeval (coordX f)) hsub
        rw [map_sub, map_add] at h3
        calc
          Polynomial.aeval (coordX f) (Lp ^ 2) +
              Polynomial.aeval (coordX f) (2 * Lp) * coordY f +
              Polynomial.aeval (coordX f) f -
              Polynomial.aeval (coordX f) (Polynomial.X ^ 2 * Dp ^ 2)
            = Polynomial.aeval (coordX f) (Lp ^ 2) +
              (Polynomial.aeval (coordX f) f -
                Polynomial.aeval (coordX f) (Polynomial.X ^ 2 * Dp ^ 2)) +
              Polynomial.aeval (coordX f) (2 * Lp) * coordY f := by ring
          _ = Polynomial.aeval (coordX f) (Lp ^ 2) +
              (Polynomial.aeval (coordX f) (Lp ^ 2) + Polynomial.aeval (coordX f) (Dp * R)) +
              Polynomial.aeval (coordX f) (2 * Lp) * coordY f := by rw [h3]
          _ = Polynomial.aeval (coordX f) (2 * Lp ^ 2 + Dp * R) +
              Polynomial.aeval (coordX f) (2 * Lp) * coordY f := by
              simp only [map_add, map_mul, map_ofNat]; ring
      rw [hsq, mul_add, ← mul_assoc]
      simp only [map_mul, Polynomial.aeval_X]
    rw [hP_eq]
    refine ⟨_, _, rfl, ?_, fun h => by omega, fun _ => ?_⟩
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X]
      have h1 : (2 * Lp ^ 2).natDegree ≤ 2 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have : (2 : Polynomial k).natDegree = 0 := Polynomial.natDegree_ofNat 2
        have h2' : (Lp ^ 2).natDegree ≤ 2 :=
          le_trans Polynomial.natDegree_pow_le (le_trans (Nat.mul_le_mul_left 2 hLp_deg) (by omega))
        omega
      have h2' : (Dp * R).natDegree ≤ 5 :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      have h3 : (2 * Lp ^ 2 + Dp * R).natDegree ≤ 5 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) h2')
      omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X]
      have h1 : (2 * Lp).natDegree ≤ 1 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have : (2 : Polynomial k).natDegree = 0 := Polynomial.natDegree_ofNat 2
        omega
      omega

lemma deg4Gens_mem_H0_node (f : Polynomial k) (α β g₀ g₁ g₂ g₃ : k)
    (hf : f = (Polynomial.C α + Polynomial.C (β - α) * Polynomial.X) ^ 2 +
      Polynomial.X * (Polynomial.X - Polynomial.C (1 : k)) *
        (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X +
          Polynomial.C g₀))
    (i : Fin 4) :
    deg4Gens f 1 α (β - α) i ∈ H0_node f α β (deg4Weights i) := by
  have hdeg := deg4Gens_mem_degBound f 1 α (β - α) g₀ g₁ g₂ g₃ hf i
  let m0 := pointIdeal f 0 (-α)
  let m1 := pointIdeal f 1 (-β)
  have hx_m0 : coordX f ∈ m0 := by
    have : coordX f = coordX f - algebraMap k _ 0 := by simp
    rw [this]; exact Ideal.subset_span (by simp)
  have hy_m0 : coordY f + algebraMap k _ α ∈ m0 := by
    have : coordY f + algebraMap k _ α = coordY f - algebraMap k _ (-α) := by simp [sub_neg_eq_add]
    rw [this]; exact Ideal.subset_span (by simp)
  have hx1_m1 : coordX f - 1 ∈ m1 := by
    have : coordX f - 1 = coordX f - algebraMap k _ 1 := by simp
    rw [this]; exact Ideal.subset_span (by simp)
  have hy_m1 : coordY f + algebraMap k _ β ∈ m1 := by
    have : coordY f + algebraMap k _ β = coordY f - algebraMap k _ (-β) := by simp [sub_neg_eq_add]
    rw [this]; exact Ideal.subset_span (by simp)
  have hD_m0 : coordX f * (coordX f - algebraMap k _ (1 : k)) ∈ m0 :=
    Ideal.mul_mem_right _ m0 hx_m0
  have hD_m1 : coordX f * (coordX f - algebraMap k _ (1 : k)) ∈ m1 := by
    rw [map_one]; exact Ideal.mul_mem_left m1 _ hx1_m1
  have hL_m0 : algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f ∈ m0 := by
    have heq : algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f =
        algebraMap k _ (β - α) * coordX f + (coordY f + algebraMap k _ α) := by ring
    rw [heq]
    exact m0.add_mem (Ideal.mul_mem_left m0 _ hx_m0) hy_m0
  have hL_m1 : algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f ∈ m1 := by
    have heq : algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f =
        algebraMap k _ (β - α) * (coordX f - 1) + (coordY f + algebraMap k _ β) := by
      rw [map_sub]; ring
    rw [heq]
    exact m1.add_mem (Ideal.mul_mem_left m1 _ hx1_m1) hy_m1
  refine ⟨hdeg, ?_, ?_⟩
  · fin_cases i
    · change coordX f * (coordX f - algebraMap k _ (1 : k)) ∈ pointIdeal f 0 (-α) ^ 1
      rw [pow_one (M := Ideal (HyperellipticCoordRing f))]; exact hD_m0
    · change coordX f * (coordX f * (coordX f - algebraMap k _ (1 : k))) ∈ pointIdeal f 0 (-α) ^ 1
      rw [pow_one (M := Ideal (HyperellipticCoordRing f))]
      exact Ideal.mul_mem_left m0 (coordX f) hD_m0
    · change algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f ∈ pointIdeal f 0 (-α) ^ 1
      rw [pow_one (M := Ideal (HyperellipticCoordRing f))]; exact hL_m0
    · change coordX f * ((algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f) ^ 2 -
          coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ (1 : k))) ^ 2) ∈ m0 ^ 2
      apply Ideal.mul_mem_left
      apply (m0 ^ 2).sub_mem
      · exact Ideal.pow_mem_pow hL_m0 2
      · apply Ideal.mul_mem_left
        exact Ideal.pow_mem_pow hD_m0 2
  · fin_cases i
    · change coordX f * (coordX f - algebraMap k _ (1 : k)) ∈ pointIdeal f 1 (-β) ^ 1
      rw [pow_one (M := Ideal (HyperellipticCoordRing f))]; exact hD_m1
    · change coordX f * (coordX f * (coordX f - algebraMap k _ (1 : k))) ∈ pointIdeal f 1 (-β) ^ 1
      rw [pow_one (M := Ideal (HyperellipticCoordRing f))]
      exact Ideal.mul_mem_left m1 (coordX f) hD_m1
    · change algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f ∈ pointIdeal f 1 (-β) ^ 1
      rw [pow_one (M := Ideal (HyperellipticCoordRing f))]; exact hL_m1
    · change coordX f * ((algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f) ^ 2 -
          coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ (1 : k))) ^ 2) ∈ m1 ^ 2
      apply Ideal.mul_mem_left
      apply (m1 ^ 2).sub_mem
      · exact Ideal.pow_mem_pow hL_m1 2
      · apply Ideal.mul_mem_left
        exact Ideal.pow_mem_pow hD_m1 2

lemma deg4Gens_mem_H0_cusp (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α l₁ g₀ g₁ g₂ g₃ : k)
    (hα : α ≠ 0)
    (hf : f = (Polynomial.C α + Polynomial.C l₁ * Polynomial.X) ^ 2 +
      Polynomial.X * (Polynomial.X - Polynomial.C (0 : k)) *
        (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X +
          Polynomial.C g₀))
    (i : Fin 4) :
    deg4Gens f 0 α l₁ i ∈ H0_cusp f α (deg4Weights i) := by
  have hdeg := deg4Gens_mem_degBound f 0 α l₁ g₀ g₁ g₂ g₃ hf i
  let m0 := pointIdeal f 0 (-α)
  have hx_m0 : coordX f ∈ m0 := by
    have : coordX f = coordX f - algebraMap k _ 0 := by simp
    rw [this]; exact Ideal.subset_span (by simp)
  have hy_m0 : coordY f + algebraMap k _ α ∈ m0 := by
    have : coordY f + algebraMap k _ α = coordY f - algebraMap k _ (-α) := by simp [sub_neg_eq_add]
    rw [this]; exact Ideal.subset_span (by simp)
  have hD_eq : coordX f * (coordX f - algebraMap k _ (0 : k)) = coordX f ^ 2 := by simp [sq]
  have hD_m02 : coordX f * (coordX f - algebraMap k _ (0 : k)) ∈ m0 ^ 2 := by
    rw [hD_eq]; exact Ideal.pow_mem_pow hx_m0 2
  have hL_m0 : algebraMap k _ α + algebraMap k _ l₁ * coordX f + coordY f ∈ m0 := by
    have heq : algebraMap k _ α + algebraMap k _ l₁ * coordX f + coordY f =
        algebraMap k _ l₁ * coordX f + (coordY f + algebraMap k _ α) := by ring
    rw [heq]; exact m0.add_mem (Ideal.mul_mem_left m0 _ hx_m0) hy_m0
  have hL_m02 : algebraMap k _ α + algebraMap k _ l₁ * coordX f + coordY f ∈ m0 ^ 2 := by
    set L := algebraMap k _ α + algebraMap k _ l₁ * coordX f
    set G := coordX f ^ 4 + algebraMap k _ g₃ * coordX f ^ 3 + algebraMap k _ g₂ * coordX f ^ 2 +
      algebraMap k _ g₁ * coordX f + algebraMap k _ g₀
    have hy2 : coordY f ^ 2 = L ^ 2 + coordX f ^ 2 * G := by
      rw [coordY_sq]
      conv_lhs => arg 2; rw [hf]
      simp only [map_add, map_mul, map_pow, map_zero, sub_zero, Polynomial.aeval_X,
        Polynomial.aeval_C, L, G]
      ring
    have hkey : algebraMap k _ (2 * α) * (L + coordY f) =
        (L + coordY f) ^ 2 - coordX f ^ 2 * G - 2 * algebraMap k _ l₁ * coordX f * (L + coordY f) := by
      rw [map_mul, map_ofNat]
      have : (L + coordY f) * (L - coordY f) = -(coordX f ^ 2 * G) := by
        calc
          (L + coordY f) * (L - coordY f) = L ^ 2 - coordY f ^ 2 := by ring
          _ = -(coordX f ^ 2 * G) := by rw [hy2]; ring
      calc
        2 * algebraMap k _ α * (L + coordY f)
          = (L + coordY f) * ((L + coordY f) + (L - coordY f) - 2 * algebraMap k _ l₁ * coordX f) := by
            dsimp [L]; ring
        _ = (L + coordY f) ^ 2 + (L + coordY f) * (L - coordY f) -
            2 * algebraMap k _ l₁ * coordX f * (L + coordY f) := by ring
        _ = _ := by rw [this]; ring
    have hrhs : (L + coordY f) ^ 2 - coordX f ^ 2 * G -
        2 * algebraMap k _ l₁ * coordX f * (L + coordY f) ∈ m0 ^ 2 := by
      apply (m0 ^ 2).sub_mem
      · apply (m0 ^ 2).sub_mem
        · exact Ideal.pow_mem_pow hL_m0 2
        · apply Ideal.mul_mem_right
          exact Ideal.pow_mem_pow hx_m0 2
      · rw [mul_assoc]
        apply Ideal.mul_mem_left
        have hmul := Ideal.mul_mem_mul hx_m0 hL_m0
        rwa [← pow_two m0] at hmul
    rw [← hkey] at hrhs
    have h2α : (2 : k) * α ≠ 0 := mul_ne_zero h2 hα
    have hinv := Ideal.mul_mem_left (m0 ^ 2) (algebraMap k _ (2 * α)⁻¹) hrhs
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2α, map_one, one_mul] at hinv
    exact hinv
  refine ⟨hdeg, ?_⟩
  fin_cases i
  · simpa [deg4Gens, deg4Weights] using hD_m02
  · simpa [deg4Gens, deg4Weights] using Ideal.mul_mem_left (m0 ^ 2) (coordX f) hD_m02
  · simpa [deg4Gens, deg4Weights] using hL_m02
  · change coordX f * ((algebraMap k _ α + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
        coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ (0 : k))) ^ 2) ∈ m0 ^ 4
    have h4 : (m0 ^ 2) ^ 2 = m0 ^ 4 := by rw [← pow_mul]
    apply Ideal.mul_mem_left
    apply (m0 ^ 4).sub_mem
    · rw [← h4]; exact Ideal.pow_mem_pow hL_m02 2
    · apply Ideal.mul_mem_left
      rw [← h4]; exact Ideal.pow_mem_pow hD_m02 2

/-- Canonical basis monomials of weighted degree `n ≥ 1` for Cases 2 & 3 (`deg4`). -/
def deg4Basis (n : ℕ) (idx : Fin (4 * n - 1)) : Fin 4 →₀ ℕ :=
  if idx.1 < n + 1 then
    Finsupp.single 0 (n - idx.1) + Finsupp.single 1 idx.1
  else if idx.1 < 2 * n + 1 then
    let b := idx.1 - (n + 1)
    Finsupp.single 0 (n - 1 - b) + Finsupp.single 1 b + Finsupp.single 2 1
  else if idx.1 < 3 * n then
    let c := idx.1 - (2 * n + 1) + 2
    Finsupp.single 0 (n - c) + Finsupp.single 2 c
  else if idx.1 < 4 * n - 2 then
    let c := idx.1 - 3 * n + 2
    Finsupp.single 0 (n - 1 - c) + Finsupp.single 1 1 + Finsupp.single 2 c
  else
    Finsupp.single 2 (n - 2) + Finsupp.single 3 1

lemma deg4Basis_wdeg (n : ℕ) (_hn : 1 ≤ n) (idx : Fin (4 * n - 1)) :
    wdeg deg4Weights (deg4Basis n idx) = n := by
  unfold deg4Basis
  split_ifs with h1 h2 h3 h4
  · simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one]
    omega
  · simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one]
    omega
  · simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val_zero, Matrix.cons_val, mul_one]
    omega
  · simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one]
    omega
  · simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val, mul_one]
    omega

/-- Helper to check support properties of a polynomial in `k[X₀, X₁, X₂, T]`. -/
lemma support_add_prop {d : ℕ} {P : (Fin d →₀ ℕ) → Prop} {p q : MvPolynomial (Fin d) k}
    (hp : ∀ s ∈ p.support, P s) (hq : ∀ s ∈ q.support, P s) :
    ∀ s ∈ (p + q).support, P s := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hp s h
  · exact hq s h

lemma support_sub_prop {d : ℕ} {P : (Fin d →₀ ℕ) → Prop} {p q : MvPolynomial (Fin d) k}
    (hp : ∀ s ∈ p.support, P s) (hq : ∀ s ∈ q.support, P s) :
    ∀ s ∈ (p - q).support, P s := by
  intro s hs
  rw [sub_eq_add_neg] at hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hp s h
  · rw [MvPolynomial.support_neg] at h; exact hq s h

lemma support_term4_prop {P : (Fin 4 →₀ ℕ) → Prop} (c : k) (a b e t : ℕ)
    (hP : P (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 e + Finsupp.single 3 t)) :
    ∀ s ∈ (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
      MvPolynomial.X 2 ^ e * MvPolynomial.X 3 ^ t : MvPolynomial (Fin 4) k).support, P s := by
  intro s hs
  have heq : (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
      MvPolynomial.X 2 ^ e * MvPolynomial.X 3 ^ t : MvPolynomial (Fin 4) k) =
      MvPolynomial.monomial
        (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 e + Finsupp.single 3 t) c := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
      smul_eq_mul, mul_one, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul]
  rw [heq] at hs
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)]
  exact hP

/-- Step 1 of `deg4` reduction: eliminate `X₁^2 X₂^2` when `m 3 = 0` by induction on `m 1 + 2 * m 2`. -/
lemma deg4_reduce_noT (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (n : ℕ) (hn : 1 ≤ n) (m : Fin 4 →₀ ℕ)
    (hw : wdeg deg4Weights m = n) (hT : m 3 = 0) :
    ∃ c : Fin (4 * n - 1) → k,
      MvPolynomial.monomial m (1 : k) -
        ∑ j : Fin (4 * n - 1),
          MvPolynomial.C (c j) * MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈
        deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ := by
  let I := deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃
  -- Define the RHS of `X₁^2 X₂^2 ≡ rhsQ (mod I)` from `embed3to4 Q`
  let rhsQ : MvPolynomial (Fin 4) k :=
    MvPolynomial.C δ * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C (2 * l₁) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C (2 * l₀) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C 1 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₃ * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₂ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₁ * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0
  have hQ_mem : MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 - rhsQ ∈ I := by
    have hR1 : deg4Rel1 ∈ I := Ideal.subset_span (by simp)
    have hR2 : deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ I := Ideal.subset_span (by simp)
    have hcomb : -((MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) * deg4Rel1 -
        MvPolynomial.X 0 * deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃) ∈ I :=
      I.neg_mem (I.sub_mem (I.mul_mem_left _ hR1) (I.mul_mem_left _ hR2))
    rw [deg4_elim, neg_neg] at hcomb
    convert hcomb using 1
    have h0 : embed3to4 (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) = MvPolynomial.X 0 := by
      simp [embed3to4]
    have h1 : embed3to4 (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) = MvPolynomial.X 1 := by
      simp [embed3to4]
    have h2 : embed3to4 (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = MvPolynomial.X 2 := by
      simp [embed3to4]
    have hC : ∀ c : k, embed3to4 (MvPolynomial.C c : MvPolynomial (Fin 3) k) = MvPolynomial.C c := by
      intro c; rw [embed3to4, MvPolynomial.aeval_C]; rfl
    unfold deg4Quartic
    simp only [rhsQ, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, h0, h1, h2, hC,
      pow_zero, pow_one, mul_one, one_mul]
    ring
  have hrhsQ_supp : ∀ s ∈ rhsQ.support,
      wdeg deg4Weights s = 4 ∧ s 3 = 0 ∧ s 1 + 2 * s 2 < 6 := by
    have hchk : ∀ c a b e, a + b + e = 4 → b + 2 * e < 6 →
        ∀ s ∈ (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
          MvPolynomial.X 2 ^ e * MvPolynomial.X 3 ^ 0 : MvPolynomial (Fin 4) k).support,
          wdeg deg4Weights s = 4 ∧ s 3 = 0 ∧ s 1 + 2 * s 2 < 6 := by
      intro c a b e hsum hlt
      apply support_term4_prop
      refine ⟨?_, by simp, ?_⟩
      · simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_one]
        omega
      · simp; omega
    exact support_add_prop
      (support_add_prop
        (support_add_prop
          (support_add_prop
            (support_add_prop
              (support_add_prop
                (support_add_prop (hchk _ 1 1 2 rfl (by omega)) (hchk _ 2 1 1 rfl (by omega)))
                (hchk _ 3 0 1 rfl (by omega)))
              (hchk _ 0 4 0 rfl (by omega)))
            (hchk _ 1 3 0 rfl (by omega)))
          (hchk _ 2 2 0 rfl (by omega)))
        (hchk _ 3 1 0 rfl (by omega)))
      (hchk _ 4 0 0 rfl (by omega))
  suffices ∀ meas (m : Fin 4 →₀ ℕ), m 1 + 2 * m 2 = meas → wdeg deg4Weights m = n → m 3 = 0 →
      ∃ c : Fin (4 * n - 1) → k,
        MvPolynomial.monomial m (1 : k) -
          ∑ j : Fin (4 * n - 1),
            MvPolynomial.C (c j) * MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈ I
    from this (m 1 + 2 * m 2) m rfl hw hT
  intro meas
  induction meas using Nat.strong_induction_on with
  | h meas ih =>
    intro m hmeas hw hT
    by_cases hred : 2 ≤ m 1 ∧ 2 ≤ m 2
    · let m₀ := m - Finsupp.single 1 2 - Finsupp.single 2 2
      have hdecomp : m = m₀ + (Finsupp.single 1 2 + Finsupp.single 2 2) := by
        ext i; fin_cases i <;> (simp [m₀]; try omega)
      let q := MvPolynomial.monomial m₀ (1 : k) * rhsQ
      have hmq : MvPolynomial.monomial m (1 : k) - q ∈ I := by
        have hmul := I.mul_mem_left (MvPolynomial.monomial m₀ (1 : k)) hQ_mem
        convert hmul using 1
        have hX12 : (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 4) k) =
            MvPolynomial.monomial (Finsupp.single 1 2 + Finsupp.single 2 2) 1 := by
          simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
            smul_eq_mul, mul_one, MvPolynomial.monomial_mul]
        rw [mul_sub, hX12, MvPolynomial.monomial_mul, one_mul, ← hdecomp]
      have hred_s : ∀ s ∈ q.support,
          ∃ cs : Fin (4 * n - 1) → k,
            MvPolynomial.monomial s (q.coeff s) -
              ∑ j : Fin (4 * n - 1),
                MvPolynomial.C (cs j) * MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈ I := by
        intro s hs
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        have hs₁_eq : s₁ = m₀ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs₁)
        subst hs₁_eq
        rcases hrhsQ_supp s₂ hs₂ with ⟨hw2, hs₂3, hlt2⟩
        have hws : wdeg deg4Weights (m₀ + s₂) = n := by
          rw [← hw, hdecomp, wdeg_add, wdeg_add, wdeg_add, wdeg_single, wdeg_single, hw2]
          simp [deg4Weights]
        have hs3 : (m₀ + s₂) 3 = 0 := by simp [m₀, hT, hs₂3]
        have hlt : (m₀ + s₂) 1 + 2 * (m₀ + s₂) 2 < meas := by
          simp [m₀]; omega
        rcases ih ((m₀ + s₂) 1 + 2 * (m₀ + s₂) 2) hlt (m₀ + s₂) rfl hws hs3 with ⟨c₀, hc₀⟩
        refine ⟨fun j => q.coeff (m₀ + s₂) * c₀ j, ?_⟩
        have hmul := I.mul_mem_left (MvPolynomial.C (q.coeff (m₀ + s₂))) hc₀
        convert hmul using 1
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · rw [MvPolynomial.C_mul_monomial, mul_one]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ← map_mul]
      choose cs hcs using hred_s
      refine ⟨fun j => ∑ s ∈ q.support.attach, cs s.1 s.2 j, ?_⟩
      have hsumI : q - ∑ j : Fin (4 * n - 1),
          MvPolynomial.C (∑ s ∈ q.support.attach, cs s.1 s.2 j) *
            MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈ I := by
        have hsub := Submodule.sum_mem I fun s (_ : s ∈ q.support.attach) => hcs s.1 s.2
        convert hsub using 1
        rw [Finset.sum_sub_distrib,
          Finset.sum_attach q.support (fun s => MvPolynomial.monomial s (q.coeff s)), ← q.as_sum]
        congr 1
        simp only [map_sum, Finset.sum_mul]
        exact Finset.sum_comm
      have hadd := I.add_mem hmq hsumI
      convert hadd using 1; ring
    · -- Already a canonical basis monomial in Groups 1–4!
      have hn_eq : n = m 0 + m 1 + m 2 := by
        rw [← hw]
        change ∑ i : Fin 4, m i * deg4Weights i = _
        rw [Fin.sum_univ_four]
        simp [deg4Weights, hT]
      have hmatch : ∃ idx : Fin (4 * n - 1), m = deg4Basis n idx := by
        by_cases hc0 : m 2 = 0
        · refine ⟨⟨m 1, by omega⟩, ?_⟩
          ext i; unfold deg4Basis
          have h1 : m 1 < n + 1 := by omega
          simp only [h1, ↓reduceIte]
          fin_cases i <;> (simp [hc0, hT]; try omega)
        · by_cases hc1 : m 2 = 1
          · refine ⟨⟨n + 1 + m 1, by omega⟩, ?_⟩
            ext i; unfold deg4Basis
            have h1 : ¬ (n + 1 + m 1 < n + 1) := by omega
            have h2 : n + 1 + m 1 < 2 * n + 1 := by omega
            simp only [h1, h2, ↓reduceIte]
            fin_cases i <;> (simp [hc1, hT]; try omega)
          · have hc2 : 2 ≤ m 2 := by omega
            have hb1 : m 1 ≤ 1 := by omega
            by_cases hb0 : m 1 = 0
            · refine ⟨⟨2 * n + 1 + (m 2 - 2), by omega⟩, ?_⟩
              ext i; unfold deg4Basis
              have h1 : ¬ (2 * n + 1 + (m 2 - 2) < n + 1) := by omega
              have h2 : ¬ (2 * n + 1 + (m 2 - 2) < 2 * n + 1) := by omega
              have h3 : 2 * n + 1 + (m 2 - 2) < 3 * n := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              fin_cases i <;> (simp [hb0, hT]; try omega)
            · have hb_eq : m 1 = 1 := by omega
              refine ⟨⟨3 * n + (m 2 - 2), by omega⟩, ?_⟩
              ext i; unfold deg4Basis
              have h1 : ¬ (3 * n + (m 2 - 2) < n + 1) := by omega
              have h2 : ¬ (3 * n + (m 2 - 2) < 2 * n + 1) := by omega
              have h3 : ¬ (3 * n + (m 2 - 2) < 3 * n) := by omega
              have h4 : 3 * n + (m 2 - 2) < 4 * n - 2 := by omega
              simp only [h1, h2, h3, h4, ↓reduceIte]
              fin_cases i <;> (simp [hb_eq, hT]; try omega)
      rcases hmatch with ⟨idx, hm_eq⟩
      refine ⟨fun j => if j = idx then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single idx]
      · simp [hm_eq]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Step 2 of `deg4` reduction: full reduction of any monomial modulo `deg4Ideal`. -/
lemma deg4_reduce_deg (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (n : ℕ) (hn : 1 ≤ n) (m : Fin 4 →₀ ℕ)
    (hw : wdeg deg4Weights m = n) :
    ∃ c : Fin (4 * n - 1) → k,
      MvPolynomial.monomial m (1 : k) -
        ∑ j : Fin (4 * n - 1),
          MvPolynomial.C (c j) * MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈
        deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ := by
  let I := deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃
  -- Rewrite rules for `X₀ T`, `X₁ T`, and `T^2`
  let rhs1 : MvPolynomial (Fin 4) k :=
    MvPolynomial.C 1 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 0 -
    MvPolynomial.C 1 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0
  have h1_mem : MvPolynomial.X 0 * MvPolynomial.X 3 - rhs1 ∈ I := by
    have hR1 : deg4Rel1 ∈ I := Ideal.subset_span (by simp)
    convert hR1 using 1
    unfold deg4Rel1
    simp only [rhs1, map_one, pow_zero, pow_one, one_mul, mul_one]
  have hrhs1_supp : ∀ s ∈ rhs1.support, wdeg deg4Weights s = 3 ∧ s 3 < 1 := by
    have hchk : ∀ c a b e, a + b + e = 3 →
        ∀ s ∈ (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
          MvPolynomial.X 2 ^ e * MvPolynomial.X 3 ^ 0 : MvPolynomial (Fin 4) k).support,
          wdeg deg4Weights s = 3 ∧ s 3 < 1 := by
      intro c a b e hsum
      apply support_term4_prop
      refine ⟨?_, by simp⟩
      simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one]; omega
    exact support_sub_prop (hchk _ 0 1 2 rfl) (hchk _ 0 3 0 rfl)
  let rhs2 : MvPolynomial (Fin 4) k :=
    MvPolynomial.C δ * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C (2 * l₁) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C (2 * l₀) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₃ * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₂ * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₁ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0
  have h2_mem : MvPolynomial.X 1 * MvPolynomial.X 3 - rhs2 ∈ I := by
    have hR1 : deg4Rel1 ∈ I := Ideal.subset_span (by simp)
    have hR2 : deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ I := Ideal.subset_span (by simp)
    have hcomb : deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ + MvPolynomial.C δ * deg4Rel1 ∈ I :=
      I.add_mem hR2 (I.mul_mem_left _ hR1)
    convert hcomb using 1
    unfold deg4Rel1 deg4Rel2
    simp only [rhs2, map_add, map_mul, map_ofNat, pow_zero, pow_one, mul_one]
    ring
  have hrhs2_supp : ∀ s ∈ rhs2.support, wdeg deg4Weights s = 3 ∧ s 3 < 1 := by
    have hchk : ∀ c a b e, a + b + e = 3 →
        ∀ s ∈ (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
          MvPolynomial.X 2 ^ e * MvPolynomial.X 3 ^ 0 : MvPolynomial (Fin 4) k).support,
          wdeg deg4Weights s = 3 ∧ s 3 < 1 := by
      intro c a b e hsum
      apply support_term4_prop
      refine ⟨?_, by simp⟩
      simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one]; omega
    exact support_add_prop
      (support_add_prop
        (support_add_prop
          (support_add_prop
            (support_add_prop
              (support_add_prop (hchk _ 0 1 2 rfl) (hchk _ 1 1 1 rfl))
              (hchk _ 2 0 1 rfl))
            (hchk _ 0 3 0 rfl))
          (hchk _ 1 2 0 rfl))
        (hchk _ 2 1 0 rfl))
      (hchk _ 3 0 0 rfl)
  let rhs3 : MvPolynomial (Fin 4) k :=
    MvPolynomial.C δ * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 1 +
    MvPolynomial.C (2 * l₁) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C (2 * l₀) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 3 ^ 0 +
    MvPolynomial.C g₃ * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 1 +
    MvPolynomial.C g₂ * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 1 +
    MvPolynomial.C g₁ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 1 +
    MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 0 -
    MvPolynomial.C (2 * l₁) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 0 -
    MvPolynomial.C (2 * l₀) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 0 -
    MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ 0
  have h3_mem : MvPolynomial.X 3 ^ 2 - rhs3 ∈ I := by
    have hR3 : deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ I := Ideal.subset_span (by simp)
    convert hR3 using 1
    unfold deg4Rel3
    simp only [rhs3, map_mul, map_ofNat, pow_zero, pow_one, mul_one]
    ring
  have hrhs3_supp : ∀ s ∈ rhs3.support, wdeg deg4Weights s = 4 ∧ s 3 < 2 := by
    have hchk : ∀ c a b e t, a + b + e + 2 * t = 4 → t < 2 →
        ∀ s ∈ (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
          MvPolynomial.X 2 ^ e * MvPolynomial.X 3 ^ t : MvPolynomial (Fin 4) k).support,
          wdeg deg4Weights s = 4 ∧ s 3 < 2 := by
      intro c a b e t hsum hlt
      apply support_term4_prop
      refine ⟨?_, by simp; omega⟩
      simp only [wdeg_add, wdeg_single, deg4Weights, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one]; omega
    exact support_sub_prop
      (support_sub_prop
        (support_sub_prop
          (support_add_prop
            (support_add_prop
              (support_add_prop
                (support_add_prop
                  (support_add_prop
                    (support_add_prop (hchk _ 0 0 2 1 rfl (by omega)) (hchk _ 0 1 3 0 rfl (by omega)))
                    (hchk _ 1 0 3 0 rfl (by omega)))
                  (hchk _ 0 2 0 1 rfl (by omega)))
                (hchk _ 1 1 0 1 rfl (by omega)))
              (hchk _ 2 0 0 1 rfl (by omega)))
            (hchk _ 2 0 2 0 rfl (by omega)))
          (hchk _ 0 3 1 0 rfl (by omega)))
        (hchk _ 1 2 1 0 rfl (by omega)))
      (hchk _ 2 2 0 0 rfl (by omega))
  suffices ∀ d (m : Fin 4 →₀ ℕ), m 3 = d → wdeg deg4Weights m = n →
      ∃ c : Fin (4 * n - 1) → k,
        MvPolynomial.monomial m (1 : k) -
          ∑ j : Fin (4 * n - 1),
            MvPolynomial.C (c j) * MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈ I
    from this (m 3) m rfl hw
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m hd hw
    have hpoly : ∀ (q : MvPolynomial (Fin 4) k),
        (∀ s ∈ q.support, wdeg deg4Weights s = n ∧ s 3 < d) →
        MvPolynomial.monomial m (1 : k) - q ∈ I →
        ∃ c : Fin (4 * n - 1) → k,
          MvPolynomial.monomial m (1 : k) -
            ∑ j : Fin (4 * n - 1),
              MvPolynomial.C (c j) * MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈ I := by
      intro q hq hmq
      have hred_s : ∀ s ∈ q.support,
          ∃ cs : Fin (4 * n - 1) → k,
            MvPolynomial.monomial s (q.coeff s) -
              ∑ j : Fin (4 * n - 1),
                MvPolynomial.C (cs j) * MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈ I := by
        intro s hs
        rcases hq s hs with ⟨hws, hds⟩
        rcases ih (s 3) hds s rfl hws with ⟨c₀, hc₀⟩
        refine ⟨fun j => q.coeff s * c₀ j, ?_⟩
        have hmul := I.mul_mem_left (MvPolynomial.C (q.coeff s)) hc₀
        convert hmul using 1
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · rw [MvPolynomial.C_mul_monomial, mul_one]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ← map_mul]
      choose cs hcs using hred_s
      refine ⟨fun j => ∑ s ∈ q.support.attach, cs s.1 s.2 j, ?_⟩
      have hsumI : q - ∑ j : Fin (4 * n - 1),
          MvPolynomial.C (∑ s ∈ q.support.attach, cs s.1 s.2 j) *
            MvPolynomial.monomial (deg4Basis n j) (1 : k) ∈ I := by
        have hsub := Submodule.sum_mem I fun s (_ : s ∈ q.support.attach) => hcs s.1 s.2
        convert hsub using 1
        rw [Finset.sum_sub_distrib,
          Finset.sum_attach q.support (fun s => MvPolynomial.monomial s (q.coeff s)), ← q.as_sum]
        congr 1
        simp only [map_sum, Finset.sum_mul]
        exact Finset.sum_comm
      have hadd := I.add_mem hmq hsumI
      convert hadd using 1; ring
    by_cases hd0 : d = 0
    · exact deg4_reduce_noT δ l₀ l₁ g₀ g₁ g₂ g₃ n hn m hw (by omega)
    · by_cases hd2 : 2 ≤ d
      · let m₀ := m - Finsupp.single 3 2
        have hdecomp : m = m₀ + Finsupp.single 3 2 := by
          ext i; fin_cases i <;> (simp [m₀]; try omega)
        refine hpoly (MvPolynomial.monomial m₀ 1 * rhs3) ?_ ?_
        · intro s hs
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
          have hs₁_eq : s₁ = m₀ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs₁)
          subst hs₁_eq
          rcases hrhs3_supp s₂ hs₂ with ⟨hw2, hlt2⟩
          refine ⟨?_, ?_⟩
          · rw [← hw, hdecomp, wdeg_add, wdeg_add, wdeg_single, hw2]
            simp [deg4Weights]
          · simp [m₀]; omega
        · have hmul := I.mul_mem_left (MvPolynomial.monomial m₀ (1 : k)) h3_mem
          convert hmul using 1
          have hX32 : (MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin 4) k) =
              MvPolynomial.monomial (Finsupp.single 3 2) 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
              smul_eq_mul, mul_one]
          conv_rhs => rw [mul_sub, hX32, MvPolynomial.monomial_mul, one_mul, ← hdecomp]
      · have hd1 : m 3 = 1 := by omega
        by_cases ha : 1 ≤ m 0
        · let m₀ := m - Finsupp.single 0 1 - Finsupp.single 3 1
          have hdecomp : m = m₀ + (Finsupp.single 0 1 + Finsupp.single 3 1) := by
            ext i; fin_cases i <;> (simp [m₀]; try omega)
          refine hpoly (MvPolynomial.monomial m₀ 1 * rhs1) ?_ ?_
          · intro s hs
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
            have hs₁_eq : s₁ = m₀ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs₁)
            subst hs₁_eq
            rcases hrhs1_supp s₂ hs₂ with ⟨hw2, hlt2⟩
            refine ⟨?_, ?_⟩
            · rw [← hw, hdecomp, wdeg_add, wdeg_add, wdeg_add, wdeg_single, wdeg_single, hw2]
              simp [deg4Weights]
            · simp [m₀]; omega
          · have hmul := I.mul_mem_left (MvPolynomial.monomial m₀ (1 : k)) h1_mem
            convert hmul using 1
            have hX03 : (MvPolynomial.X 0 * MvPolynomial.X 3 : MvPolynomial (Fin 4) k) =
                MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 3 1) 1 := by
              rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            conv_rhs => rw [mul_sub, hX03, MvPolynomial.monomial_mul, one_mul, ← hdecomp]
        · by_cases hb : 1 ≤ m 1
          · let m₀ := m - Finsupp.single 1 1 - Finsupp.single 3 1
            have hdecomp : m = m₀ + (Finsupp.single 1 1 + Finsupp.single 3 1) := by
              ext i; fin_cases i <;> (simp [m₀]; try omega)
            refine hpoly (MvPolynomial.monomial m₀ 1 * rhs2) ?_ ?_
            · intro s hs
              rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
              have hs₁_eq : s₁ = m₀ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs₁)
              subst hs₁_eq
              rcases hrhs2_supp s₂ hs₂ with ⟨hw2, hlt2⟩
              refine ⟨?_, ?_⟩
              · rw [← hw, hdecomp, wdeg_add, wdeg_add, wdeg_add, wdeg_single, wdeg_single, hw2]
                simp [deg4Weights]
              · simp [m₀]; omega
            · have hmul := I.mul_mem_left (MvPolynomial.monomial m₀ (1 : k)) h2_mem
              convert hmul using 1
              have hX13 : (MvPolynomial.X 1 * MvPolynomial.X 3 : MvPolynomial (Fin 4) k) =
                  MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) 1 := by
                rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
              rw [mul_sub, hX13, MvPolynomial.monomial_mul, one_mul, ← hdecomp]
          · -- `m 0 = 0, m 1 = 0, m 3 = 1`, so `m = X₂^{n-2} * T = deg4Basis n (4*n - 2)`!
            have hn_eq : n = m 2 + 2 := by
              rw [← hw]
              change ∑ i : Fin 4, m i * deg4Weights i = _
              rw [Fin.sum_univ_four]
              simp [deg4Weights, hd1]; omega
            let idx : Fin (4 * n - 1) := ⟨4 * n - 2, by omega⟩
            have hm_eq : m = deg4Basis n idx := by
              ext i
              unfold deg4Basis
              have h1 : ¬ (idx.1 < n + 1) := by dsimp [idx]; omega
              have h2 : ¬ (idx.1 < 2 * n + 1) := by dsimp [idx]; omega
              have h3 : ¬ (idx.1 < 3 * n) := by dsimp [idx]; omega
              have h4 : ¬ (idx.1 < 4 * n - 2) := by dsimp [idx]; omega
              simp only [h1, h2, h3, h4, ↓reduceIte]
              fin_cases i <;> (simp [hd1]; try omega)
            refine ⟨fun j => if j = idx then 1 else 0, ?_⟩
            rw [Finset.sum_eq_single idx]
            · simp [hm_eq]
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h

lemma deg4_reduce (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (m : Fin 4 →₀ ℕ) (hm1 : 1 ≤ wdeg deg4Weights m) :
    ∃ c : Fin (4 * wdeg deg4Weights m - 1) → k,
      MvPolynomial.monomial m (1 : k) -
        ∑ j : Fin (4 * wdeg deg4Weights m - 1),
          MvPolynomial.C (c j) * MvPolynomial.monomial (deg4Basis (wdeg deg4Weights m) j) (1 : k) ∈
        deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
  deg4_reduce_deg δ l₀ l₁ g₀ g₁ g₂ g₃ (wdeg deg4Weights m) hm1 m rfl

/-- Point evaluation `A(f) →ₐ[k] k` at a point `(a, b)` on `y^2 = f(x)`. -/
def evPoint (f : Polynomial k) (a b : k) (hfa : f.eval a = b ^ 2) :
    HyperellipticCoordRing f →ₐ[k] k :=
  Ideal.Quotient.liftₐ
    (Ideal.span ({MvPolynomial.X 1 ^ 2 -
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k)))
    (MvPolynomial.aeval ![a, b])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hrel : MvPolynomial.aeval (![a, b] : Fin 2 → k)
          (MvPolynomial.X 1 ^ 2 -
            Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
        rw [map_sub, map_pow, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
          MvPolynomial.aeval_X]
        change b ^ 2 - Polynomial.eval₂ (RingHom.id k) a f = 0
        rw [Polynomial.eval₂_id, hfa, sub_self]
      rw [hrel, zero_mul])

@[simp] lemma evPoint_coordX (f : Polynomial k) (a b : k) (hfa : f.eval a = b ^ 2) :
    evPoint f a b hfa (coordX f) = a := by
  change (MvPolynomial.aeval ![a, b] : MvPolynomial (Fin 2) k →ₐ[k] k) (MvPolynomial.X 0) = a
  simp

@[simp] lemma evPoint_coordY (f : Polynomial k) (a b : k) (hfa : f.eval a = b ^ 2) :
    evPoint f a b hfa (coordY f) = b := by
  change (MvPolynomial.aeval ![a, b] : MvPolynomial (Fin 2) k →ₐ[k] k) (MvPolynomial.X 1) = b
  simp

/-- Ideal of higher-order terms `D₀^p * u^q` with `p ≥ 1` and `2p + q ≥ m + 1`. -/
def tailIdeal (f : Polynomial k) (δ l₀ l₁ : k) (m : ℕ) : Ideal (HyperellipticCoordRing f) :=
  let D₀ := coordX f * (coordX f - algebraMap k _ δ)
  let u := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
  Ideal.span {z | ∃ p q : ℕ, 1 ≤ p ∧ m + 1 ≤ 2 * p + q ∧ z = D₀ ^ p * u ^ q}

lemma mem_tailIdeal (f : Polynomial k) (δ l₀ l₁ : k) (m p q : ℕ)
    (hp : 1 ≤ p) (hord : m + 1 ≤ 2 * p + q) (a : HyperellipticCoordRing f) :
    a * ((coordX f * (coordX f - algebraMap k _ δ)) ^ p *
      (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ q) ∈
      tailIdeal f δ l₀ l₁ m :=
  Ideal.mul_mem_left _ a (Ideal.subset_span ⟨p, q, hp, hord, rfl⟩)

lemma deg4Basis_evalMon (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) (hn : 1 ≤ n)
    (idx : Fin (4 * n - 1)) :
    let D₀ := coordX f * (coordX f - algebraMap k _ δ)
    let u := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
    evalMon (deg4Gens f δ l₀ l₁) (deg4Basis n idx) =
      if idx.1 < n + 1 then coordX f ^ idx.1 * D₀ ^ n
      else if idx.1 < 2 * n + 1 then coordX f ^ (idx.1 - (n + 1)) * D₀ ^ (n - 1) * u
      else if idx.1 < 3 * n then D₀ ^ (n - (idx.1 - (2 * n + 1) + 2)) * u ^ (idx.1 - (2 * n + 1) + 2)
      else if idx.1 < 4 * n - 2 then
        coordX f * D₀ ^ (n - (idx.1 - 3 * n + 2)) * u ^ (idx.1 - 3 * n + 2)
      else coordX f * u ^ n - coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2) := by
  intro D₀ u
  unfold deg4Basis
  split_ifs with h1 h2 h3 h4
  · simp only [evalMon_add, evalMon_single]
    change D₀ ^ (n - idx.1) * (coordX f * D₀) ^ idx.1 = _
    rw [mul_pow (coordX f) D₀]
    calc
      D₀ ^ (n - idx.1) * (coordX f ^ idx.1 * D₀ ^ idx.1)
        = coordX f ^ idx.1 * (D₀ ^ (n - idx.1) * D₀ ^ idx.1) := by ring
      _ = coordX f ^ idx.1 * D₀ ^ (n - idx.1 + idx.1) := by rw [pow_add]
      _ = coordX f ^ idx.1 * D₀ ^ n := by congr 2; omega
  · simp only [evalMon_add, evalMon_single]
    set b := idx.1 - (n + 1)
    change D₀ ^ (n - 1 - b) * (coordX f * D₀) ^ b * u ^ 1 = _
    rw [pow_one, mul_pow (coordX f) D₀]
    calc
      D₀ ^ (n - 1 - b) * (coordX f ^ b * D₀ ^ b) * u
        = coordX f ^ b * (D₀ ^ (n - 1 - b) * D₀ ^ b) * u := by ring
      _ = coordX f ^ b * D₀ ^ (n - 1 - b + b) * u := by rw [pow_add]
      _ = coordX f ^ b * D₀ ^ (n - 1) * u := by congr 3; omega
  · simp only [evalMon_add, evalMon_single]
    rfl
  · simp only [evalMon_add, evalMon_single]
    set c := idx.1 - 3 * n + 2
    change D₀ ^ (n - 1 - c) * (coordX f * D₀) ^ 1 * u ^ c = _
    rw [pow_one]
    calc
      D₀ ^ (n - 1 - c) * (coordX f * D₀) * u ^ c
        = coordX f * (D₀ ^ (n - 1 - c) * D₀ ^ 1) * u ^ c := by ring
      _ = coordX f * D₀ ^ (n - 1 - c + 1) * u ^ c := by rw [← pow_add D₀]
      _ = coordX f * D₀ ^ (n - c) * u ^ c := by congr 3; omega
  · simp only [evalMon_add, evalMon_single]
    change u ^ (n - 2) * (coordX f * (u ^ 2 - coordX f ^ 2 * D₀ ^ 2)) ^ 1 = _
    rw [pow_one]
    have hpow : u ^ (n - 2) * u ^ 2 = u ^ n := by
      rw [← pow_add]; congr 1; omega
    calc
      u ^ (n - 2) * (coordX f * (u ^ 2 - coordX f ^ 2 * D₀ ^ 2))
        = coordX f * (u ^ (n - 2) * u ^ 2) - coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2) := by ring
      _ = coordX f * u ^ n - coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2) := by rw [hpow]

/-- Unified linear independence of `deg4Basis n` images in `HyperellipticCoordRing f`! -/
lemma deg4_evalBasis_injective (f : Polynomial k) (δ l₀ l₁ : k)
    (hkill : ∀ m : ℕ, 2 ≤ m → ∀ r s : k, ∀ w ∈ tailIdeal f δ l₀ l₁ m,
      (algebraMap k _ r + algebraMap k _ s * coordX f) *
        (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ m + w = 0 →
      r = 0 ∧ s = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ c : Fin (4 * n - 1) → k,
      (∑ j : Fin (4 * n - 1), c j • evalMon (deg4Gens f δ l₀ l₁) (deg4Basis n j)) = 0 →
      c = 0 := by
  intro c hsum
  let D₀ := coordX f * (coordX f - algebraMap k _ δ)
  let u := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
  have hD₀_poly : D₀ = Polynomial.aeval (coordX f) (Polynomial.X * (Polynomial.X - Polynomial.C δ)) := by
    simp [D₀]
  have hD₀_ne : (Polynomial.X * (Polynomial.X - Polynomial.C δ) : Polynomial k) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero δ)
  -- Define clean accessors for the 5 groups of coefficients
  let a0 (b : Fin (n + 1)) : k := c ⟨b.1, by omega⟩
  let a1 (b : Fin n) : k := c ⟨n + 1 + b.1, by omega⟩
  let r (m : ℕ) : k := if h : 2 ≤ m ∧ m ≤ n then c ⟨2 * n + 1 + (m - 2), by omega⟩ else 0
  let s (m : ℕ) : k :=
    if h1 : 2 ≤ m ∧ m < n then c ⟨3 * n + (m - 2), by omega⟩
    else if h2 : 2 ≤ m ∧ m = n then c ⟨4 * n - 2, by omega⟩
    else 0
  -- Express `hsum` cleanly in terms of `a0, a1, r, s`
  have hsum_eq :
      (∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀ ^ n)) +
      (∑ b : Fin n, a1 b • (coordX f ^ b.1 * D₀ ^ (n - 1) * u)) +
      (∑ m ∈ Finset.Icc 2 n, (algebraMap k _ (r m) + algebraMap k _ (s m) * coordX f) *
        D₀ ^ (n - m) * u ^ m) -
      (if 2 ≤ n then algebraMap k _ (s n) * (coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0) = 0 := by
    conv_rhs => rw [← hsum]
    -- Partition `Fin (4 * n - 1)` by index ranges
    have hsplit : ∀ (idx : Fin (4 * n - 1)),
        c idx • evalMon (deg4Gens f δ l₀ l₁) (deg4Basis n idx) =
        (if idx.1 < n + 1 then c idx • (coordX f ^ idx.1 * D₀ ^ n) else 0) +
        (if n + 1 ≤ idx.1 ∧ idx.1 < 2 * n + 1 then
          c idx • (coordX f ^ (idx.1 - (n + 1)) * D₀ ^ (n - 1) * u) else 0) +
        (if 2 * n + 1 ≤ idx.1 ∧ idx.1 < 3 * n then
          c idx • (D₀ ^ (n - (idx.1 - (2 * n + 1) + 2)) * u ^ (idx.1 - (2 * n + 1) + 2)) else 0) +
        (if 3 * n ≤ idx.1 ∧ idx.1 < 4 * n - 2 then
          c idx • (coordX f * D₀ ^ (n - (idx.1 - 3 * n + 2)) * u ^ (idx.1 - 3 * n + 2)) else 0) +
        (if 2 ≤ n ∧ 4 * n - 2 ≤ idx.1 then
          c idx • (coordX f * u ^ n - coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0) := by
      intro idx
      rw [deg4Basis_evalMon f δ l₀ l₁ n hn idx]
      by_cases h1 : idx.1 < n + 1
      · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        simp only [add_zero]; rfl
      · by_cases h2 : idx.1 < 2 * n + 1
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
          simp only [zero_add, add_zero]; rfl
        · by_cases h3 : idx.1 < 3 * n
          · rw [if_neg h1, if_neg h2, if_pos h3, if_neg h1, if_neg (by omega),
              if_pos (by omega), if_neg (by omega), if_neg (by omega)]
            simp only [zero_add, add_zero]; rfl
          · by_cases h4 : idx.1 < 4 * n - 2
            · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg h1, if_neg (by omega),
                if_neg (by omega), if_pos (by omega), if_neg (by omega)]
              simp only [zero_add, add_zero]; rfl
            · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h1, if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              simp only [zero_add]; rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hS1 : (∑ idx : Fin (4 * n - 1),
        if idx.1 < n + 1 then c idx • (coordX f ^ idx.1 * D₀ ^ n) else 0) =
        ∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀ ^ n) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun idx hidx => ⟨idx.1, (Finset.mem_filter.mp hidx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hS2 : (∑ idx : Fin (4 * n - 1),
        if n + 1 ≤ idx.1 ∧ idx.1 < 2 * n + 1 then
          c idx • (coordX f ^ (idx.1 - (n + 1)) * D₀ ^ (n - 1) * u) else 0) =
        ∑ b : Fin n, a1 b • (coordX f ^ b.1 * D₀ ^ (n - 1) * u) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun idx hidx => ⟨idx.1 - (n + 1), by have := (Finset.mem_filter.mp hidx).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h₁ i₂ h₂ h => by
          have hi₁ := (Finset.mem_filter.mp h₁).2
          have hi₂ := (Finset.mem_filter.mp h₂).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext (by omega))
        (fun b _ => ⟨⟨n + 1 + b.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun idx hidx => by
          have hi := (Finset.mem_filter.mp hidx).2
          have hidx_eq : (⟨n + 1 + (idx.1 - (n + 1)), by omega⟩ : Fin (4 * n - 1)) = idx :=
            Fin.ext (by dsimp only; omega)
          dsimp only [a1]; rw [hidx_eq])
    have hS3 : (∑ idx : Fin (4 * n - 1),
        if 2 * n + 1 ≤ idx.1 ∧ idx.1 < 3 * n then
          c idx • (D₀ ^ (n - (idx.1 - (2 * n + 1) + 2)) * u ^ (idx.1 - (2 * n + 1) + 2)) else 0) =
        ∑ m ∈ Finset.Icc 2 n, algebraMap k _ (r m) * D₀ ^ (n - m) * u ^ m := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun idx _ => idx.1 - (2 * n + 1) + 2)
        (fun idx hidx => by
          have hi := (Finset.mem_filter.mp hidx).2
          rw [Finset.mem_Icc]; omega)
        (fun i₁ h₁ i₂ h₂ h => by
          have hi₁ := (Finset.mem_filter.mp h₁).2
          have hi₂ := (Finset.mem_filter.mp h₂).2
          exact Fin.ext (by omega))
        (fun m hm => by
          rw [Finset.mem_Icc] at hm
          exact ⟨⟨2 * n + 1 + (m - 2), by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩)
        (fun idx hidx => by
          have hi := (Finset.mem_filter.mp hidx).2
          set m := idx.1 - (2 * n + 1) + 2
          have hm : 2 ≤ m ∧ m ≤ n := by omega
          have hidx_eq : (⟨2 * n + 1 + (m - 2), by omega⟩ : Fin (4 * n - 1)) = idx :=
            Fin.ext (by dsimp only [m]; omega)
          dsimp only [r]; rw [dif_pos hm, hidx_eq, smul_coordRing, mul_assoc])
    have hS4 : (∑ idx : Fin (4 * n - 1),
        if 3 * n ≤ idx.1 ∧ idx.1 < 4 * n - 2 then
          c idx • (coordX f * D₀ ^ (n - (idx.1 - 3 * n + 2)) * u ^ (idx.1 - 3 * n + 2)) else 0) =
        ∑ m ∈ Finset.Ico 2 n, (algebraMap k _ (s m) * coordX f) * D₀ ^ (n - m) * u ^ m := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun idx _ => idx.1 - 3 * n + 2)
        (fun idx hidx => by
          have hi := (Finset.mem_filter.mp hidx).2
          rw [Finset.mem_Ico]; omega)
        (fun i₁ h₁ i₂ h₂ h => by
          have hi₁ := (Finset.mem_filter.mp h₁).2
          have hi₂ := (Finset.mem_filter.mp h₂).2
          exact Fin.ext (by omega))
        (fun m hm => by
          rw [Finset.mem_Ico] at hm
          exact ⟨⟨3 * n + (m - 2), by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩)
        (fun idx hidx => by
          have hi := (Finset.mem_filter.mp hidx).2
          set m := idx.1 - 3 * n + 2
          have hm : 2 ≤ m ∧ m < n := by omega
          have hidx_eq : (⟨3 * n + (m - 2), by omega⟩ : Fin (4 * n - 1)) = idx :=
            Fin.ext (by dsimp only [m]; omega)
          dsimp only [s]; rw [dif_pos hm, hidx_eq, smul_coordRing]; ring)
    have hS5 : (∑ idx : Fin (4 * n - 1),
        if 2 ≤ n ∧ 4 * n - 2 ≤ idx.1 then
          c idx • (coordX f * u ^ n - coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0) =
        (if 2 ≤ n then (algebraMap k _ (s n) * coordX f) * D₀ ^ (n - n) * u ^ n else 0) -
        (if 2 ≤ n then algebraMap k _ (s n) * (coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0) := by
      by_cases h2n : 2 ≤ n
      · rw [if_pos h2n, if_pos h2n]
        let last : Fin (4 * n - 1) := ⟨4 * n - 2, by omega⟩
        rw [Finset.sum_eq_single last]
        · have hcond : 2 ≤ n ∧ 4 * n - 2 ≤ last.1 := ⟨h2n, le_rfl⟩
          rw [if_pos hcond]
          have hsn : s n = c last := by
            dsimp only [s, last]; rw [dif_neg (by omega), dif_pos ⟨h2n, rfl⟩]
          rw [hsn, smul_coordRing, Nat.sub_self, pow_zero, mul_one]; ring
        · intro idx _ hne
          have hlt : ¬ (2 ≤ n ∧ 4 * n - 2 ≤ idx.1) := by
            intro h; apply hne; exact Fin.ext (by dsimp only [last]; omega)
          rw [if_neg hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg h2n, if_neg h2n, sub_zero]
        refine Finset.sum_eq_zero fun idx _ => ?_
        rw [if_neg (by tauto)]
    have hS45 : (∑ m ∈ Finset.Ico 2 n, (algebraMap k _ (s m) * coordX f) * D₀ ^ (n - m) * u ^ m) +
        (if 2 ≤ n then (algebraMap k _ (s n) * coordX f) * D₀ ^ (n - n) * u ^ n else 0) =
        ∑ m ∈ Finset.Icc 2 n, (algebraMap k _ (s m) * coordX f) * D₀ ^ (n - m) * u ^ m := by
      by_cases h2n : 2 ≤ n
      · rw [if_pos h2n]
        have hIcc_eq : Finset.Icc 2 n = insert n (Finset.Ico 2 n) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        have hnotmem : n ∉ Finset.Ico 2 n := by simp
        rw [hIcc_eq, Finset.sum_insert hnotmem, add_comm]
      · rw [if_neg h2n, add_zero, Finset.Ico_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]
    have hS345 : (∑ m ∈ Finset.Icc 2 n, algebraMap k _ (r m) * D₀ ^ (n - m) * u ^ m) +
        (∑ m ∈ Finset.Icc 2 n, (algebraMap k _ (s m) * coordX f) * D₀ ^ (n - m) * u ^ m) =
        ∑ m ∈ Finset.Icc 2 n, (algebraMap k _ (r m) + algebraMap k _ (s m) * coordX f) *
          D₀ ^ (n - m) * u ^ m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hS1, hS2, hS3, hS4, hS5]
    rw [← hS345, ← hS45]
    ring
  -- Step A: Show `r m = 0 ∧ s m = 0` for all `2 ≤ m ≤ n` by descending induction on `m`
  have hrs_zero : ∀ d : ℕ, ∀ m : ℕ, 2 ≤ m → m ≤ n → n - m = d → r m = 0 ∧ s m = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m hm2 hmn hdm
      -- All `j` with `m < j ≤ n` have `r j = 0 ∧ s j = 0`
      have hgt : ∀ j ∈ Finset.Icc 2 n, m < j → r j = 0 ∧ s j = 0 := by
        intro j hj hmj
        rw [Finset.mem_Icc] at hj
        exact ih (n - j) (by omega) j hj.1 hj.2 rfl
      -- Factor out `D₀ ^ (n - m)` from `hsum_eq`
      have hfact : D₀ ^ (n - m) *
          ((algebraMap k _ (r m) + algebraMap k _ (s m) * coordX f) * u ^ m +
            ((∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀ ^ m)) +
             (∑ b : Fin n, a1 b • (coordX f ^ b.1 * D₀ ^ (m - 1) * u)) +
             (∑ j ∈ Finset.Icc 2 (m - 1),
               (algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) * D₀ ^ (m - j) * u ^ j) -
             (if m = n then algebraMap k _ (s n) * (coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0))) = 0 := by
        conv_rhs => rw [← hsum_eq]
        have hIcc : (∑ j ∈ Finset.Icc 2 n,
            (algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) * D₀ ^ (n - j) * u ^ j) =
            (algebraMap k _ (r m) + algebraMap k _ (s m) * coordX f) * D₀ ^ (n - m) * u ^ m +
            ∑ j ∈ Finset.Icc 2 (m - 1),
              (algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) * D₀ ^ (n - j) * u ^ j := by
          have hsub : Finset.Icc 2 n = insert m (Finset.Icc 2 (m - 1)) ∪ Finset.Icc (m + 1) n := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
          have hdisj : Disjoint (insert m (Finset.Icc 2 (m - 1))) (Finset.Icc (m + 1) n) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_insert, Finset.mem_Icc] at hj1 hj2; omega
          have hnotmem : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
          rw [hsub, Finset.sum_union hdisj, Finset.sum_insert hnotmem]
          have hupper : ∑ j ∈ Finset.Icc (m + 1) n,
              (algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) * D₀ ^ (n - j) * u ^ j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            rcases hgt j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩) (by omega) with ⟨hrj, hsj⟩
            simp [hrj, hsj]
          rw [hupper, add_zero]
        rw [hIcc]
        have hsn_eq : (if 2 ≤ n then algebraMap k _ (s n) * (coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0) =
            D₀ ^ (n - m) * (if m = n then algebraMap k _ (s n) * (coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0) := by
          have h2n : 2 ≤ n := by omega
          rw [if_pos h2n]
          by_cases hmn' : m = n
          · subst hmn'; simp
          · rw [if_neg hmn', mul_zero]
            have hsn0 : s n = 0 := (hgt n (Finset.mem_Icc.mpr ⟨h2n, le_rfl⟩) (by omega)).2
            simp [hsn0]
        rw [hsn_eq]
        have hpow_n : D₀ ^ (n - m) * D₀ ^ m = D₀ ^ n := by rw [← pow_add]; congr 1; omega
        have hpow_n1 : D₀ ^ (n - m) * D₀ ^ (m - 1) = D₀ ^ (n - 1) := by rw [← pow_add]; congr 1; omega
        have h1 : D₀ ^ (n - m) * (∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀ ^ m)) =
            ∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀ ^ n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_coordRing, smul_coordRing, ← hpow_n]; ring
        have h2 : D₀ ^ (n - m) * (∑ b : Fin n, a1 b • (coordX f ^ b.1 * D₀ ^ (m - 1) * u)) =
            ∑ b : Fin n, a1 b • (coordX f ^ b.1 * D₀ ^ (n - 1) * u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_coordRing, smul_coordRing, ← hpow_n1]; ring
        have h3 : D₀ ^ (n - m) * (∑ j ∈ Finset.Icc 2 (m - 1),
            (algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) * D₀ ^ (m - j) * u ^ j) =
            ∑ j ∈ Finset.Icc 2 (m - 1),
              (algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) * D₀ ^ (n - j) * u ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hpowj : D₀ ^ (n - m) * D₀ ^ (m - j) = D₀ ^ (n - j) := by
            rw [← pow_add]; congr 1; omega
          calc
            D₀ ^ (n - m) * ((algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) *
                D₀ ^ (m - j) * u ^ j)
              = (algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) *
                (D₀ ^ (n - m) * D₀ ^ (m - j)) * u ^ j := by ring
            _ = _ := by rw [hpowj]
        rw [mul_add, mul_sub, mul_add, mul_add, h1, h2, h3]
        ring
      have hDpow_eq : D₀ ^ (n - m) =
          Polynomial.aeval (coordX f) ((Polynomial.X * (Polynomial.X - Polynomial.C δ)) ^ (n - m)) := by
        rw [map_pow, ← hD₀_poly]
      rw [hDpow_eq] at hfact
      have hcancel := aeval_coordX_mul_cancel f (pow_ne_zero _ hD₀_ne) hfact
      -- Check the tail lies in `tailIdeal f δ l₀ l₁ m`
      have htail :
          (∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀ ^ m)) +
          (∑ b : Fin n, a1 b • (coordX f ^ b.1 * D₀ ^ (m - 1) * u)) +
          (∑ j ∈ Finset.Icc 2 (m - 1),
            (algebraMap k _ (r j) + algebraMap k _ (s j) * coordX f) * D₀ ^ (m - j) * u ^ j) -
          (if m = n then algebraMap k _ (s n) * (coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0) ∈
          tailIdeal f δ l₀ l₁ m := by
        apply (tailIdeal f δ l₀ l₁ m).sub_mem
        · apply (tailIdeal f δ l₀ l₁ m).add_mem
          · apply (tailIdeal f δ l₀ l₁ m).add_mem
            · refine Submodule.sum_mem _ fun b _ => ?_
              have heq : a0 b • (coordX f ^ b.1 * D₀ ^ m) =
                  (algebraMap k _ (a0 b) * coordX f ^ b.1) * (D₀ ^ m * u ^ 0) := by
                rw [smul_coordRing, pow_zero, mul_one, mul_assoc]
              rw [heq]; exact mem_tailIdeal f δ l₀ l₁ m m 0 (by omega) (by omega) _
            · refine Submodule.sum_mem _ fun b _ => ?_
              have heq : a1 b • (coordX f ^ b.1 * D₀ ^ (m - 1) * u) =
                  (algebraMap k _ (a1 b) * coordX f ^ b.1) * (D₀ ^ (m - 1) * u ^ 1) := by
                rw [smul_coordRing, pow_one]; ring
              rw [heq]; exact mem_tailIdeal f δ l₀ l₁ m (m - 1) 1 (by omega) (by omega) _
          · refine Submodule.sum_mem _ fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            rw [mul_assoc]
            exact mem_tailIdeal f δ l₀ l₁ m (m - j) j (by omega) (by omega) _
        · split_ifs with hmn'
          · subst hmn'
            have heq : algebraMap k _ (s m) * (coordX f ^ 3 * D₀ ^ 2 * u ^ (m - 2)) =
                (algebraMap k _ (s m) * coordX f ^ 3) * (D₀ ^ 2 * u ^ (m - 2)) := by ring
            rw [heq]; exact mem_tailIdeal f δ l₀ l₁ m 2 (m - 2) (by omega) (by omega) _
          · exact (tailIdeal f δ l₀ l₁ m).zero_mem
      exact hkill m hm2 (r m) (s m) _ htail hcancel
  -- Step B: All `r m = 0, s m = 0` (`2 ≤ m ≤ n`), so only `a0` and `a1` remain!
  have hlow : (∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀ ^ n)) +
      (∑ b : Fin n, a1 b • (coordX f ^ b.1 * D₀ ^ (n - 1) * u)) = 0 := by
    have hIcc0 : (∑ m ∈ Finset.Icc 2 n,
        (algebraMap k _ (r m) + algebraMap k _ (s m) * coordX f) * D₀ ^ (n - m) * u ^ m) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rcases hrs_zero (n - m) m hm.1 hm.2 rfl with ⟨hrm, hsm⟩
      simp [hrm, hsm]
    have hsn0 : (if 2 ≤ n then algebraMap k _ (s n) * (coordX f ^ 3 * D₀ ^ 2 * u ^ (n - 2)) else 0) = 0 := by
      split_ifs with h2n
      · rw [(hrs_zero 0 n h2n le_rfl (Nat.sub_self n)).2, map_zero, zero_mul]
      · rfl
    rw [hIcc0, add_zero, hsn0, sub_zero] at hsum_eq
    exact hsum_eq
  -- Cancel `D₀ ^ (n - 1)`
  have hfact_low : Polynomial.aeval (coordX f) ((Polynomial.X * (Polynomial.X - Polynomial.C δ)) ^ (n - 1)) *
      ((∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀)) +
        (∑ b : Fin n, a1 b • (coordX f ^ b.1 * u))) = 0 := by
    rw [map_pow, ← hD₀_poly, ← hlow, mul_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hpow : D₀ ^ (n - 1) * D₀ = D₀ ^ n := by rw [← pow_succ]; congr 1; omega
      rw [smul_coordRing, smul_coordRing, ← hpow]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_coordRing, smul_coordRing]; ring
  have hlin := aeval_coordX_mul_cancel f (pow_ne_zero _ hD₀_ne) hfact_low
  let P0 : Polynomial k := ∑ b : Fin (n + 1), Polynomial.C (a0 b) * Polynomial.X ^ b.1
  let P1 : Polynomial k := ∑ b : Fin n, Polynomial.C (a1 b) * Polynomial.X ^ b.1
  let Dp : Polynomial k := Polynomial.X * (Polynomial.X - Polynomial.C δ)
  let Lp : Polynomial k := Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X
  have hlin_poly : Polynomial.aeval (coordX f) (P0 * Dp + P1 * Lp) +
      Polynomial.aeval (coordX f) P1 * coordY f =
      Polynomial.aeval (coordX f) (0 : Polynomial k) +
        Polynomial.aeval (coordX f) (0 : Polynomial k) * coordY f := by
    simp only [map_zero, zero_mul, add_zero]
    rw [← hlin]
    have hP0 : (∑ b : Fin (n + 1), a0 b • (coordX f ^ b.1 * D₀)) =
        Polynomial.aeval (coordX f) (P0 * Dp) := by
      rw [map_mul, ← hD₀_poly]
      dsimp [P0]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, smul_coordRing, mul_assoc]
    have hP1 : (∑ b : Fin n, a1 b • (coordX f ^ b.1 * u)) =
        Polynomial.aeval (coordX f) (P1 * Lp) + Polynomial.aeval (coordX f) P1 * coordY f := by
      have hu_eq : u = Polynomial.aeval (coordX f) Lp + coordY f := by simp [u, Lp]
      rw [map_mul, ← mul_add, ← hu_eq]
      dsimp [P1]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, smul_coordRing, mul_assoc]
    rw [map_add, hP0, hP1]; ring
  rcases aeval_coordX_add_mul_coordY_inj f hlin_poly with ⟨hre, hP1_0⟩
  rw [hP1_0, zero_mul, add_zero] at hre
  have hP0_0 : P0 = 0 := (mul_eq_zero.mp hre).resolve_right hD₀_ne
  -- Conclude `c idx = 0` for every `idx : Fin (4 * n - 1)`!
  funext idx
  by_cases h1 : idx.1 < n + 1
  · have := congrArg (fun P : Polynomial k => P.coeff idx.1) hP0_0
    rw [coeff_sum_C_mul_X_pow, dif_pos h1, Polynomial.coeff_zero] at this
    exact this
  · by_cases h2 : idx.1 < 2 * n + 1
    · have hlt : idx.1 - (n + 1) < n := by omega
      have := congrArg (fun P : Polynomial k => P.coeff (idx.1 - (n + 1))) hP1_0
      rw [coeff_sum_C_mul_X_pow, dif_pos hlt, Polynomial.coeff_zero] at this
      have hidx : (⟨n + 1 + (idx.1 - (n + 1)), by omega⟩ : Fin (4 * n - 1)) = idx :=
        Fin.ext (by dsimp only; omega)
      simpa [a1, hidx] using this
    · by_cases h3 : idx.1 < 3 * n
      · let m := idx.1 - (2 * n + 1) + 2
        have hrm := (hrs_zero (n - m) m (by omega) (by omega) rfl).1
        have hcond : 2 ≤ m ∧ m ≤ n := by omega
        dsimp only [r] at hrm
        rw [dif_pos hcond] at hrm
        have hidx : (⟨2 * n + 1 + (m - 2), by omega⟩ : Fin (4 * n - 1)) = idx :=
          Fin.ext (by dsimp only [m]; omega)
        simpa [hidx] using hrm
      · by_cases h4 : idx.1 < 4 * n - 2
        · let m := idx.1 - 3 * n + 2
          have hsm := (hrs_zero (n - m) m (by omega) (by omega) rfl).2
          have hcond : 2 ≤ m ∧ m < n := by omega
          dsimp only [s] at hsm
          rw [dif_pos hcond] at hsm
          have hidx : (⟨3 * n + (m - 2), by omega⟩ : Fin (4 * n - 1)) = idx :=
            Fin.ext (by dsimp only [m]; omega)
          simpa [hidx] using hsm
        · have h2n : 2 ≤ n := by omega
          have hsn := (hrs_zero 0 n h2n le_rfl (Nat.sub_self n)).2
          dsimp only [s] at hsn
          rw [dif_neg (by omega), dif_pos ⟨h2n, rfl⟩] at hsn
          have hidx : (⟨4 * n - 2, by omega⟩ : Fin (4 * n - 1)) = idx :=
            Fin.ext (by dsimp only; omega)
          simpa [hidx] using hsn

/-- Tail-killing lemma for Case 3 (`δ = 0, α ≠ 0`). -/
lemma tailKill_cusp (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α l₁ : k)
    (hf0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) :
    ∀ m : ℕ, 2 ≤ m → ∀ r s : k, ∀ w ∈ tailIdeal f 0 α l₁ m,
      (algebraMap k _ r + algebraMap k _ s * coordX f) *
        (algebraMap k _ α + algebraMap k _ l₁ * coordX f + coordY f) ^ m + w = 0 →
      r = 0 ∧ s = 0 := by
  intro m _ r s w hw heq
  -- Every element of `tailIdeal f 0 α l₁ m` is a multiple of `coordX f ^ 2`
  have hx2_dvd : ∃ w' : HyperellipticCoordRing f, w = coordX f ^ 2 * w' := by
    have hle : tailIdeal f 0 α l₁ m ≤ Ideal.span {coordX f ^ 2} := by
      rw [tailIdeal, Ideal.span_le]
      rintro _ ⟨p, q, hp, _, rfl⟩
      have hD : coordX f * (coordX f - algebraMap k _ (0 : k)) = coordX f ^ 2 := by simp [sq]
      rw [hD, show p = (p - 1) + 1 by omega, pow_add, pow_one, mul_comm _ (coordX f ^ 2), mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rcases Ideal.mem_span_singleton.mp (hle hw) with ⟨w', hw'⟩
    exact ⟨w', hw'⟩
  rcases hx2_dvd with ⟨w', rfl⟩
  let ev := evPoint f 0 α hf0
  have hev_u : ev (algebraMap k _ α + algebraMap k _ l₁ * coordX f + coordY f) = 2 * α := by
    simp only [ev, map_add, map_mul, AlgHom.commutes, evPoint_coordX, evPoint_coordY,
      Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero]
    ring
  have h2α : (2 : k) * α ≠ 0 := mul_ne_zero h2 hα
  have hr0 : r = 0 := by
    have h0 := congrArg ev heq
    have hevx : ev (coordX f) = 0 := evPoint_coordX f 0 α hf0
    simp only [map_add, map_mul, map_pow, map_zero, AlgHom.commutes, hevx,
      Algebra.algebraMap_self, RingHom.id_apply, hev_u] at h0
    have h1 : r * (2 * α) ^ m = 0 := by simpa using h0
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero m h2α)
  subst hr0
  have hfac : Polynomial.aeval (coordX f) (Polynomial.X : Polynomial k) *
      (algebraMap k _ s * (algebraMap k _ α + algebraMap k _ l₁ * coordX f + coordY f) ^ m +
        coordX f * w') = 0 := by
    rw [Polynomial.aeval_X, ← heq, map_zero, zero_add]; ring
  have hcancel := aeval_coordX_mul_cancel f Polynomial.X_ne_zero hfac
  have hs0 : s = 0 := by
    have h0 := congrArg ev hcancel
    have hevx : ev (coordX f) = 0 := evPoint_coordX f 0 α hf0
    simp only [map_add, map_mul, map_pow, map_zero, AlgHom.commutes, hevx,
      Algebra.algebraMap_self, RingHom.id_apply, hev_u] at h0
    have h1 : s * (2 * α) ^ m = 0 := by simpa using h0
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero m h2α)
  exact ⟨rfl, hs0⟩

/-- Tail-killing lemma for Case 2 (`δ = 1`). -/
lemma tailKill_node (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α β : k)
    (hf0 : f.eval 0 = α ^ 2) (hf1 : f.eval 1 = β ^ 2)
    (hns0 : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f))
    (hns1 : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f)) :
    ∀ m : ℕ, 2 ≤ m → ∀ r s : k, ∀ w ∈ tailIdeal f 1 α (β - α) m,
      (algebraMap k _ r + algebraMap k _ s * coordX f) *
        (algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f) ^ m + w = 0 →
      r = 0 ∧ s = 0 := by
  intro m hm2 r s w hw heq
  let D₀ := coordX f * (coordX f - algebraMap k _ (1 : k))
  let u := algebraMap k _ α + algebraMap k _ (β - α) * coordX f + coordY f
  -- Helper: any ring hom `φ` sending `D₀` to `0` vanishes on `tailIdeal`
  have hvan_of_D0 : ∀ (φ : HyperellipticCoordRing f →+* k),
      φ D₀ = 0 → φ w = 0 := by
    intro φ hφD
    have hle : tailIdeal f 1 α (β - α) m ≤ RingHom.ker φ := by
      rw [tailIdeal, Ideal.span_le]
      rintro _ ⟨p, q, hp, _, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_mul, map_pow]
      have : φ D₀ ^ p = 0 := by rw [hφD, zero_pow (by omega)]
      rw [this, zero_mul]
    exact hle hw
  -- Helper: any `φ : A →ₐ[k] TruncPoly k (m + 1)` with `φ D₀ ∈ (t)^2` and `φ u ∈ (t)` vanishes on `tailIdeal`
  have hvan_of_trunc : ∀ (φ : HyperellipticCoordRing f →ₐ[k] TruncPoly k (m + 1)),
      φ D₀ ∈ Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k (m + 1))) ^ 2 →
      φ u ∈ Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k (m + 1))) →
      φ w = 0 := by
    intro φ hφD hφu
    let tI : Ideal (TruncPoly k (m + 1)) := Ideal.span {Ideal.Quotient.mk _ Polynomial.X}
    have htI_pow : tI ^ (m + 1) = ⊥ := by
      rw [Ideal.span_singleton_pow, ← map_pow]
      have h0 : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ (m + 1)} : Set (Polynomial k)))
          (Polynomial.X ^ (m + 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, Ideal.span_singleton_eq_bot]
    have hle : tailIdeal f 1 α (β - α) m ≤ RingHom.ker φ.toRingHom := by
      rw [tailIdeal, Ideal.span_le]
      rintro _ ⟨p, q, hp, hord, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change φ (D₀ ^ p * u ^ q) = 0
      rw [map_mul, map_pow, map_pow]
      have h1 : φ D₀ ^ p ∈ tI ^ (2 * p) := by
        have hpow : (tI ^ 2) ^ p = tI ^ (2 * p) := (pow_mul tI 2 p).symm
        rw [← hpow]; exact Ideal.pow_mem_pow hφD p
      have h2' : φ u ^ q ∈ tI ^ q := Ideal.pow_mem_pow hφu q
      have h3 : φ D₀ ^ p * φ u ^ q ∈ tI ^ (2 * p + q) := by
        have hpow : tI ^ (2 * p) * tI ^ q = tI ^ (2 * p + q) := (pow_add tI (2 * p) q).symm
        rw [← hpow]; exact Ideal.mul_mem_mul h1 h2'
      have h4 : tI ^ (2 * p + q) ≤ tI ^ (m + 1) := Ideal.pow_le_pow_right hord
      exact Ideal.mem_bot.mp (htI_pow ▸ h4 h3)
    exact hle hw
  -- Step 1: Prove `r = 0`
  have hr0 : r = 0 := by
    by_cases hα : α = 0
    · subst hα
      have hf0' : f.eval 0 = 0 := by simpa using hf0
      have hns0' : ¬ ((Polynomial.X - Polynomial.C (0 : k)) ^ 2 ∣ f) := by simpa using hns0 rfl
      have hcoeff1 := shifted_coeff_one_ne_zero f 0 hf0' hns0'
      let ev := evWeierstrass f 0 hf0' hcoeff1 (m + 1)
      let U := henselU f 0 (m + 1)
      have hUspec := henselU_spec f 0 hf0' hcoeff1 (m + 1)
      have hU_lt : ∀ i < 2, U.coeff i = 0 := Polynomial.X_pow_dvd_iff.mp hUspec.1
      have hev_x : ev (coordX f) = Ideal.Quotient.mk _ U := by
        dsimp only [ev]; rw [evWeierstrass_coordX, map_zero, zero_add]
      have hev_D : ev D₀ ∈ Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k (m + 1))) ^ 2 := by
        rw [Ideal.span_singleton_pow, ← map_pow]
        dsimp only [D₀]; rw [map_mul, hev_x]
        rcases hUspec.1 with ⟨q, hq⟩
        dsimp only [U]
        rw [hq, map_mul, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hev_u : ev u = Ideal.Quotient.mk _ (Polynomial.C β * U + Polynomial.X) := by
        dsimp only [u, ev]
        rw [map_add, map_add, map_mul, map_zero, map_zero, zero_add, sub_zero, evWeierstrass_coordX,
          evWeierstrass_coordY, map_zero, zero_add, AlgHom.commutes]
        rfl
      have hev_u_mem : ev u ∈ Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k (m + 1))) := by
        rw [hev_u]
        have hdvd : Polynomial.X ∣ Polynomial.C β * U + Polynomial.X := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_add, Polynomial.coeff_C_mul, hU_lt 0 (by omega),
            mul_zero, Polynomial.coeff_X_zero, add_zero]
        rcases hdvd with ⟨q, hq⟩
        rw [hq, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hw0 : ev w = 0 := hvan_of_trunc ev hev_D hev_u_mem
      have h0 := congrArg (fun z => truncCoeff (m + 1) (ev z) ⟨m, by omega⟩) heq
      have hrhs0 : truncCoeff (m + 1) (ev 0) ⟨m, by omega⟩ = 0 := by
        rw [map_zero, map_zero]; rfl
      rw [hrhs0, map_add, map_mul, map_pow, hw0, add_zero] at h0
      have hlhs : ev (algebraMap k _ r + algebraMap k _ s * coordX f) * ev u ^ m =
          Ideal.Quotient.mk _ ((Polynomial.C r + Polynomial.C s * U) *
            (Polynomial.C β * U + Polynomial.X) ^ m) := by
        rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hev_x, hev_u]
        rfl
      rw [hlhs, truncCoeff_mk] at h0
      have hbase_lt : ∀ i < 1, (Polynomial.C β * U + Polynomial.X).coeff i = 0 := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hU_lt 0 (by omega), mul_zero,
          Polynomial.coeff_X_zero, add_zero]
      have hbase_1 : (Polynomial.C β * U + Polynomial.X).coeff 1 = 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hU_lt 1 (by omega), mul_zero,
          Polynomial.coeff_X_one, zero_add]
      have hpow := coeff_pow_shift hbase_lt m
      rw [mul_one, hbase_1, one_pow] at hpow
      have hmul := coeff_mul_shift_pow (Q := Polynomial.C r + Polynomial.C s * U) hpow.1
      rw [hmul.2, hpow.2, mul_one] at h0
      rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, hU_lt 0 (by omega),
        mul_zero, add_zero] at h0
      exact h0
    · let ev := evPoint f 0 α hf0
      have hev_D : ev D₀ = 0 := by
        simp [ev, D₀]
      have hw0 : ev w = 0 := hvan_of_D0 ev.toRingHom hev_D
      have h0 := congrArg ev heq
      have hev_u : ev u = 2 * α := by
        simp only [ev, u, map_add, map_mul, AlgHom.commutes, evPoint_coordX, evPoint_coordY,
          Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero]
        ring
      rw [map_add, map_mul, map_pow, hw0, add_zero, map_zero, map_add, map_mul, AlgHom.commutes,
        AlgHom.commutes, evPoint_coordX, hev_u] at h0
      have h1 : r * (2 * α) ^ m = 0 := by simpa using h0
      exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero m (mul_ne_zero h2 hα))
  -- Step 2: Prove `s = 0` (using `r = 0`)
  subst hr0
  have hs0 : s = 0 := by
    by_cases hβ : β = 0
    · subst hβ
      have hf1' : f.eval 1 = 0 := by simpa using hf1
      have hns1' : ¬ ((Polynomial.X - Polynomial.C (1 : k)) ^ 2 ∣ f) := by simpa using hns1 rfl
      have hcoeff1 := shifted_coeff_one_ne_zero f 1 hf1' hns1'
      let ev := evWeierstrass f 1 hf1' hcoeff1 (m + 1)
      let U := henselU f 1 (m + 1)
      have hUspec := henselU_spec f 1 hf1' hcoeff1 (m + 1)
      have hU_lt : ∀ i < 2, U.coeff i = 0 := Polynomial.X_pow_dvd_iff.mp hUspec.1
      have hev_x : ev (coordX f) = Ideal.Quotient.mk _ (1 + U) := by
        dsimp only [ev]; rw [evWeierstrass_coordX, map_one]
      have hev_x1 : ev (coordX f - algebraMap k _ (1 : k)) = Ideal.Quotient.mk _ U := by
        rw [map_sub, map_one, map_one, hev_x]
        change Ideal.Quotient.mk _ (1 + U) - Ideal.Quotient.mk _ 1 = _
        rw [← map_sub, add_sub_cancel_left]
      have hev_D : ev D₀ ∈ Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k (m + 1))) ^ 2 := by
        rw [Ideal.span_singleton_pow, ← map_pow]
        dsimp only [D₀]; rw [map_mul, hev_x1]
        rcases hUspec.1 with ⟨q, hq⟩
        dsimp only [U]
        rw [hq, map_mul, mul_comm (Ideal.Quotient.mk _ (Polynomial.X ^ 2)), ← mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      have hev_u : ev u = Ideal.Quotient.mk _ (-Polynomial.C α * U + Polynomial.X) := by
        have hu_eq : u = algebraMap k _ (-α) * (coordX f - algebraMap k _ (1 : k)) + coordY f := by
          dsimp [u]; rw [map_neg, map_sub, map_zero, zero_sub, map_one]; ring
        rw [hu_eq, map_add, map_mul, AlgHom.commutes, hev_x1]
        dsimp only [ev]; rw [evWeierstrass_coordY]
        change Ideal.Quotient.mk _ (Polynomial.C (-α)) * Ideal.Quotient.mk _ U +
          Ideal.Quotient.mk _ Polynomial.X = _
        rw [map_neg, ← map_mul, ← map_add]
      have hev_u_mem : ev u ∈ Ideal.span ({Ideal.Quotient.mk _ Polynomial.X} : Set (TruncPoly k (m + 1))) := by
        rw [hev_u]
        have hdvd : Polynomial.X ∣ -Polynomial.C α * U + Polynomial.X := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg,
            Polynomial.coeff_C_mul, hU_lt 0 (by omega), mul_zero, neg_zero,
            Polynomial.coeff_X_zero, add_zero]
        rcases hdvd with ⟨q, hq⟩
        rw [hq, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hw0 : ev w = 0 := hvan_of_trunc ev hev_D hev_u_mem
      have h0 := congrArg (fun z => truncCoeff (m + 1) (ev z) ⟨m, by omega⟩) heq
      have hrhs0 : truncCoeff (m + 1) (ev 0) ⟨m, by omega⟩ = 0 := by
        rw [map_zero, map_zero]; rfl
      rw [hrhs0, map_add, map_mul, map_pow, hw0, add_zero] at h0
      have hlhs : ev (algebraMap k _ 0 + algebraMap k _ s * coordX f) * ev u ^ m =
          Ideal.Quotient.mk _ ((Polynomial.C s * (1 + U)) *
            (-Polynomial.C α * U + Polynomial.X) ^ m) := by
        rw [map_zero, zero_add, map_mul, AlgHom.commutes, hev_x, hev_u]
        rfl
      rw [hlhs, truncCoeff_mk] at h0
      have hbase_lt : ∀ i < 1, (-Polynomial.C α * U + Polynomial.X).coeff i = 0 := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
          hU_lt 0 (by omega), mul_zero, neg_zero, Polynomial.coeff_X_zero, add_zero]
      have hbase_1 : (-Polynomial.C α * U + Polynomial.X).coeff 1 = 1 := by
        rw [Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
          hU_lt 1 (by omega), mul_zero, neg_zero, Polynomial.coeff_X_one, zero_add]
      have hpow := coeff_pow_shift hbase_lt m
      rw [mul_one, hbase_1, one_pow] at hpow
      have hmul := coeff_mul_shift_pow (Q := Polynomial.C s * (1 + U)) hpow.1
      rw [hmul.2, hpow.2, mul_one] at h0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_one_zero,
        hU_lt 0 (by omega), add_zero, mul_one] at h0
      exact h0
    · let ev := evPoint f 1 β hf1
      have hev_D : ev D₀ = 0 := by
        simp [ev, D₀]
      have hw0 : ev w = 0 := hvan_of_D0 ev.toRingHom hev_D
      have h0 := congrArg ev heq
      have hev_u : ev u = 2 * β := by
        simp only [ev, u, map_add, map_mul, AlgHom.commutes, evPoint_coordX, evPoint_coordY,
          Algebra.algebraMap_self, RingHom.id_apply, mul_one]
        ring
      rw [map_add, map_mul, map_pow, hw0, add_zero, map_zero, map_zero, zero_add, map_mul,
        AlgHom.commutes, evPoint_coordX, hev_u] at h0
      have h1 : s * (2 * β) ^ m = 0 := by simpa using h0
      exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero m (mul_ne_zero h2 hβ))
  exact ⟨rfl, hs0⟩

/-- No nonzero cubic relations in `X₀, X₁, X₂` alone! -/
lemma deg4_no_cubic_rel (f : Polynomial k) (δ l₀ l₁ : k)
    (hinj : ∀ n, 1 ≤ n → ∀ (c : Fin (4 * n - 1) → k),
      (∑ j : Fin (4 * n - 1), c j • evalMon (deg4Gens f δ l₀ l₁) (deg4Basis n j)) = 0 →
      c = 0)
    (P : MvPolynomial (Fin 3) k) (hdeg : P.totalDegree ≤ 3)
    (h0 : deg4Map f δ l₀ l₁ (embed3to4 P) = 0) :
    P = 0 := by
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ P.support
  · let n := m 0 + m 1 + m 2
    have hn_le : n ≤ 3 := by
      have hle := MvPolynomial.le_totalDegree hm
      have hsum : (m.sum fun _ e => e) = n := by
        rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => rfl),
          Fin.sum_univ_three]
      omega
    -- Lifting `m' : Fin 3 →₀ ℕ` to `Fin 4 →₀ ℕ`
    let lift3 (m' : Fin 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
      Finsupp.single 0 (m' 0) + Finsupp.single 1 (m' 1) + Finsupp.single 2 (m' 2)
    have hlift_inj : Function.Injective lift3 := by
      intro m₁ m₂ h
      ext i
      fin_cases i
      · simpa [lift3] using congrArg (fun x => x 0) h
      · simpa [lift3] using congrArg (fun x => x 1) h
      · simpa [lift3] using congrArg (fun x => x 2) h
    have hlift_wdeg : ∀ m' : Fin 3 →₀ ℕ, wdeg deg4Weights (lift3 m') = m' 0 + m' 1 + m' 2 := by
      intro m'
      simp [lift3, wdeg_add, wdeg_single, deg4Weights]
    have hembed_mon : ∀ (m' : Fin 3 →₀ ℕ) (c : k),
        embed3to4 (MvPolynomial.monomial m' c) = MvPolynomial.monomial (lift3 m') c := by
      intro m' c
      have hm'_eq : m' = Finsupp.single 0 (m' 0) + Finsupp.single 1 (m' 1) + Finsupp.single 2 (m' 2) := by
        ext i; fin_cases i <;> simp
      have hprod : MvPolynomial.monomial m' c =
          MvPolynomial.C c * MvPolynomial.X 0 ^ m' 0 * MvPolynomial.X 1 ^ m' 1 *
            MvPolynomial.X 2 ^ m' 2 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
          smul_eq_mul, mul_one, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, ← hm'_eq]
      rw [hprod]
      have hX0 : embed3to4 (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) = MvPolynomial.X 0 := by
        simp [embed3to4]
      have hX1 : embed3to4 (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) = MvPolynomial.X 1 := by
        simp [embed3to4]
      have hX2 : embed3to4 (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = MvPolynomial.X 2 := by
        simp [embed3to4]
      have hC : embed3to4 (MvPolynomial.C c : MvPolynomial (Fin 3) k) = MvPolynomial.C c := by
        rw [embed3to4, MvPolynomial.aeval_C]; rfl
      simp only [map_mul, map_pow, hX0, hX1, hX2, hC]
      simp only [lift3, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul]
    have hcoeff_n : (∑ m' ∈ P.support with m' 0 + m' 1 + m' 2 = n,
        P.coeff m' • evalMon (deg4Gens f δ l₀ l₁) (lift3 m')) = 0 := by
      have hc0 : (deg4Map f δ l₀ l₁ (embed3to4 P)).coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [deg4Map_eq] at hc0
      conv_lhs at hc0 => rw [P.as_sum, map_sum, map_sum]
      rw [Polynomial.finsetSum_coeff] at hc0
      rw [← hc0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [hembed_mon, graded_aeval_monomial, hlift_wdeg, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases h : m' 0 + m' 1 + m' 2 = n
      · simp [h]
      · have h' : n ≠ m' 0 + m' 1 + m' 2 := Ne.symm h
        simp [h, h']
    by_cases hn0 : n = 0
    · have hm0 : m = 0 := by
        dsimp only [n] at hn0
        have h0 : m 0 = 0 := by omega
        have h1 : m 1 = 0 := by omega
        have h2 : m 2 = 0 := by omega
        ext i; fin_cases i <;> simp [h0, h1, h2]
      subst hm0
      have hfilt : P.support.filter (fun m' => m' 0 + m' 1 + m' 2 = 0) = {0} := by
        ext m'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h'
          have h0 : m' 0 = 0 := by omega
          have h1 : m' 1 = 0 := by omega
          have h2 : m' 2 = 0 := by omega
          ext i; fin_cases i <;> simp [h0, h1, h2]
        · rintro rfl; exact ⟨hm, rfl⟩
      rw [hn0, hfilt, Finset.sum_singleton] at hcoeff_n
      have hlift0 : lift3 0 = 0 := by simp [lift3]
      rw [hlift0, evalMon_zero, smul_coordRing, mul_one] at hcoeff_n
      exact algebraMap_coordRing_inj f (by simpa using hcoeff_n)
    · have hn1 : 1 ≤ n := by omega
      -- Every `m' : Fin 3 →₀ ℕ` of total degree `n ≤ 3` equals `deg4Basis n (idx m')`!
      let proj (s : Fin 4 →₀ ℕ) : Fin 3 →₀ ℕ :=
        Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2)
      have hproj_lift : ∀ m', proj (lift3 m') = m' := by
        intro m'; ext i; fin_cases i <;> simp [proj, lift3]
      have hlift_proj : ∀ s, s 3 = 0 → lift3 (proj s) = s := by
        intro s hs; ext i; fin_cases i <;> simp [proj, lift3, hs]
      have hbasis_inj : Function.Injective (deg4Basis n) := by
        let invIdx (s : Fin 4 →₀ ℕ) : ℕ :=
          if s 3 = 1 then 4 * n - 2
          else if s 2 = 0 then s 1
          else if s 2 = 1 then n + 1 + s 1
          else if s 1 = 0 then 2 * n + 1 + (s 2 - 2)
          else 3 * n + (s 2 - 2)
        have hinv : ∀ idx : Fin (4 * n - 1), invIdx (deg4Basis n idx) = idx.1 := by
          intro idx
          unfold deg4Basis
          by_cases h1 : idx.1 < n + 1
          · rw [if_pos h1]; dsimp only [invIdx]; simp
          · by_cases h2 : idx.1 < 2 * n + 1
            · rw [if_neg h1, if_pos h2]; dsimp only [invIdx]; simp; omega
            · by_cases h3 : idx.1 < 3 * n
              · rw [if_neg h1, if_neg h2, if_pos h3]; dsimp only [invIdx]
                set s : Fin 4 →₀ ℕ := Finsupp.single 0 (n - (idx.1 - (2 * n + 1) + 2)) +
                    Finsupp.single 2 (idx.1 - (2 * n + 1) + 2)
                have hs3 : s 3 = 0 := by simp [s]
                have hs2 : s 2 = idx.1 - (2 * n + 1) + 2 := by simp [s]
                have hs1 : s 1 = 0 := by simp [s]
                rw [hs3, hs2, hs1]; simp only [Nat.reduceEqDiff, ↓reduceIte]; omega
              · by_cases h4 : idx.1 < 4 * n - 2
                · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; dsimp only [invIdx]
                  set s : Fin 4 →₀ ℕ := Finsupp.single 0 (n - 1 - (idx.1 - 3 * n + 2)) +
                      Finsupp.single 1 1 + Finsupp.single 2 (idx.1 - 3 * n + 2)
                  have hs3 : s 3 = 0 := by simp [s]
                  have hs2 : s 2 = idx.1 - 3 * n + 2 := by simp [s]
                  have hs1 : s 1 = 1 := by simp [s]
                  rw [hs3, hs2, hs1]; simp only [Nat.reduceEqDiff, one_ne_zero, ↓reduceIte]; omega
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; dsimp only [invIdx]
                  simp; omega
        intro i₁ i₂ h
        exact Fin.ext (by rw [← hinv i₁, ← hinv i₂, h])
      have hbasis_hit : ∀ m' : Fin 3 →₀ ℕ, m' 0 + m' 1 + m' 2 = n →
          ∃ j : Fin (4 * n - 1), deg4Basis n j = lift3 m' := by
        intro m' hm'
        have h12 : m' 1 ≤ 1 ∨ m' 2 ≤ 1 := by omega
        by_cases hc0 : m' 2 = 0
        · refine ⟨⟨m' 1, by omega⟩, ?_⟩
          ext i; unfold deg4Basis; dsimp only
          rw [if_pos (by omega)]
          fin_cases i <;> (simp [lift3, hc0]; try omega)
        · by_cases hc1 : m' 2 = 1
          · refine ⟨⟨n + 1 + m' 1, by omega⟩, ?_⟩
            ext i; unfold deg4Basis; dsimp only
            rw [if_neg (by omega), if_pos (by omega)]
            fin_cases i <;> (simp [lift3, hc1]; try omega)
          · by_cases hb0 : m' 1 = 0
            · refine ⟨⟨2 * n + 1 + (m' 2 - 2), by omega⟩, ?_⟩
              ext i; unfold deg4Basis; dsimp only
              rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              fin_cases i <;> (simp [lift3, hb0]; try omega)
            · have hb1 : m' 1 = 1 := by omega
              refine ⟨⟨3 * n + (m' 2 - 2), by omega⟩, ?_⟩
              ext i; unfold deg4Basis; dsimp only
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              fin_cases i <;> (simp [lift3, hb1]; try omega)
      let c : Fin (4 * n - 1) → k := fun j =>
        if deg4Basis n j 3 = 0 then P.coeff (proj (deg4Basis n j)) else 0
      have hc_sum : (∑ j : Fin (4 * n - 1), c j • evalMon (deg4Gens f δ l₀ l₁) (deg4Basis n j)) = 0 := by
        rw [← hcoeff_n]
        have h1 : (∑ j : Fin (4 * n - 1), c j • evalMon (deg4Gens f δ l₀ l₁) (deg4Basis n j)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * n - 1) =>
                deg4Basis n j 3 = 0 ∧ proj (deg4Basis n j) ∈ P.support),
              P.coeff (proj (deg4Basis n j)) • evalMon (deg4Gens f δ l₀ l₁) (deg4Basis n j) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [c]
          by_cases h3 : deg4Basis n j 3 = 0
          · rw [if_pos h3]
            by_cases hs : proj (deg4Basis n j) ∈ P.support
            · rw [if_pos ⟨h3, hs⟩]
            · rw [if_neg (by tauto), MvPolynomial.notMem_support_iff.mp hs, zero_smul]
          · rw [if_neg h3, if_neg (by tauto), zero_smul]
        rw [h1]
        refine Finset.sum_bij (fun j _ => proj (deg4Basis n j))
          (fun j hj => ?_)
          (fun j₁ hj₁ j₂ hj₂ heq => ?_)
          (fun m' hm' => ?_)
          (fun j hj => ?_)
        · rw [Finset.mem_filter] at hj ⊢
          refine ⟨hj.2.2, ?_⟩
          have hw := deg4Basis_wdeg n hn1 j
          rw [← hlift_proj (deg4Basis n j) hj.2.1, hlift_wdeg] at hw
          exact hw
        · rw [Finset.mem_filter] at hj₁ hj₂
          apply hbasis_inj
          rw [← hlift_proj (deg4Basis n j₁) hj₁.2.1, ← hlift_proj (deg4Basis n j₂) hj₂.2.1, heq]
        · rw [Finset.mem_filter] at hm'
          rcases hbasis_hit m' hm'.2 with ⟨j, hj⟩
          refine ⟨j, ?_, by rw [hj, hproj_lift]⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [hj]; simp [lift3]
          · rw [hj, hproj_lift]; exact hm'.1
        · rw [Finset.mem_filter] at hj
          rw [hlift_proj (deg4Basis n j) hj.2.1]
      have hc0 := hinj n hn1 c hc_sum
      rcases hbasis_hit m rfl with ⟨jm, hjm⟩
      have := congrFun hc0 jm
      dsimp only [c] at this
      have hjm3 : deg4Basis n jm 3 = 0 := by rw [hjm]; simp [lift3]
      rw [if_pos hjm3, hjm, hproj_lift] at this
      exact this
  · exact MvPolynomial.notMem_support_iff.mp hm

/-- Explicit affine chart `X₂ = 1` of `deg4Quartic` and all low-order coefficients. -/
lemma deg4Quartic_affineChart_coeffs (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    let qAff := affineChartAt001 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃)
    MvPolynomial.coeff 0 qAff = 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
    MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = -δ ∧
    MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1 ∧
    MvPolynomial.coeff (Finsupp.single 0 3) qAff = -2 * l₀ := by
  intro qAff
  have hq : qAff =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-δ) +
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (-2 * l₁) +
      MvPolynomial.monomial (Finsupp.single 0 3) (-2 * l₀) +
      MvPolynomial.monomial (Finsupp.single 1 4) (-1) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 3) (-g₃) +
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (-g₂) +
      MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 1) (-g₁) +
      MvPolynomial.monomial (Finsupp.single 0 4) (-g₀) := by
    have h0 : affineChartAt001 (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) = MvPolynomial.X 0 := by
      simp [affineChartAt001]
    have h1 : affineChartAt001 (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) = MvPolynomial.X 1 := by
      simp [affineChartAt001]
    have h2 : affineChartAt001 (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = 1 := by
      simp [affineChartAt001]
    have hC : ∀ c : k, affineChartAt001 (MvPolynomial.C c : MvPolynomial (Fin 3) k) = MvPolynomial.C c := by
      intro c; rw [affineChartAt001, MvPolynomial.aeval_C]; rfl
    have hmon : ∀ (a b : ℕ) (c : k),
        (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c :
            MvPolynomial (Fin 2) k) =
          MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
      intro a b c
      simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul]
    have hmon0 : ∀ (a : ℕ) (c : k),
        (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a) c : MvPolynomial (Fin 2) k) =
          MvPolynomial.C c * MvPolynomial.X 0 ^ a := by
      intro a c
      simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one, MvPolynomial.C_mul_monomial]
    have hmon1 : ∀ (b : ℕ) (c : k),
        (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) b) c : MvPolynomial (Fin 2) k) =
          MvPolynomial.C c * MvPolynomial.X 1 ^ b := by
      intro b c
      simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one, MvPolynomial.C_mul_monomial]
    dsimp only [qAff]
    unfold deg4Quartic
    simp only [map_sub, map_add, map_mul, map_pow, h0, h1, h2, hC, hmon, hmon0, hmon1, map_neg,
      map_one, map_ofNat]
    ring
  rw [hq]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, Finsupp.ext_iff,
    Fin.forall_fin_two, Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

end Deg4Unified

/-! ### Section 6: Final Assembly (`Case 2`, `Case 3`, and `OMA.solution`) -/

section Assembly

variable {k : Type*} [Field k]

lemma H0_node_mul (f : Polynomial k) (hf : f.natDegree ≤ 6) (α β : k) (m n : ℕ)
    (x y : HyperellipticCoordRing f) (hx : x ∈ H0_node f α β m) (hy : y ∈ H0_node f α β n) :
    x * y ∈ H0_node f α β (m + n) := by
  refine ⟨by simpa [Nat.mul_add] using degBound_mul_mem hf hx.1 hy.1, ?_, ?_⟩
  · change x * y ∈ pointIdeal f 0 (-α) ^ (m + n)
    rw [pow_add (M := Ideal (HyperellipticCoordRing f))]
    exact Ideal.mul_mem_mul hx.2.1 hy.2.1
  · change x * y ∈ pointIdeal f 1 (-β) ^ (m + n)
    rw [pow_add (M := Ideal (HyperellipticCoordRing f))]
    exact Ideal.mul_mem_mul hx.2.2 hy.2.2

lemma H0_cusp_mul (f : Polynomial k) (hf : f.natDegree ≤ 6) (α : k) (m n : ℕ)
    (x y : HyperellipticCoordRing f) (hx : x ∈ H0_cusp f α m) (hy : y ∈ H0_cusp f α n) :
    x * y ∈ H0_cusp f α (m + n) := by
  refine ⟨by simpa [Nat.mul_add] using degBound_mul_mem hf hx.1 hy.1, ?_⟩
  change x * y ∈ pointIdeal f 0 (-α) ^ (2 * (m + n))
  rw [Nat.mul_add, pow_add (M := Ideal (HyperellipticCoordRing f))]
  exact Ideal.mul_mem_mul hx.2 hy.2

lemma one_mem_H0_node (f : Polynomial k) (α β : k) :
    (1 : HyperellipticCoordRing f) ∈ H0_node f α β 0 :=
  ⟨one_mem_degBound f 0,
    by change (1 : HyperellipticCoordRing f) ∈ pointIdeal f 0 (-α) ^ 0
       rw [pow_zero (M := Ideal (HyperellipticCoordRing f)), Ideal.one_eq_top]; trivial,
    by change (1 : HyperellipticCoordRing f) ∈ pointIdeal f 1 (-β) ^ 0
       rw [pow_zero (M := Ideal (HyperellipticCoordRing f)), Ideal.one_eq_top]; trivial⟩

lemma one_mem_H0_cusp (f : Polynomial k) (α : k) :
    (1 : HyperellipticCoordRing f) ∈ H0_cusp f α 0 :=
  ⟨one_mem_degBound f 0,
    by change (1 : HyperellipticCoordRing f) ∈ pointIdeal f 0 (-α) ^ 0
       rw [pow_zero (M := Ideal (HyperellipticCoordRing f)), Ideal.one_eq_top]; trivial⟩

/-- Complete proof of Case 2 (`D = K + p + q`, nodal quartic). -/
theorem case2_main (f : Polynomial k) (h2 : (2 : k) ≠ 0) (hmon : f.Monic) (hdeg : f.natDegree = 6)
    (α β : k) (hf0 : f.eval 0 = α ^ 2) (hf1 : f.eval 1 = β ^ 2)
    (hns0 : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f))
    (hns1 : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f)) :
    ∃ g₀ g₁ g₂ g₃ : k,
      let l₀ : k := α
      let l₁ : k := β - α
      let Q := deg4Quartic (1 : k) l₀ l₁ g₀ g₁ g₂ g₃
      RingHom.ker (deg4Map f 1 l₀ l₁).toRingHom = deg4Ideal 1 l₀ l₁ g₀ g₁ g₂ g₃ ∧
      Set.range (deg4Map f 1 l₀ l₁) = gradedSectionCarrier f (H0_node f α β) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_node f α β n)) ∧
      (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
        deg4Map f 1 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
      ((MvPolynomial.X 1 - MvPolynomial.X 0) * deg4Rel1 -
          MvPolynomial.X 0 * deg4Rel2 1 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
      deg4Map f 1 l₀ l₁ (embed3to4 Q) = 0 ∧
      (let qAff := affineChartAt001 Q;
        MvPolynomial.coeff 0 qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = -1 ∧
        MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1) := by
  rcases exists_quartic_of_dvd f hmon hdeg 1 α (β - α) (dvd_node f α β hf0 hf1) with
    ⟨g₀, g₁, g₂, g₃, hf⟩
  refine ⟨g₀, g₁, g₂, g₃, ?_⟩
  dsimp only
  have hker := deg4Ideal_le_ker f 1 α (β - α) g₀ g₁ g₂ g₃ hf
  have hinj_raw := deg4_evalBasis_injective f 1 α (β - α)
    (tailKill_node f h2 α β hf0 hf1 hns0 hns1)
  have hbij : ∀ n (hn : 1 ≤ n),
      Function.Bijective
        (evalBasisMap (H := H0_node f α β) (one_mem_H0_node f α β)
          (H0_node_mul f (by omega) α β) (deg4Gens_mem_H0_node f α β g₀ g₁ g₂ g₃ hf)
          n (deg4Basis n) (deg4Basis_wdeg n hn)) := by
    intro n hn
    let _ : Module.Finite k (H0_node f α β n) := finite_of_le_degBound f n hn inf_le_left
    apply bijective_of_injective_of_finrank_le
    · intro c₁ c₂ heq
      have hdiff : evalBasisMap (H := H0_node f α β) (one_mem_H0_node f α β)
          (H0_node_mul f (by omega) α β) (deg4Gens_mem_H0_node f α β g₀ g₁ g₂ g₃ hf)
          n (deg4Basis n) (deg4Basis_wdeg n hn) (c₁ - c₂) = 0 := by
        rw [map_sub, heq, sub_self]
      have h0 : (∑ j : Fin (4 * n - 1),
          (c₁ - c₂) j • evalMon (deg4Gens f 1 α (β - α)) (deg4Basis n j)) = 0 :=
        congrArg Subtype.val hdiff
      exact sub_eq_zero.mp (hinj_raw n hn (c₁ - c₂) h0)
    · exact finrank_H0_node_le f h2 α β hf0 hf1 hns0 hns1 n hn
  have hpres := graded_presentation deg4Weights
    (fun i => by fin_cases i <;> simp [deg4Weights])
    (deg4Gens f 1 α (β - α)) (H0_node f α β)
    (one_mem_H0_node f α β)
    (H0_node_mul f (by omega) α β)
    (deg4Gens_mem_H0_node f α β g₀ g₁ g₂ g₃ hf)
    (fun g hg => (degBound_zero_iff f g).mp hg.1)
    (deg4Ideal 1 α (β - α) g₀ g₁ g₂ g₃)
    (by rw [← deg4Map_eq]; exact hker)
    deg4Basis deg4Basis_wdeg (deg4_reduce 1 α (β - α) g₀ g₁ g₂ g₃) hbij
  rw [← deg4Map_eq] at hpres
  have helim : (MvPolynomial.X 1 - MvPolynomial.X 0) * deg4Rel1 -
      MvPolynomial.X 0 * deg4Rel2 1 α (β - α) g₀ g₁ g₂ g₃ =
      -embed3to4 (deg4Quartic 1 α (β - α) g₀ g₁ g₂ g₃) := by
    simpa using deg4_elim (1 : k) α (β - α) g₀ g₁ g₂ g₃
  have hQ0 : deg4Map f 1 α (β - α) (embed3to4 (deg4Quartic 1 α (β - α) g₀ g₁ g₂ g₃)) = 0 := by
    have hmem : -embed3to4 (deg4Quartic 1 α (β - α) g₀ g₁ g₂ g₃) ∈
        deg4Ideal 1 α (β - α) g₀ g₁ g₂ g₃ := by
      rw [← helim]
      exact (deg4Ideal 1 α (β - α) g₀ g₁ g₂ g₃).sub_mem
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    have h0 := hker hmem
    rw [RingHom.mem_ker] at h0
    change deg4Map f 1 α (β - α) (-embed3to4 _) = 0 at h0
    rw [map_neg, neg_eq_zero] at h0
    exact h0
  have haff := deg4Quartic_affineChart_coeffs (1 : k) α (β - α) g₀ g₁ g₂ g₃
  refine ⟨hpres.1, hpres.2.1, hpres.2.2,
    deg4_no_cubic_rel f 1 α (β - α) hinj_raw, helim, hQ0,
    haff.1, haff.2.1, haff.2.2.1, haff.2.2.2.1, haff.2.2.2.2.1, haff.2.2.2.2.2.1⟩

/-- Complete proof of Case 3 (`D = K + 2p`, cuspidal quartic). -/
theorem case3_main (f : Polynomial k) (h2 : (2 : k) ≠ 0) (hmon : f.Monic) (hdeg : f.natDegree = 6)
    (α : k) (hf0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) :
    ∃ g₀ g₁ g₂ g₃ : k,
      let l₀ : k := α
      let l₁ : k := f.coeff 1 / (2 * α)
      let Q := deg4Quartic (0 : k) l₀ l₁ g₀ g₁ g₂ g₃
      RingHom.ker (deg4Map f 0 l₀ l₁).toRingHom = deg4Ideal 0 l₀ l₁ g₀ g₁ g₂ g₃ ∧
      Set.range (deg4Map f 0 l₀ l₁) = gradedSectionCarrier f (H0_cusp f α) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_cusp f α n)) ∧
      (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
        deg4Map f 0 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
      (MvPolynomial.X 1 * deg4Rel1 -
          MvPolynomial.X 0 * deg4Rel2 0 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
      deg4Map f 0 l₀ l₁ (embed3to4 Q) = 0 ∧
      (let qAff := affineChartAt001 Q;
        MvPolynomial.coeff 0 qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1 ∧
        MvPolynomial.coeff (Finsupp.single 0 3) qAff = -2 * α) := by
  let l₁ : k := f.coeff 1 / (2 * α)
  rcases exists_quartic_of_dvd f hmon hdeg 0 α l₁ (dvd_cusp f h2 α hf0 hα) with
    ⟨g₀, g₁, g₂, g₃, hf⟩
  refine ⟨g₀, g₁, g₂, g₃, ?_⟩
  dsimp only
  have hker := deg4Ideal_le_ker f 0 α l₁ g₀ g₁ g₂ g₃ hf
  have hinj_raw := deg4_evalBasis_injective f 0 α l₁
    (tailKill_cusp f h2 α l₁ hf0 hα)
  have hbij : ∀ n (hn : 1 ≤ n),
      Function.Bijective
        (evalBasisMap (H := H0_cusp f α) (one_mem_H0_cusp f α)
          (H0_cusp_mul f (by omega) α) (deg4Gens_mem_H0_cusp f h2 α l₁ g₀ g₁ g₂ g₃ hα hf)
          n (deg4Basis n) (deg4Basis_wdeg n hn)) := by
    intro n hn
    let _ : Module.Finite k (H0_cusp f α n) := finite_of_le_degBound f n hn inf_le_left
    apply bijective_of_injective_of_finrank_le
    · intro c₁ c₂ heq
      have hdiff : evalBasisMap (H := H0_cusp f α) (one_mem_H0_cusp f α)
          (H0_cusp_mul f (by omega) α) (deg4Gens_mem_H0_cusp f h2 α l₁ g₀ g₁ g₂ g₃ hα hf)
          n (deg4Basis n) (deg4Basis_wdeg n hn) (c₁ - c₂) = 0 := by
        rw [map_sub, heq, sub_self]
      have h0 : (∑ j : Fin (4 * n - 1),
          (c₁ - c₂) j • evalMon (deg4Gens f 0 α l₁) (deg4Basis n j)) = 0 :=
        congrArg Subtype.val hdiff
      exact sub_eq_zero.mp (hinj_raw n hn (c₁ - c₂) h0)
    · exact finrank_H0_cusp_le f h2 α hf0 hα n hn
  have hpres := graded_presentation deg4Weights
    (fun i => by fin_cases i <;> simp [deg4Weights])
    (deg4Gens f 0 α l₁) (H0_cusp f α)
    (one_mem_H0_cusp f α)
    (H0_cusp_mul f (by omega) α)
    (deg4Gens_mem_H0_cusp f h2 α l₁ g₀ g₁ g₂ g₃ hα hf)
    (fun g hg => (degBound_zero_iff f g).mp hg.1)
    (deg4Ideal 0 α l₁ g₀ g₁ g₂ g₃)
    (by rw [← deg4Map_eq]; exact hker)
    deg4Basis deg4Basis_wdeg (deg4_reduce 0 α l₁ g₀ g₁ g₂ g₃) hbij
  rw [← deg4Map_eq] at hpres
  have helim : MvPolynomial.X 1 * deg4Rel1 -
      MvPolynomial.X 0 * deg4Rel2 0 α l₁ g₀ g₁ g₂ g₃ =
      -embed3to4 (deg4Quartic 0 α l₁ g₀ g₁ g₂ g₃) := by
    simpa using deg4_elim (0 : k) α l₁ g₀ g₁ g₂ g₃
  have hQ0 : deg4Map f 0 α l₁ (embed3to4 (deg4Quartic 0 α l₁ g₀ g₁ g₂ g₃)) = 0 := by
    have hmem : -embed3to4 (deg4Quartic 0 α l₁ g₀ g₁ g₂ g₃) ∈
        deg4Ideal 0 α l₁ g₀ g₁ g₂ g₃ := by
      rw [← helim]
      exact (deg4Ideal 0 α l₁ g₀ g₁ g₂ g₃).sub_mem
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    have h0 := hker hmem
    rw [RingHom.mem_ker] at h0
    change deg4Map f 0 α l₁ (-embed3to4 _) = 0 at h0
    rw [map_neg, neg_eq_zero] at h0
    exact h0
  have haff := deg4Quartic_affineChart_coeffs (0 : k) α l₁ g₀ g₁ g₂ g₃
  refine ⟨hpres.1, hpres.2.1, hpres.2.2,
    deg4_no_cubic_rel f 0 α l₁ hinj_raw, helim, hQ0,
    haff.1, haff.2.1, haff.2.2.1, haff.2.2.2.1, by simpa using haff.2.2.2.2.1,
    haff.2.2.2.2.2.1, haff.2.2.2.2.2.2⟩

/-- Main theorem combining Cases 1, 2, and 3. -/
theorem solution : type_of% @OMA.S_mo_206473.main := by
  intro k _ h2 f hmon hdeg
  exact ⟨case1_main f hmon hdeg, case2_main f h2 hmon hdeg, case3_main f h2 hmon hdeg⟩

end Assembly

end OMA.P_mo_206473

end

theorem OMA.solution : type_of% @OMA.S_mo_206473.main := OMA.P_mo_206473.solution
