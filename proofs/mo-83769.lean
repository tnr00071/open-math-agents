import OMAStatements.S_mo_83769

open OMA.S_mo_83769

namespace OMA.P_mo_83769

universe u

section Helpers

variable {K : Type u} [Field K]

/-- Positive-integer power in an arbitrary semigroup. -/
def powPos {α : Type*} [Semigroup α] (x : α) : ℕ+ → α :=
  fun n => Nat.rec x (fun _ acc => acc * x) (n.val - 1)

theorem powPos_one {α : Type*} [Semigroup α] (x : α) : powPos x 1 = x := rfl

theorem powPos_succ {α : Type*} [Semigroup α] (x : α) (n : ℕ+) :
    powPos x (n + 1) = powPos x n * x := by
  unfold powPos
  have h : (n + 1 : ℕ+).val - 1 = (n.val - 1) + 1 := by
    have hn : 1 ≤ n.val := n.2
    change n.val + 1 - 1 = n.val - 1 + 1
    omega
  rw [h]

theorem map_powPos {α β : Type*} [Semigroup α] [Semigroup β]
    (f : α →ₙ* β) (x : α) (n : ℕ+) :
    f (powPos x n) = powPos (f x) n := by
  induction n using PNat.recOn with
  | one => rw [powPos_one, powPos_one]
  | succ k ih => rw [powPos_succ, powPos_succ, map_mul, ih]

theorem powPos_eq_pow {α : Type*} [Monoid α] (x : α) (n : ℕ+) :
    powPos x n = x ^ (n : ℕ) := by
  induction n using PNat.recOn with
  | one => rw [powPos_one]; exact (pow_one x).symm
  | succ k ih =>
    rw [powPos_succ, ih]
    change x ^ (k : ℕ) * x = x ^ ((k : ℕ) + 1)
    rw [pow_succ]

theorem positive_eq_powPos (n : Positive) :
    n = powPos (Multiplicative.ofAdd (1 : ℕ+)) n.toAdd := by
  induction hn : n.toAdd using PNat.recOn generalizing n with
  | one =>
    rw [powPos_one]
    exact Multiplicative.toAdd.injective hn
  | succ k ih =>
    have h1 : n = Multiplicative.ofAdd k * Multiplicative.ofAdd 1 := by
      apply Multiplicative.toAdd.injective
      simp [hn]
    rw [powPos_succ, ← ih (Multiplicative.ofAdd k) rfl]
    exact h1

/-- Evaluation of `MvPolynomial.bind₁`. -/
theorem eval_bind₁ {σ τ : Type*} (f : σ → MvPolynomial τ K) (x : τ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

theorem isPolyCoord_comp {n m : ℕ} {S : Set (Fin n → K)} {f : S → Fin m → K}
    (hf : ∀ j, ∃ p : MvPolynomial (Fin n) K, ∀ x : S, MvPolynomial.eval x.val p = f x j)
    (q : MvPolynomial (Fin m) K) :
    ∃ r : MvPolynomial (Fin n) K, ∀ x : S, MvPolynomial.eval x.val r = MvPolynomial.eval (f x) q := by
  choose p hp using hf
  refine ⟨MvPolynomial.bind₁ p q, fun x => ?_⟩
  have hfun : (fun j => MvPolynomial.eval x.val (p j)) = f x := funext (fun j => hp j x)
  rw [eval_bind₁, hfun]

theorem isRegular_comp {X Y Z : AffineSet K} {f : X.points → Y.points} {g : Y.points → Z.points}
    (hf : X.IsRegular Y f) (hg : Y.IsRegular Z g) :
    X.IsRegular Z (g ∘ f) := by
  intro k
  rcases hg k with ⟨q, hq⟩
  rcases isPolyCoord_comp hf q with ⟨r, hr⟩
  exact ⟨r, fun x => (hr x).trans (hq (f x))⟩

/-- A `K`-linear map `(Fin n → K) →ₗ[K] K` is polynomial. -/
theorem linearMap_eval_poly {n : ℕ} (L : (Fin n → K) →ₗ[K] K) :
    ∃ p : MvPolynomial (Fin n) K, ∀ x : Fin n → K, MvPolynomial.eval x p = L x := by
  refine ⟨∑ i : Fin n, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i, fun x => ?_⟩
  rw [map_sum]
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

/-- Left multiplication by a fixed element in an affine semigroup is regular. -/
theorem regular_mul_left (S : AffineSemigroup K) (a : S.space.points) :
    S.space.IsRegular S.space (fun x => a * x) := by
  intro j
  rcases S.regularMul j with ⟨p, hp⟩
  let sub : Fin S.space.dim ⊕ Fin S.space.dim → MvPolynomial (Fin S.space.dim) K :=
    Sum.elim (fun i => MvPolynomial.C (a.val i)) MvPolynomial.X
  refine ⟨MvPolynomial.bind₁ sub p, fun x => ?_⟩
  have hfun : (fun i => MvPolynomial.eval x.val (sub i)) = Sum.elim a.val x.val := by
    ext (i | i) <;> simp [sub]
  rw [eval_bind₁, hfun, hp a x]

/-- Right multiplication by a fixed element in an affine semigroup is regular. -/
theorem regular_mul_right (S : AffineSemigroup K) (b : S.space.points) :
    S.space.IsRegular S.space (fun x => x * b) := by
  intro j
  rcases S.regularMul j with ⟨p, hp⟩
  let sub : Fin S.space.dim ⊕ Fin S.space.dim → MvPolynomial (Fin S.space.dim) K :=
    Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (b.val i))
  refine ⟨MvPolynomial.bind₁ sub p, fun x => ?_⟩
  have hfun : (fun i => MvPolynomial.eval x.val (sub i)) = Sum.elim x.val b.val := by
    ext (i | i) <;> simp [sub]
  rw [eval_bind₁, hfun, hp x b]

/-- An algebraically closed field is infinite. -/
theorem infinite_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K] : Infinite K := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have hfin : Fintype K := Fintype.ofFinite K
  let p : Polynomial K := 1 + ∏ a : K, (Polynomial.X - Polynomial.C a)
  have hdeg : p.degree ≠ 0 := by
    have hprod : (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card K := by
      rw [Polynomial.natDegree_prod_of_monic]
      · simp
      · intro a _
        exact Polynomial.monic_X_sub_C a
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    have hnd : p.natDegree = Fintype.card K := by
      change (1 + ∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card K
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hprod
      · rw [Polynomial.natDegree_one, hprod]
        exact hpos
    intro h0
    have hnd0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  rcases IsAlgClosed.exists_root p hdeg with ⟨r, hr⟩
  have hprod0 : Polynomial.eval r (∏ a : K, (Polynomial.X - Polynomial.C a)) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have h1 : (1 : K) = 0 := by
    have := hr
    change Polynomial.eval r (1 + ∏ a : K, (Polynomial.X - Polynomial.C a)) = 0 at this
    rw [Polynomial.eval_add, Polynomial.eval_one, hprod0, add_zero] at this
    exact this
  exact one_ne_zero h1

/-- Lagrange basis polynomial at `c k` over `Fin (M + 1)`. -/
noncomputable def lagrangePoly {σ : Type*} (c : ℕ ↪ K) (M : ℕ) (k : Fin (M + 1))
    (Xvar : MvPolynomial σ K) : MvPolynomial σ K :=
  ∏ j ∈ Finset.univ.erase k,
    MvPolynomial.C (c k.val - c j.val)⁻¹ * (Xvar - MvPolynomial.C (c j.val))

theorem eval_lagrangePoly {σ : Type*} (c : ℕ ↪ K) (M : ℕ) (k i : Fin (M + 1))
    (Xvar : MvPolynomial σ K) (x : σ → K) (hx : MvPolynomial.eval x Xvar = c i.val) :
    MvPolynomial.eval x (lagrangePoly c M k Xvar) = if i = k then 1 else 0 := by
  unfold lagrangePoly
  rw [map_prod]
  split_ifs with hik
  · subst hik
    apply Finset.prod_eq_one
    intro j hj
    have hne : c i.val - c j.val ≠ 0 :=
      sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (c.injective h)).symm)
    simp [hx, inv_mul_cancel₀ hne]
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
    simp [hx]

/-- Construct a `Module.Basis (Fin (finrank K V)) K V` from an explicit `Module.Finite K V` proof. -/
noncomputable def finBasisOfFinite {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] : Module.Basis (Fin (Module.finrank K V)) K V :=
  Module.finBasis K V

end Helpers

section GroupHelpers

variable {K : Type u} [Field K]

/-- Non-typeclass wrapper for a compatible algebraic group structure on `S`, preventing
instance diamonds with `S.semigroup`. -/
structure AlgGroupData (S : AffineSemigroup K) where
  one : S.space.points
  inv : S.space.points → S.space.points
  one_mul : ∀ x, one * x = x
  mul_one : ∀ x, x * one = x
  inv_mul : ∀ x, inv x * x = one
  mul_inv : ∀ x, x * inv x = one
  inv_reg : S.space.IsRegular S.space inv

theorem algGroupData_isAlgebraicGroup {S : AffineSemigroup K} (d : AlgGroupData S) :
    S.IsAlgebraicGroup := by
  let grp : Group S.space.points :=
    { mul := (· * ·)
      mul_assoc := mul_assoc
      one := d.one
      one_mul := d.one_mul
      mul_one := d.mul_one
      inv := d.inv
      inv_mul_cancel := d.inv_mul }
  exact ⟨grp, fun _ _ => rfl, d.inv_reg⟩

theorem alg_mul_cancel_left {S : AffineSemigroup K} (d : AlgGroupData S)
    {a b c : S.space.points} (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun z => d.inv a * z) h
  rw [← mul_assoc, ← mul_assoc, d.inv_mul, d.one_mul, d.one_mul] at h1
  exact h1

theorem alg_mul_cancel_right {S : AffineSemigroup K} (d : AlgGroupData S)
    {a b c : S.space.points} (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun z => z * d.inv c) h
  rw [mul_assoc, mul_assoc, d.mul_inv, d.mul_one, d.mul_one] at h1
  exact h1

/-- Explicit natural-number power using `S.semigroup`'s multiplication and `d.one`. -/
def gpow {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) :
    ℕ → S.space.points
  | 0 => d.one
  | n + 1 => gpow d x n * x

theorem gpow_zero {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) :
    gpow d x 0 = d.one := rfl

theorem gpow_succ {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) (n : ℕ) :
    gpow d x (n + 1) = gpow d x n * x := rfl

theorem gpow_one {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) :
    gpow d x 1 = x :=
  d.one_mul x

theorem gpow_add {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) (m n : ℕ) :
    gpow d x (m + n) = gpow d x m * gpow d x n := by
  induction n with
  | zero => rw [add_zero, gpow_zero, d.mul_one]
  | succ k ih => rw [← add_assoc, gpow_succ, gpow_succ, ih, mul_assoc]

theorem gpow_comm_inv {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) (n : ℕ) :
    d.inv x * gpow d x n = gpow d x n * d.inv x := by
  induction n with
  | zero => rw [gpow_zero, d.mul_one, d.one_mul]
  | succ k ih =>
    calc d.inv x * (gpow d x k * x)
        = (d.inv x * gpow d x k) * x := (mul_assoc _ _ _).symm
      _ = (gpow d x k * d.inv x) * x := by rw [ih]
      _ = gpow d x k * (d.inv x * x) := mul_assoc _ _ _
      _ = gpow d x k := by rw [d.inv_mul, d.mul_one]
      _ = gpow d x k * (x * d.inv x) := by rw [d.mul_inv, d.mul_one]
      _ = (gpow d x k * x) * d.inv x := (mul_assoc _ _ _).symm

theorem gpow_inv_mul_gpow {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) (n : ℕ) :
    gpow d (d.inv x) n * gpow d x n = d.one := by
  induction n with
  | zero => rw [gpow_zero, gpow_zero, d.one_mul]
  | succ k ih =>
    calc (gpow d (d.inv x) k * d.inv x) * (gpow d x k * x)
        = gpow d (d.inv x) k * (d.inv x * gpow d x k) * x := by
            rw [mul_assoc, ← mul_assoc (d.inv x), ← mul_assoc]
      _ = gpow d (d.inv x) k * (gpow d x k * d.inv x) * x := by rw [gpow_comm_inv d]
      _ = (gpow d (d.inv x) k * gpow d x k) * (d.inv x * x) := by
            rw [mul_assoc, mul_assoc, ← mul_assoc (gpow d (d.inv x) k)]
      _ = d.one * d.one := by rw [ih, d.inv_mul]
      _ = d.one := d.one_mul d.one

/-- Explicit integer power using `gpow` and `d.inv`. -/
def gzpow {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) :
    ℤ → S.space.points
  | Int.ofNat n => gpow d x n
  | Int.negSucc n => gpow d (d.inv x) (n + 1)

theorem gzpow_ofNat {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) (n : ℕ) :
    gzpow d x (n : ℤ) = gpow d x n := rfl

theorem gzpow_one {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) :
    gzpow d x 1 = x :=
  gpow_one d x

theorem gzpow_add {S : AffineSemigroup K} (d : AlgGroupData S) (x : S.space.points) (m n : ℤ) :
    gzpow d x (m + n) = gzpow d x m * gzpow d x n := by
  have hinv_comm : ∀ a b : ℕ, gpow d x a * gpow d (d.inv x) b = gpow d (d.inv x) b * gpow d x a := by
    intro a b
    induction b with
    | zero => rw [gpow_zero, d.mul_one, d.one_mul]
    | succ k ih =>
      calc gpow d x a * (gpow d (d.inv x) k * d.inv x)
          = (gpow d x a * gpow d (d.inv x) k) * d.inv x := (mul_assoc _ _ _).symm
        _ = (gpow d (d.inv x) k * gpow d x a) * d.inv x := by rw [ih]
        _ = gpow d (d.inv x) k * (gpow d x a * d.inv x) := mul_assoc _ _ _
        _ = gpow d (d.inv x) k * (d.inv x * gpow d x a) := by rw [gpow_comm_inv d]
        _ = (gpow d (d.inv x) k * d.inv x) * gpow d x a := (mul_assoc _ _ _).symm
  have hcancel_nat_neg : ∀ a b : ℕ,
      gzpow d x ((a : ℤ) - (b : ℤ)) = gpow d x a * gpow d (d.inv x) b := by
    intro a b
    by_cases h : b ≤ a
    · rcases Nat.exists_eq_add_of_le h with ⟨k, rfl⟩
      have hsub : ((b + k : ℕ) : ℤ) - (b : ℤ) = (k : ℤ) := by omega
      rw [hsub, gzpow_ofNat, add_comm b k, gpow_add d, mul_assoc,
        hinv_comm b b, gpow_inv_mul_gpow d, d.mul_one]
    · have hlt : a < b := Nat.lt_of_not_le h
      rcases Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt) with ⟨k, hk⟩
      have hsub : (a : ℤ) - (b : ℤ) = Int.negSucc k := by omega
      rw [hsub]
      change gpow d (d.inv x) (k + 1) = gpow d x a * gpow d (d.inv x) b
      have hb : b = a + (k + 1) := by omega
      rw [hb, gpow_add d (d.inv x) a (k + 1), ← mul_assoc, hinv_comm a a,
        gpow_inv_mul_gpow d, d.one_mul]
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b => exact gpow_add d x a b
    | negSucc b =>
      have h : Int.ofNat a + Int.negSucc b = (a : ℤ) - ((b + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]
      exact hcancel_nat_neg a (b + 1)
  | negSucc a =>
    cases n with
    | ofNat b =>
      have h : Int.negSucc a + Int.ofNat b = (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, hcancel_nat_neg b (a + 1), hinv_comm]
      rfl
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h]
      change gpow d (d.inv x) (a + b + 1 + 1) = gpow d (d.inv x) (a + 1) * gpow d (d.inv x) (b + 1)
      have heq : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [heq]
      exact gpow_add d (d.inv x) (a + 1) (b + 1)

/-- Any `MulHom` between algebraic groups preserves `one`. -/
theorem mulHom_group_one {S T : AffineSemigroup K}
    (dS : AlgGroupData S) (dT : AlgGroupData T)
    (f : S.space.points →ₙ* T.space.points) :
    f dS.one = dT.one := by
  apply alg_mul_cancel_left dT (a := f dS.one)
  rw [← map_mul, dS.one_mul, dT.mul_one]

/-- Two `MulHom`s from `Multiplicative ℤ` into an algebraic group that agree on `ofAdd 1`
are equal everywhere. -/
theorem intMulHom_eq_of_eq_one {T : AffineSemigroup K}
    (dT : AlgGroupData T)
    (f₁ f₂ : Multiplicative ℤ →ₙ* T.space.points)
    (h1 : f₁ (Multiplicative.ofAdd 1) = f₂ (Multiplicative.ofAdd 1)) :
    ∀ z : Multiplicative ℤ, f₁ z = f₂ z := by
  have h0 : f₁ (Multiplicative.ofAdd 0) = dT.one := by
    apply alg_mul_cancel_left dT (a := f₁ (Multiplicative.ofAdd 0))
    rw [← map_mul, ← ofAdd_add, add_zero, dT.mul_one]
  have h0' : f₂ (Multiplicative.ofAdd 0) = dT.one := by
    apply alg_mul_cancel_left dT (a := f₂ (Multiplicative.ofAdd 0))
    rw [← map_mul, ← ofAdd_add, add_zero, dT.mul_one]
  have hnat : ∀ n : ℕ, f₁ (Multiplicative.ofAdd (n : ℤ)) = f₂ (Multiplicative.ofAdd (n : ℤ)) := by
    intro n
    induction n with
    | zero => exact h0.trans h0'.symm
    | succ k ih =>
      have hk : Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ) =
          Multiplicative.ofAdd (k : ℤ) * Multiplicative.ofAdd (1 : ℤ) := by
        rw [← ofAdd_add]; push_cast; rfl
      rw [hk, map_mul, map_mul, ih, h1]
  have hneg : ∀ z : ℤ, f₁ (Multiplicative.ofAdd (-z)) = dT.inv (f₁ (Multiplicative.ofAdd z)) := by
    intro z
    apply alg_mul_cancel_left dT (a := f₁ (Multiplicative.ofAdd z))
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, h0, dT.mul_inv]
  have hneg' : ∀ z : ℤ, f₂ (Multiplicative.ofAdd (-z)) = dT.inv (f₂ (Multiplicative.ofAdd z)) := by
    intro z
    apply alg_mul_cancel_left dT (a := f₂ (Multiplicative.ofAdd z))
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, h0', dT.mul_inv]
  intro z
  rcases Int.eq_nat_or_neg z.toAdd with ⟨n, hn | hn⟩
  · have hz : z = Multiplicative.ofAdd (n : ℤ) := Multiplicative.toAdd.injective hn
    rw [hz]
    exact hnat n
  · have hz : z = Multiplicative.ofAdd (-(n : ℤ)) := Multiplicative.toAdd.injective hn
    rw [hz, hneg, hneg', hnat n]

end GroupHelpers

section ZariskiClosure

variable {K : Type u} [Field K]

/-- Point set of the Zariski closure of `E` inside `G`. -/
def zariskiClosurePts (G : AffineSemigroup K) (E : Set G.space.points) :
    Set (Fin G.space.dim → K) :=
  { x | ∃ _ : x ∈ G.space.points,
      ∀ p : MvPolynomial (Fin G.space.dim) K,
        (∀ e ∈ E, MvPolynomial.eval e.val p = 0) → MvPolynomial.eval x p = 0 }

theorem zariskiClosurePts_closed (G : AffineSemigroup K) (E : Set G.space.points) :
    ∃ equations : Set (MvPolynomial (Fin G.space.dim) K),
      zariskiClosurePts G E = { x | ∀ p ∈ equations, MvPolynomial.eval x p = 0 } := by
  rcases G.space.closed with ⟨eqG, heqG⟩
  refine ⟨eqG ∪ { p | ∀ e ∈ E, MvPolynomial.eval e.val p = 0 }, ?_⟩
  ext x
  simp only [zariskiClosurePts, Set.mem_ofPred_eq, Set.mem_union, heqG]
  constructor
  · rintro ⟨hxG, hxI⟩ p (hpG | hpI)
    · exact hxG p hpG
    · exact hxI p hpI
  · intro hx
    exact ⟨fun p hp => hx p (Or.inl hp), fun p hp => hx p (Or.inr hp)⟩

theorem zariskiClosurePts_mul (G : AffineSemigroup K) (E : Set G.space.points)
    (hE_mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E)
    {x y : G.space.points} (hx : x.val ∈ zariskiClosurePts G E)
    (hy : y.val ∈ zariskiClosurePts G E) :
    (x * y).val ∈ zariskiClosurePts G E := by
  have h_emul : ∀ e ∈ E, ∀ h : G.space.points, h.val ∈ zariskiClosurePts G E →
      (e * h).val ∈ zariskiClosurePts G E := by
    intro e he h hh
    refine ⟨(e * h).prop, fun p hp => ?_⟩
    rcases isPolyCoord_comp (regular_mul_left G e) p with ⟨q, hq⟩
    have hq0 := hh.2 q (fun e' he' => (hq e').trans (hp (e * e') (hE_mul e he e' he')))
    exact (hq h).symm.trans hq0
  refine ⟨(x * y).prop, fun p hp => ?_⟩
  rcases isPolyCoord_comp (regular_mul_right G y) p with ⟨q, hq⟩
  have hq0 := hx.2 q (fun e he => (hq e).trans ((h_emul e he y hy).2 p hp))
  exact (hq x).symm.trans hq0

def zariskiMul (G : AffineSemigroup K) (E : Set G.space.points)
    (hE_mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E)
    (x y : zariskiClosurePts G E) : zariskiClosurePts G E :=
  ⟨(⟨x.val, x.prop.1⟩ * ⟨y.val, y.prop.1⟩ : G.space.points).val,
    zariskiClosurePts_mul G E hE_mul x.prop y.prop⟩

/-- The Zariski closure of a nonempty subsemigroup `E` inside an affine semigroup `G`. -/
def zariskiClosureSemigroup (G : AffineSemigroup K) (E : Set G.space.points)
    (hE_mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E) : AffineSemigroup K where
  space := ⟨G.space.dim, zariskiClosurePts G E, zariskiClosurePts_closed G E⟩
  semigroup :=
    { mul := zariskiMul G E hE_mul
      mul_assoc := fun x y z => Subtype.ext (congrArg (Subtype.val : G.space.points → _)
        (mul_assoc (⟨x.val, x.prop.1⟩ : G.space.points) ⟨y.val, y.prop.1⟩ ⟨z.val, z.prop.1⟩)) }
  regularMul := fun j => by
    rcases G.regularMul j with ⟨p, hp⟩
    exact ⟨p, fun x y => hp ⟨x.val, x.prop.1⟩ ⟨y.val, y.prop.1⟩⟩

/-- Key Noetherian theorem: the Zariski closure of a nonempty subsemigroup inside an affine
algebraic group is an affine algebraic group (zero Nullstellensatz). -/
noncomputable def zariskiClosureSemigroup_algGroupData (G : AffineSemigroup K)
    (dG : AlgGroupData G)
    (E : Set G.space.points) (hE_ne : E.Nonempty)
    (hE_mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E) :
    AlgGroupData (zariskiClosureSemigroup G E hE_mul) := by
  have hE_sub : ∀ e ∈ E, e.val ∈ zariskiClosurePts G E :=
    fun e he => ⟨e.prop, fun p hp => hp e he⟩
  have hH_inv_mul : ∀ h : G.space.points, h.val ∈ zariskiClosurePts G E →
      ∀ x : G.space.points, x.val ∈ zariskiClosurePts G E →
        (dG.inv h * x).val ∈ zariskiClosurePts G E := by
    intro h hh
    let chain : ℕ → Ideal (MvPolynomial (Fin G.space.dim) K) := fun k =>
      { carrier := { p | ∀ x : G.space.points, x.val ∈ zariskiClosurePts G E →
          MvPolynomial.eval (gpow dG h k * x).val p = 0 }
        add_mem' := fun ha hb x hx => by
          rw [map_add, ha x hx, hb x hx, add_zero]
        zero_mem' := fun x _ => map_zero _
        smul_mem' := fun c p hp x hx => by
          change MvPolynomial.eval (gpow dG h k * x).val (c * p) = 0
          rw [map_mul, hp x hx, mul_zero] }
    have hmono : Monotone chain := by
      intro a b hab p hp x hx
      rcases Nat.exists_eq_add_of_le hab with ⟨d, rfl⟩
      have hdH : ∀ m : ℕ, ∀ y : G.space.points, y.val ∈ zariskiClosurePts G E →
          (gpow dG h m * y).val ∈ zariskiClosurePts G E := by
        intro m
        induction m with
        | zero =>
          intro y hy
          rw [gpow_zero, dG.one_mul]
          exact hy
        | succ m ihm =>
          intro y hy
          rw [gpow_succ, mul_assoc]
          exact ihm (h * y) (zariskiClosurePts_mul G E hE_mul hh hy)
      change MvPolynomial.eval (gpow dG h (a + d) * x).val p = 0
      rw [gpow_add dG, mul_assoc]
      exact hp (gpow dG h d * x) (hdH d x hx)
    have hstab : ∃ k, chain k = chain (k + 1) := by
      obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨chain, hmono⟩
      exact ⟨k, hk (k + 1) (Nat.le_succ k)⟩
    rcases hstab with ⟨k, hk⟩
    intro x hx
    refine ⟨(dG.inv h * x).prop, fun p hp => ?_⟩
    rcases isPolyCoord_comp (regular_mul_left G (gpow dG (dG.inv h) (k + 1))) p with ⟨q, hq⟩
    have hq_succ : q ∈ chain (k + 1) := by
      intro y hy
      have hqy : MvPolynomial.eval (gpow dG h (k + 1) * y).val q =
          MvPolynomial.eval (gpow dG (dG.inv h) (k + 1) * (gpow dG h (k + 1) * y)).val p :=
        hq (gpow dG h (k + 1) * y)
      rw [hqy, ← mul_assoc, gpow_inv_mul_gpow dG h (k + 1), dG.one_mul]
      exact hy.2 p hp
    have hq_k : q ∈ chain k := by rwa [hk]
    have h0 : MvPolynomial.eval (gpow dG h k * x).val q = 0 := hq_k x hx
    have hqx : MvPolynomial.eval (gpow dG h k * x).val q =
        MvPolynomial.eval (gpow dG (dG.inv h) (k + 1) * (gpow dG h k * x)).val p :=
      hq (gpow dG h k * x)
    rw [hqx] at h0
    have hsimp : gpow dG (dG.inv h) (k + 1) * (gpow dG h k * x) = dG.inv h * x := by
      rw [gpow_succ]
      calc (gpow dG (dG.inv h) k * dG.inv h) * (gpow dG h k * x)
          = gpow dG (dG.inv h) k * (dG.inv h * gpow dG h k) * x := by
              rw [mul_assoc, ← mul_assoc (dG.inv h), ← mul_assoc]
        _ = gpow dG (dG.inv h) k * (gpow dG h k * dG.inv h) * x := by rw [gpow_comm_inv dG]
        _ = (gpow dG (dG.inv h) k * gpow dG h k) * (dG.inv h * x) := by
              rw [mul_assoc, mul_assoc, ← mul_assoc (gpow dG (dG.inv h) k)]
        _ = dG.one * (dG.inv h * x) := by rw [gpow_inv_mul_gpow dG]
        _ = dG.inv h * x := dG.one_mul _
    rw [hsimp] at h0
    exact h0
  have hH_one : dG.one.val ∈ zariskiClosurePts G E := by
    rcases hE_ne with ⟨e₀, he₀⟩
    have := hH_inv_mul e₀ (hE_sub e₀ he₀) e₀ (hE_sub e₀ he₀)
    rwa [dG.inv_mul] at this
  have hH_inv : ∀ h : G.space.points, h.val ∈ zariskiClosurePts G E →
      (dG.inv h).val ∈ zariskiClosurePts G E := by
    intro h hh
    have := hH_inv_mul h hh dG.one hH_one
    rwa [dG.mul_one] at this
  let H := zariskiClosureSemigroup G E hE_mul
  let toG : H.space.points → G.space.points := fun x => ⟨x.val, x.prop.1⟩
  exact
    { one := ⟨dG.one.val, hH_one⟩
      inv := fun x => ⟨(dG.inv (toG x)).val, hH_inv (toG x) x.prop⟩
      one_mul := fun x => Subtype.ext (congrArg (Subtype.val : G.space.points → _) (dG.one_mul (toG x)))
      mul_one := fun x => Subtype.ext (congrArg (Subtype.val : G.space.points → _) (dG.mul_one (toG x)))
      inv_mul := fun x => Subtype.ext (congrArg (Subtype.val : G.space.points → _) (dG.inv_mul (toG x)))
      mul_inv := fun x => Subtype.ext (congrArg (Subtype.val : G.space.points → _) (dG.mul_inv (toG x)))
      inv_reg := fun j => by
        rcases dG.inv_reg j with ⟨p, hp⟩
        exact ⟨p, fun x => hp (toG x)⟩ }

/-- Point set of the product of two affine semigroups. -/
def prodPts (G₁ G₂ : AffineSemigroup K) : Set (Fin (G₁.space.dim + G₂.space.dim) → K) :=
  { z | (fun i => z (Fin.castAdd G₂.space.dim i)) ∈ G₁.space.points ∧
        (fun j => z (Fin.natAdd G₁.space.dim j)) ∈ G₂.space.points }

theorem prodPts_closed (G₁ G₂ : AffineSemigroup K) :
    ∃ equations : Set (MvPolynomial (Fin (G₁.space.dim + G₂.space.dim)) K),
      prodPts G₁ G₂ = { z | ∀ p ∈ equations, MvPolynomial.eval z p = 0 } := by
  rcases G₁.space.closed with ⟨eq₁, heq₁⟩
  rcases G₂.space.closed with ⟨eq₂, heq₂⟩
  refine ⟨(MvPolynomial.rename (Fin.castAdd G₂.space.dim) '' eq₁) ∪
    (MvPolynomial.rename (Fin.natAdd G₁.space.dim) '' eq₂), ?_⟩
  ext z
  simp only [prodPts, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, heq₁, heq₂]
  constructor
  · rintro ⟨hz₁, hz₂⟩ p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · rw [MvPolynomial.eval_rename]; exact hz₁ q hq
    · rw [MvPolynomial.eval_rename]; exact hz₂ q hq
  · intro hz
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have := hz _ (Or.inl ⟨q, hq, rfl⟩); rwa [MvPolynomial.eval_rename] at this
    · have := hz _ (Or.inr ⟨q, hq, rfl⟩); rwa [MvPolynomial.eval_rename] at this

def prodPairFun {α : Type*} {d₁ d₂ : ℕ} (x : Fin d₁ → α) (y : Fin d₂ → α) : Fin (d₁ + d₂) → α :=
  Fin.addCases (motive := fun _ => α) x y

theorem prodPairFun_left {α : Type*} {d₁ d₂ : ℕ} (x : Fin d₁ → α) (y : Fin d₂ → α) (i : Fin d₁) :
    prodPairFun x y (Fin.castAdd d₂ i) = x i :=
  Fin.addCases_left (motive := fun _ => α) i

theorem prodPairFun_right {α : Type*} {d₁ d₂ : ℕ} (x : Fin d₁ → α) (y : Fin d₂ → α) (j : Fin d₂) :
    prodPairFun x y (Fin.natAdd d₁ j) = y j :=
  Fin.addCases_right (motive := fun _ => α) j

def prodPairRaw {G₁ G₂ : AffineSemigroup K} (x : G₁.space.points) (y : G₂.space.points) :
    prodPts G₁ G₂ :=
  ⟨prodPairFun x.val y.val,
    ⟨by convert x.prop using 1; ext i; exact prodPairFun_left _ _ i,
     by convert y.prop using 1; ext j; exact prodPairFun_right _ _ j⟩⟩

def prodFstRaw {G₁ G₂ : AffineSemigroup K} (z : prodPts G₁ G₂) : G₁.space.points :=
  ⟨fun i => z.val (Fin.castAdd G₂.space.dim i), z.prop.1⟩

def prodSndRaw {G₁ G₂ : AffineSemigroup K} (z : prodPts G₁ G₂) : G₂.space.points :=
  ⟨fun j => z.val (Fin.natAdd G₁.space.dim j), z.prop.2⟩

theorem prodFstRaw_pair {G₁ G₂ : AffineSemigroup K} (x : G₁.space.points) (y : G₂.space.points) :
    prodFstRaw (prodPairRaw x y) = x :=
  Subtype.ext (by ext i; exact prodPairFun_left _ _ i)

theorem prodSndRaw_pair {G₁ G₂ : AffineSemigroup K} (x : G₁.space.points) (y : G₂.space.points) :
    prodSndRaw (prodPairRaw x y) = y :=
  Subtype.ext (by ext j; exact prodPairFun_right _ _ j)

theorem prodPairRaw_ext {G₁ G₂ : AffineSemigroup K} (z : prodPts G₁ G₂) :
    prodPairRaw (prodFstRaw z) (prodSndRaw z) = z := by
  apply Subtype.ext
  ext k
  refine Fin.addCases (fun i => prodPairFun_left _ _ i) (fun j => prodPairFun_right _ _ j) k

/-- Product of two affine semigroups. -/
def prodSemigroup (G₁ G₂ : AffineSemigroup K) : AffineSemigroup K where
  space := ⟨G₁.space.dim + G₂.space.dim, prodPts G₁ G₂, prodPts_closed G₁ G₂⟩
  semigroup :=
    { mul := fun x y => prodPairRaw (prodFstRaw x * prodFstRaw y) (prodSndRaw x * prodSndRaw y)
      mul_assoc := fun x y z => by
        change prodPairRaw (prodFstRaw (prodPairRaw _ _) * prodFstRaw z)
            (prodSndRaw (prodPairRaw _ _) * prodSndRaw z) =
          prodPairRaw (prodFstRaw x * prodFstRaw (prodPairRaw _ _))
            (prodSndRaw x * prodSndRaw (prodPairRaw _ _))
        rw [prodFstRaw_pair, prodSndRaw_pair, prodFstRaw_pair, prodSndRaw_pair, mul_assoc, mul_assoc] }
  regularMul := fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rcases G₁.regularMul i with ⟨q, hq⟩
      refine ⟨MvPolynomial.rename (Sum.map (Fin.castAdd G₂.space.dim) (Fin.castAdd G₂.space.dim)) q,
        fun x y => ?_⟩
      rw [MvPolynomial.eval_rename]
      have harg : Sum.elim x.val y.val ∘ Sum.map (Fin.castAdd G₂.space.dim) (Fin.castAdd G₂.space.dim) =
          Sum.elim (prodFstRaw x).val (prodFstRaw y).val := by
        ext (a | a) <;> rfl
      rw [harg, hq (prodFstRaw x) (prodFstRaw y)]
      exact (prodPairFun_left _ _ i).symm
    · rcases G₂.regularMul j with ⟨q, hq⟩
      refine ⟨MvPolynomial.rename (Sum.map (Fin.natAdd G₁.space.dim) (Fin.natAdd G₁.space.dim)) q,
        fun x y => ?_⟩
      rw [MvPolynomial.eval_rename]
      have harg : Sum.elim x.val y.val ∘ Sum.map (Fin.natAdd G₁.space.dim) (Fin.natAdd G₁.space.dim) =
          Sum.elim (prodSndRaw x).val (prodSndRaw y).val := by
        ext (a | a) <;> rfl
      rw [harg, hq (prodSndRaw x) (prodSndRaw y)]
      exact (prodPairFun_right _ _ j).symm

def prodFst {G₁ G₂ : AffineSemigroup K} :
    (prodSemigroup G₁ G₂).space.points →ₙ* G₁.space.points where
  toFun := prodFstRaw
  map_mul' _ _ := prodFstRaw_pair _ _

def prodSnd {G₁ G₂ : AffineSemigroup K} :
    (prodSemigroup G₁ G₂).space.points →ₙ* G₂.space.points where
  toFun := prodSndRaw
  map_mul' _ _ := prodSndRaw_pair _ _

def prodSemigroup_algGroupData (G₁ G₂ : AffineSemigroup K)
    (d₁ : AlgGroupData G₁) (d₂ : AlgGroupData G₂) :
    AlgGroupData (prodSemigroup G₁ G₂) where
  one := prodPairRaw d₁.one d₂.one
  inv := fun z => prodPairRaw (d₁.inv (prodFstRaw z)) (d₂.inv (prodSndRaw z))
  one_mul := fun z => by
    change prodPairRaw (prodFstRaw (prodPairRaw d₁.one d₂.one) * prodFstRaw z)
      (prodSndRaw (prodPairRaw d₁.one d₂.one) * prodSndRaw z) = z
    rw [prodFstRaw_pair, prodSndRaw_pair, d₁.one_mul, d₂.one_mul]
    exact prodPairRaw_ext z
  mul_one := fun z => by
    change prodPairRaw (prodFstRaw z * prodFstRaw (prodPairRaw d₁.one d₂.one))
      (prodSndRaw z * prodSndRaw (prodPairRaw d₁.one d₂.one)) = z
    rw [prodFstRaw_pair, prodSndRaw_pair, d₁.mul_one, d₂.mul_one]
    exact prodPairRaw_ext z
  inv_mul := fun z => by
    change prodPairRaw (prodFstRaw (prodPairRaw _ _) * prodFstRaw z)
      (prodSndRaw (prodPairRaw _ _) * prodSndRaw z) = prodPairRaw d₁.one d₂.one
    rw [prodFstRaw_pair, prodSndRaw_pair, d₁.inv_mul, d₂.inv_mul]
  mul_inv := fun z => by
    change prodPairRaw (prodFstRaw z * prodFstRaw (prodPairRaw _ _))
      (prodSndRaw z * prodSndRaw (prodPairRaw _ _)) = prodPairRaw d₁.one d₂.one
    rw [prodFstRaw_pair, prodSndRaw_pair, d₁.mul_inv, d₂.mul_inv]
  inv_reg := fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) (k : Fin (G₁.space.dim + G₂.space.dim))
    · rcases d₁.inv_reg i with ⟨q, hq⟩
      refine ⟨MvPolynomial.rename (Fin.castAdd G₂.space.dim) q, fun z => ?_⟩
      have hev : MvPolynomial.eval (z.val : Fin (G₁.space.dim + G₂.space.dim) → K)
          (MvPolynomial.rename (Fin.castAdd G₂.space.dim) q) =
          MvPolynomial.eval (prodFstRaw z).val q := MvPolynomial.eval_rename _ _ _
      exact hev.trans ((hq (prodFstRaw z)).trans (prodPairFun_left _ _ i).symm)
    · rcases d₂.inv_reg j with ⟨q, hq⟩
      refine ⟨MvPolynomial.rename (Fin.natAdd G₁.space.dim) q, fun z => ?_⟩
      have hev : MvPolynomial.eval (z.val : Fin (G₁.space.dim + G₂.space.dim) → K)
          (MvPolynomial.rename (Fin.natAdd G₁.space.dim) q) =
          MvPolynomial.eval (prodSndRaw z).val q := MvPolynomial.eval_rename _ _ _
      exact hev.trans ((hq (prodSndRaw z)).trans (prodPairFun_right _ _ j).symm)

end ZariskiClosure

section GLGroup

/-- Coordinate equivalence between `Fin (r * r + 1)` and `(Fin r × Fin r) ⊕ Unit`. -/
def glEquiv (r : ℕ) : Fin (r * r + 1) ≃ (Fin r × Fin r) ⊕ Unit where
  toFun k :=
    if h : k.val < r * r then
      Sum.inl (finProdFinEquiv.symm ⟨k.val, h⟩)
    else
      Sum.inr ()
  invFun s := match s with
    | Sum.inl p => ⟨(finProdFinEquiv p).val, Nat.lt_succ_of_lt (finProdFinEquiv p).isLt⟩
    | Sum.inr () => ⟨r * r, Nat.lt_succ_self (r * r)⟩
  left_inv k := by
    dsimp only
    split_ifs with h
    · apply Fin.ext
      change (finProdFinEquiv (finProdFinEquiv.symm ⟨k.val, h⟩)).val = k.val
      rw [Equiv.apply_symm_apply]
    · apply Fin.ext
      change r * r = k.val
      have hk := k.isLt
      omega
  right_inv s := by
    cases s with
    | inl p =>
      dsimp only
      rw [dif_pos (finProdFinEquiv p).isLt]
      congr 1
      exact Equiv.symm_apply_apply finProdFinEquiv p
    | inr u =>
      cases u
      dsimp only
      rw [dif_neg (Nat.lt_irrefl (r * r))]

def glMat {K : Type u} {r : ℕ} (x : Fin (r * r + 1) → K) : Matrix (Fin r) (Fin r) K :=
  fun i j => x ((glEquiv r).symm (Sum.inl (i, j)))

def glDetInv {K : Type u} {r : ℕ} (x : Fin (r * r + 1) → K) : K :=
  x ((glEquiv r).symm (Sum.inr ()))

def glEncode {K : Type u} {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (D : K) :
    Fin (r * r + 1) → K :=
  fun k => Sum.elim (fun p => M p.1 p.2) (fun _ => D) (glEquiv r k)

theorem glMat_encode {K : Type u} {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (D : K) :
    glMat (glEncode M D) = M := by
  ext i j
  simp [glMat, glEncode]

theorem glDetInv_encode {K : Type u} {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (D : K) :
    glDetInv (glEncode M D) = D := by
  simp [glDetInv, glEncode]

theorem glEncode_decode {K : Type u} {r : ℕ} (x : Fin (r * r + 1) → K) :
    glEncode (glMat x) (glDetInv x) = x := by
  ext k
  unfold glEncode glMat glDetInv
  cases h : glEquiv r k with
  | inl p =>
    change x ((glEquiv r).symm (Sum.inl p)) = x k
    rw [← h, Equiv.symm_apply_apply]
  | inr u =>
    cases u
    change x ((glEquiv r).symm (Sum.inr ())) = x k
    rw [← h, Equiv.symm_apply_apply]

section GLField

variable {K : Type u} [Field K]

/-- Generic `r × r` matrix of coordinate variables in `MvPolynomial (Fin (r * r + 1)) K`. -/
noncomputable def glGenericMat (r : ℕ) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin (r * r + 1)) K) :=
  fun i j => MvPolynomial.X ((glEquiv r).symm (Sum.inl (i, j)))

theorem mapMatrix_glGenericMat {r : ℕ} (x : Fin (r * r + 1) → K) :
    (MvPolynomial.eval x).mapMatrix (glGenericMat r) = glMat x := by
  ext i j
  simp [glGenericMat, glMat]

theorem eval_glGenericMat_det {r : ℕ} (x : Fin (r * r + 1) → K) :
    MvPolynomial.eval x (glGenericMat r).det = (glMat x).det := by
  rw [RingHom.map_det, mapMatrix_glGenericMat]

theorem eval_glGenericMat_adjugate {r : ℕ} (x : Fin (r * r + 1) → K) (i j : Fin r) :
    MvPolynomial.eval x ((glGenericMat r).adjugate i j) = (glMat x).adjugate i j := by
  have h := RingHom.map_adjugate (MvPolynomial.eval x) (glGenericMat r)
  rw [mapMatrix_glGenericMat] at h
  exact congrFun (congrFun h i) j

def glPoints (K : Type u) [Field K] (r : ℕ) : Set (Fin (r * r + 1) → K) :=
  { x | (glMat x).det * glDetInv x = 1 }

theorem glPoints_closed (K : Type u) [Field K] (r : ℕ) :
    ∃ equations : Set (MvPolynomial (Fin (r * r + 1)) K),
      glPoints K r = { x | ∀ p ∈ equations, MvPolynomial.eval x p = 0 } := by
  refine ⟨{(glGenericMat r).det * MvPolynomial.X ((glEquiv r).symm (Sum.inr ())) - 1}, ?_⟩
  ext x
  simp only [glPoints, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
    map_sub, map_mul, map_one, eval_glGenericMat_det, MvPolynomial.eval_X, sub_eq_zero]
  rfl

def glMulRaw {r : ℕ} (x y : glPoints K r) : glPoints K r :=
  ⟨glEncode (glMat x.val * glMat y.val) (glDetInv x.val * glDetInv y.val), by
    show (glMat _).det * glDetInv _ = 1
    rw [glMat_encode, glDetInv_encode, Matrix.det_mul]
    calc (glMat x.val).det * (glMat y.val).det * (glDetInv x.val * glDetInv y.val)
        = ((glMat x.val).det * glDetInv x.val) * ((glMat y.val).det * glDetInv y.val) := by ring
      _ = 1 * 1 := by rw [x.prop, y.prop]
      _ = 1 := one_mul 1⟩

theorem glInv_reg_aux (r : ℕ) (k : Fin (r * r + 1)) :
    ∃ p : MvPolynomial (Fin (r * r + 1)) K,
      ∀ x : glPoints K r,
        MvPolynomial.eval x.val p =
          glEncode (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det k := by
  cases hk : glEquiv r k with
  | inl pq =>
    refine ⟨MvPolynomial.X ((glEquiv r).symm (Sum.inr ())) *
      (glGenericMat r).adjugate pq.1 pq.2, fun x => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, eval_glGenericMat_adjugate]
    change glDetInv x.val * (glMat x.val).adjugate pq.1 pq.2 =
      Sum.elim (fun p => (glDetInv x.val • (glMat x.val).adjugate) p.1 p.2) _ (glEquiv r k)
    rw [hk]
    rfl
  | inr u =>
    cases u
    refine ⟨(glGenericMat r).det, fun x => ?_⟩
    rw [eval_glGenericMat_det]
    change (glMat x.val).det = Sum.elim _ (fun _ => (glMat x.val).det) (glEquiv r k)
    rw [hk]
    rfl

/-- The affine algebraic group `GL_r(K)` embedded in `Fin (r * r + 1) → K`. -/
def glAffineGroup (K : Type u) [Field K] (r : ℕ) : AffineSemigroup K where
  space := ⟨r * r + 1, glPoints K r, glPoints_closed K r⟩
  semigroup :=
    { mul := glMulRaw
      mul_assoc := fun x y z => Subtype.ext (by
        change glEncode (glMat (glEncode _ _) * glMat z.val)
            (glDetInv (glEncode _ _) * glDetInv z.val) =
          glEncode (glMat x.val * glMat (glEncode _ _))
            (glDetInv x.val * glDetInv (glEncode _ _))
        rw [glMat_encode, glDetInv_encode, glMat_encode, glDetInv_encode, mul_assoc, mul_assoc]) }
  regularMul := fun k => by
    cases hk : glEquiv r k with
    | inl pq =>
      refine ⟨∑ t : Fin r,
        MvPolynomial.X (Sum.inl ((glEquiv r).symm (Sum.inl (pq.1, t)))) *
        MvPolynomial.X (Sum.inr ((glEquiv r).symm (Sum.inl (t, pq.2)))), fun x y => ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
      change (∑ t : Fin r, glMat x.val pq.1 t * glMat y.val t pq.2) =
        Sum.elim (fun p => (glMat x.val * glMat y.val) p.1 p.2) _ (glEquiv r k)
      rw [hk]
      simp [Matrix.mul_apply]
    | inr u =>
      cases u
      refine ⟨MvPolynomial.X (Sum.inl ((glEquiv r).symm (Sum.inr ()))) *
        MvPolynomial.X (Sum.inr ((glEquiv r).symm (Sum.inr ()))), fun x y => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
      change glDetInv x.val * glDetInv y.val =
        Sum.elim _ (fun _ => glDetInv x.val * glDetInv y.val) (glEquiv r k)
      rw [hk]
      rfl

def glAffineGroup_algGroupData (K : Type u) [Field K] (r : ℕ) :
    AlgGroupData (glAffineGroup K r) where
  one := ⟨glEncode 1 1, by
    show (glMat _).det * glDetInv _ = 1
    rw [glMat_encode, glDetInv_encode, Matrix.det_one, one_mul]⟩
  inv := fun x =>
    ⟨glEncode (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det, by
      show (glMat _).det * glDetInv _ = 1
      rw [glMat_encode, glDetInv_encode, ← Matrix.det_mul, Matrix.smul_mul, Matrix.adjugate_mul,
        smul_smul, mul_comm (glDetInv x.val), x.prop, one_smul, Matrix.det_one]⟩
  one_mul := fun x => Subtype.ext (by
    change glEncode (glMat (glEncode 1 1) * glMat x.val)
      (glDetInv (glEncode 1 1) * glDetInv x.val) = x.val
    rw [glMat_encode, glDetInv_encode, one_mul, one_mul]
    exact glEncode_decode x.val)
  mul_one := fun x => Subtype.ext (by
    change glEncode (glMat x.val * glMat (glEncode 1 1))
      (glDetInv x.val * glDetInv (glEncode 1 1)) = x.val
    rw [glMat_encode, glDetInv_encode, mul_one, mul_one]
    exact glEncode_decode x.val)
  inv_mul := fun x => Subtype.ext (by
    change glEncode (glMat (glEncode (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det) * glMat x.val)
      (glDetInv (glEncode (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det) * glDetInv x.val) =
      glEncode 1 1
    rw [glMat_encode, glDetInv_encode, Matrix.smul_mul, Matrix.adjugate_mul,
      smul_smul, mul_comm (glDetInv x.val), x.prop, one_smul])
  mul_inv := fun x => Subtype.ext (by
    change glEncode (glMat x.val * glMat (glEncode (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det))
      (glDetInv x.val * glDetInv (glEncode (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det)) =
      glEncode 1 1
    rw [glMat_encode, glDetInv_encode, Matrix.mul_smul, Matrix.mul_adjugate,
      smul_smul, mul_comm (glDetInv x.val), x.prop, one_smul])
  inv_reg := fun k => glInv_reg_aux r k

end GLField

end GLGroup

section LinearizationAndFitting

variable {K : Type u} [Field K]

/-- Right regular representation of an affine semigroup on `Option S.space.points → K`. -/
def rightRep (S : AffineSemigroup K) (s : S.space.points) :
    (Option S.space.points → K) →ₗ[K] (Option S.space.points → K) where
  toFun f o := match o with
    | some x => f (some (x * s))
    | none => f (some s)
  map_add' _ _ := by ext (_ | _) <;> rfl
  map_smul' _ _ := by ext (_ | _) <;> rfl

theorem rightRep_mul (S : AffineSemigroup K) (s t : S.space.points) :
    rightRep S (s * t) = (rightRep S s).comp (rightRep S t) := by
  ext f (_ | x)
  · rfl
  · change f (some (x * (s * t))) = f (some ((x * s) * t))
    rw [mul_assoc]

def coordFun (S : AffineSemigroup K) (j : Fin S.space.dim) : Option S.space.points → K
  | some x => x.val j
  | none => 0

def deltaNone (S : AffineSemigroup K) : Option S.space.points → K
  | some _ => 0
  | none => 1

/-- The invariant finite-dimensional submodule generated by coordinate functions and their shifts. -/
def repSubmodule (S : AffineSemigroup K) : Submodule K (Option S.space.points → K) :=
  Submodule.span K
    (Set.range (coordFun S) ∪ { f | ∃ (s : S.space.points) (j : Fin S.space.dim),
      f = rightRep S s (coordFun S j) })

theorem coordFun_mem_repSubmodule (S : AffineSemigroup K) (j : Fin S.space.dim) :
    coordFun S j ∈ repSubmodule S :=
  Submodule.subset_span (Or.inl ⟨j, rfl⟩)

theorem rightRep_mapsTo_repSubmodule (S : AffineSemigroup K) (t : S.space.points) :
    ∀ v ∈ repSubmodule S, rightRep S t v ∈ repSubmodule S := by
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro f (⟨j, rfl⟩ | ⟨s, j, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨t, j, rfl⟩)
    · have h : rightRep S t (rightRep S s (coordFun S j)) = rightRep S (t * s) (coordFun S j) := by
        rw [rightRep_mul]; rfl
      rw [h]
      exact Submodule.subset_span (Or.inr ⟨t * s, j, rfl⟩)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Decomposition of `rightRep S s (coordFun S j)` into a fixed finite family of functions
with coefficients that are polynomial in `s`. -/
theorem rightRep_coordFun_decomp (S : AffineSemigroup K) (j : Fin S.space.dim) :
    ∃ (ι : Type) (_ : Fintype ι) (basisF : ι → (Option S.space.points → K))
      (coeffP : ι → MvPolynomial (Fin S.space.dim) K),
      ∀ s : S.space.points,
        rightRep S s (coordFun S j) =
          s.val j • deltaNone S +
          ∑ i : ι, MvPolynomial.eval s.val (coeffP i) • basisF i := by
  classical
  rcases S.regularMul j with ⟨P, hP⟩
  let supp := P.support
  refine ⟨{ m // m ∈ supp }, inferInstance,
    fun m => fun o => match o with
      | some x => ∏ k : Fin S.space.dim, x.val k ^ m.val (Sum.inl k)
      | none => 0,
    fun m => MvPolynomial.C (MvPolynomial.coeff m.val P) *
      ∏ k : Fin S.space.dim, MvPolynomial.X k ^ m.val (Sum.inr k),
    fun s => ?_⟩
  ext o
  cases o with
  | none =>
    simp [rightRep, coordFun, deltaNone]
  | some x =>
    have hmul : (rightRep S s (coordFun S j)) (some x) =
        MvPolynomial.eval (Sum.elim x.val s.val) P := (hP x s).symm
    rw [hmul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, deltaNone, mul_zero, zero_add,
      Finset.sum_apply, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]
    rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort supp]
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_assoc]
    congr 1
    rw [Fintype.prod_sum_type, mul_comm]
    rfl

theorem finiteDimensional_repSubmodule (S : AffineSemigroup K) :
    Module.Finite K (repSubmodule S) := by
  classical
  choose ι hι basisF coeffP hdecomp using rightRep_coordFun_decomp S
  let G : Set (Option S.space.points → K) :=
    Set.range (coordFun S) ∪ {deltaNone S} ∪
      ⋃ j : Fin S.space.dim, Set.range (basisF j)
  have hG_fin : G.Finite := by
    refine ((Set.finite_range _).union (Set.finite_singleton _)).union ?_
    exact Set.finite_iUnion fun j => Set.finite_range (basisF j)
  have hsub : repSubmodule S ≤ Submodule.span K G := by
    rw [repSubmodule, Submodule.span_le]
    rintro f (⟨j, rfl⟩ | ⟨s, j, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨j, rfl⟩))
    · rw [hdecomp j s]
      refine Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr rfl))))
        (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨j, i, rfl⟩))))
  have hW_fin : Module.Finite K (Submodule.span K G) :=
    Module.Finite.span_of_finite K hG_fin
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

/-- Restricted representation `S →ₙ* End K (repSubmodule S)`. -/
def repHom (S : AffineSemigroup K) : S.space.points →ₙ* Module.End K (repSubmodule S) where
  toFun s := (rightRep S s).restrict (rightRep_mapsTo_repSubmodule S s)
  map_mul' s t := by
    ext v o
    exact congrFun (LinearMap.congr_fun (rightRep_mul S s t) v.val) o

/-- Linear left inverse of `repHom S` recovering the coordinates of `s`. -/
def repLeftInv (S : AffineSemigroup K) :
    Module.End K (repSubmodule S) →ₗ[K] (Fin S.space.dim → K) where
  toFun T j := (T ⟨coordFun S j, coordFun_mem_repSubmodule S j⟩).val none
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl

theorem repLeftInv_repHom (S : AffineSemigroup K) (s : S.space.points) :
    repLeftInv S (repHom S s) = s.val := by
  ext j
  rfl

/-- Fitting decomposition for an endomorphism `A` of a finite-dimensional vector space `V`. -/
theorem fitting_decomposition {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A : Module.End K V) :
    let m := Module.finrank K V
    IsCompl (LinearMap.ker (A ^ m)) (LinearMap.range (A ^ m)) ∧
    (∀ v ∈ LinearMap.range (A ^ m), A v ∈ LinearMap.range (A ^ m)) ∧
    ∀ hmaps : ∀ v ∈ LinearMap.range (A ^ m), A v ∈ LinearMap.range (A ^ m),
      Function.Bijective (A.restrict hmaps) := by
  intro m
  have hker_mono : Monotone (fun k : ℕ => LinearMap.ker (A ^ k)) := by
    intro a b hab v hv
    rcases Nat.exists_eq_add_of_le hab with ⟨d, rfl⟩
    rw [LinearMap.mem_ker] at hv ⊢
    rw [add_comm, pow_add, Module.End.mul_apply, hv, map_zero]
  have hker_stab_step : ∀ k, LinearMap.ker (A ^ k) = LinearMap.ker (A ^ (k + 1)) →
      ∀ j, LinearMap.ker (A ^ (k + j)) = LinearMap.ker (A ^ k) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      apply le_antisymm
      · intro v hv
        rw [LinearMap.mem_ker] at hv
        have h1 : A v ∈ LinearMap.ker (A ^ (k + j)) := by
          rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, add_assoc]
          exact hv
        rw [ih] at h1
        have h2 : v ∈ LinearMap.ker (A ^ (k + 1)) := by
          rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply]
          exact h1
        rwa [← hk] at h2
      · exact hker_mono (Nat.le_add_right k (j + 1))
  have hker_eq : ∃ k ≤ m, LinearMap.ker (A ^ k) = LinearMap.ker (A ^ (k + 1)) := by
    by_contra h
    push Not at h
    have hstrict : ∀ k ≤ m + 1, k ≤ Module.finrank K (LinearMap.ker (A ^ k)) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hklt : LinearMap.ker (A ^ k) < LinearMap.ker (A ^ (k + 1)) :=
          lt_of_le_of_ne (hker_mono (Nat.le_succ k)) (h k (Nat.le_of_succ_le_succ hk))
        have hfl := Submodule.finrank_lt_finrank_of_lt hklt
        have := ih (Nat.le_of_succ_le hk)
        omega
    have hle : Module.finrank K (LinearMap.ker (A ^ (m + 1))) ≤ m :=
      Submodule.finrank_le (LinearMap.ker (A ^ (m + 1)))
    have hge := hstrict (m + 1) (le_refl _)
    omega
  rcases hker_eq with ⟨k₀, hk₀_le, hk₀_eq⟩
  have hker_m : ∀ j, LinearMap.ker (A ^ (m + j)) = LinearMap.ker (A ^ m) := by
    intro j
    rcases Nat.exists_eq_add_of_le hk₀_le with ⟨d, hd⟩
    have hm_eq : LinearMap.ker (A ^ m) = LinearMap.ker (A ^ k₀) := by
      rw [hd]; exact hker_stab_step k₀ hk₀_eq d
    have hmj_eq : LinearMap.ker (A ^ (m + j)) = LinearMap.ker (A ^ k₀) := by
      rw [hd, add_assoc]; exact hker_stab_step k₀ hk₀_eq (d + j)
    rw [hmj_eq, hm_eq]
  have hdisj : Disjoint (LinearMap.ker (A ^ m)) (LinearMap.range (A ^ m)) := by
    rw [Submodule.disjoint_def]
    rintro x hxker ⟨y, rfl⟩
    rw [LinearMap.mem_ker] at hxker
    have hy : y ∈ LinearMap.ker (A ^ (m + m)) := by
      rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply]
      exact hxker
    rw [hker_m m] at hy
    exact hy
  have hcodisj : Codisjoint (LinearMap.ker (A ^ m)) (LinearMap.range (A ^ m)) := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (A ^ m)) (LinearMap.range (A ^ m))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker (A ^ m)
    omega
  have hcompl : IsCompl (LinearMap.ker (A ^ m)) (LinearMap.range (A ^ m)) := ⟨hdisj, hcodisj⟩
  have hmaps : ∀ v ∈ LinearMap.range (A ^ m), A v ∈ LinearMap.range (A ^ m) := by
    rintro _ ⟨w, rfl⟩
    refine ⟨A w, ?_⟩
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
  refine ⟨hcompl, hmaps, fun hmaps' => ?_⟩
  have hinj : Function.Injective (A.restrict hmaps') := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    have hAv : A v.val = 0 := congrArg Subtype.val hv
    by_cases hm0 : m = 0
    · have htop : (⊤ : Submodule K V) = ⊥ := Submodule.finrank_eq_zero.mp (by
        rw [finrank_top]; exact hm0)
      have hv_bot : v.val ∈ (⊥ : Submodule K V) := by
        rw [← htop]; trivial
      exact (Submodule.mem_bot K).mp hv_bot
    · have hpow : A ^ m = A ^ (m - 1) * A := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
      have hker_v : v.val ∈ LinearMap.ker (A ^ m) := by
        rw [LinearMap.mem_ker]
        have hev : (A ^ m) v.val = (A ^ (m - 1) * A) v.val :=
          congrArg (fun f : Module.End K V => f v.val) hpow
        rw [hev, Module.End.mul_apply, hAv, map_zero]
      exact (Submodule.disjoint_def.mp hdisj) v.val hker_v v.prop
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Extracted algebraic group data for any marked affine algebraic semigroup `i`. -/
structure GroupData (K : Type u) [Field K] (i : TestObject K Positive (fun _ => True)) where
  N : ℕ
  hN : 1 ≤ N
  obj : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup
  grpData : AlgGroupData obj.target
  phi : obj.target.space.points →ₙ* i.target.space.points
  phi_reg : obj.target.space.IsRegular i.target.space phi
  phi_mark : ∀ n : ℕ+, N ≤ n.val →
    phi (obj.mark (Multiplicative.ofAdd (n.val : ℤ))) = i.mark (Multiplicative.ofAdd n)
  phi_mul_left : ∀ (n : ℕ+) (h : obj.target.space.points),
    i.mark (Multiplicative.ofAdd n) * phi h =
      phi (obj.mark (Multiplicative.ofAdd (n.val : ℤ)) * h)
  phi_mul_right : ∀ (h : obj.target.space.points) (n : ℕ+),
    phi h * i.mark (Multiplicative.ofAdd n) =
      phi (h * obj.mark (Multiplicative.ofAdd (n.val : ℤ)))

/-- Intermediate Fitting + matrix linearization data for `i`. -/
structure FittingData (K : Type u) [Field K] (i : TestObject K Positive (fun _ => True)) where
  N : ℕ
  hN : 1 ≤ N
  r : ℕ
  M1 : Matrix (Fin r) (Fin r) K
  M1inv : Matrix (Fin r) (Fin r) K
  hM1_mul : M1 * M1inv = 1
  psi : (Fin (r * r + 1) → K) →ₗ[K] (Fin i.target.space.dim → K)
  hpsi_pow : ∀ (n : ℕ) (hn : N ≤ n) (x : Fin (r * r + 1) → K),
    glMat x = M1 ^ n →
      psi x = (i.mark (Multiplicative.ofAdd ⟨n, lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hn)⟩)).val

theorem exists_fittingData (i : TestObject K Positive (fun _ => True))
    [Module.Finite K (repSubmodule i.target)] : Nonempty (FittingData K i) := by
  let S := i.target
  let V := repSubmodule S
  let a : S.space.points := i.mark (Multiplicative.ofAdd 1)
  let A : Module.End K V := repHom S a
  let m := Module.finrank K V
  let N := max m 1
  have hN : 1 ≤ N := le_max_right m 1
  have hmN : m ≤ N := le_max_left m 1
  have hfit := fitting_decomposition (K := K) A
  have hcompl : IsCompl (LinearMap.ker (A ^ m)) (LinearMap.range (A ^ m)) := hfit.1
  have hmaps : ∀ v ∈ LinearMap.range (A ^ m), A v ∈ LinearMap.range (A ^ m) := hfit.2.1
  have hbij : Function.Bijective (A.restrict hmaps) := hfit.2.2 hmaps
  let U := LinearMap.range (A ^ m)
  have hUfin : Module.Finite K U :=
    Module.Finite.of_injective U.subtype Subtype.val_injective
  let A1 : U ≃ₗ[K] U := LinearEquiv.ofBijective (A.restrict hmaps) hbij
  let projU : V →ₗ[K] U := Submodule.projectionOnto U (LinearMap.ker (A ^ m)) hcompl.symm
  have hprojU_subtype : ∀ u : U, projU u.val = u := fun u =>
    Submodule.projectionOnto_apply_left hcompl.symm u
  have hprojU_ker : ∀ v ∈ LinearMap.ker (A ^ m), projU v = 0 := fun v hv =>
    Submodule.projectionOnto_apply_right hcompl.symm ⟨v, hv⟩
  let extEnd : Module.End K U →ₗ[K] Module.End K V :=
    { toFun := fun T => U.subtype.comp (T.comp projU)
      map_add' := fun T₁ T₂ => by ext v; simp
      map_smul' := fun c T => by ext v; simp }
  have hA_pow : ∀ n : ℕ, m ≤ n → A ^ n = extEnd ((A1.toLinearMap) ^ n) := by
    intro n hn
    ext v
    have hsplit := Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := v))
    rcases hsplit with ⟨vk, hvk, vu, hvu, hsum⟩
    rw [← hsum, map_add, map_add]
    have h1 : (A ^ n) vk = 0 := by
      rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
      rw [add_comm, pow_add, Module.End.mul_apply, LinearMap.mem_ker.mp hvk, map_zero]
    have h2 : (A ^ n) vu = ((A1.toLinearMap ^ n) ⟨vu, hvu⟩).val := by
      clear h1 hsum vk hvk hn
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
    have h3 : (extEnd (A1.toLinearMap ^ n)) vk = 0 := by
      simp [extEnd, hprojU_ker vk hvk]
    have h4 : (extEnd (A1.toLinearMap ^ n)) vu = ((A1.toLinearMap ^ n) ⟨vu, hvu⟩).val := by
      change ((A1.toLinearMap ^ n) (projU (⟨vu, hvu⟩ : U).val)).val = _
      rw [hprojU_subtype]
    rw [h1, h2, h3, h4]
  let r := Module.finrank K U
  let bU : Module.Basis (Fin r) K U := @finBasisOfFinite K _ U _ _ hUfin
  let toMat : Module.End K U ≃ₐ[K] Matrix (Fin r) (Fin r) K := LinearMap.toMatrixAlgEquiv bU
  let M1 : Matrix (Fin r) (Fin r) K := toMat A1.toLinearMap
  let M1inv : Matrix (Fin r) (Fin r) K := toMat A1.symm.toLinearMap
  have hM1_mul : M1 * M1inv = 1 := by
    rw [← map_mul]
    have h1 : A1.toLinearMap * A1.symm.toLinearMap = 1 := by
      apply LinearMap.ext
      intro u
      exact A1.apply_symm_apply u
    rw [h1, map_one]
  let glMatLin : (Fin (r * r + 1) → K) →ₗ[K] Matrix (Fin r) (Fin r) K :=
    { toFun := glMat
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let psi : (Fin (r * r + 1) → K) →ₗ[K] (Fin S.space.dim → K) :=
    (repLeftInv S).comp (extEnd.comp (toMat.symm.toLinearMap.comp glMatLin))
  refine ⟨⟨N, hN, r, M1, M1inv, hM1_mul, psi, ?_⟩⟩
  intro n hn x hx
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hn)
  let nP : ℕ+ := ⟨n, hnpos⟩
  have hmark_eq : i.mark (Multiplicative.ofAdd nP) = powPos a nP := by
    have hp := positive_eq_powPos (Multiplicative.ofAdd nP)
    conv_lhs => rw [hp]
    exact map_powPos i.mark _ _
  rw [hmark_eq]
  have hrep_pow : repHom S (powPos a nP) = A ^ n := by
    rw [map_powPos]
    exact powPos_eq_pow A nP
  change repLeftInv S (extEnd (toMat.symm (glMat x))) = _
  rw [hx]
  have htoMat : toMat.symm (M1 ^ n) = A1.toLinearMap ^ n := by
    rw [map_pow]
    congr 1
    exact toMat.symm_apply_apply A1.toLinearMap
  rw [htoMat, ← hA_pow n (le_trans hmN hn), ← hrep_pow, repLeftInv_repHom]

/-- Existence of `GroupData` from `FittingData`. -/
theorem exists_groupData_of_fitting (i : TestObject K Positive (fun _ => True))
    (F : FittingData K i) : Nonempty (GroupData K i) := by
  let S := i.target
  let N := F.N
  have hN : 1 ≤ N := F.hN
  let r := F.r
  let M1 := F.M1
  let M1inv := F.M1inv
  have hM1_det : M1.det * M1inv.det = 1 := by
    rw [← Matrix.det_mul, F.hM1_mul, Matrix.det_one]
  let glG := glAffineGroup K r
  let dGL : AlgGroupData glG := glAffineGroup_algGroupData K r
  let g0 : glG.space.points := ⟨glEncode M1 M1inv.det, by
    show (glMat _).det * glDetInv _ = 1
    rw [glMat_encode, glDetInv_encode]
    exact hM1_det⟩
  have hg0_pow_mat : ∀ n : ℕ, glMat (gpow dGL g0 n).val = M1 ^ n := by
    intro n
    induction n with
    | zero =>
      have hone_mat : glMat dGL.one.val = 1 := glMat_encode 1 1
      rw [gpow_zero, pow_zero]
      exact hone_mat
    | succ k ih =>
      rw [gpow_succ]
      change glMat (glEncode (glMat (gpow dGL g0 k).val * glMat g0.val) _) = M1 ^ (k + 1)
      rw [glMat_encode, ih, pow_succ]
      congr 1
      exact glMat_encode M1 M1inv.det
  let E : Set glG.space.points := { x | ∃ n : ℕ, N ≤ n ∧ x = gpow dGL g0 n }
  have hE_ne : E.Nonempty := ⟨gpow dGL g0 N, N, le_refl N, rfl⟩
  have hE_mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E := by
    rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
    exact ⟨n₁ + n₂, le_trans hn₁ (Nat.le_add_right n₁ n₂), (gpow_add dGL g0 n₁ n₂).symm⟩
  let H := zariskiClosureSemigroup glG E hE_mul
  let dH : AlgGroupData H := zariskiClosureSemigroup_algGroupData glG dGL E hE_ne hE_mul
  have hH_grp : H.IsAlgebraicGroup := algGroupData_isAlgebraicGroup dH
  have hH_mem_of_E : ∀ n : ℕ, N ≤ n → (gpow dGL g0 n).val ∈ H.space.points :=
    fun n hn => ⟨(gpow dGL g0 n).prop, fun p hp => hp (gpow dGL g0 n) ⟨n, hn, rfl⟩⟩
  let gN : H.space.points := ⟨(gpow dGL g0 N).val, hH_mem_of_E N (le_refl N)⟩
  let gN1 : H.space.points := ⟨(gpow dGL g0 (N + 1)).val, hH_mem_of_E (N + 1) (Nat.le_succ N)⟩
  let genH : H.space.points := gN1 * dH.inv gN
  have hgenH_val : genH.val = g0.val := by
    have hmul_eq : (genH * gN).val = gN1.val := by
      have : genH * gN = gN1 := by
        change (gN1 * dH.inv gN) * gN = gN1
        rw [mul_assoc, dH.inv_mul, dH.mul_one]
      rw [this]
    have h1 : (⟨genH.val, genH.prop.1⟩ * gpow dGL g0 N : glG.space.points) =
        gpow dGL g0 (N + 1) := Subtype.ext hmul_eq
    have h2 : (⟨genH.val, genH.prop.1⟩ * gpow dGL g0 N : glG.space.points) =
        g0 * gpow dGL g0 N := by
      rw [h1, add_comm, gpow_add dGL, gpow_one dGL]
    exact congrArg (Subtype.val : glG.space.points → _) (alg_mul_cancel_right dGL h2)
  have hmarkH_pow : ∀ n : ℕ, (gpow dH genH n).val = (gpow dGL g0 n).val := by
    intro n
    induction n with
    | zero =>
      have h1 : (⟨dH.one.val, dH.one.prop.1⟩ * gpow dGL g0 N : glG.space.points) =
          gpow dGL g0 N :=
        Subtype.ext (congrArg (Subtype.val : H.space.points → _) (dH.one_mul gN))
      have h2 : (⟨dH.one.val, dH.one.prop.1⟩ * gpow dGL g0 N : glG.space.points) =
          dGL.one * gpow dGL g0 N := by
        rw [h1, dGL.one_mul]
      rw [gpow_zero, gpow_zero]
      exact congrArg (Subtype.val : glG.space.points → _) (alg_mul_cancel_right dGL h2)
    | succ k ih =>
      rw [gpow_succ, gpow_succ]
      change (⟨(gpow dH genH k).val, (gpow dH genH k).prop.1⟩ *
        ⟨genH.val, genH.prop.1⟩ : glG.space.points).val = _
      have hsub1 : (⟨(gpow dH genH k).val, (gpow dH genH k).prop.1⟩ : glG.space.points) =
          gpow dGL g0 k := Subtype.ext ih
      have hsub2 : (⟨genH.val, genH.prop.1⟩ : glG.space.points) = g0 := Subtype.ext hgenH_val
      rw [hsub1, hsub2]
  let markH : Multiplicative ℤ →ₙ* H.space.points :=
    { toFun := fun z => gzpow dH genH z.toAdd
      map_mul' := fun x y => gzpow_add dH genH x.toAdd y.toAdd }
  let objH : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    ⟨H, hH_grp, markH⟩
  let psi := F.psi
  have hpsi_poly : ∀ j : Fin S.space.dim,
      ∃ p : MvPolynomial (Fin (r * r + 1)) K, ∀ x : Fin (r * r + 1) → K,
        MvPolynomial.eval x p = psi x j := fun j =>
    linearMap_eval_poly ((LinearMap.proj j).comp psi)
  have hpsi_E : ∀ (n : ℕ) (hn : N ≤ n),
      psi (gpow dGL g0 n).val =
        (i.mark (Multiplicative.ofAdd ⟨n, lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hn)⟩)).val :=
    fun n hn => F.hpsi_pow n hn (gpow dGL g0 n).val (hg0_pow_mat n)
  have hH_vanish : ∀ (p : MvPolynomial (Fin (r * r + 1)) K),
      (∀ n : ℕ, N ≤ n → MvPolynomial.eval (gpow dGL g0 n).val p = 0) →
      ∀ h : H.space.points, MvPolynomial.eval (h.val : Fin (r * r + 1) → K) p = 0 := by
    intro p hp h
    exact h.prop.2 p (by rintro _ ⟨n, hn, rfl⟩; exact hp n hn)
  have hpsi_mem : ∀ h : H.space.points, psi h.val ∈ S.space.points := by
    intro h
    rcases S.space.closed with ⟨eqS, heqS⟩
    rw [heqS]
    intro q hq
    choose pS hpS using hpsi_poly
    let qPull : MvPolynomial (Fin (r * r + 1)) K := MvPolynomial.bind₁ pS q
    have hpull_eval : ∀ x : Fin (r * r + 1) → K,
        MvPolynomial.eval x qPull = MvPolynomial.eval (psi x) q := by
      intro x
      have hfun : (fun j => MvPolynomial.eval x (pS j)) = psi x := funext (fun j => hpS j x)
      rw [eval_bind₁, hfun]
    have hzero : MvPolynomial.eval (h.val : Fin (r * r + 1) → K) qPull = 0 := by
      apply hH_vanish qPull _ h
      intro n hn
      have h1 := hpull_eval (gpow dGL g0 n).val
      have h2 := hpsi_E n hn
      have hmem : (i.mark (Multiplicative.ofAdd ⟨n, lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hn)⟩)).val ∈
          { x : Fin S.space.dim → K | ∀ p ∈ eqS, MvPolynomial.eval x p = 0 } :=
        heqS ▸ (i.mark (Multiplicative.ofAdd ⟨n, lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hn)⟩)).prop
      exact h1.trans (h2.symm ▸ hmem q hq)
    exact (hpull_eval h.val).symm.trans hzero
  let phiFun : H.space.points → S.space.points := fun h => ⟨psi h.val, hpsi_mem h⟩
  have hphi_reg : H.space.IsRegular S.space phiFun := by
    intro j
    rcases hpsi_poly j with ⟨p, hp⟩
    exact ⟨p, fun h => hp h.val⟩
  have hphi_mark : ∀ n : ℕ+, N ≤ n.val →
      phiFun (objH.mark (Multiplicative.ofAdd (n.val : ℤ))) = i.mark (Multiplicative.ofAdd n) := by
    intro n hn
    apply Subtype.ext
    change psi (gzpow dH genH (n.val : ℤ)).val = _
    rw [gzpow_ofNat, hmarkH_pow]
    exact hpsi_E n.val hn
  have hH_eq_of_E : ∀ (f₁ f₂ : H.space.points → S.space.points),
      H.space.IsRegular S.space f₁ → H.space.IsRegular S.space f₂ →
      (∀ (n : ℕ) (hn : N ≤ n),
        f₁ ⟨(gpow dGL g0 n).val, hH_mem_of_E n hn⟩ =
        f₂ ⟨(gpow dGL g0 n).val, hH_mem_of_E n hn⟩) →
      ∀ h : H.space.points, f₁ h = f₂ h := by
    intro f₁ f₂ hf₁ hf₂ hagree h
    apply Subtype.ext
    ext j
    rcases hf₁ j with ⟨p₁, hp₁⟩
    rcases hf₂ j with ⟨p₂, hp₂⟩
    let dPoly : MvPolynomial (Fin (r * r + 1)) K := p₁ - p₂
    have hev_d : ∀ x : H.space.points,
        MvPolynomial.eval (x.val : Fin (r * r + 1) → K) dPoly = (f₁ x).val j - (f₂ x).val j := by
      intro x
      change MvPolynomial.eval x.val (p₁ - p₂) = _
      rw [map_sub, hp₁ x, hp₂ x]
    have hd0 : MvPolynomial.eval (h.val : Fin (r * r + 1) → K) dPoly = 0 := by
      apply hH_vanish dPoly _ h
      intro n hn
      have h1 := hev_d ⟨(gpow dGL g0 n).val, hH_mem_of_E n hn⟩
      rw [hagree n hn, sub_self] at h1
      exact h1
    have hh := hev_d h
    rw [hd0] at hh
    exact sub_eq_zero.mp hh.symm
  have hphi_mul_left_raw : ∀ (n : ℕ+) (h : H.space.points),
      i.mark (Multiplicative.ofAdd n) * phiFun h =
        phiFun (objH.mark (Multiplicative.ofAdd (n.val : ℤ)) * h) := by
    intro n
    apply hH_eq_of_E
    · exact isRegular_comp hphi_reg (regular_mul_left S (i.mark (Multiplicative.ofAdd n)))
    · exact isRegular_comp (regular_mul_left H (objH.mark (Multiplicative.ofAdd (n.val : ℤ)))) hphi_reg
    · intro k hk
      have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hk)
      let kP : ℕ+ := ⟨k, hkpos⟩
      have harg : (⟨(gpow dGL g0 k).val, hH_mem_of_E k hk⟩ : H.space.points) =
          objH.mark (Multiplicative.ofAdd (kP.val : ℤ)) := by
        apply Subtype.ext
        change (gpow dGL g0 k).val = (gzpow dH genH (k : ℤ)).val
        rw [gzpow_ofNat, hmarkH_pow]
      rw [harg, ← map_mul, hphi_mark kP hk]
      have hnk : objH.mark (Multiplicative.ofAdd (n.val : ℤ) * Multiplicative.ofAdd (kP.val : ℤ)) =
          objH.mark (Multiplicative.ofAdd ((n + kP).val : ℤ)) := rfl
      rw [hnk, hphi_mark (n + kP) (le_trans hk (Nat.le_add_left k n.val)), ← map_mul]
      rfl
  have hphi_mul_right_raw : ∀ (h : H.space.points) (n : ℕ+),
      phiFun h * i.mark (Multiplicative.ofAdd n) =
        phiFun (h * objH.mark (Multiplicative.ofAdd (n.val : ℤ))) := by
    intro h n
    revert h
    apply hH_eq_of_E
    · exact isRegular_comp hphi_reg (regular_mul_right S (i.mark (Multiplicative.ofAdd n)))
    · exact isRegular_comp (regular_mul_right H (objH.mark (Multiplicative.ofAdd (n.val : ℤ)))) hphi_reg
    · intro k hk
      have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hk)
      let kP : ℕ+ := ⟨k, hkpos⟩
      have harg : (⟨(gpow dGL g0 k).val, hH_mem_of_E k hk⟩ : H.space.points) =
          objH.mark (Multiplicative.ofAdd (kP.val : ℤ)) := by
        apply Subtype.ext
        change (gpow dGL g0 k).val = (gzpow dH genH (k : ℤ)).val
        rw [gzpow_ofNat, hmarkH_pow]
      rw [harg, ← map_mul, hphi_mark kP hk]
      have hkn : objH.mark (Multiplicative.ofAdd (kP.val : ℤ) * Multiplicative.ofAdd (n.val : ℤ)) =
          objH.mark (Multiplicative.ofAdd ((kP + n).val : ℤ)) := rfl
      rw [hkn, hphi_mark (kP + n) (le_trans hk (Nat.le_add_right k n.val)), ← map_mul]
      rfl
  have hphi_mul : ∀ h₁ h₂ : H.space.points, phiFun (h₁ * h₂) = phiFun h₁ * phiFun h₂ := by
    intro h₁ h₂
    revert h₁
    apply hH_eq_of_E
    · exact isRegular_comp (regular_mul_right H h₂) hphi_reg
    · exact isRegular_comp hphi_reg (regular_mul_right S (phiFun h₂))
    · intro k hk
      have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hk)
      let kP : ℕ+ := ⟨k, hkpos⟩
      have harg : (⟨(gpow dGL g0 k).val, hH_mem_of_E k hk⟩ : H.space.points) =
          objH.mark (Multiplicative.ofAdd (kP.val : ℤ)) := by
        apply Subtype.ext
        change (gpow dGL g0 k).val = (gzpow dH genH (k : ℤ)).val
        rw [gzpow_ofNat, hmarkH_pow]
      rw [harg, hphi_mark kP hk, hphi_mul_left_raw kP h₂]
  exact ⟨⟨N, hN, objH, dH, ⟨phiFun, hphi_mul⟩, hphi_reg, hphi_mark,
    hphi_mul_left_raw, hphi_mul_right_raw⟩⟩

/-- Main structure theorem: every marked affine algebraic semigroup `i` receives a regular
homomorphism from an algebraic group agreeing with markings for all `n ≥ N`. -/
noncomputable def extractGroupData (i : TestObject K Positive (fun _ => True)) : GroupData K i :=
  Classical.choice (exists_groupData_of_fitting i
    (Classical.choice (@exists_fittingData K _ i (finiteDimensional_repSubmodule i.target))))

end LinearizationAndFitting

section FiniteAndExtendedTargets

/-- Multiplication on `Fin (M + 1)` representing `{∞, 1, ..., M}` with `0 = ∞`. -/
def uMul (M : ℕ) (a b : Fin (M + 1)) : Fin (M + 1) :=
  if h : a.val ≠ 0 ∧ b.val ≠ 0 ∧ a.val + b.val ≤ M then
    ⟨a.val + b.val, Nat.lt_succ_of_le h.2.2⟩
  else
    ⟨0, Nat.zero_lt_succ M⟩

theorem uMul_val (M : ℕ) (a b : Fin (M + 1)) :
    (uMul M a b).val =
      if a.val ≠ 0 ∧ b.val ≠ 0 ∧ a.val + b.val ≤ M then a.val + b.val else 0 := by
  unfold uMul
  split_ifs <;> rfl

theorem uMul_assoc (M : ℕ) (a b c : Fin (M + 1)) :
    uMul M (uMul M a b) c = uMul M a (uMul M b c) := by
  apply Fin.ext
  simp only [uMul_val]
  split_ifs <;> omega

theorem uMul_zero_left (M : ℕ) (b : Fin (M + 1)) :
    uMul M ⟨0, Nat.zero_lt_succ M⟩ b = ⟨0, Nat.zero_lt_succ M⟩ := by
  simp [uMul]

def uPoints {K : Type u} (c : ℕ ↪ K) (M : ℕ) : Set (Fin 1 → K) :=
  { x | ∃ k : Fin (M + 1), x 0 = c k.val }

noncomputable def uIdx {K : Type u} (c : ℕ ↪ K) (M : ℕ) (x : uPoints c M) : Fin (M + 1) :=
  Classical.choose x.prop

theorem uIdx_spec {K : Type u} (c : ℕ ↪ K) (M : ℕ) (x : uPoints c M) :
    x.val 0 = c (uIdx c M x).val :=
  Classical.choose_spec x.prop

theorem uIdx_eq {K : Type u} (c : ℕ ↪ K) (M : ℕ) (x : uPoints c M) (k : Fin (M + 1))
    (hk : x.val 0 = c k.val) :
    uIdx c M x = k :=
  Fin.ext (c.injective ((uIdx_spec c M x).symm.trans hk))

def uMk {K : Type u} (c : ℕ ↪ K) (M : ℕ) (k : Fin (M + 1)) : uPoints c M :=
  ⟨fun _ => c k.val, ⟨k, rfl⟩⟩

theorem uIdx_uMk {K : Type u} (c : ℕ ↪ K) (M : ℕ) (k : Fin (M + 1)) :
    uIdx c M (uMk c M k) = k :=
  uIdx_eq c M (uMk c M k) k rfl

section FiniteField

variable {K : Type u} [Field K]

theorem uPoints_closed (c : ℕ ↪ K) (M : ℕ) :
    ∃ equations : Set (MvPolynomial (Fin 1) K),
      uPoints c M = { x | ∀ p ∈ equations, MvPolynomial.eval x p = 0 } := by
  refine ⟨{∏ k : Fin (M + 1), (MvPolynomial.X 0 - MvPolynomial.C (c k.val))}, ?_⟩
  ext x
  simp only [uPoints, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_prod,
    map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero]

/-- The finite affine algebraic semigroup `U M = {∞, 1, ..., M}` embedded in `K^1` via `c`. -/
noncomputable def uSemigroup (c : ℕ ↪ K) (M : ℕ) : AffineSemigroup K where
  space := ⟨1, uPoints c M, uPoints_closed c M⟩
  semigroup :=
    { mul := fun x y => uMk c M (uMul M (uIdx c M x) (uIdx c M y))
      mul_assoc := fun x y z => Subtype.ext (by
        ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        change c (uMul M (uIdx c M (uMk c M (uMul M (uIdx c M x) (uIdx c M y)))) (uIdx c M z)).val =
          c (uMul M (uIdx c M x) (uIdx c M (uMk c M (uMul M (uIdx c M y) (uIdx c M z))))).val
        rw [uIdx_uMk, uIdx_uMk, uMul_assoc]) }
  regularMul := fun _ => by
    refine ⟨∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
      MvPolynomial.C (c (uMul M a b).val) *
      lagrangePoly c M a (MvPolynomial.X (Sum.inl 0)) *
      lagrangePoly c M b (MvPolynomial.X (Sum.inr 0)), fun x y => ?_⟩
    rw [map_sum, Finset.sum_eq_single (uIdx c M x)]
    · rw [map_sum, Finset.sum_eq_single (uIdx c M y)]
      · rw [map_mul, map_mul, MvPolynomial.eval_C,
          eval_lagrangePoly c M (uIdx c M x) (uIdx c M x) _ _ (by simp [uIdx_spec c M x]),
          eval_lagrangePoly c M (uIdx c M y) (uIdx c M y) _ _ (by simp [uIdx_spec c M y])]
        simp only [↓reduceIte, mul_one]
        rfl
      · intro b _ hb
        rw [map_mul, map_mul,
          eval_lagrangePoly c M b (uIdx c M y) _ _ (by simp [uIdx_spec c M y]),
          if_neg (Ne.symm hb), mul_zero]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    · intro a _ ha
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro b _
      rw [map_mul, map_mul,
        eval_lagrangePoly c M a (uIdx c M x) _ _ (by simp [uIdx_spec c M x]),
        if_neg (Ne.symm ha), mul_zero, zero_mul]
    · intro hx; exact absurd (Finset.mem_univ _) hx

theorem uSemigroup_mul_eval (c : ℕ ↪ K) (M : ℕ) (x y : (uSemigroup c M).space.points) :
    (x * y).val (0 : Fin 1) = c (uMul M (uIdx c M x) (uIdx c M y)).val := rfl

/-- Marked test object `uTest c M` for `U M`. -/
noncomputable def uTest (c : ℕ ↪ K) (M : ℕ) : TestObject K Positive (fun _ => True) where
  target := uSemigroup c M
  allowed := trivial
  mark :=
    let markIdx : Positive → Fin (M + 1) := fun n =>
      if h : n.toAdd.val ≤ M then ⟨n.toAdd.val, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ M⟩
    { toFun := fun n => uMk c M (markIdx n)
      map_mul' := fun m n => by
        apply Subtype.ext
        ext j
        let j' : Fin 1 := j
        have hj : j' = (0 : Fin 1) := Subsingleton.elim j' 0
        let xm : (uSemigroup c M).space.points := uMk c M (markIdx m)
        let xn : (uSemigroup c M).space.points := uMk c M (markIdx n)
        change (uMk c M (markIdx (m * n))).val j' = (xm * xn).val j'
        rw [hj]
        change c (markIdx (m * n)).val =
          c (uMul M (uIdx c M (uMk c M (markIdx m))) (uIdx c M (uMk c M (markIdx n)))).val
        rw [uIdx_uMk, uIdx_uMk]
        congr 1
        have hmi : ∀ k : Positive,
            (markIdx k).val = if k.toAdd.val ≤ M then k.toAdd.val else 0 := by
          intro k; simp only [markIdx]; split_ifs <;> rfl
        have hm : 0 < m.toAdd.val := m.toAdd.2
        have hn : 0 < n.toAdd.val := n.toAdd.2
        have hmn : (m * n).toAdd.val = m.toAdd.val + n.toAdd.val := rfl
        rw [uMul_val, hmi, hmi, hmi]
        split_ifs <;> omega }

theorem uTest_mark_eval (c : ℕ ↪ K) (M : ℕ) (n : Positive) :
    ((uTest c M).mark n).val (0 : Fin 1) = if n.toAdd.val ≤ M then c n.toAdd.val else c 0 := by
  change c (if h : n.toAdd.val ≤ M then (⟨n.toAdd.val, Nat.lt_succ_of_le h⟩ : Fin (M + 1))
    else ⟨0, Nat.zero_lt_succ M⟩).val = _
  split_ifs <;> rfl

theorem truncU_reg_aux (c : ℕ ↪ K) {M₁ M₂ : ℕ} (truncIdx : Fin (M₂ + 1) → Fin (M₁ + 1)) :
    ∃ p : MvPolynomial (Fin 1) K, ∀ x : uPoints c M₂,
      MvPolynomial.eval x.val p = c (truncIdx (uIdx c M₂ x)).val := by
  refine ⟨∑ a : Fin (M₂ + 1),
    MvPolynomial.C (c (truncIdx a).val) * lagrangePoly c M₂ a (MvPolynomial.X 0), fun x => ?_⟩
  rw [map_sum, Finset.sum_eq_single (uIdx c M₂ x)]
  · rw [map_mul, MvPolynomial.eval_C,
      eval_lagrangePoly c M₂ (uIdx c M₂ x) (uIdx c M₂ x) _ _ (by simp [uIdx_spec c M₂ x])]
    simp
  · intro a _ ha
    rw [map_mul, eval_lagrangePoly c M₂ a (uIdx c M₂ x) _ _ (by simp [uIdx_spec c M₂ x]),
      if_neg (Ne.symm ha), mul_zero]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- Truncation transition `uTest c M₂ → uTest c M₁` when `M₁ ≤ M₂`. -/
noncomputable def truncU (c : ℕ ↪ K) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    Transition (K := K) (D := Positive) (fun _ => True) := by
  let truncIdx : Fin (M₂ + 1) → Fin (M₁ + 1) := fun k =>
    if h : k.val ≤ M₁ then ⟨k.val, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ M₁⟩
  have htrunc_val : ∀ k : Fin (M₂ + 1), (truncIdx k).val = if k.val ≤ M₁ then k.val else 0 := by
    intro k; simp only [truncIdx]; split_ifs <;> rfl
  have htrunc_mul : ∀ a b : Fin (M₂ + 1),
      truncIdx (uMul M₂ a b) = uMul M₁ (truncIdx a) (truncIdx b) := by
    intro a b
    apply Fin.ext
    simp only [htrunc_val, uMul_val]
    split_ifs <;> omega
  let homFun : (uTest c M₂).target.space.points → (uTest c M₁).target.space.points := fun x =>
    uMk c M₁ (truncIdx (uIdx c M₂ x))
  have hhom_mul : ∀ x y, homFun (x * y) = homFun x * homFun y := by
    intro x y
    apply Subtype.ext
    ext j
    let j' : Fin 1 := j
    have hj : j' = (0 : Fin 1) := Subsingleton.elim j' 0
    change (homFun (x * y)).val j' = (homFun x * homFun y).val j'
    rw [hj]
    change c (truncIdx (uIdx c M₂ (uMk c M₂ (uMul M₂ (uIdx c M₂ x) (uIdx c M₂ y))))).val =
      c (uMul M₁ (uIdx c M₁ (uMk c M₁ (truncIdx (uIdx c M₂ x))))
        (uIdx c M₁ (uMk c M₁ (truncIdx (uIdx c M₂ y))))).val
    rw [uIdx_uMk, uIdx_uMk, uIdx_uMk, htrunc_mul]
  have hreg : (uTest c M₂).target.space.IsRegular (uTest c M₁).target.space homFun :=
    fun _ => truncU_reg_aux c truncIdx
  have hcomm : ∀ d : Positive, homFun ((uTest c M₂).mark d) = (uTest c M₁).mark d := by
    intro d
    apply Subtype.ext
    ext j
    let j' : Fin 1 := j
    have hj : j' = (0 : Fin 1) := Subsingleton.elim j' 0
    change (homFun ((uTest c M₂).mark d)).val j' = ((uTest c M₁).mark d).val j'
    rw [hj]
    change c (truncIdx (uIdx c M₂ ((uTest c M₂).mark d))).val = ((uTest c M₁).mark d).val (0 : Fin 1)
    rw [uTest_mark_eval c M₁ d]
    by_cases h1 : d.toAdd.val ≤ M₁
    · have h2 : d.toAdd.val ≤ M₂ := le_trans h1 hM
      have hi : uIdx c M₂ ((uTest c M₂).mark d) = ⟨d.toAdd.val, Nat.lt_succ_of_le h2⟩ :=
        uIdx_eq c M₂ _ _ (by rw [uTest_mark_eval c M₂ d, if_pos h2])
      rw [hi, if_pos h1, htrunc_val, if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : d.toAdd.val ≤ M₂
      · have hi : uIdx c M₂ ((uTest c M₂).mark d) = ⟨d.toAdd.val, Nat.lt_succ_of_le h2⟩ :=
          uIdx_eq c M₂ _ _ (by rw [uTest_mark_eval c M₂ d, if_pos h2])
        rw [hi, htrunc_val, if_neg h1]
      · have hi : uIdx c M₂ ((uTest c M₂).mark d) = ⟨0, Nat.zero_lt_succ M₂⟩ :=
          uIdx_eq c M₂ _ _ (by rw [uTest_mark_eval c M₂ d, if_neg h2])
        rw [hi, htrunc_val]
        simp
  exact ⟨uTest c M₂, uTest c M₁, ⟨homFun, hhom_mul⟩, hreg, hcomm⟩

theorem truncU_eval (c : ℕ ↪ K) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (x : (uTest c M₂).target.space.points) :
    ((truncU c hM).hom x).val (0 : Fin 1) =
      if (uIdx c M₂ x).val ≤ M₁ then c (uIdx c M₂ x).val else c 0 := by
  change c (if h : (uIdx c M₂ x).val ≤ M₁ then (⟨(uIdx c M₂ x).val, Nat.lt_succ_of_le h⟩ : Fin (M₁ + 1))
    else ⟨0, Nat.zero_lt_succ M₁⟩).val = _
  split_ifs <;> rfl

/-- Restriction of a `Multiplicative ℤ`-marked algebraic group to a `Positive`-marked semigroup. -/
abbrev restrictTestObj (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    TestObject K Positive (fun _ => True) where
  target := j.target
  allowed := trivial
  mark :=
    { toFun := fun n => j.mark (Multiplicative.ofAdd (n.toAdd.val : ℤ))
      map_mul' := fun m n => by
        rw [← map_mul]
        rfl }

/-- Point set of the extended semigroup `T_M(j) = {1, ..., M} ⊔ j.target`. -/
def extPoints (c : ℕ ↪ K) (M : ℕ) (H : AffineSemigroup K) : Set (Fin (H.space.dim + 1) → K) :=
  { z | (z 0 = c 0 ∧ (fun r => z r.succ) ∈ H.space.points) ∨
        (∃ k : Fin (M + 1), k.val ≠ 0 ∧ z 0 = c k.val ∧ ∀ r : Fin H.space.dim, z r.succ = 0) }

theorem extPoints_closed (c : ℕ ↪ K) (M : ℕ) (H : AffineSemigroup K) :
    ∃ equations : Set (MvPolynomial (Fin (H.space.dim + 1)) K),
      extPoints c M H = { z | ∀ p ∈ equations, MvPolynomial.eval z p = 0 } := by
  rcases H.space.closed with ⟨eqH, heqH⟩
  let nonZeroFins : Finset (Fin (M + 1)) := Finset.univ.erase ⟨0, Nat.zero_lt_succ M⟩
  let eq0 : MvPolynomial (Fin (H.space.dim + 1)) K :=
    ∏ k : Fin (M + 1), (MvPolynomial.X 0 - MvPolynomial.C (c k.val))
  let nzProd : MvPolynomial (Fin (H.space.dim + 1)) K :=
    ∏ k ∈ nonZeroFins, (MvPolynomial.X 0 - MvPolynomial.C (c k.val))
  let eq1 : Set (MvPolynomial (Fin (H.space.dim + 1)) K) :=
    (fun q => nzProd * MvPolynomial.rename Fin.succ q) '' eqH
  let eq2 : Set (MvPolynomial (Fin (H.space.dim + 1)) K) :=
    Set.range (fun r : Fin H.space.dim =>
      (MvPolynomial.X 0 - MvPolynomial.C (c 0)) * MvPolynomial.X r.succ)
  refine ⟨{eq0} ∪ eq1 ∪ eq2, ?_⟩
  ext z
  simp only [extPoints, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, heqH]
  constructor
  · rintro (⟨hz0, hzH⟩ | ⟨k, hk0, hzk, hzsucc⟩) p ((rfl | ⟨q, hq, rfl⟩) | ⟨r, rfl⟩)
    · simp only [eq0, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.zero_lt_succ M⟩) (by simp [hz0])
    · simp only [map_mul, MvPolynomial.eval_rename]
      have : MvPolynomial.eval (z ∘ Fin.succ) q = 0 := hzH q hq
      rw [this, mul_zero]
    · simp [hz0]
    · simp only [eq0, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hzk])
    · simp only [map_mul, nzProd, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      have hkmem : k ∈ nonZeroFins :=
        Finset.mem_erase.mpr ⟨fun h => hk0 (congrArg Fin.val h), Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hkmem (by simp [hzk]), zero_mul]
    · simp [hzsucc r]
  · intro hz
    have h0 := hz eq0 (Or.inl (Or.inl rfl))
    simp only [eq0, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] at h0
    rcases h0 with ⟨k, hzk⟩
    by_cases hk0 : k.val = 0
    · left
      rw [hk0] at hzk
      refine ⟨hzk, fun q hq => ?_⟩
      have hq0 := hz _ (Or.inl (Or.inr ⟨q, hq, rfl⟩))
      simp only [map_mul, MvPolynomial.eval_rename, nzProd, map_prod, map_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C] at hq0
      have hnz : (∏ j ∈ nonZeroFins, (z 0 - c j.val)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        rw [hzk]
        exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (c.injective h).symm))
      exact (mul_eq_zero.mp hq0).resolve_left hnz
    · right
      refine ⟨k, hk0, hzk, fun r => ?_⟩
      have hr0 := hz _ (Or.inr ⟨r, rfl⟩)
      simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hr0
      have hne : z 0 - c 0 ≠ 0 := by
        rw [hzk]
        exact sub_ne_zero.mpr (fun h => hk0 (c.injective h))
      exact (mul_eq_zero.mp hr0).resolve_left hne

theorem extPoints_exists_idx (c : ℕ ↪ K) (M : ℕ) {H : AffineSemigroup K} (z : extPoints c M H) :
    ∃ k : Fin (M + 1), z.val 0 = c k.val := by
  rcases z.prop with ⟨hz0, _⟩ | ⟨k, _, hzk, _⟩
  · exact ⟨⟨0, Nat.zero_lt_succ M⟩, hz0⟩
  · exact ⟨k, hzk⟩

noncomputable def extIdx (c : ℕ ↪ K) (M : ℕ) {H : AffineSemigroup K} (z : extPoints c M H) :
    Fin (M + 1) :=
  Classical.choose (extPoints_exists_idx c M z)

theorem extIdx_spec (c : ℕ ↪ K) (M : ℕ) {H : AffineSemigroup K} (z : extPoints c M H) :
    z.val 0 = c (extIdx c M z).val :=
  Classical.choose_spec (extPoints_exists_idx c M z)

theorem extIdx_eq (c : ℕ ↪ K) (M : ℕ) {H : AffineSemigroup K} (z : extPoints c M H)
    (k : Fin (M + 1)) (hk : z.val 0 = c k.val) :
    extIdx c M z = k :=
  Fin.ext (c.injective ((extIdx_spec c M z).symm.trans hk))

def extMkFin (c : ℕ ↪ K) (M : ℕ) {H : AffineSemigroup K} (k : Fin (M + 1)) (hk : k.val ≠ 0) :
    extPoints c M H :=
  ⟨Fin.cons (c k.val) (fun _ => 0), Or.inr ⟨k, hk, rfl, fun _ => rfl⟩⟩

def extMkGrp (c : ℕ ↪ K) (M : ℕ) {H : AffineSemigroup K} (h : H.space.points) :
    extPoints c M H :=
  ⟨Fin.cons (c 0) h.val, Or.inl ⟨rfl, h.prop⟩⟩

noncomputable def extToH (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (z : extPoints c M j.target) : j.target.space.points :=
  if h0 : (extIdx c M z).val = 0 then
    ⟨fun r => z.val r.succ, by
      rcases z.prop with ⟨_, hzH⟩ | ⟨k, hk0, hzk, _⟩
      · exact hzH
      · exfalso
        have := extIdx_eq c M z k hzk
        rw [this] at h0
        exact hk0 h0⟩
  else
    j.mark (Multiplicative.ofAdd ((extIdx c M z).val : ℤ))

theorem extToH_mkFin (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (k : Fin (M + 1)) (hk : k.val ≠ 0) :
    extToH c M j (extMkFin c M k hk) = j.mark (Multiplicative.ofAdd (k.val : ℤ)) := by
  have hi : extIdx c M (extMkFin c M (H := j.target) k hk) = k :=
    extIdx_eq c M (extMkFin c M k hk) k rfl
  simp [extToH, hi, hk]

theorem extToH_mkGrp (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (h : j.target.space.points) :
    extToH c M j (extMkGrp c M h) = h := by
  have hi : (extIdx c M (extMkGrp c M (H := j.target) h)).val = 0 :=
    congrArg Fin.val (extIdx_eq c M (extMkGrp c M h) ⟨0, Nat.zero_lt_succ M⟩ rfl)
  unfold extToH
  rw [dif_pos hi]
  rfl

theorem ext_eta (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (z : extPoints c M j.target) :
    z = if h0 : (extIdx c M z).val = 0 then extMkGrp c M (extToH c M j z)
        else extMkFin c M (extIdx c M z) h0 := by
  split_ifs with h0
  · apply Subtype.ext
    ext k
    refine Fin.cases ?_ (fun r => ?_) k
    · simp [extMkGrp, extIdx_spec c M z, h0]
    · simp [extMkGrp, extToH, h0]
  · apply Subtype.ext
    ext k
    refine Fin.cases ?_ (fun r => ?_) k
    · simp [extMkFin, extIdx_spec c M z]
    · rcases z.prop with ⟨hz0, _⟩ | ⟨k', _, hzk', hzsucc⟩
      · exfalso
        have := extIdx_eq c M z ⟨0, Nat.zero_lt_succ M⟩ hz0
        exact h0 (congrArg Fin.val this)
      · simp [extMkFin, hzsucc r]

noncomputable def extMulFun (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (x y : extPoints c M j.target) : extPoints c M j.target :=
  if h : (uMul M (extIdx c M x) (extIdx c M y)).val = 0 then
    extMkGrp c M (extToH c M j x * extToH c M j y)
  else
    extMkFin c M (uMul M (extIdx c M x) (extIdx c M y)) h

theorem extIdx_mulFun (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (x y : extPoints c M j.target) :
    extIdx c M (extMulFun c M j x y) = uMul M (extIdx c M x) (extIdx c M y) := by
  unfold extMulFun
  split_ifs with h
  · apply extIdx_eq
    change c 0 = c (uMul M (extIdx c M x) (extIdx c M y)).val
    rw [h]
  · exact extIdx_eq c M (extMkFin c M _ h) _ rfl

theorem extToH_mulFun (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (x y : extPoints c M j.target) :
    extToH c M j (extMulFun c M j x y) = extToH c M j x * extToH c M j y := by
  unfold extMulFun
  split_ifs with h
  · exact extToH_mkGrp c M j _
  · rw [extToH_mkFin]
    have hne : (extIdx c M x).val ≠ 0 ∧ (extIdx c M y).val ≠ 0 ∧
        (extIdx c M x).val + (extIdx c M y).val ≤ M := by
      rw [uMul_val] at h
      split_ifs at h with hc
      · exact hc
      · exact absurd rfl h
    have huval : (uMul M (extIdx c M x) (extIdx c M y)).val =
        (extIdx c M x).val + (extIdx c M y).val := by
      rw [uMul_val, if_pos hne]
    have hx : extToH c M j x = j.mark (Multiplicative.ofAdd ((extIdx c M x).val : ℤ)) := by
      simp [extToH, hne.1]
    have hy : extToH c M j y = j.mark (Multiplicative.ofAdd ((extIdx c M y).val : ℤ)) := by
      simp [extToH, hne.2.1]
    rw [hx, hy, huval, ← map_mul]
    rfl

theorem ext_eq_of_idx_toH (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    {a b : extPoints c M j.target}
    (hi : extIdx c M a = extIdx c M b)
    (hh : extToH c M j a = extToH c M j b) : a = b := by
  rw [ext_eta c M j a, ext_eta c M j b]
  by_cases ha : (extIdx c M a).val = 0
  · have hb : (extIdx c M b).val = 0 := by rw [← hi]; exact ha
    rw [dif_pos ha, dif_pos hb, hh]
  · have hb : (extIdx c M b).val ≠ 0 := by rw [← hi]; exact ha
    rw [dif_neg ha, dif_neg hb]
    apply Subtype.ext
    ext k
    refine Fin.cases ?_ (fun r => ?_) k
    · change c (extIdx c M a).val = c (extIdx c M b).val
      rw [hi]
    · rfl

/-- The extended affine algebraic semigroup `T_M(j) = {1, ..., M} ⊔ j.target`. -/
noncomputable def extendedSemigroup (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    AffineSemigroup K where
  space := ⟨j.target.space.dim + 1, extPoints c M j.target, extPoints_closed c M j.target⟩
  semigroup :=
    { mul := extMulFun c M j
      mul_assoc := fun x y z => by
        apply ext_eq_of_idx_toH c M j
        · change extIdx c M (extMulFun c M j (extMulFun c M j x y) z) =
            extIdx c M (extMulFun c M j x (extMulFun c M j y z))
          rw [extIdx_mulFun, extIdx_mulFun, extIdx_mulFun, extIdx_mulFun, uMul_assoc]
        · change extToH c M j (extMulFun c M j (extMulFun c M j x y) z) =
            extToH c M j (extMulFun c M j x (extMulFun c M j y z))
          rw [extToH_mulFun, extToH_mulFun, extToH_mulFun, extToH_mulFun, mul_assoc] }
  regularMul := fun k => by
    refine Fin.cases ?_ (fun r => ?_) k
    · refine ⟨∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
        MvPolynomial.C (c (uMul M a b).val) *
        lagrangePoly c M a (MvPolynomial.X (Sum.inl 0)) *
        lagrangePoly c M b (MvPolynomial.X (Sum.inr 0)), fun x y => ?_⟩
      rw [map_sum, Finset.sum_eq_single (extIdx c M x)]
      · rw [map_sum, Finset.sum_eq_single (extIdx c M y)]
        · rw [map_mul, map_mul, MvPolynomial.eval_C,
            eval_lagrangePoly c M (extIdx c M x) (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
            eval_lagrangePoly c M (extIdx c M y) (extIdx c M y) _ _ (by simp [extIdx_spec c M y])]
          simp only [↓reduceIte, mul_one]
          change _ = (extMulFun c M j x y).val (0 : Fin (j.target.space.dim + 1))
          rw [extIdx_spec c M (extMulFun c M j x y), extIdx_mulFun]
        · intro b _ hb
          rw [map_mul, map_mul,
            eval_lagrangePoly c M b (extIdx c M y) _ _ (by simp [extIdx_spec c M y]),
            if_neg (Ne.symm hb), mul_zero]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      · intro a _ ha
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro b _
        rw [map_mul, map_mul,
          eval_lagrangePoly c M a (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
          if_neg (Ne.symm ha), mul_zero, zero_mul]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · rcases j.target.regularMul r with ⟨pH, hpH⟩
      let p00 : MvPolynomial (Fin (j.target.space.dim + 1) ⊕ Fin (j.target.space.dim + 1)) K :=
        MvPolynomial.rename (Sum.map Fin.succ Fin.succ) pH
      let pLeft : Fin (M + 1) →
          MvPolynomial (Fin (j.target.space.dim + 1) ⊕ Fin (j.target.space.dim + 1)) K := fun a =>
        MvPolynomial.bind₁
          (Sum.elim
            (fun i => MvPolynomial.C ((j.mark (Multiplicative.ofAdd (a.val : ℤ))).val i))
            (fun i => MvPolynomial.X (Sum.inr i.succ)))
          pH
      let pRight : Fin (M + 1) →
          MvPolynomial (Fin (j.target.space.dim + 1) ⊕ Fin (j.target.space.dim + 1)) K := fun b =>
        MvPolynomial.bind₁
          (Sum.elim
            (fun i => MvPolynomial.X (Sum.inl i.succ))
            (fun i => MvPolynomial.C ((j.mark (Multiplicative.ofAdd (b.val : ℤ))).val i)))
          pH
      let pAB : Fin (M + 1) → Fin (M + 1) →
          MvPolynomial (Fin (j.target.space.dim + 1) ⊕ Fin (j.target.space.dim + 1)) K := fun a b =>
        if a.val = 0 ∧ b.val = 0 then p00
        else if a.val ≠ 0 ∧ b.val = 0 then pLeft a
        else if a.val = 0 ∧ b.val ≠ 0 then pRight b
        else if (uMul M a b).val = 0 then
          MvPolynomial.C ((j.mark (Multiplicative.ofAdd ((a.val + b.val : ℕ) : ℤ))).val r)
        else 0
      refine ⟨∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
        pAB a b *
        lagrangePoly c M a (MvPolynomial.X (Sum.inl 0)) *
        lagrangePoly c M b (MvPolynomial.X (Sum.inr 0)), fun x y => ?_⟩
      rw [map_sum, Finset.sum_eq_single (extIdx c M x)]
      · rw [map_sum, Finset.sum_eq_single (extIdx c M y)]
        · rw [map_mul, map_mul,
            eval_lagrangePoly c M (extIdx c M x) (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
            eval_lagrangePoly c M (extIdx c M y) (extIdx c M y) _ _ (by simp [extIdx_spec c M y])]
          simp only [↓reduceIte, mul_one]
          by_cases ha : (extIdx c M x).val = 0 <;> by_cases hb : (extIdx c M y).val = 0
          · have hab0 : (uMul M (extIdx c M x) (extIdx c M y)).val = 0 := by simp [uMul, ha]
            have hL : MvPolynomial.eval (Sum.elim x.val y.val) (pAB (extIdx c M x) (extIdx c M y)) =
                (extToH c M j x * extToH c M j y).val r := by
              simp only [pAB, ha, hb, and_self, ↓reduceIte, p00, MvPolynomial.eval_rename]
              have harg : Sum.elim x.val y.val ∘ Sum.map Fin.succ Fin.succ =
                  Sum.elim (extToH c M j x).val (extToH c M j y).val := by
                ext (i | i) <;> simp [extToH, ha, hb]
              rw [harg, hpH (extToH c M j x) (extToH c M j y)]
            rw [hL]
            change _ = (extMulFun c M j x y).val r.succ
            simp [extMulFun, hab0, extMkGrp]
          · have hab0 : (uMul M (extIdx c M x) (extIdx c M y)).val = 0 := by simp [uMul, ha]
            have hL : MvPolynomial.eval (Sum.elim x.val y.val) (pAB (extIdx c M x) (extIdx c M y)) =
                (extToH c M j x * extToH c M j y).val r := by
              have hp : pAB (extIdx c M x) (extIdx c M y) = pRight (extIdx c M y) := by
                dsimp only [pAB]
                rw [if_neg (fun h => hb h.2), if_neg (fun h => h.1 ha), if_pos ⟨ha, hb⟩]
              rw [hp]
              dsimp only [pRight]
              rw [eval_bind₁]
              have harg : (fun i => MvPolynomial.eval (Sum.elim x.val y.val)
                  (Sum.elim (fun i => MvPolynomial.X (Sum.inl i.succ))
                    (fun i => MvPolynomial.C
                      ((j.mark (Multiplicative.ofAdd ((extIdx c M y).val : ℤ))).val i)) i)) =
                  Sum.elim (extToH c M j x).val (extToH c M j y).val := by
                ext (i | i) <;> simp [extToH, ha, hb]
              rw [harg, hpH (extToH c M j x) (extToH c M j y)]
            rw [hL]
            change _ = (extMulFun c M j x y).val r.succ
            simp [extMulFun, hab0, extMkGrp]
          · have hab0 : (uMul M (extIdx c M x) (extIdx c M y)).val = 0 := by simp [uMul, hb]
            have hL : MvPolynomial.eval (Sum.elim x.val y.val) (pAB (extIdx c M x) (extIdx c M y)) =
                (extToH c M j x * extToH c M j y).val r := by
              have hp : pAB (extIdx c M x) (extIdx c M y) = pLeft (extIdx c M x) := by
                dsimp only [pAB]
                rw [if_neg (fun h => ha h.1), if_pos ⟨ha, hb⟩]
              rw [hp]
              dsimp only [pLeft]
              rw [eval_bind₁]
              have harg : (fun i => MvPolynomial.eval (Sum.elim x.val y.val)
                  (Sum.elim
                    (fun i => MvPolynomial.C
                      ((j.mark (Multiplicative.ofAdd ((extIdx c M x).val : ℤ))).val i))
                    (fun i => MvPolynomial.X (Sum.inr i.succ)) i)) =
                  Sum.elim (extToH c M j x).val (extToH c M j y).val := by
                ext (i | i) <;> simp [extToH, ha, hb]
              rw [harg, hpH (extToH c M j x) (extToH c M j y)]
            rw [hL]
            change _ = (extMulFun c M j x y).val r.succ
            simp [extMulFun, hab0, extMkGrp]
          · by_cases hab0 : (uMul M (extIdx c M x) (extIdx c M y)).val = 0
            · simp only [pAB, ha, hb, and_false, false_and, hab0, ↓reduceIte, MvPolynomial.eval_C]
              change _ = (extMulFun c M j x y).val r.succ
              simp only [extMulFun, hab0, ↓reduceDIte, extMkGrp, Fin.cons_succ]
              have hmul_toH : extToH c M j x * extToH c M j y =
                  j.mark (Multiplicative.ofAdd (((extIdx c M x).val + (extIdx c M y).val : ℕ) : ℤ)) := by
                simp only [extToH, ha, hb, ↓reduceDIte, ← map_mul]
                rfl
              rw [hmul_toH]
            · simp only [pAB, ha, hb, and_false, false_and, hab0, ↓reduceIte, map_zero]
              change 0 = (extMulFun c M j x y).val r.succ
              simp [extMulFun, hab0, extMkFin]
        · intro b _ hb
          rw [map_mul, map_mul,
            eval_lagrangePoly c M b (extIdx c M y) _ _ (by simp [extIdx_spec c M y]),
            if_neg (Ne.symm hb), mul_zero]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      · intro a _ ha
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro b _
        rw [map_mul, map_mul,
          eval_lagrangePoly c M a (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
          if_neg (Ne.symm ha), mul_zero, zero_mul]
      · intro hx; exact absurd (Finset.mem_univ _) hx

noncomputable def extendedMark (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (n : Positive) : extPoints c M j.target :=
  if h : n.toAdd.val ≤ M then
    extMkFin c M ⟨n.toAdd.val, Nat.lt_succ_of_le h⟩ (Nat.ne_of_gt n.toAdd.2)
  else
    extMkGrp c M (j.mark (Multiplicative.ofAdd (n.toAdd.val : ℤ)))

theorem extIdx_extendedMark (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) (n : Positive) :
    extIdx c M (extendedMark c M j n) =
      if h : n.toAdd.val ≤ M then ⟨n.toAdd.val, Nat.lt_succ_of_le h⟩
      else ⟨0, Nat.zero_lt_succ M⟩ := by
  by_cases h : n.toAdd.val ≤ M
  · simp only [extendedMark, h, ↓reduceDIte]
    exact extIdx_eq c M _ _ rfl
  · simp only [extendedMark, h, ↓reduceDIte]
    exact extIdx_eq c M _ _ rfl

theorem extToH_extendedMark (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) (n : Positive) :
    extToH c M j (extendedMark c M j n) = j.mark (Multiplicative.ofAdd (n.toAdd.val : ℤ)) := by
  by_cases h : n.toAdd.val ≤ M
  · simp only [extendedMark, h, ↓reduceDIte]
    exact extToH_mkFin c M j _ _
  · simp only [extendedMark, h, ↓reduceDIte]
    exact extToH_mkGrp c M j _

/-- The marked test object `extendedTest c M j`. -/
noncomputable def extendedTest (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    TestObject K Positive (fun _ => True) where
  target := extendedSemigroup c M j
  allowed := trivial
  mark :=
    { toFun := extendedMark c M j
      map_mul' := fun m n => by
        change extendedMark c M j (m * n) = extMulFun c M j (extendedMark c M j m) (extendedMark c M j n)
        unfold extMulFun
        have hval : ∀ k : Positive,
            (extIdx c M (extendedMark c M j k)).val = if k.toAdd.val ≤ M then k.toAdd.val else 0 := by
          intro k; rw [extIdx_extendedMark]; split_ifs <;> rfl
        have hu : uMul M (extIdx c M (extendedMark c M j m)) (extIdx c M (extendedMark c M j n)) =
            extIdx c M (extendedMark c M j (m * n)) := by
          apply Fin.ext
          rw [uMul_val, hval, hval, hval]
          have hm : 0 < m.toAdd.val := m.toAdd.2
          have hn : 0 < n.toAdd.val := n.toAdd.2
          have hmn : (m * n).toAdd.val = m.toAdd.val + n.toAdd.val := rfl
          split_ifs <;> omega
        have hmulH : extToH c M j (extendedMark c M j m) * extToH c M j (extendedMark c M j n) =
            extToH c M j (extendedMark c M j (m * n)) := by
          rw [extToH_extendedMark, extToH_extendedMark, extToH_extendedMark, ← map_mul]
          rfl
        rw [hu, hmulH]
        exact ext_eta c M j (extendedMark c M j (m * n)) }

/-- Transition `extendedTest c M j → uTest c M`. -/
noncomputable def extendedToU (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    Transition (K := K) (D := Positive) (fun _ => True) where
  source := extendedTest c M j
  destination := uTest c M
  hom :=
    { toFun := fun x => ⟨fun _ => x.val (0 : Fin (j.target.space.dim + 1)),
        ⟨extIdx c M x, extIdx_spec c M x⟩⟩
      map_mul' := fun x y => by
        apply Subtype.ext
        ext k
        let k' : Fin 1 := k
        have hk : k' = (0 : Fin 1) := Subsingleton.elim k' 0
        let x' : extPoints c M j.target := x
        let y' : extPoints c M j.target := y
        let fx : (uSemigroup c M).space.points :=
          ⟨fun _ => x'.val (0 : Fin (j.target.space.dim + 1)), ⟨extIdx c M x', extIdx_spec c M x'⟩⟩
        let fy : (uSemigroup c M).space.points :=
          ⟨fun _ => y'.val (0 : Fin (j.target.space.dim + 1)), ⟨extIdx c M y', extIdx_spec c M y'⟩⟩
        change (extMulFun c M j x' y').val (0 : Fin (j.target.space.dim + 1)) = (fx * fy).val k'
        rw [hk]
        change (extMulFun c M j x' y').val (0 : Fin (j.target.space.dim + 1)) =
          c (uMul M (uIdx c M fx) (uIdx c M fy)).val
        rw [extIdx_spec c M (extMulFun c M j x' y'), extIdx_mulFun,
          uIdx_eq c M fx (extIdx c M x') (extIdx_spec c M x'),
          uIdx_eq c M fy (extIdx c M y') (extIdx_spec c M y')] }
  regular := fun _ =>
    ⟨MvPolynomial.X (0 : Fin (j.target.space.dim + 1)), fun _ => MvPolynomial.eval_X _⟩
  commutes := fun n => by
    apply Subtype.ext
    ext k
    let k' : Fin 1 := k
    have hk : k' = (0 : Fin 1) := Subsingleton.elim k' 0
    change (extendedMark c M j n).val (0 : Fin (j.target.space.dim + 1)) =
      ((uTest c M).mark n).val k'
    rw [hk, uTest_mark_eval c M n, extIdx_spec c M (extendedMark c M j n), extIdx_extendedMark]
    split_ifs <;> rfl

theorem extendedToH_reg_aux (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (r : Fin j.target.space.dim) :
    ∃ p : MvPolynomial (Fin (j.target.space.dim + 1)) K,
      ∀ x : extPoints c M j.target, MvPolynomial.eval x.val p = (extToH c M j x).val r := by
  let nonZeroFins : Finset (Fin (M + 1)) := Finset.univ.erase ⟨0, Nat.zero_lt_succ M⟩
  refine ⟨lagrangePoly c M ⟨0, Nat.zero_lt_succ M⟩ (MvPolynomial.X 0) * MvPolynomial.X r.succ +
    ∑ k ∈ nonZeroFins,
      MvPolynomial.C ((j.mark (Multiplicative.ofAdd (k.val : ℤ))).val r) *
      lagrangePoly c M k (MvPolynomial.X 0), fun x => ?_⟩
  rw [map_add, map_mul, MvPolynomial.eval_X, map_sum,
    eval_lagrangePoly c M ⟨0, Nat.zero_lt_succ M⟩ (extIdx c M x) _ _ (by simp [extIdx_spec c M x])]
  by_cases h0 : (extIdx c M x).val = 0
  · have hi0 : extIdx c M x = ⟨0, Nat.zero_lt_succ M⟩ := Fin.ext h0
    rw [if_pos hi0, one_mul]
    have hsum0 : (∑ k ∈ nonZeroFins, MvPolynomial.eval x.val
        (MvPolynomial.C ((j.mark (Multiplicative.ofAdd (k.val : ℤ))).val r) *
        lagrangePoly c M k (MvPolynomial.X 0))) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [map_mul, eval_lagrangePoly c M k (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
        if_neg (fun heq => (Finset.mem_erase.mp hk).1 (heq.symm.trans hi0)), mul_zero]
    rw [hsum0, add_zero]
    simp [extToH, h0]
  · have hi0 : extIdx c M x ≠ ⟨0, Nat.zero_lt_succ M⟩ := fun h => h0 (congrArg Fin.val h)
    rw [if_neg hi0, zero_mul, zero_add]
    have hmem : extIdx c M x ∈ nonZeroFins := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (extIdx c M x)]
    · rw [map_mul, MvPolynomial.eval_C,
        eval_lagrangePoly c M (extIdx c M x) (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
        if_pos rfl, mul_one]
      simp [extToH, h0]
    · intro k _ hk
      rw [map_mul, eval_lagrangePoly c M k (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
        if_neg (Ne.symm hk), mul_zero]
    · intro hx; exact absurd hmem hx

/-- Transition `extendedTest c M j → restrictTestObj j`. -/
noncomputable def extendedToH (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    Transition (K := K) (D := Positive) (fun _ => True) where
  source := extendedTest c M j
  destination := restrictTestObj j
  hom := ⟨extToH c M j, extToH_mulFun c M j⟩
  regular := fun r => extendedToH_reg_aux c M j r
  commutes := extToH_extendedMark c M j

def extToTargetAux (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (i : TestObject K Positive (fun _ => True))
    (phi : j.target.space.points →ₙ* i.target.space.points)
    (idx : Fin (M + 1)) (hVal : j.target.space.points) : i.target.space.points :=
  if h0 : idx.val = 0 then
    phi hVal
  else
    i.mark (Multiplicative.ofAdd ⟨idx.val, Nat.pos_of_ne_zero h0⟩)

noncomputable def extendedToTargetFun (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (i : TestObject K Positive (fun _ => True))
    (phi : j.target.space.points →ₙ* i.target.space.points)
    (x : extPoints c M j.target) : i.target.space.points :=
  extToTargetAux M j i phi (extIdx c M x) (extToH c M j x)

theorem extendedToTargetFun_mul (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (i : TestObject K Positive (fun _ => True))
    (phi : j.target.space.points →ₙ* i.target.space.points)
    (hphi_mark : ∀ n : ℕ+, M < n.val →
      phi (j.mark (Multiplicative.ofAdd (n.val : ℤ))) = i.mark (Multiplicative.ofAdd n))
    (hphi_left : ∀ (n : ℕ+) (h : j.target.space.points),
      i.mark (Multiplicative.ofAdd n) * phi h =
        phi (j.mark (Multiplicative.ofAdd (n.val : ℤ)) * h))
    (hphi_right : ∀ (h : j.target.space.points) (n : ℕ+),
      phi h * i.mark (Multiplicative.ofAdd n) =
        phi (h * j.mark (Multiplicative.ofAdd (n.val : ℤ))))
    (x y : extPoints c M j.target) :
    extendedToTargetFun c M j i phi (extMulFun c M j x y) =
      extendedToTargetFun c M j i phi x * extendedToTargetFun c M j i phi y := by
  unfold extendedToTargetFun
  rw [extIdx_mulFun, extToH_mulFun]
  unfold extToTargetAux
  by_cases hx : (extIdx c M x).val = 0 <;> by_cases hy : (extIdx c M y).val = 0
  · have hxy : (uMul M (extIdx c M x) (extIdx c M y)).val = 0 := by simp [uMul, hx]
    simp [hx, hy, hxy, map_mul]
  · have hxy : (uMul M (extIdx c M x) (extIdx c M y)).val = 0 := by simp [uMul, hx]
    simp only [hx, hy, hxy, ↓reduceDIte]
    have htoHy : extToH c M j y = j.mark (Multiplicative.ofAdd ((extIdx c M y).val : ℤ)) := by
      simp [extToH, hy]
    rw [htoHy]
    exact (hphi_right (extToH c M j x) ⟨(extIdx c M y).val, Nat.pos_of_ne_zero hy⟩).symm
  · have hxy : (uMul M (extIdx c M x) (extIdx c M y)).val = 0 := by simp [uMul, hy]
    simp only [hx, hy, hxy, ↓reduceDIte]
    have htoHx : extToH c M j x = j.mark (Multiplicative.ofAdd ((extIdx c M x).val : ℤ)) := by
      simp [extToH, hx]
    rw [htoHx]
    exact (hphi_left ⟨(extIdx c M x).val, Nat.pos_of_ne_zero hx⟩ (extToH c M j y)).symm
  · simp only [hx, hy, ↓reduceDIte]
    have hpos_sum : 0 < (extIdx c M x).val + (extIdx c M y).val :=
      Nat.add_pos_left (Nat.pos_of_ne_zero hx) _
    let sP : ℕ+ := ⟨(extIdx c M x).val + (extIdx c M y).val, hpos_sum⟩
    have hmark_sum : i.mark (Multiplicative.ofAdd ⟨(extIdx c M x).val, Nat.pos_of_ne_zero hx⟩) *
        i.mark (Multiplicative.ofAdd ⟨(extIdx c M y).val, Nat.pos_of_ne_zero hy⟩) =
        i.mark (Multiplicative.ofAdd sP) := by
      rw [← map_mul]; rfl
    rw [hmark_sum]
    by_cases hle : (extIdx c M x).val + (extIdx c M y).val ≤ M
    · have huval : (uMul M (extIdx c M x) (extIdx c M y)).val =
          (extIdx c M x).val + (extIdx c M y).val := by
        rw [uMul_val, if_pos ⟨hx, hy, hle⟩]
      have hune : (uMul M (extIdx c M x) (extIdx c M y)).val ≠ 0 := by rw [huval]; omega
      rw [dif_neg hune]
      congr 2; exact Subtype.ext huval
    · have hu0 : (uMul M (extIdx c M x) (extIdx c M y)).val = 0 := by
        rw [uMul_val, if_neg (fun h => hle h.2.2)]
      rw [dif_pos hu0]
      have htoHxy : extToH c M j x * extToH c M j y = j.mark (Multiplicative.ofAdd (sP.val : ℤ)) := by
        simp only [extToH, hx, hy, ↓reduceDIte, ← map_mul]
        rfl
      rw [htoHxy, hphi_mark sP (Nat.lt_of_not_le hle)]

theorem extendedToTargetFun_reg (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (i : TestObject K Positive (fun _ => True))
    (phi : j.target.space.points →ₙ* i.target.space.points)
    (hphi_reg : j.target.space.IsRegular i.target.space phi)
    (r : Fin i.target.space.dim) :
    ∃ p : MvPolynomial (Fin (j.target.space.dim + 1)) K,
      ∀ x : extPoints c M j.target,
        MvPolynomial.eval x.val p = (extendedToTargetFun c M j i phi x).val r := by
  let nonZeroFins : Finset (Fin (M + 1)) := Finset.univ.erase ⟨0, Nat.zero_lt_succ M⟩
  rcases hphi_reg r with ⟨pPhi, hpPhi⟩
  refine ⟨lagrangePoly c M ⟨0, Nat.zero_lt_succ M⟩ (MvPolynomial.X 0) *
      MvPolynomial.rename Fin.succ pPhi +
    ∑ k ∈ nonZeroFins,
      MvPolynomial.C
        (if hk : k.val = 0 then (0 : K) else
          (i.mark (Multiplicative.ofAdd ⟨k.val, Nat.pos_of_ne_zero hk⟩)).val r) *
      lagrangePoly c M k (MvPolynomial.X 0), fun x => ?_⟩
  rw [map_add, map_mul, MvPolynomial.eval_rename, map_sum,
    eval_lagrangePoly c M ⟨0, Nat.zero_lt_succ M⟩ (extIdx c M x) _ _ (by simp [extIdx_spec c M x])]
  by_cases h0 : (extIdx c M x).val = 0
  · have hi0 : extIdx c M x = ⟨0, Nat.zero_lt_succ M⟩ := Fin.ext h0
    rw [if_pos hi0, one_mul]
    have hsum0 : (∑ k ∈ nonZeroFins, MvPolynomial.eval x.val
        (MvPolynomial.C (if hk : k.val = 0 then (0 : K) else
          (i.mark (Multiplicative.ofAdd ⟨k.val, Nat.pos_of_ne_zero hk⟩)).val r) *
        lagrangePoly c M k (MvPolynomial.X 0))) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [map_mul, eval_lagrangePoly c M k (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
        if_neg (fun heq => (Finset.mem_erase.mp hk).1 (heq.symm.trans hi0)), mul_zero]
    rw [hsum0, add_zero]
    have hval : (extToH c M j x).val = x.val ∘ Fin.succ := by simp [extToH, h0]; rfl
    rw [← hval, hpPhi (extToH c M j x)]
    simp [extendedToTargetFun, extToTargetAux, h0]
  · have hi0 : extIdx c M x ≠ ⟨0, Nat.zero_lt_succ M⟩ := fun h => h0 (congrArg Fin.val h)
    rw [if_neg hi0, zero_mul, zero_add]
    have hmem : extIdx c M x ∈ nonZeroFins := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (extIdx c M x)]
    · rw [map_mul, MvPolynomial.eval_C,
        eval_lagrangePoly c M (extIdx c M x) (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
        if_pos rfl, mul_one]
      simp [extendedToTargetFun, extToTargetAux, h0]
    · intro k _ hk
      rw [map_mul, eval_lagrangePoly c M k (extIdx c M x) _ _ (by simp [extIdx_spec c M x]),
        if_neg (Ne.symm hk), mul_zero]
    · intro hx; exact absurd hmem hx

theorem extendedToTargetFun_comm (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (i : TestObject K Positive (fun _ => True))
    (phi : j.target.space.points →ₙ* i.target.space.points)
    (hphi_mark : ∀ n : ℕ+, M < n.val →
      phi (j.mark (Multiplicative.ofAdd (n.val : ℤ))) = i.mark (Multiplicative.ofAdd n))
    (n : Positive) :
    extendedToTargetFun c M j i phi (extendedMark c M j n) = i.mark n := by
  unfold extendedToTargetFun
  rw [extIdx_extendedMark, extToH_extendedMark]
  by_cases hle : n.toAdd.val ≤ M
  · rw [dif_pos hle]
    unfold extToTargetAux
    split_ifs with h0
    · exact absurd h0 (Nat.ne_of_gt n.toAdd.2)
    · rfl
  · rw [dif_neg hle]
    unfold extToTargetAux
    split_ifs with h0
    · exact hphi_mark n.toAdd (Nat.lt_of_not_le hle)
    · exact absurd rfl h0

/-- Transition `extendedTest c M j → i` built from a compatible regular hom `phi : j.target →ₙ* i.target`. -/
noncomputable def extendedToTarget (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (i : TestObject K Positive (fun _ => True))
    (phi : j.target.space.points →ₙ* i.target.space.points)
    (hphi_reg : j.target.space.IsRegular i.target.space phi)
    (hphi_mark : ∀ n : ℕ+, M < n.val →
      phi (j.mark (Multiplicative.ofAdd (n.val : ℤ))) = i.mark (Multiplicative.ofAdd n))
    (hphi_left : ∀ (n : ℕ+) (h : j.target.space.points),
      i.mark (Multiplicative.ofAdd n) * phi h =
        phi (j.mark (Multiplicative.ofAdd (n.val : ℤ)) * h))
    (hphi_right : ∀ (h : j.target.space.points) (n : ℕ+),
      phi h * i.mark (Multiplicative.ofAdd n) =
        phi (h * j.mark (Multiplicative.ofAdd (n.val : ℤ)))) :
    Transition (K := K) (D := Positive) (fun _ => True) where
  source := extendedTest c M j
  destination := i
  hom := ⟨extendedToTargetFun c M j i phi,
    extendedToTargetFun_mul c M j i phi hphi_mark hphi_left hphi_right⟩
  regular := extendedToTargetFun_reg c M j i phi hphi_reg
  commutes := extendedToTargetFun_comm c M j i phi hphi_mark

theorem extendedToTarget_eval_zero (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (i : TestObject K Positive (fun _ => True))
    (phi : j.target.space.points →ₙ* i.target.space.points)
    (hphi_reg hphi_mark hphi_left hphi_right)
    (x : (extendedTest c M j).target.space.points)
    (hx : (fun r => x.val r.succ) ∈ j.target.space.points)
    (hx0 : x.val (0 : Fin (j.target.space.dim + 1)) = c 0) :
    (extendedToTarget c M j i phi hphi_reg hphi_mark hphi_left hphi_right).hom x =
      phi ⟨fun r => x.val r.succ, hx⟩ := by
  let x' : extPoints c M j.target := x
  have hi0 : (extIdx c M x').val = 0 :=
    congrArg Fin.val (extIdx_eq c M x' ⟨0, Nat.zero_lt_succ M⟩ hx0)
  change extendedToTargetFun c M j i phi x' = _
  unfold extendedToTargetFun extToTargetAux
  rw [dif_pos hi0]
  simp only [extToH, hi0, ↓reduceDIte]
  rfl

theorem extendedToTarget_eval_pos (c : ℕ ↪ K) (M : ℕ)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (i : TestObject K Positive (fun _ => True))
    (phi : j.target.space.points →ₙ* i.target.space.points)
    (hphi_reg hphi_mark hphi_left hphi_right)
    (x : (extendedTest c M j).target.space.points)
    (k : Fin (M + 1)) (hk : 0 < k.val)
    (hxk : x.val (0 : Fin (j.target.space.dim + 1)) = c k.val) :
    (extendedToTarget c M j i phi hphi_reg hphi_mark hphi_left hphi_right).hom x =
      i.mark (Multiplicative.ofAdd ⟨k.val, hk⟩) := by
  let x' : extPoints c M j.target := x
  have hik : extIdx c M x' = k := extIdx_eq c M x' k hxk
  have hne : (extIdx c M x').val ≠ 0 := by rw [hik]; exact Nat.ne_of_gt hk
  change extendedToTargetFun c M j i phi x' = _
  unfold extendedToTargetFun extToTargetAux
  rw [dif_neg hne]
  congr 2
  exact Subtype.ext (congrArg Fin.val hik)

end FiniteField

end FiniteAndExtendedTargets

section MainEquivalence

variable {K : Type u} [Field K]

/-- Forward map from `integerCompletion K` into `positiveCompletion K`. -/
noncomputable def fromIntegerCompletion (g : integerCompletion K) : positiveCompletion K := by
  let raw : (i : TestObject K Positive (fun _ => True)) → i.target.space.points :=
    fun i => (extractGroupData i).phi (g.val (extractGroupData i).obj)
  refine ⟨raw, Subsemigroup.mem_iInf.mpr fun t => MulHom.mem_eqLocus.mpr ?_⟩
  change t.hom (raw t.source) = raw t.destination
  let d₁ := extractGroupData t.source
  let d₂ := extractGroupData t.destination
  let H₁ := d₁.obj.target
  let H₂ := d₂.obj.target
  let dH₁ : AlgGroupData H₁ := d₁.grpData
  let dH₂ : AlgGroupData H₂ := d₂.grpData
  let P := prodSemigroup H₁ H₂
  let dP : AlgGroupData P := prodSemigroup_algGroupData H₁ H₂ dH₁ dH₂
  let N := max d₁.N d₂.N
  have hN1 : d₁.N ≤ N := le_max_left _ _
  have hN2 : d₂.N ≤ N := le_max_right _ _
  have hNpos : 1 ≤ N := le_trans d₁.hN hN1
  let genP : P.space.points :=
    prodPairRaw (d₁.obj.mark (Multiplicative.ofAdd 1)) (d₂.obj.mark (Multiplicative.ofAdd 1))
  have hpr₁_pow : ∀ n : ℕ, prodFst (gpow dP genP n) = d₁.obj.mark (Multiplicative.ofAdd (n : ℤ)) := by
    have hgen1 : prodFst genP = d₁.obj.mark (Multiplicative.ofAdd 1) := prodFstRaw_pair _ _
    intro n
    induction n with
    | zero =>
      rw [gpow_zero, Nat.cast_zero]
      have h0 : d₁.obj.mark (Multiplicative.ofAdd (0 : ℤ)) = dH₁.one := by
        apply alg_mul_cancel_left dH₁ (a := d₁.obj.mark (Multiplicative.ofAdd 0))
        rw [← map_mul, ← ofAdd_add, add_zero, dH₁.mul_one]
      rw [h0]
      exact mulHom_group_one dP dH₁ prodFst
    | succ k ih =>
      rw [gpow_succ, map_mul, ih, hgen1, ← map_mul]
      rfl
  have hpr₂_pow : ∀ n : ℕ, prodSnd (gpow dP genP n) = d₂.obj.mark (Multiplicative.ofAdd (n : ℤ)) := by
    have hgen2 : prodSnd genP = d₂.obj.mark (Multiplicative.ofAdd 1) := prodSndRaw_pair _ _
    intro n
    induction n with
    | zero =>
      rw [gpow_zero, Nat.cast_zero]
      have h0 : d₂.obj.mark (Multiplicative.ofAdd (0 : ℤ)) = dH₂.one := by
        apply alg_mul_cancel_left dH₂ (a := d₂.obj.mark (Multiplicative.ofAdd 0))
        rw [← map_mul, ← ofAdd_add, add_zero, dH₂.mul_one]
      rw [h0]
      exact mulHom_group_one dP dH₂ prodSnd
    | succ k ih =>
      rw [gpow_succ, map_mul, ih, hgen2, ← map_mul]
      rfl
  let E : Set P.space.points := { z | ∃ n : ℕ, N ≤ n ∧ z = gpow dP genP n }
  have hE_ne : E.Nonempty := ⟨gpow dP genP N, N, le_refl N, rfl⟩
  have hE_mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E := by
    rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
    exact ⟨n₁ + n₂, le_trans hn₁ (Nat.le_add_right n₁ n₂), (gpow_add dP genP n₁ n₂).symm⟩
  let Q := zariskiClosureSemigroup P E hE_mul
  let dQ : AlgGroupData Q := zariskiClosureSemigroup_algGroupData P dP E hE_ne hE_mul
  have hQ_grp : Q.IsAlgebraicGroup := algGroupData_isAlgebraicGroup dQ
  let incQ : Q.space.points →ₙ* P.space.points :=
    ⟨fun q => ⟨q.val, q.prop.1⟩, fun _ _ => rfl⟩
  have hQ_mem_E : ∀ n : ℕ, N ≤ n → (gpow dP genP n).val ∈ Q.space.points :=
    fun n hn => ⟨(gpow dP genP n).prop, fun p hp => hp (gpow dP genP n) ⟨n, hn, rfl⟩⟩
  let qN : Q.space.points := ⟨(gpow dP genP N).val, hQ_mem_E N (le_refl N)⟩
  let qN1 : Q.space.points := ⟨(gpow dP genP (N + 1)).val, hQ_mem_E (N + 1) (Nat.le_succ N)⟩
  let genQ : Q.space.points := qN1 * dQ.inv qN
  have hincQ_genQ : incQ genQ = genP := by
    have h1 : incQ genQ * gpow dP genP N = gpow dP genP (N + 1) := by
      have : genQ * qN = qN1 := by
        change (qN1 * dQ.inv qN) * qN = qN1
        rw [mul_assoc, dQ.inv_mul, dQ.mul_one]
      have hmap := congrArg incQ this
      rw [map_mul] at hmap
      exact hmap
    have h2 : incQ genQ * gpow dP genP N = genP * gpow dP genP N := by
      rw [h1, add_comm, gpow_add dP, gpow_one dP]
    exact alg_mul_cancel_right dP h2
  let markQ : Multiplicative ℤ →ₙ* Q.space.points :=
    { toFun := fun z => gzpow dQ genQ z.toAdd
      map_mul' := fun x y => gzpow_add dQ genQ x.toAdd y.toAdd }
  let objQ : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    ⟨Q, hQ_grp, markQ⟩
  let q1Hom : Q.space.points →ₙ* H₁.space.points := prodFst.comp incQ
  let q2Hom : Q.space.points →ₙ* H₂.space.points := prodSnd.comp incQ
  have hq1_reg : Q.space.IsRegular H₁.space q1Hom := fun i =>
    ⟨MvPolynomial.X (Fin.castAdd H₂.space.dim i), fun _ => MvPolynomial.eval_X _⟩
  have hq2_reg : Q.space.IsRegular H₂.space q2Hom := fun j =>
    ⟨MvPolynomial.X (Fin.natAdd H₁.space.dim j), fun _ => MvPolynomial.eval_X _⟩
  have hq1_comm : ∀ z : Multiplicative ℤ, q1Hom (objQ.mark z) = d₁.obj.mark z := by
    apply intMulHom_eq_of_eq_one dH₁ (q1Hom.comp objQ.mark) d₁.obj.mark
    change prodFst (incQ (gzpow dQ genQ 1)) = d₁.obj.mark (Multiplicative.ofAdd 1)
    rw [gzpow_one dQ, hincQ_genQ]
    exact prodFstRaw_pair _ _
  have hq2_comm : ∀ z : Multiplicative ℤ, q2Hom (objQ.mark z) = d₂.obj.mark z := by
    apply intMulHom_eq_of_eq_one dH₂ (q2Hom.comp objQ.mark) d₂.obj.mark
    change prodSnd (incQ (gzpow dQ genQ 1)) = d₂.obj.mark (Multiplicative.ofAdd 1)
    rw [gzpow_one dQ, hincQ_genQ]
    exact prodSndRaw_pair _ _
  let tr1 : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    ⟨objQ, d₁.obj, q1Hom, hq1_reg, hq1_comm⟩
  let tr2 : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    ⟨objQ, d₂.obj, q2Hom, hq2_reg, hq2_comm⟩
  have hg1_eq : q1Hom (g.val objQ) = g.val d₁.obj :=
    MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp g.prop tr1)
  have hg2_eq : q2Hom (g.val objQ) = g.val d₂.obj :=
    MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp g.prop tr2)
  change t.hom (d₁.phi (g.val d₁.obj)) = d₂.phi (g.val d₂.obj)
  rw [← hg1_eq, ← hg2_eq]
  have hf1_reg : Q.space.IsRegular t.destination.target.space (fun q => t.hom (d₁.phi (q1Hom q))) :=
    isRegular_comp (isRegular_comp hq1_reg d₁.phi_reg) t.regular
  have hf2_reg : Q.space.IsRegular t.destination.target.space (fun q => d₂.phi (q2Hom q)) :=
    isRegular_comp hq2_reg d₂.phi_reg
  apply Subtype.ext
  ext c
  rcases hf1_reg c with ⟨p₁, hp₁⟩
  rcases hf2_reg c with ⟨p₂, hp₂⟩
  let dPoly : MvPolynomial (Fin P.space.dim) K := p₁ - p₂
  have hev_d : ∀ q : Q.space.points,
      MvPolynomial.eval (q.val : Fin P.space.dim → K) dPoly =
        (t.hom (d₁.phi (q1Hom q))).val c - (d₂.phi (q2Hom q)).val c := by
    intro q
    change MvPolynomial.eval q.val (p₁ - p₂) = _
    rw [map_sub, hp₁ q, hp₂ q]
  have hvan : MvPolynomial.eval ((g.val objQ).val : Fin P.space.dim → K) dPoly = 0 := by
    apply (g.val objQ).prop.2 dPoly
    rintro _ ⟨n, hn, rfl⟩
    have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans hNpos hn)
    let nP : ℕ+ := ⟨n, hnpos⟩
    let qn : Q.space.points := ⟨(gpow dP genP n).val, hQ_mem_E n hn⟩
    have h1 := hev_d qn
    have hq1_n : q1Hom qn = d₁.obj.mark (Multiplicative.ofAdd (nP.val : ℤ)) := hpr₁_pow n
    have hq2_n : q2Hom qn = d₂.obj.mark (Multiplicative.ofAdd (nP.val : ℤ)) := hpr₂_pow n
    rw [hq1_n, hq2_n, d₁.phi_mark nP (le_trans hN1 hn), d₂.phi_mark nP (le_trans hN2 hn),
      t.commutes, sub_self] at h1
    exact h1
  have hg_ev := hev_d (g.val objQ)
  rw [hvan] at hg_ev
  exact sub_eq_zero.mp hg_ev.symm

/-- Evaluation of `fromIntegerCompletion g` on a restricted algebraic group `restrictTestObj j`
recovers `g.val j`. -/
theorem fromIntegerCompletion_restrict (g : integerCompletion K)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    (fromIntegerCompletion g).val (restrictTestObj j) = g.val j := by
  let d := extractGroupData (restrictTestObj j)
  let dH : AlgGroupData d.obj.target := d.grpData
  let e := j.mark (Multiplicative.ofAdd (0 : ℤ))
  let e' := d.phi dH.one
  have hd0 : d.obj.mark (Multiplicative.ofAdd (0 : ℤ)) = dH.one := by
    apply alg_mul_cancel_left dH (a := d.obj.mark (Multiplicative.ofAdd 0))
    rw [← map_mul, ← ofAdd_add, add_zero, dH.mul_one]
  have he_left : ∀ z : ℤ, e * j.mark (Multiplicative.ofAdd z) = j.mark (Multiplicative.ofAdd z) := by
    intro z; dsimp only [e]; rw [← map_mul, ← ofAdd_add, zero_add]
  have he_right : ∀ z : ℤ, j.mark (Multiplicative.ofAdd z) * e = j.mark (Multiplicative.ofAdd z) := by
    intro z; dsimp only [e]; rw [← map_mul, ← ofAdd_add, add_zero]
  have he_inv_right : ∀ z : ℤ,
      j.mark (Multiplicative.ofAdd z) * j.mark (Multiplicative.ofAdd (-z)) = e := by
    intro z; dsimp only [e]; rw [← map_mul, ← ofAdd_add, add_neg_cancel]
  have he_inv_left : ∀ z : ℤ,
      j.mark (Multiplicative.ofAdd (-z)) * j.mark (Multiplicative.ofAdd z) = e := by
    intro z; dsimp only [e]; rw [← map_mul, ← ofAdd_add, neg_add_cancel]
  let nP : ℕ+ := ⟨d.N, d.hN⟩
  let nZ : ℤ := (d.N : ℤ)
  have hN : d.phi (d.obj.mark (Multiplicative.ofAdd nZ)) = j.mark (Multiplicative.ofAdd nZ) :=
    d.phi_mark nP (le_refl d.N)
  have he'_eq_e : e' = e := by
    have h1 : e' * e = e := by
      calc e' * e
          = e' * (j.mark (Multiplicative.ofAdd nZ) * j.mark (Multiplicative.ofAdd (-nZ))) := by
              rw [he_inv_right]
        _ = (d.phi dH.one * d.phi (d.obj.mark (Multiplicative.ofAdd nZ))) *
              j.mark (Multiplicative.ofAdd (-nZ)) := by rw [← mul_assoc, ← hN]
        _ = d.phi (dH.one * d.obj.mark (Multiplicative.ofAdd nZ)) *
              j.mark (Multiplicative.ofAdd (-nZ)) := by rw [← map_mul]
        _ = j.mark (Multiplicative.ofAdd nZ) * j.mark (Multiplicative.ofAdd (-nZ)) := by
              rw [dH.one_mul, hN]
        _ = e := he_inv_right nZ
    have h2 : e' = e' * e := by
      have hd_inv : d.obj.mark (Multiplicative.ofAdd (-nZ)) * d.obj.mark (Multiplicative.ofAdd nZ) =
          dH.one := by
        rw [← map_mul, ← ofAdd_add, neg_add_cancel, hd0]
      calc e' = d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ)) * d.obj.mark (Multiplicative.ofAdd nZ)) := by
            dsimp only [e']; rw [hd_inv]
        _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ))) * j.mark (Multiplicative.ofAdd nZ) := by
            rw [map_mul, hN]
        _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ))) * (j.mark (Multiplicative.ofAdd nZ) * e) := by
            rw [he_right]
        _ = (d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ))) * j.mark (Multiplicative.ofAdd nZ)) * e := by
            rw [mul_assoc]
        _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ)) * d.obj.mark (Multiplicative.ofAdd nZ)) * e := by
            rw [← hN, ← map_mul]
        _ = e' * e := by dsimp only [e']; rw [hd_inv]
    exact h2.trans h1
  have h1 : d.phi (d.obj.mark (Multiplicative.ofAdd 1)) = j.mark (Multiplicative.ofAdd 1) := by
    let n1P : ℕ+ := ⟨d.N + 1, Nat.succ_pos d.N⟩
    have hN1 : d.phi (d.obj.mark (Multiplicative.ofAdd ((d.N + 1 : ℕ) : ℤ))) =
        j.mark (Multiplicative.ofAdd ((d.N + 1 : ℕ) : ℤ)) := d.phi_mark n1P (Nat.le_succ d.N)
    have hstep_d : d.obj.mark (Multiplicative.ofAdd ((d.N + 1 : ℕ) : ℤ)) =
        d.obj.mark (Multiplicative.ofAdd nZ) * d.obj.mark (Multiplicative.ofAdd 1) := by
      rw [← map_mul]; rfl
    have hstep_j : j.mark (Multiplicative.ofAdd (-nZ)) * j.mark (Multiplicative.ofAdd ((d.N + 1 : ℕ) : ℤ)) =
        j.mark (Multiplicative.ofAdd 1) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      dsimp only [nZ]
      omega
    calc d.phi (d.obj.mark (Multiplicative.ofAdd 1))
        = d.phi (dH.one * d.obj.mark (Multiplicative.ofAdd 1)) := by rw [dH.one_mul]
      _ = e' * d.phi (d.obj.mark (Multiplicative.ofAdd 1)) := map_mul d.phi _ _
      _ = e * d.phi (d.obj.mark (Multiplicative.ofAdd 1)) := by rw [he'_eq_e]
      _ = (j.mark (Multiplicative.ofAdd (-nZ)) * j.mark (Multiplicative.ofAdd nZ)) *
            d.phi (d.obj.mark (Multiplicative.ofAdd 1)) := by rw [he_inv_left]
      _ = j.mark (Multiplicative.ofAdd (-nZ)) *
            (d.phi (d.obj.mark (Multiplicative.ofAdd nZ)) *
              d.phi (d.obj.mark (Multiplicative.ofAdd 1))) := by rw [mul_assoc, hN]
      _ = j.mark (Multiplicative.ofAdd (-nZ)) *
            d.phi (d.obj.mark (Multiplicative.ofAdd ((d.N + 1 : ℕ) : ℤ))) := by
            rw [← map_mul, ← hstep_d]
      _ = j.mark (Multiplicative.ofAdd (-nZ)) *
            j.mark (Multiplicative.ofAdd ((d.N + 1 : ℕ) : ℤ)) := by rw [hN1]
      _ = j.mark (Multiplicative.ofAdd 1) := hstep_j
  have hneg1 : d.phi (d.obj.mark (Multiplicative.ofAdd (-1))) = j.mark (Multiplicative.ofAdd (-1)) := by
    calc d.phi (d.obj.mark (Multiplicative.ofAdd (-1)))
        = d.phi (d.obj.mark (Multiplicative.ofAdd (-1)) * dH.one) := by rw [dH.mul_one]
      _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-1))) * e' := map_mul d.phi _ _
      _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-1))) * e := by rw [he'_eq_e]
      _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-1))) *
            (j.mark (Multiplicative.ofAdd 1) * j.mark (Multiplicative.ofAdd (-1))) := by
            rw [he_inv_right]
      _ = (d.phi (d.obj.mark (Multiplicative.ofAdd (-1))) *
            d.phi (d.obj.mark (Multiplicative.ofAdd 1))) * j.mark (Multiplicative.ofAdd (-1)) := by
            rw [← mul_assoc, h1]
      _ = d.phi (d.obj.mark (Multiplicative.ofAdd 0)) * j.mark (Multiplicative.ofAdd (-1)) := by
            rw [← map_mul, ← map_mul, ← ofAdd_add, neg_add_cancel]
      _ = e' * j.mark (Multiplicative.ofAdd (-1)) := by rw [hd0]
      _ = e * j.mark (Multiplicative.ofAdd (-1)) := by rw [he'_eq_e]
      _ = j.mark (Multiplicative.ofAdd (-1)) := he_left (-1)
  have hnat : ∀ n : ℕ, d.phi (d.obj.mark (Multiplicative.ofAdd (n : ℤ))) =
      j.mark (Multiplicative.ofAdd (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      change d.phi (d.obj.mark (Multiplicative.ofAdd (0 : ℤ))) = e
      rw [hd0]
      exact he'_eq_e
    | succ k ih =>
      have hk : Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ) =
          Multiplicative.ofAdd (k : ℤ) * Multiplicative.ofAdd (1 : ℤ) := by
        rw [← ofAdd_add]; push_cast; rfl
      rw [hk, map_mul, map_mul, map_mul, ih, h1]
  have hneg : ∀ n : ℕ, d.phi (d.obj.mark (Multiplicative.ofAdd (-(n : ℤ)))) =
      j.mark (Multiplicative.ofAdd (-(n : ℤ))) := by
    intro n
    induction n with
    | zero =>
      change d.phi (d.obj.mark (Multiplicative.ofAdd (0 : ℤ))) = e
      rw [hd0]
      exact he'_eq_e
    | succ k ih =>
      have hk : Multiplicative.ofAdd (-((k + 1 : ℕ) : ℤ)) =
          Multiplicative.ofAdd (-(k : ℤ)) * Multiplicative.ofAdd (-1 : ℤ) := by
        rw [← ofAdd_add]; congr 1; push_cast; ring
      rw [hk, map_mul, map_mul, map_mul, ih, hneg1]
  have hcomm : ∀ z : Multiplicative ℤ, d.phi (d.obj.mark z) = j.mark z := by
    intro z
    rcases Int.eq_nat_or_neg z.toAdd with ⟨n, hn | hn⟩
    · have hz : z = Multiplicative.ofAdd (n : ℤ) := Multiplicative.toAdd.injective hn
      rw [hz]; exact hnat n
    · have hz : z = Multiplicative.ofAdd (-(n : ℤ)) := Multiplicative.toAdd.injective hn
      rw [hz]; exact hneg n
  let tr : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    ⟨d.obj, j, d.phi, d.phi_reg, hcomm⟩
  exact MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp g.prop tr)

/-- The marking of `0 : ℤ` acts as a left identity on any element of `integerCompletion K`. -/
theorem integerCompletion_zero_mul (g : integerCompletion K)
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    j.mark (Multiplicative.ofAdd (0 : ℤ)) * g.val j = g.val j := by
  let d := extractGroupData (restrictTestObj j)
  let dH : AlgGroupData d.obj.target := d.grpData
  have hres : d.phi (g.val d.obj) = g.val j := fromIntegerCompletion_restrict g j
  have hd0 : d.obj.mark (Multiplicative.ofAdd (0 : ℤ)) = dH.one := by
    apply alg_mul_cancel_left dH (a := d.obj.mark (Multiplicative.ofAdd 0))
    rw [← map_mul, ← ofAdd_add, add_zero, dH.mul_one]
  let nP : ℕ+ := ⟨d.N, d.hN⟩
  let nZ : ℤ := (d.N : ℤ)
  have hN : d.phi (d.obj.mark (Multiplicative.ofAdd nZ)) = j.mark (Multiplicative.ofAdd nZ) :=
    d.phi_mark nP (le_refl d.N)
  have he_right : j.mark (Multiplicative.ofAdd nZ) * j.mark (Multiplicative.ofAdd (0 : ℤ)) =
      j.mark (Multiplicative.ofAdd nZ) := by
    rw [← map_mul, ← ofAdd_add, add_zero]
  have he_inv : j.mark (Multiplicative.ofAdd nZ) * j.mark (Multiplicative.ofAdd (-nZ)) =
      j.mark (Multiplicative.ofAdd (0 : ℤ)) := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel]
  have he'_eq_e : d.phi dH.one = j.mark (Multiplicative.ofAdd (0 : ℤ)) := by
    have h1 : d.phi dH.one * j.mark (Multiplicative.ofAdd (0 : ℤ)) =
        j.mark (Multiplicative.ofAdd (0 : ℤ)) := by
      calc d.phi dH.one * j.mark (Multiplicative.ofAdd (0 : ℤ))
          = d.phi dH.one * (j.mark (Multiplicative.ofAdd nZ) * j.mark (Multiplicative.ofAdd (-nZ))) := by
              rw [he_inv]
        _ = (d.phi dH.one * d.phi (d.obj.mark (Multiplicative.ofAdd nZ))) *
              j.mark (Multiplicative.ofAdd (-nZ)) := by rw [← mul_assoc, ← hN]
        _ = d.phi (dH.one * d.obj.mark (Multiplicative.ofAdd nZ)) *
              j.mark (Multiplicative.ofAdd (-nZ)) := by rw [← map_mul]
        _ = j.mark (Multiplicative.ofAdd nZ) * j.mark (Multiplicative.ofAdd (-nZ)) := by
              rw [dH.one_mul, hN]
        _ = j.mark (Multiplicative.ofAdd (0 : ℤ)) := he_inv
    have h2 : d.phi dH.one = d.phi dH.one * j.mark (Multiplicative.ofAdd (0 : ℤ)) := by
      have hd_inv : d.obj.mark (Multiplicative.ofAdd (-nZ)) * d.obj.mark (Multiplicative.ofAdd nZ) =
          dH.one := by rw [← map_mul, ← ofAdd_add, neg_add_cancel, hd0]
      calc d.phi dH.one
          = d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ)) * d.obj.mark (Multiplicative.ofAdd nZ)) := by
              rw [hd_inv]
        _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ))) * j.mark (Multiplicative.ofAdd nZ) := by
              rw [map_mul, hN]
        _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ))) *
              (j.mark (Multiplicative.ofAdd nZ) * j.mark (Multiplicative.ofAdd (0 : ℤ))) := by
              rw [he_right]
        _ = (d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ))) * j.mark (Multiplicative.ofAdd nZ)) *
              j.mark (Multiplicative.ofAdd (0 : ℤ)) := by rw [mul_assoc]
        _ = d.phi (d.obj.mark (Multiplicative.ofAdd (-nZ)) * d.obj.mark (Multiplicative.ofAdd nZ)) *
              j.mark (Multiplicative.ofAdd (0 : ℤ)) := by rw [← hN, ← map_mul]
        _ = d.phi dH.one * j.mark (Multiplicative.ofAdd (0 : ℤ)) := by rw [hd_inv]
    exact h2.trans h1
  rw [← hres, ← he'_eq_e, ← map_mul, dH.one_mul]

/-- The forward map `Positive ⊕ integerCompletion K → positiveCompletion K`. -/
noncomputable def forwardMap : Positive ⊕ integerCompletion K → positiveCompletion K
  | .inl n => completionPoint (fun _ => True) n
  | .inr g => fromIntegerCompletion g

theorem forwardMap_mul (x y : Positive ⊕ integerCompletion K) :
    forwardMap (disjointMul K x y) = forwardMap x * forwardMap y := by
  cases x with
  | inl m =>
    cases y with
    | inl n =>
      apply Subtype.ext
      funext i
      exact map_mul i.mark m n
    | inr g =>
      apply Subtype.ext
      funext i
      change (extractGroupData i).phi
          ((positiveToIntegerCompletion K m * g).val (extractGroupData i).obj) =
        i.mark m * (extractGroupData i).phi (g.val (extractGroupData i).obj)
      have hmul : (positiveToIntegerCompletion K m * g).val (extractGroupData i).obj =
          (extractGroupData i).obj.mark (Multiplicative.ofAdd (m.toAdd.val : ℤ)) *
          g.val (extractGroupData i).obj := rfl
      rw [hmul, ← (extractGroupData i).phi_mul_left m.toAdd (g.val (extractGroupData i).obj)]
      rfl
  | inr g =>
    cases y with
    | inl n =>
      apply Subtype.ext
      funext i
      change (extractGroupData i).phi
          ((g * positiveToIntegerCompletion K n).val (extractGroupData i).obj) =
        (extractGroupData i).phi (g.val (extractGroupData i).obj) * i.mark n
      have hmul : (g * positiveToIntegerCompletion K n).val (extractGroupData i).obj =
          g.val (extractGroupData i).obj *
          (extractGroupData i).obj.mark (Multiplicative.ofAdd (n.toAdd.val : ℤ)) := rfl
      rw [hmul, ← (extractGroupData i).phi_mul_right (g.val (extractGroupData i).obj) n.toAdd]
      rfl
    | inr h =>
      apply Subtype.ext
      funext i
      change (extractGroupData i).phi ((g * h).val (extractGroupData i).obj) =
        (extractGroupData i).phi (g.val (extractGroupData i).obj) *
        (extractGroupData i).phi (h.val (extractGroupData i).obj)
      exact map_mul (extractGroupData i).phi _ _

end MainEquivalence

section MainEquivalenceAlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K]

theorem forwardMap_inl_ne_inr (m : Positive) (g : integerCompletion K) :
    forwardMap (.inl m) ≠ forwardMap (.inr g) := by
  have hinf : Infinite K := infinite_of_isAlgClosed K
  let c : ℕ ↪ K := @Infinite.natEmbedding K hinf
  intro hxy
  let M := m.toAdd.val
  let m1 : Positive := Multiplicative.ofAdd ⟨M + 1, Nat.succ_pos M⟩
  let negPt : integerCompletion K :=
    completionPoint AffineSemigroup.IsAlgebraicGroup
      (Multiplicative.ofAdd (-((M + 1 : ℕ) : ℤ)))
  have hg_factor : g = positiveToIntegerCompletion K m1 * (negPt * g) := by
    apply Subtype.ext
    funext j
    change g.val j = j.mark (Multiplicative.ofAdd ((M + 1 : ℕ) : ℤ)) *
      (j.mark (Multiplicative.ofAdd (-((M + 1 : ℕ) : ℤ))) * g.val j)
    rw [← mul_assoc, ← map_mul, ← ofAdd_add, add_neg_cancel, integerCompletion_zero_mul]
  have hfactor_pos : forwardMap (.inr g) =
      forwardMap (.inl m1) * forwardMap (.inr (negPt * g)) := by
    rw [← forwardMap_mul]
    change forwardMap (.inr g) = forwardMap (.inr (positiveToIntegerCompletion K m1 * (negPt * g)))
    rw [← hg_factor]
  have hev := congrArg (fun p : positiveCompletion K => (p.val (uTest c M)).val (0 : Fin 1))
    (hxy.trans hfactor_pos)
  have hL : ((forwardMap (.inl m)).val (uTest c M)).val (0 : Fin 1) = c M := by
    change ((uTest c M).mark m).val (0 : Fin 1) = c M
    rw [uTest_mark_eval c M m, if_pos (le_refl M)]
  have hR_m1 : uIdx c M ((uTest c M).mark m1) = ⟨0, Nat.zero_lt_succ M⟩ :=
    uIdx_eq c M _ _ (by
      rw [uTest_mark_eval c M m1]
      change (if M + 1 ≤ M then c (M + 1) else c 0) = c 0
      rw [if_neg (Nat.not_succ_le_self M)])
  have hR : ((forwardMap (.inl m1) * forwardMap (.inr (negPt * g))).val (uTest c M)).val (0 : Fin 1) = c 0 := by
    let p1 : (uSemigroup c M).space.points := (uTest c M).mark m1
    let p2 : (uSemigroup c M).space.points := (forwardMap (.inr (negPt * g))).val (uTest c M)
    change (p1 * p2).val (0 : Fin 1) = c 0
    rw [uSemigroup_mul_eval c M p1 p2, hR_m1, uMul_zero_left]
  rw [hL, hR] at hev
  exact Nat.ne_of_gt m.toAdd.2 (c.injective hev)

theorem forwardMap_injective : Function.Injective (forwardMap (K := K)) := by
  have hinf : Infinite K := infinite_of_isAlgClosed K
  let c : ℕ ↪ K := @Infinite.natEmbedding K hinf
  intro x y hxy
  cases x with
  | inl m =>
    cases y with
    | inl n =>
      congr 1
      let M := max m.toAdd.val n.toAdd.val
      have hev := congrArg (fun p : positiveCompletion K => (p.val (uTest c M)).val (0 : Fin 1)) hxy
      change ((uTest c M).mark m).val (0 : Fin 1) = ((uTest c M).mark n).val (0 : Fin 1) at hev
      rw [uTest_mark_eval c M m, uTest_mark_eval c M n,
        if_pos (le_max_left _ _), if_pos (le_max_right _ _)] at hev
      exact Multiplicative.toAdd.injective (Subtype.ext (c.injective hev))
    | inr g => exact absurd hxy (forwardMap_inl_ne_inr m g)
  | inr g =>
    cases y with
    | inl n => exact absurd hxy.symm (forwardMap_inl_ne_inr n g)
    | inr h =>
      congr 1
      apply Subtype.ext
      funext j
      have hev := congrArg (fun p : positiveCompletion K => p.val (restrictTestObj j)) hxy
      change (fromIntegerCompletion g).val (restrictTestObj j) =
        (fromIntegerCompletion h).val (restrictTestObj j) at hev
      rw [fromIntegerCompletion_restrict, fromIntegerCompletion_restrict] at hev
      exact hev

theorem forwardMap_surjective : Function.Surjective (forwardMap (K := K)) := by
  have hinf : Infinite K := infinite_of_isAlgClosed K
  let c : ℕ ↪ K := @Infinite.natEmbedding K hinf
  intro x
  by_cases hfin : ∃ M : ℕ, (x.val (uTest c M)).val (0 : Fin 1) ≠ c 0
  · -- Case 1: `x` lands in `{1, ..., M}` on some `uTest c M`
    rcases hfin with ⟨M, hM⟩
    let k := uIdx c M (x.val (uTest c M))
    have hk : (x.val (uTest c M)).val (0 : Fin 1) = c k.val := uIdx_spec c M _
    have hk_ne : k.val ≠ 0 := by
      intro hk0
      apply hM
      rw [hk, hk0]
    let nP : ℕ+ := ⟨k.val, Nat.pos_of_ne_zero hk_ne⟩
    refine ⟨.inl (Multiplicative.ofAdd nP), ?_⟩
    apply Subtype.ext
    funext i
    let d := extractGroupData i
    let M' := max M d.N
    have hM_le : M ≤ M' := le_max_left M d.N
    have hN_le : d.N ≤ M' := le_max_right M d.N
    have hk_le_M' : k.val ≤ M' := le_trans (Nat.le_of_lt_succ k.isLt) hM_le
    let k' : Fin (M' + 1) := ⟨k.val, Nat.lt_succ_of_le hk_le_M'⟩
    have htrunc_eq : (truncU c hM_le).hom (x.val (uTest c M')) = x.val (uTest c M) :=
      MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.prop (truncU c hM_le))
    have h0 := congrArg (fun p : (uTest c M).target.space.points => p.val (0 : Fin 1)) htrunc_eq
    rw [truncU_eval, hk] at h0
    have hj_eq_k : (uIdx c M' (x.val (uTest c M'))).val = k.val := by
      split_ifs at h0 with hle
      · exact c.injective h0
      · exact absurd (c.injective h0).symm hk_ne
    have hxM'_val : (x.val (uTest c M')).val (0 : Fin 1) = c k'.val :=
      (uIdx_spec c M' (x.val (uTest c M'))).trans (congrArg c hj_eq_k)
    let tU := extendedToU c M' d.obj
    let tI := extendedToTarget c M' d.obj i d.phi d.phi_reg
      (fun n hn => d.phi_mark n (le_trans hN_le (le_of_lt hn)))
      d.phi_mul_left d.phi_mul_right
    have hxU_compat : tU.hom (x.val (extendedTest c M' d.obj)) = x.val (uTest c M') :=
      MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.prop tU)
    have hxI_compat : tI.hom (x.val (extendedTest c M' d.obj)) = x.val i :=
      MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.prop tI)
    have hxT0 : (x.val (extendedTest c M' d.obj)).val (0 : Fin (d.obj.target.space.dim + 1)) = c k'.val := by
      have h := congrArg (fun p : (uTest c M').target.space.points => p.val (0 : Fin 1)) hxU_compat
      exact h.trans hxM'_val
    have hxI := extendedToTarget_eval_pos c M' d.obj i d.phi d.phi_reg
      (fun n hn => d.phi_mark n (le_trans hN_le (le_of_lt hn)))
      d.phi_mul_left d.phi_mul_right (x.val (extendedTest c M' d.obj))
      k' (Nat.pos_of_ne_zero hk_ne) hxT0
    rw [← hxI_compat, hxI]
    rfl
  · -- Case 2: `(x.val (uTest c M)).val 0 = c 0` for all `M`
    push Not at hfin
    let gRaw : (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) →
        j.target.space.points := fun j => x.val (restrictTestObj j)
    have hg_mem : gRaw ∈ integerCompletion K := by
      refine Subsemigroup.mem_iInf.mpr fun t => MulHom.mem_eqLocus.mpr ?_
      let tRes : Transition (K := K) (D := Positive) (fun _ => True) :=
        ⟨restrictTestObj t.source, restrictTestObj t.destination, t.hom, t.regular,
          fun n => t.commutes (Multiplicative.ofAdd (n.toAdd.val : ℤ))⟩
      exact MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.prop tRes)
    let g : integerCompletion K := ⟨gRaw, hg_mem⟩
    refine ⟨.inr g, ?_⟩
    apply Subtype.ext
    funext i
    let d := extractGroupData i
    let tU := extendedToU c d.N d.obj
    let tH := extendedToH c d.N d.obj
    let tI := extendedToTarget c d.N d.obj i d.phi d.phi_reg
      (fun n hn => d.phi_mark n (le_of_lt hn))
      d.phi_mul_left d.phi_mul_right
    have hxU_compat : tU.hom (x.val (extendedTest c d.N d.obj)) = x.val (uTest c d.N) :=
      MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.prop tU)
    have hxH_compat : tH.hom (x.val (extendedTest c d.N d.obj)) = x.val (restrictTestObj d.obj) :=
      MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.prop tH)
    have hxI_compat : tI.hom (x.val (extendedTest c d.N d.obj)) = x.val i :=
      MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.prop tI)
    have hxT0 : (x.val (extendedTest c d.N d.obj)).val (0 : Fin (d.obj.target.space.dim + 1)) = c 0 := by
      have h := congrArg (fun p : (uTest c d.N).target.space.points => p.val (0 : Fin 1)) hxU_compat
      exact h.trans (hfin d.N)
    have hxT_mem : (fun r => (x.val (extendedTest c d.N d.obj)).val r.succ) ∈
        d.obj.target.space.points := by
      rcases (x.val (extendedTest c d.N d.obj)).prop with ⟨_, hmem⟩ | ⟨k, hk0, hzk, _⟩
      · exact hmem
      · exfalso
        exact hk0 (c.injective (hzk.symm.trans hxT0))
    have hg_eq : g.val d.obj = ⟨fun r => (x.val (extendedTest c d.N d.obj)).val r.succ, hxT_mem⟩ := by
      change x.val (restrictTestObj d.obj) = _
      rw [← hxH_compat]
      have hi0 : (extIdx c d.N (x.val (extendedTest c d.N d.obj))).val = 0 :=
        congrArg Fin.val (extIdx_eq c d.N _ ⟨0, Nat.zero_lt_succ d.N⟩ hxT0)
      change extToH c d.N d.obj (x.val (extendedTest c d.N d.obj)) = _
      simp [extToH, hi0]
    have hxI := extendedToTarget_eval_zero c d.N d.obj i d.phi d.phi_reg
      (fun n hn => d.phi_mark n (le_of_lt hn))
      d.phi_mul_left d.phi_mul_right (x.val (extendedTest c d.N d.obj)) hxT_mem hxT0
    change d.phi (g.val d.obj) = x.val i
    rw [hg_eq, ← hxI, hxI_compat]

end MainEquivalenceAlgClosed

theorem solution : ∀ (K : Type u) [Field K] [IsAlgClosed K],
    ∃ e : (Positive ⊕ integerCompletion K) ≃ positiveCompletion K,
      (∀ x y, e (disjointMul K x y) = e x * e y) := by
  intro K _ _
  refine ⟨Equiv.ofBijective (forwardMap (K := K)) ⟨forwardMap_injective, forwardMap_surjective⟩, ?_⟩
  intro x y
  exact forwardMap_mul x y

end OMA.P_mo_83769

theorem OMA.solution : type_of% @OMA.S_mo_83769.main := OMA.P_mo_83769.solution
