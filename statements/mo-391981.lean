import Mathlib

namespace OMA.S_mo_391981

/-! ### Subalgebras of a graded algebra and the Hodge-Riemann relations -/

section criterion

variable {H : Type} [CommRing H] [Algebra ℝ H]

/-- The part of degree `n` of a subalgebra `A` of a graded algebra. -/
def piece (gr : ℕ → Submodule ℝ H) (A : Subalgebra ℝ H) (n : ℕ) : Submodule ℝ H :=
  Subalgebra.toSubmodule A ⊓ gr n

/-- `A` has top degree `d`, contains the class `ℓ` of degree 1, and the Hodge-Riemann relations
hold for the elements of `A`: if `a ≠ 0` has degree `n ≤ d/2` and is primitive, that is
`ℓ ^ (d - 2n + 1) a = 0`, then `(-1) ^ n ∫ ℓ ^ (d - 2n) a a > 0`. When `H` is the algebra of
algebraic cycle classes, of codimension `n` in degree `n`, on a smooth projective variety of
dimension `d` and `ℓ` is ample, this holds for every subalgebra containing `ℓ`. -/
structure HodgeRiemann (gr : ℕ → Submodule ℝ H) (A : Subalgebra ℝ H) (d : ℕ) (ℓ : H)
    (I : H →ₗ[ℝ] ℝ) : Prop where
  mem : ℓ ∈ piece gr A 1
  top : ∀ n, d < n → piece gr A n = ⊥
  pos : ∀ n, 2 * n ≤ d → ∀ a ∈ piece gr A n, a ≠ 0 → ℓ ^ (d - 2 * n + 1) * a = 0 →
    0 < (-1) ^ n * I (ℓ ^ (d - 2 * n) * a * a)

/-- Pieces of complementary degree have the same dimension. -/
def DimensionSymmetry (gr : ℕ → Submodule ℝ H) (A : Subalgebra ℝ H) (d : ℕ) : Prop :=
  ∀ n ≤ d, Module.finrank ℝ (piece gr A n) = Module.finrank ℝ (piece gr A (d - n))

/-- The Hard Lefschetz property of `A` with respect to `ℓ`. -/
def HardLefschetz (gr : ℕ → Submodule ℝ H) (A : Subalgebra ℝ H) (d : ℕ) (ℓ : H) : Prop :=
  ∀ n, 2 * n ≤ d → ∀ b ∈ piece gr A (d - n), ∃! a, a ∈ piece gr A n ∧ ℓ ^ (d - 2 * n) * a = b

/-- Poincaré duality inside `A`. -/
def PoincareDuality (gr : ℕ → Submodule ℝ H) (A : Subalgebra ℝ H) (d : ℕ) (I : H →ₗ[ℝ] ℝ) :
    Prop :=
  ∀ n ≤ d, ∀ a ∈ piece gr A n, (∀ b ∈ piece gr A (d - n), I (a * b) = 0) → a = 0

end criterion

/-! ### The cohomology ring of the blow-up of `ℙ⁵` along `ℙ¹ × ℙ¹` -/

/-- The cohomology of `Z = ℙ¹ × ℙ¹`: `c + x X + y Y + p XY` with `X² = Y² = 0`; here `XY` is the
class of a point. -/
structure Surf where
  c : ℝ
  x : ℝ
  y : ℝ
  p : ℝ

namespace Surf

def add (a b : Surf) : Surf := ⟨a.c + b.c, a.x + b.x, a.y + b.y, a.p + b.p⟩
def sub (a b : Surf) : Surf := ⟨a.c - b.c, a.x - b.x, a.y - b.y, a.p - b.p⟩
def mul (a b : Surf) : Surf :=
  ⟨a.c * b.c, a.c * b.x + a.x * b.c, a.c * b.y + a.y * b.c,
    a.c * b.p + a.p * b.c + a.x * b.y + a.y * b.x⟩

/-- First Chern class of the normal bundle of `Z` in `ℙ⁵`, for the embedding by `O(1,2)`. -/
def chern₁ : Surf := ⟨0, 4, 10, 0⟩
/-- Second Chern class of the normal bundle. -/
def chern₂ : Surf := ⟨0, 0, 0, 28⟩

end Surf

/-- The even cohomology of the blow-up `W` of `ℙ⁵` along `Z`: the element is
`p₀ + p₁ H + ⋯ + p₅ H⁵ + E u + E² v`, where `H` is the hyperplane class, `E` is the class of the
exceptional divisor, `u` and `v` are classes on `Z`, and `E ^ k z` is the push-forward to `W` of
the class `(E|_E) ^ (k-1) z` on the exceptional divisor. -/
structure Coh where
  p₀ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  p₃ : ℝ
  p₄ : ℝ
  p₅ : ℝ
  u : Surf
  v : Surf

namespace Coh

/-- Restriction to `Z` of the part coming from `ℙ⁵`; `H` restricts to `X + 2 Y`. -/
def res (a : Coh) : Surf := ⟨a.p₀, a.p₁, 2 * a.p₁, 4 * a.p₂⟩

/-- The part `E w` of the product (`w` collects all terms `E³ w`). The cubes of `E` are
eliminated with the relation `E³ w = i_* w + E² (c₁ w) - E (c₂ w)`, where `i_*` is the
push-forward from `Z` to `ℙ⁵`: `i_* 1 = 4 H³`, `i_* X = 2 H⁴`, `i_* Y = H⁴`, `i_* XY = H⁵`. -/
def cube (a b : Coh) : Surf :=
  ((a.u.mul b.v).add (a.v.mul b.u)).add (Surf.chern₁.mul (a.v.mul b.v))

def mul (a b : Coh) : Coh where
  p₀ := a.p₀ * b.p₀
  p₁ := a.p₀ * b.p₁ + a.p₁ * b.p₀
  p₂ := a.p₀ * b.p₂ + a.p₁ * b.p₁ + a.p₂ * b.p₀
  p₃ := a.p₀ * b.p₃ + a.p₁ * b.p₂ + a.p₂ * b.p₁ + a.p₃ * b.p₀ + 4 * (cube a b).c
  p₄ := a.p₀ * b.p₄ + a.p₁ * b.p₃ + a.p₂ * b.p₂ + a.p₃ * b.p₁ + a.p₄ * b.p₀
    + (2 * (cube a b).x + (cube a b).y)
  p₅ := a.p₀ * b.p₅ + a.p₁ * b.p₄ + a.p₂ * b.p₃ + a.p₃ * b.p₂ + a.p₄ * b.p₁ + a.p₅ * b.p₀
    + (cube a b).p
  u := (((res a).mul b.u).add ((res b).mul a.u)).sub (Surf.chern₂.mul (cube a b))
  v := (((((res a).mul b.v).add ((res b).mul a.v)).add (a.u.mul b.u)).add
    (Surf.chern₁.mul (cube a b))).sub (Surf.chern₂.mul (a.v.mul b.v))

def zero : Coh := ⟨0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

def add (a b : Coh) : Coh := ⟨a.p₀ + b.p₀, a.p₁ + b.p₁, a.p₂ + b.p₂, a.p₃ + b.p₃, a.p₄ + b.p₄,
  a.p₅ + b.p₅, a.u.add b.u, a.v.add b.v⟩

def smul (t : ℝ) (a : Coh) : Coh := ⟨t * a.p₀, t * a.p₁, t * a.p₂, t * a.p₃, t * a.p₄, t * a.p₅,
  ⟨t * a.u.c, t * a.u.x, t * a.u.y, t * a.u.p⟩, ⟨t * a.v.c, t * a.v.x, t * a.v.y, t * a.v.p⟩⟩

/-- Real numbers as elements of degree 0. -/
def const (t : ℝ) : Coh := ⟨t, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

instance : Zero Coh := ⟨zero⟩
instance : One Coh := ⟨const 1⟩
instance : Add Coh := ⟨add⟩
instance : Neg Coh := ⟨smul (-1)⟩
instance : Mul Coh := ⟨mul⟩
instance : SMul ℝ Coh := ⟨smul⟩

instance : AddCommGroup Coh where
  add_assoc a b c := by
    change add (add a b) c = add a (add b c)
    simp only [add, Surf.add,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  zero_add a := by
    change add zero a = a
    simp only [add, zero, Surf.add, zero_add,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  add_zero a := by
    change add a zero = a
    simp only [add, zero, Surf.add, add_zero,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  add_comm a b := by
    change add a b = add b a
    simp only [add, Surf.add,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  neg_add_cancel a := by
    change add (smul (-1) a) a = zero
    simp only [add, smul, zero, Surf.add,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : CommMonoid Coh where
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    simp only [mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  one_mul a := by
    change mul (const 1) a = a
    simp only [const, mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  mul_one a := by
    change mul a (const 1) = a
    simp only [const, mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  mul_comm a b := by
    change mul a b = mul b a
    simp only [mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  npow := npowRec

instance : Distrib Coh where
  left_distrib a b c := by
    change mul a (add b c) = add (mul a b) (mul a c)
    simp only [add, mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    simp only [add, mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring

/-- The ring structure. -/
instance : CommRing Coh where
  __ := (inferInstance : AddCommGroup Coh)
  __ := (inferInstance : CommMonoid Coh)
  __ := (inferInstance : Distrib Coh)
  zero_mul a := by
    change mul zero a = zero
    simp only [zero, mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
  mul_zero a := by
    change mul a zero = zero
    simp only [zero, mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring

instance : Algebra ℝ Coh where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' := by
        intro s t
        change const (s * t) = mul (const s) (const t)
        simp only [const, mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
          Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring
      map_zero' := rfl
      map_add' := by
        intro s t
        change const (s + t) = add (const s) (const t)
        simp only [const, add, Surf.add, Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring }
  commutes' t a := mul_comm _ _
  smul_def' t a := by
    change smul t a = mul (const t) a
    simp only [smul, const, mul, cube, res, Surf.mul, Surf.add, Surf.sub, Surf.chern₁, Surf.chern₂,
      Coh.mk.injEq, Surf.mk.injEq] <;> and_intros <;> first | trivial | ring

/-- The part of degree `n`, that is the cohomology `H^(2n)` of the blow-up. The classes
`Hᵏ`, `E z`, `E² z` have degrees `k`, `1 + deg z`, `2 + deg z`. -/
def gr (n : ℕ) : Submodule ℝ Coh where
  carrier := {a | (n ≠ 0 → a.p₀ = 0) ∧ (n ≠ 1 → a.p₁ = 0) ∧ (n ≠ 2 → a.p₂ = 0) ∧
    (n ≠ 3 → a.p₃ = 0) ∧ (n ≠ 4 → a.p₄ = 0) ∧ (n ≠ 5 → a.p₅ = 0) ∧
    (n ≠ 1 → a.u.c = 0) ∧ (n ≠ 2 → a.u.x = 0) ∧ (n ≠ 2 → a.u.y = 0) ∧ (n ≠ 3 → a.u.p = 0) ∧
    (n ≠ 2 → a.v.c = 0) ∧ (n ≠ 3 → a.v.x = 0) ∧ (n ≠ 3 → a.v.y = 0) ∧ (n ≠ 4 → a.v.p = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
    have k : ∀ {x y : ℝ}, x = 0 → y = 0 → x + y = 0 := by
      rintro x y rfl rfl; exact add_zero _
    exact ⟨fun h => k (a0 h) (b0 h), fun h => k (a1 h) (b1 h), fun h => k (a2 h) (b2 h),
      fun h => k (a3 h) (b3 h), fun h => k (a4 h) (b4 h), fun h => k (a5 h) (b5 h),
      fun h => k (a6 h) (b6 h), fun h => k (a7 h) (b7 h), fun h => k (a8 h) (b8 h),
      fun h => k (a9 h) (b9 h), fun h => k (a10 h) (b10 h), fun h => k (a11 h) (b11 h),
      fun h => k (a12 h) (b12 h), fun h => k (a13 h) (b13 h)⟩
  smul_mem' := by
    rintro t a ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
    have k : ∀ {x : ℝ}, x = 0 → t * x = 0 := by
      rintro x rfl; exact mul_zero _
    exact ⟨fun h => k (a0 h), fun h => k (a1 h), fun h => k (a2 h), fun h => k (a3 h),
      fun h => k (a4 h), fun h => k (a5 h), fun h => k (a6 h), fun h => k (a7 h),
      fun h => k (a8 h), fun h => k (a9 h), fun h => k (a10 h), fun h => k (a11 h),
      fun h => k (a12 h), fun h => k (a13 h)⟩

/-- Integration over the blow-up: the coefficient of the class of a point. -/
def integral : Coh →ₗ[ℝ] ℝ where
  toFun a := a.p₅
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The hyperplane class. -/
def hyperplane : Coh := ⟨0, 1, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
/-- The class of the exceptional divisor. -/
def exceptional : Coh := ⟨0, 0, 0, 0, 0, 0, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
/-- The ample class `3 H - E`. -/
def ample : Coh := ⟨0, 3, 0, 0, 0, 0, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- The subalgebra generated by the classes of the divisors `H` and `E`. -/
def divisorAlgebra : Subalgebra ℝ Coh := Algebra.adjoin ℝ {hyperplane, exceptional}

end Coh

/-- **When an algebra of cycle classes has symmetric dimensions.**

* Criterion. Let `A` be a graded algebra of classes with top degree `d` (which may be smaller than
  the dimension of the variety), and `ℓ ∈ A¹` a class for which the Hodge-Riemann relations hold
  on `A`. Then `dim Aⁿ ≤ dim A^(d-n)` for `n ≤ d/2`, and the following are equivalent: the
  dimensions are symmetric; `A` has the Hard Lefschetz property; `A` has Poincaré duality.
* Symmetry can fail even if `A¹` contains an ample class. On the blow-up of `ℙ⁵` along
  `ℙ¹ × ℙ¹` embedded by `O(1,2)`, the whole algebra has dimensions `1, 2, 4, 4, 2, 1` and satisfies
  the Hodge-Riemann relations for the class `3 H - E`, and the subalgebra generated by the
  divisors `H` and `E` contains `3 H - E` and has dimensions `1, 2, 3, 4, 2, 1`. -/
theorem main :
    (∀ (H : Type) [CommRing H] [Algebra ℝ H] (gr : ℕ → Submodule ℝ H) [SetLike.GradedMonoid gr]
      (A : Subalgebra ℝ H) (d : ℕ) (ℓ : H) (I : H →ₗ[ℝ] ℝ),
      (∀ n, FiniteDimensional ℝ (piece gr A n)) → HodgeRiemann gr A d ℓ I →
      (∀ n, 2 * n ≤ d →
        Module.finrank ℝ (piece gr A n) ≤ Module.finrank ℝ (piece gr A (d - n))) ∧
      (DimensionSymmetry gr A d ↔ HardLefschetz gr A d ℓ) ∧
      (DimensionSymmetry gr A d ↔ PoincareDuality gr A d I)) ∧
    (SetLike.GradedMonoid Coh.gr ∧
      HodgeRiemann Coh.gr ⊤ 5 Coh.ample Coh.integral ∧
      HardLefschetz Coh.gr ⊤ 5 Coh.ample ∧ PoincareDuality Coh.gr ⊤ 5 Coh.integral ∧
      (List.range 6).map (fun n => Module.finrank ℝ (piece Coh.gr ⊤ n)) = [1, 2, 4, 4, 2, 1] ∧
      HodgeRiemann Coh.gr Coh.divisorAlgebra 5 Coh.ample Coh.integral ∧
      (List.range 6).map (fun n => Module.finrank ℝ (piece Coh.gr Coh.divisorAlgebra n)) =
        [1, 2, 3, 4, 2, 1] ∧
      ¬ DimensionSymmetry Coh.gr Coh.divisorAlgebra 5) := by
  sorry

end OMA.S_mo_391981
