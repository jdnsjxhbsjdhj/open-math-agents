import Mathlib

/-!
# Formal Group Laws, Infinitesimal Commutators, and the Jacobi Identity (MO 291051)

Source: https://mathoverflow.net/q/291051
Claims live in Question body:
- Question recalls that in synthetic differential geometry (SDG), exponentiating a microlinear
  group by standard first-order infinitesimals and taking the infinitesimal commutator yields a
  Lie algebra (satisfying bilinearity, skew-symmetry, and the Jacobi identity), and that this
  operation factors through formal group laws (FGLs).

Conventions mapped to Mathlib:
- Given a commutative ring `R : Type u` and an associative `R`-algebra `A : Type v`, model the
  mixed second-order infinitesimal ring `A[ε₁, ε₂]/(ε₁², ε₂²)` by the explicit 4-component ring
  `Dual2 A` with elements `a₀ + ε₁ a₁ + ε₂ a₂ + ε₁ ε₂ a₁₂`.
- Define the infinitesimal elements `exp₁ x := ⟨1, x, 0, 0⟩`, `exp₂ y := ⟨1, 0, y, 0⟩`, with exact
  inverses `exp₁ (-x)` and `exp₂ (-y)`.
- We prove:
  1. `Dual2 A` is a ring (`Ring (Dual2 A)`) and `exp₁ x`, `exp₂ y` satisfy
     `exp₁ x * exp₁ (-x) = 1`, `exp₁ (-x) * exp₁ x = 1`, `exp₂ y * exp₂ (-y) = 1`, and
     `exp₂ (-y) * exp₂ y = 1`.
  2. The group commutator `exp₁ x * exp₂ y * exp₁ (-x) * exp₂ (-y)` equals
     `⟨1, 0, 0, x * y - y * x⟩`, extracting the Lie bracket `[x, y] = x * y - y * x` in the
     `ε₁ ε₂` slot.
  3. The extracted bracket `[x, y]` is bilinear over `R`, alternating (`[x, x] = 0`),
     skew-symmetric (`[x, y] = -[y, x]`), satisfies the Jacobi identity
     `[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0`, and satisfies the Leibniz rule
     `[x, y * z] = [x, y] * z + y * [x, z]`.
  4. Factorization through quadratic formal group laws: for any `R`-module `M : Type v` and any
     `R`-bilinear map `B : M →ₗ[R] M →ₗ[R] M`, the associative quadratic formal group law
     `fglOp B (x₁, x₂, x₁₂) (y₁, y₂, y₁₂) = (x₁ + y₁, x₂ + y₂, x₁₂ + y₁₂ + B x₁ y₂ + B x₂ y₁)`
     has identity `0`, associativity, inverses `(-x, 0, 0)` and `(0, -y, 0)` for pure tangents, and
     group commutator `(x, 0, 0) ⋆ (0, y, 0) ⋆ (-x, 0, 0) ⋆ (0, -y, 0) = (0, 0, B x y - B y x)`,
     which is skew-symmetric and vanishes identically iff `B` is symmetric.
  5. Concrete non-abelian Heisenberg witness on `ℤ × ℤ × ℤ`: the bilinear map
     `B x y = (0, 0, x.1 * y.2)` yields a nonzero bracket satisfying the Jacobi identity.

What is not stated: synthetic differential geometry axioms (Kock-Lawvere) in a lined topos,
higher-order microlinearity, or Leibniz algebras from non-associative higher-order formal group laws.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_291051

/-- The mixed second-order infinitesimal ring `A[ε₁, ε₂] / (ε₁², ε₂²)` over a ring `A`. -/
structure Dual2 (A : Type v) where
  c0 : A
  c1 : A
  c2 : A
  c12 : A

/-- Multiplication in `A[ε₁, ε₂] / (ε₁², ε₂²)`. -/
def dual2Mul {A : Type v} [Ring A] (p q : Dual2 A) : Dual2 A :=
  ⟨p.c0 * q.c0,
   p.c0 * q.c1 + p.c1 * q.c0,
   p.c0 * q.c2 + p.c2 * q.c0,
   p.c0 * q.c12 + p.c1 * q.c2 + p.c2 * q.c1 + p.c12 * q.c0⟩

/-- Additive abelian group structure on `Dual2 A`. -/
instance dual2AddCommGroup {A : Type v} [Ring A] : AddCommGroup (Dual2 A) where
  zero := ⟨0, 0, 0, 0⟩
  add p q := ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c12 + q.c12⟩
  neg p := ⟨-p.c0, -p.c1, -p.c2, -p.c12⟩
  sub p q := ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c12 - q.c12⟩
  nsmul n p := ⟨n • p.c0, n • p.c1, n • p.c2, n • p.c12⟩
  zsmul z p := ⟨z • p.c0, z • p.c1, z • p.c2, z • p.c12⟩
  add_assoc a b c := by
    cases a; cases b; cases c
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact add_assoc _ _ _
  zero_add a := by
    cases a
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact zero_add _
  add_zero a := by
    cases a
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact add_zero _
  nsmul_zero a := by
    cases a
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact zero_nsmul _
  nsmul_succ n a := by
    cases a
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact succ_nsmul _ n
  zsmul_zero' a := by
    cases a
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact zero_zsmul _
  zsmul_succ' n a := by
    cases a
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by
    cases a
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by
    cases a
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact neg_add_cancel _
  add_comm a b := by
    cases a; cases b
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact add_comm _ _
  sub_eq_add_neg a b := by
    cases a; cases b
    show Dual2.mk _ _ _ _ = Dual2.mk _ _ _ _
    congr 1 <;> exact sub_eq_add_neg _ _

/-- Ring structure on `Dual2 A`. -/
instance dual2Ring {A : Type v} [Ring A] : Ring (Dual2 A) where
  one := ⟨1, 0, 0, 0⟩
  mul := dual2Mul
  left_distrib a b c := by
    cases a; cases b; cases c
    change dual2Mul _ ⟨_ + _, _ + _, _ + _, _ + _⟩ =
      ⟨(dual2Mul _ _).c0 + (dual2Mul _ _).c0, (dual2Mul _ _).c1 + (dual2Mul _ _).c1,
       (dual2Mul _ _).c2 + (dual2Mul _ _).c2, (dual2Mul _ _).c12 + (dual2Mul _ _).c12⟩
    dsimp [dual2Mul]
    congr 1
    · exact mul_add _ _ _
    · simp only [mul_add]; abel
    · simp only [mul_add]; abel
    · simp only [mul_add]; abel
  right_distrib a b c := by
    cases a; cases b; cases c
    change dual2Mul ⟨_ + _, _ + _, _ + _, _ + _⟩ _ =
      ⟨(dual2Mul _ _).c0 + (dual2Mul _ _).c0, (dual2Mul _ _).c1 + (dual2Mul _ _).c1,
       (dual2Mul _ _).c2 + (dual2Mul _ _).c2, (dual2Mul _ _).c12 + (dual2Mul _ _).c12⟩
    dsimp [dual2Mul]
    congr 1
    · exact add_mul _ _ _
    · simp only [add_mul]; abel
    · simp only [add_mul]; abel
    · simp only [add_mul]; abel
  zero_mul a := by
    cases a
    change dual2Mul ⟨0, 0, 0, 0⟩ _ = ⟨0, 0, 0, 0⟩
    dsimp [dual2Mul]; congr 1 <;> simp
  mul_zero a := by
    cases a
    change dual2Mul _ ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩
    dsimp [dual2Mul]; congr 1 <;> simp
  mul_assoc a b c := by
    cases a; cases b; cases c
    change dual2Mul (dual2Mul _ _) _ = dual2Mul _ (dual2Mul _ _)
    dsimp [dual2Mul]
    congr 1
    · exact mul_assoc _ _ _
    · simp only [mul_add, add_mul, mul_assoc]; abel
    · simp only [mul_add, add_mul, mul_assoc]; abel
    · simp only [mul_add, add_mul, mul_assoc]; abel
  one_mul a := by
    cases a
    change dual2Mul ⟨1, 0, 0, 0⟩ _ = _
    dsimp [dual2Mul]; congr 1 <;> simp
  mul_one a := by
    cases a
    change dual2Mul _ ⟨1, 0, 0, 0⟩ = _
    dsimp [dual2Mul]; congr 1 <;> simp

/-- Infinitesimal tangent element `1 + ε₁ x`. -/
def exp1 {A : Type v} [Ring A] (x : A) : Dual2 A := ⟨1, x, 0, 0⟩

/-- Infinitesimal tangent element `1 + ε₂ y`. -/
def exp2 {A : Type v} [Ring A] (y : A) : Dual2 A := ⟨1, 0, y, 0⟩

/-- Commutator bracket `[x, y] = x * y - y * x`. -/
def comm {A : Type v} [Ring A] (x y : A) : A := x * y - y * x

/-- Truncated quadratic formal group law operation on `M × M × M` associated to a bilinear map `B`. -/
def fglOp {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) (p q : M × M × M) : M × M × M :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + B p.1 q.2.1 + B p.2.1 q.1)

/-- Infinitesimal commutator extraction in `Dual2 A`, Lie/Jacobi/Leibniz identities, factorization
through quadratic formal group laws, and a non-abelian Heisenberg witness over `ℤ`. -/
theorem main : (∀ (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A] (x y z : A) (r : R), exp1 x * exp1 (-x) = 1 ∧ exp1 (-x) * exp1 x = 1 ∧ exp2 y * exp2 (-y) = 1 ∧ exp2 (-y) * exp2 y = 1 ∧ exp1 x * exp2 y * exp1 (-x) * exp2 (-y) = ⟨1, 0, 0, comm x y⟩ ∧ comm (r • x) y = r • comm x y ∧ comm x (r • y) = r • comm x y ∧ comm x x = 0 ∧ comm x y = -comm y x ∧ comm x (comm y z) + comm y (comm z x) + comm z (comm x y) = 0 ∧ comm x (y * z) = comm x y * z + y * comm x z) ∧ (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] (B : M →ₗ[R] M →ₗ[R] M) (p q s : M × M × M) (x y : M), fglOp B (0, 0, 0) p = p ∧ fglOp B p (0, 0, 0) = p ∧ fglOp B (fglOp B p q) s = fglOp B p (fglOp B q s) ∧ fglOp B (x, 0, 0) (-x, 0, 0) = (0, 0, 0) ∧ fglOp B (0, y, 0) (0, -y, 0) = (0, 0, 0) ∧ fglOp B (fglOp B (fglOp B (x, 0, 0) (0, y, 0)) (-x, 0, 0)) (0, -y, 0) = (0, 0, B x y - B y x) ∧ (B x y - B y x = -(B y x - B x y)) ∧ ((∀ a b : M, B a b - B b a = 0) ↔ (∀ a b : M, B a b = B b a))) ∧ (∃ B : (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ), (∃ x y, B x y - B y x ≠ 0) ∧ ∀ x y z, (B x (B y z - B z y) - B (B y z - B z y) x) + (B y (B z x - B x z) - B (B z x - B x z) y) + (B z (B x y - B y x) - B (B x y - B y x) z) = 0) := by sorry

end OMA.S_mo_291051
