import Mathlib

/-!
# Atkinson-Mingo theorem

Source: https://mathoverflow.net/questions/343510

Following N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Chapter 17:
Let `A` be a (not necessarily unital) complex C*-algebra and `H_A` the standard Hilbert
`A`-module of sequences `x : ℕ → A` such that `∑_{n=0}^∞ x_n* x_n` converges in norm in `A`.
Let `B(H_A)` be the algebra of bounded (adjointable) operators on `H_A`, `K(H_A) ⊆ B(H_A)`
the closed ideal of compact operators (operator-norm closure of the span of rank-one operators
`θ_{x, y}(z) = x ⟨y, z⟩`), `F_A ⊆ B(H_A)` the Fredholm operators (those invertible modulo
`K(H_A)`), and `F'_A ⊆ B(H_A)` the operators `F` admitting a compact perturbation `F + K`
with closed image whose kernel and cokernel are of finite rank (right `A`-module direct
summands of `A^m` for some `m : ℕ`). Does the inclusion `F_A ⊆ F'_A` hold whenever `A` is
`σ`-unital?
-/

namespace OMA.S_mo_343510

open scoped BigOperators

/-- Positive elements `b* b` of a complex C*-algebra `A`. -/
def IsPosElem {A : Type*} [NonUnitalCStarAlgebra A] (a : A) : Prop :=
  ∃ b : A, a = star b * b

/-- A complex C*-algebra `A` is `σ`-unital if it admits a countable increasing positive
contractive two-sided approximate unit. -/
def IsSigmaUnital (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ∃ u : ℕ → A,
    (∀ n, IsPosElem (u n)) ∧
    (∀ n, IsPosElem (u (n + 1) - u n)) ∧
    (∀ n, ‖u n‖ ≤ 1) ∧
    (∀ a : A,
      Filter.Tendsto (fun n => u n * a) Filter.atTop (nhds a) ∧
      Filter.Tendsto (fun n => a * u n) Filter.atTop (nhds a))

/-- Norm convergence in `A` of the series `∑_{n=0}^∞ x_n* x_n`. -/
def IsSquareSummable {A : Type*} [NonUnitalCStarAlgebra A] (x : ℕ → A) : Prop :=
  ∃ s : A, Filter.Tendsto
    (fun N => ∑ n ∈ Finset.range N, star (x n) * x n) Filter.atTop (nhds s)

/-- The standard Hilbert `A`-module `H_A = { x : ℕ → A | ∑ x_n* x_n converges in A }`. -/
abbrev StdHilbertMod (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  { x : ℕ → A // IsSquareSummable x }

/-- The zero element of `H_A`. -/
def hZero {A : Type*} [NonUnitalCStarAlgebra A] : StdHilbertMod A :=
  ⟨fun _ => 0, 0, tendsto_const_nhds.congr fun _ =>
    (Finset.sum_eq_zero fun _ _ => mul_zero (star (0 : A))).symm⟩

/-- The `A`-valued inner product `⟨x, y⟩ = ∑_{n=0}^∞ x_n* y_n` on `H_A`. -/
noncomputable def hInner {A : Type*} [NonUnitalCStarAlgebra A]
    (x y : StdHilbertMod A) : A :=
  Filter.limUnder Filter.atTop (fun N => ∑ n ∈ Finset.range N, star (x.1 n) * y.1 n)

/-- The Hilbert `A`-module norm `‖x‖ = ‖⟨x, x⟩‖^{1/2}` on `H_A`. -/
noncomputable def hNorm {A : Type*} [NonUnitalCStarAlgebra A]
    (x : StdHilbertMod A) : ℝ :=
  Real.sqrt ‖hInner x x‖

/-- The Hilbert `A`-module distance `‖x - y‖ = ‖⟨x - y, x - y⟩‖^{1/2}` on `H_A`. -/
noncomputable def hDist {A : Type*} [NonUnitalCStarAlgebra A]
    (x y : StdHilbertMod A) : ℝ :=
  Real.sqrt ‖Filter.limUnder Filter.atTop
    (fun N => ∑ n ∈ Finset.range N, star (x.1 n - y.1 n) * (x.1 n - y.1 n))‖

/-- Bounded (adjointable) operators `B(H_A)` on the standard Hilbert `A`-module `H_A`.
Every adjointable map on `H_A` is automatically `ℂ`-linear, right `A`-linear, and
norm-bounded (Wegge-Olsen, Lemma 15.2.3). -/
structure BoundedOp (A : Type*) [NonUnitalCStarAlgebra A] where
  toFun : StdHilbertMod A → StdHilbertMod A
  adj : StdHilbertMod A → StdHilbertMod A
  isAdjoint : ∀ x y : StdHilbertMod A, hInner (toFun x) y = hInner x (adj y)

/-- Finite-rank operators on `H_A`: finite sums of rank-one operators `θ_{x, y}(z) = x ⟨y, z⟩`
(complex scalars absorb into `x`). -/
def IsFiniteRankOp {A : Type*} [NonUnitalCStarAlgebra A] (R : BoundedOp A) : Prop :=
  ∃ (m : ℕ) (x y : Fin m → StdHilbertMod A),
    ∀ (z : StdHilbertMod A) (n : ℕ),
      (R.toFun z).1 n = ∑ i : Fin m, (x i).1 n * hInner (y i) z

/-- Compact operators `K(H_A) ⊆ B(H_A)`: the operator-norm closure of the finite-rank
operators on `H_A`. -/
def IsCompactOp {A : Type*} [NonUnitalCStarAlgebra A] (K : BoundedOp A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (R : BoundedOp A) (c : ℝ),
      IsFiniteRankOp R ∧ 0 ≤ c ∧ c < ε ∧
      ∀ z : StdHilbertMod A, hDist (K.toFun z) (R.toFun z) ≤ c * hNorm z

/-- Fredholm operators `F_A ⊆ B(H_A)`: operators in `B(H_A)` invertible modulo `K(H_A)`. -/
def IsFredholmOp {A : Type*} [NonUnitalCStarAlgebra A] (F : BoundedOp A) : Prop :=
  ∃ G K₁ K₂ : BoundedOp A,
    IsCompactOp K₁ ∧ IsCompactOp K₂ ∧
    (∀ (z : StdHilbertMod A) (n : ℕ),
      (F.toFun (G.toFun z)).1 n - z.1 n = (K₁.toFun z).1 n) ∧
    (∀ (z : StdHilbertMod A) (n : ℕ),
      (G.toFun (F.toFun z)).1 n - z.1 n = (K₂.toFun z).1 n)

/-- Closedness of the image `im T ⊆ H_A` with respect to the Hilbert `A`-module norm. -/
def HasClosedImage {A : Type*} [NonUnitalCStarAlgebra A] (T : BoundedOp A) : Prop :=
  ∀ (u : ℕ → StdHilbertMod A) (y : StdHilbertMod A),
    (∀ k, u k ∈ Set.range T.toFun) →
    Filter.Tendsto (fun k => hDist (u k) y) Filter.atTop (nhds 0) →
    y ∈ Set.range T.toFun

/-- The kernel `ker T = { x ∈ H_A | T x = 0 }` of `T ∈ B(H_A)`. -/
abbrev OpKernel {A : Type*} [NonUnitalCStarAlgebra A] (T : BoundedOp A) : Type _ :=
  { x : StdHilbertMod A // T.toFun x = hZero }

/-- `ker T` is of finite rank: isomorphic as a complex right `A`-module to a direct summand
of `A^m` for some `m : ℕ`. -/
def HasFiniteRankKernel {A : Type*} [NonUnitalCStarAlgebra A] (T : BoundedOp A) : Prop :=
  ∃ (m : ℕ) (f : OpKernel T → Fin m → A) (g : (Fin m → A) → OpKernel T),
    (∀ x y z : OpKernel T, (∀ n, z.1.1 n = x.1.1 n + y.1.1 n) → f z = f x + f y) ∧
    (∀ (c : ℂ) (x z : OpKernel T), (∀ n, z.1.1 n = c • x.1.1 n) → f z = c • f x) ∧
    (∀ (a : A) (x z : OpKernel T),
      (∀ n, z.1.1 n = x.1.1 n * a) → ∀ i, f z i = f x i * a) ∧
    (∀ (u v : Fin m → A) (n : ℕ), (g (u + v)).1.1 n = (g u).1.1 n + (g v).1.1 n) ∧
    (∀ (c : ℂ) (u : Fin m → A) (n : ℕ), (g (c • u)).1.1 n = c • (g u).1.1 n) ∧
    (∀ (a : A) (u : Fin m → A) (n : ℕ),
      (g (fun i => u i * a)).1.1 n = (g u).1.1 n * a) ∧
    (∀ x : OpKernel T, g (f x) = x)

/-- The cokernel `coker T = H_A / im T` of `T ∈ B(H_A)`. -/
def OpCokernel {A : Type*} [NonUnitalCStarAlgebra A] (T : BoundedOp A) : Type _ :=
  Quot fun x y : StdHilbertMod A =>
    ∃ w : StdHilbertMod A, ∀ n : ℕ, x.1 n - y.1 n = (T.toFun w).1 n

/-- `coker T = H_A / im T` is of finite rank: isomorphic as a complex right `A`-module to a
direct summand of `A^m` for some `m : ℕ`. -/
def HasFiniteRankCokernel {A : Type*} [NonUnitalCStarAlgebra A] (T : BoundedOp A) : Prop :=
  let π : StdHilbertMod A → OpCokernel T := Quot.mk _
  ∃ (m : ℕ) (f : OpCokernel T → Fin m → A) (g : (Fin m → A) → OpCokernel T),
    (∀ x y z : StdHilbertMod A,
      (∀ n, z.1 n = x.1 n + y.1 n) → f (π z) = f (π x) + f (π y)) ∧
    (∀ (c : ℂ) (x z : StdHilbertMod A),
      (∀ n, z.1 n = c • x.1 n) → f (π z) = c • f (π x)) ∧
    (∀ (a : A) (x z : StdHilbertMod A),
      (∀ n, z.1 n = x.1 n * a) → ∀ i, f (π z) i = f (π x) i * a) ∧
    (∀ (u v : Fin m → A) (x y z : StdHilbertMod A),
      π x = g u → π y = g v → (∀ n, z.1 n = x.1 n + y.1 n) → g (u + v) = π z) ∧
    (∀ (c : ℂ) (u : Fin m → A) (x z : StdHilbertMod A),
      π x = g u → (∀ n, z.1 n = c • x.1 n) → g (c • u) = π z) ∧
    (∀ (a : A) (u : Fin m → A) (x z : StdHilbertMod A),
      π x = g u → (∀ n, z.1 n = x.1 n * a) → g (fun i => u i * a) = π z) ∧
    (∀ q : OpCokernel T, g (f q) = q)

/-- The subspace `F'_A ⊆ B(H_A)` of operators `F` admitting a compact perturbation `F + K`
with closed image whose kernel and cokernel are of finite rank. -/
def IsInFPrime {A : Type*} [NonUnitalCStarAlgebra A] (F : BoundedOp A) : Prop :=
  ∃ K T : BoundedOp A,
    IsCompactOp K ∧
    (∀ (z : StdHilbertMod A) (n : ℕ),
      (T.toFun z).1 n = (F.toFun z).1 n + (K.toFun z).1 n) ∧
    HasClosedImage T ∧
    HasFiniteRankKernel T ∧
    HasFiniteRankCokernel T

/-- Does the Atkinson-Mingo inclusion `F_A ⊆ F'_A` hold for every `σ`-unital complex
C*-algebra `A`? -/
theorem main :
    ∀ (A : Type) [NonUnitalCStarAlgebra A],
      IsSigmaUnital A →
      ∀ F : BoundedOp A, IsFredholmOp F → IsInFPrime F := by
  sorry

end OMA.S_mo_343510
