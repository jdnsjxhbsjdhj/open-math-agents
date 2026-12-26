import Mathlib

/-!
# All maximal tori of a special orthogonal group

Source: https://mathoverflow.net/questions/489842

Mikhail Borovoi asked how to describe all maximal tori in the special orthogonal group
`G = SO(V, q) ⊂ SL(V)` of a non-degenerate quadratic form `q(x₁, …, xₙ) = a₁ x₁² + … + aₙ xₙ²`
over a field `K` of characteristic different from `2`, for `n ≥ 5`.

This file formalizes Weil's classification of maximal tori in `SO(V, q)` in terms of
commutative étale `K`-algebras with involution of the first kind:

1. **Data:** Given `m = ⌊n/2⌋`, a Weil datum consists of a finite-dimensional
   commutative `K`-algebra `E` of dimension `2m` that is étale over `K` (equivalently, its trace
   bilinear form `(x, y) ↦ Tr_{E/K}(xy)` is non-degenerate), equipped with a `K`-algebra
   involution `τ`, an anti-invariant unit `u ∈ Eˣ` with `τ u = -u` (ensuring `E / E^τ` is a
   quadratic étale extension of dimension `2` over the fixed algebra `F = E^τ`), and an
   invariant unit `λ ∈ Eˣ` with `τ λ = λ`.
   It carries the Weil quadratic form `q_{E,τ,λ}(x) = Tr_{E/K}(λ · x · τ(x))` and the norm-1
   torus `T_{E,τ} = { L_t | t ∈ E, t · τ(t) = 1 } ⊂ End_K(E)`.

2. **Soundness:** For every such `(E, τ, u, λ)`, `q_{E,τ,λ}` is non-degenerate, `T_{E,τ}` is a
   commutative subgroup of `SO(E, q_{E,τ,λ})` (preserving `q_{E,τ,λ}` and having determinant `1`),
   and `T_{E,τ}` equals the centralizer of `E` in `O(E, q_{E,τ,λ})` (hence is self-centralizing
   in `SO(E, q_{E,τ,λ})`).

3. **Completeness:** Given any orthogonal decomposition `V = V₀ ⊕ W` with `dim V₀ = n mod 2`,
   `dim W = 2 ⌊n/2⌋`, and `W` non-degenerate, and any `2 ⌊n/2⌋`-dimensional commutative étale
   `K`-subalgebra `S ⊂ End_K(W)` stable under the adjoint involution `σ` of `q|_W` and containing
   a `σ`-anti-invariant unit, there exist a `σ`-invariant unit `λ ∈ Sˣ` and a `K`-linear isometry
   equivalence `φ : S ≃ₗ[K] W` from `(S, q_{S,σ,λ})` to `(W, q|_W)` intertwining left
   multiplication by `S` with the action of `S` on `W` (so `φ` identifies `T_{S,σ}` with the
   elements of `S` in `SO(W, q|_W)`). Moreover, when `n` is odd, `V₀` is isometric to `(K, c z²)`
   for some nonzero `c ∈ K`.
-/

namespace OMA.S_mo_489842

/-- The diagonal quadratic form `q(x₁, …, xₙ) = a₁ x₁² + … + aₙ xₙ²`. -/
noncomputable def diagForm {K : Type} [Field K] {n : ℕ} (a : Fin n → K) :
    QuadraticForm K (Fin n → K) :=
  QuadraticMap.weightedSumSquares K a

/-- Non-degeneracy of a symmetric bilinear form `B`: its left radical is trivial. -/
def BilinNondeg {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : Prop :=
  ∀ x : V, (∀ y : V, B x y = 0) → x = 0

/-- A finite-dimensional commutative `K`-algebra `E` is étale over `K` if its trace bilinear
form `(x, y) ↦ Tr_{E/K}(xy)` is non-degenerate. -/
def IsEtaleTrace (K E : Type) [Field K] [CommRing E] [Algebra K E] : Prop :=
  ∀ x : E, (∀ y : E, Algebra.trace K E (x * y) = 0) → x = 0

/-- The Weil quadratic form `q_{E,τ,λ}(x) = Tr_{E/K}(λ · x · τ(x))` on `E`. -/
noncomputable def weilQuadForm (K E : Type) [Field K] [CommRing E] [Algebra K E]
    (τ : E ≃ₐ[K] E) (lam : E) : QuadraticForm K E where
  toFun x := Algebra.trace K E (lam * (x * τ x))
  toFun_smul c x := by
    have h1 : (c • x) * τ (c • x) = (c * c) • (x * τ x) := by
      rw [map_smul, smul_mul_smul_comm]
    rw [h1, mul_smul_comm, map_smul, smul_eq_mul]
  exists_companion' := by
    refine ⟨{
      toFun := fun x => {
        toFun := fun y => Algebra.trace K E (lam * (x * τ y + τ x * y))
        map_add' := fun y z => by
          rw [← map_add]
          congr 1
          rw [map_add τ]
          ring
        map_smul' := fun c y => by
          rw [map_smul, mul_smul_comm, mul_smul_comm, ← smul_add, mul_smul_comm, map_smul,
            RingHom.id_apply]
      }
      map_add' := fun x y => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
        rw [show (x + y) * τ z + (τ x + τ y) * z = (x * τ z + τ x * z) + (y * τ z + τ y * z) by
          ring, mul_add, map_add]
      map_smul' := fun c x => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, smul_mul_assoc, ← smul_add, mul_smul_comm]
    }, ?_⟩
    intro x y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add]
    rw [show (x + y) * (τ x + τ y) = x * τ x + y * τ y + (x * τ y + τ x * y) by ring,
      mul_add, mul_add, map_add, map_add]

/-- The norm-1 torus `T_{E,τ}` viewed as a subset of `End_K(E)` via left multiplication. -/
def normOneTorus {K E : Type} [Field K] [CommRing E] [Algebra K E]
    (τ : E ≃ₐ[K] E) : Set (E →ₗ[K] E) :=
  { f | ∃ t : E, t * τ t = 1 ∧ f = LinearMap.mulLeft K t }

/-- Soundness of Weil's construction: for every `2m`-dimensional commutative étale `K`-algebra `E`
with involution `τ`, anti-invariant unit `u ∈ Eˣ`, and `τ`-invariant unit `λ ∈ Eˣ`, the Weil
quadratic form `q_{E,τ,λ}` is non-degenerate, every element of `normOneTorus τ` preserves it and
has determinant `1`, and `normOneTorus τ` is commutative and equals the centralizer of `L(E)` in
`O(E, q_{E,τ,λ})`. -/
def Soundness (K : Type) [Field K] (m : ℕ) : Prop :=
  ∀ (E : Type) [CommRing E] [Algebra K E] [Module.Finite K E],
    Module.finrank K E = 2 * m →
    IsEtaleTrace K E →
    ∀ (τ : E ≃ₐ[K] E),
      (∀ x : E, τ (τ x) = x) →
      (∃ u : Eˣ, τ (u : E) = -(u : E)) →
      ∀ (lam : Eˣ),
        τ (lam : E) = (lam : E) →
        let q := weilQuadForm K E τ (lam : E)
        let T := normOneTorus (K := K) τ
        BilinNondeg q.polarBilin ∧
        (∀ f ∈ T, (∀ x : E, q (f x) = q x) ∧ LinearMap.det f = 1) ∧
        (∀ f ∈ T, ∀ g ∈ T, f.comp g = g.comp f) ∧
        (∀ g : E →ₗ[K] E,
          (∀ x : E, q (g x) = q x) →
          (∀ a : E, g.comp (LinearMap.mulLeft K a) = (LinearMap.mulLeft K a).comp g) →
          g ∈ T)

/-- Completeness of Weil's classification for `q(x) = ∑ a_i x_i²` on `V = Kⁿ`:
every orthogonal splitting `V = V₀ ⊕ W` (`dim V₀ = n mod 2`, `dim W = 2 ⌊n/2⌋`, `W`
non-degenerate) together with a `2 ⌊n/2⌋`-dimensional commutative étale `K`-subalgebra
`S ⊂ End_K(W)` closed under the adjoint involution `σ` of `q|_W` and containing a
`σ`-anti-invariant unit arises from a `σ`-invariant unit `λ ∈ Sˣ` and an isometry
`φ : (S, q_{S,σ,λ}) ≃ₗ[K] (W, q|_W)` intertwining left multiplication by `S` with the action
of `S` on `W`; when `n` is odd, `V₀` is isometric to `(K, c z²)` for some `c ≠ 0`. -/
def Completeness (K : Type) [Field K] {n : ℕ} (a : Fin n → K) : Prop :=
  let q := diagForm a
  let B := q.polarBilin
  let m := n / 2
  let r := n % 2
  ∀ (V₀ W : Submodule K (Fin n → K)),
    IsCompl V₀ W →
    (∀ v ∈ V₀, ∀ w ∈ W, B v w = 0) →
    Module.finrank K V₀ = r →
    Module.finrank K W = 2 * m →
    (∀ w ∈ W, (∀ w' ∈ W, B w w' = 0) → w = 0) →
    ∀ (S : Subalgebra K (W →ₗ[K] W)),
      (∀ s ∈ S, ∀ t ∈ S, s * t = t * s) →
      Module.finrank K S = 2 * m →
      (∀ s : S, (∀ t : S, LinearMap.trace K S (LinearMap.mulLeft K (s * t)) = 0) → s = 0) →
      ∀ (τ : S →ₗ[K] S),
        (∀ s : S, ∀ x y : W, B ((s : W →ₗ[K] W) x) y = B x ((τ s : W →ₗ[K] W) y)) →
        (∃ u : S, (∃ v : S, u * v = 1) ∧ τ u + u = 0) →
        ∃ (τAlg : S ≃ₐ[K] S) (lam : S) (φ : S ≃ₗ[K] W),
          (∀ s : S, τAlg s = τ s) ∧
          (∀ s : S, τAlg (τAlg s) = s) ∧
          (∃ mu : S, lam * mu = 1) ∧
          τAlg lam = lam ∧
          (∀ s : S, q (φ s) = LinearMap.trace K S (LinearMap.mulLeft K (lam * (s * τAlg s)))) ∧
          (∀ s t : S, φ (s * t) = (s : W →ₗ[K] W) (φ t)) ∧
          (∀ s : S,
            ((∀ w : W, q ((s : W →ₗ[K] W) w) = q w) ∧ LinearMap.det (s : W →ₗ[K] W) = 1) ↔
              s * τAlg s = 1) ∧
          (r = 1 → ∃ (c : K) (ψ : K ≃ₗ[K] V₀), c ≠ 0 ∧ ∀ z : K, q (ψ z) = c * z ^ 2)

/-- Weil's classification of maximal tori in `SO(V, q)` for any non-degenerate diagonal
quadratic form `q(x₁, …, xₙ) = a₁ x₁² + … + aₙ xₙ²` (`n ≥ 5`) over any field `K` of
characteristic different from `2`. -/
theorem main :
    ∀ (K : Type) [Field K] [NeZero (2 : K)] (n : ℕ), 5 ≤ n →
    ∀ (a : Fin n → K), (∀ i, a i ≠ 0) →
      Soundness K (n / 2) ∧ Completeness K a := by
  sorry

end OMA.S_mo_489842
