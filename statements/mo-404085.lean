import Mathlib

/-!
# Smooth Fiber Bundles `f : ℂ³ → ℂ`: Contractibility, Triangular Trivialization, Singular-Fiber Obstructions, and Cancellation Unit Rigidity

Source: https://mathoverflow.net/questions/404085
- Question & answer: Asks whether a morphism of algebraic varieties $f : \mathbb{C}^3 \to \mathbb{C}$
  that is a smooth fiber bundle must have fiber isomorphic to $\mathbb{C}^2$. The answer notes that
  $f$ is smooth as a morphism of varieties and that if $\mathbb{C}^3 \cong S \times \mathbb{C}$
  (global product), then $S \cong \mathbb{C}^2$ by Miyanishi–Sugie–Fujita Zariski cancellation for
  $\mathbb{A}^2$.

Conventions & Scope:
- Part 1 (Topological Fiber Bundle over a Contractible Base):
  1. `Fin 3 → ℂ` and `ℂ` are contractible (`ContractibleSpace`).
  2. For any continuous map `f : E → B` with a global trivialization `e : E ≃ₜ B × F` over `B`
     (`∀ x, (e x).1 = f x`) and `ContractibleSpace E`:
     - Every fiber `{x : E // f x = c}` is homeomorphic to `F`.
     - All fibers `{x : E // f x = c₁}` and `{x : E // f x = c₂}` are homeomorphic.
     - `F` (and hence every fiber `{x : E // f x = c}`) is contractible and path-connected.
- Part 2 (Quasi-Linear / Triangular Polynomial Morphisms `f = a X₀ + g(X₁, X₂)` over `ℂ`):
  For any `a : ℂ` with `a ≠ 0` and any `g : MvPolynomial (Fin 2) ℂ`, let
  `triPoly a g := C a * X 0 + lift23 g : MvPolynomial (Fin 3) ℂ`. Proves:
  1. Global algebraic & topological trivialization: there is a homeomorphism
     `Φ : (Fin 3 → ℂ) ≃ₜ ℂ × (Fin 2 → ℂ)` with `(Φ x).1 = MvPolynomial.eval x (triPoly a g)` for
     all `x : Fin 3 → ℂ` (making `eval (triPoly a g)` a globally trivial bundle with fiber `ℂ²`).
  2. Every fiber `{x : Fin 3 → ℂ // MvPolynomial.eval x (triPoly a g) = c}` is homeomorphic to
     `Fin 2 → ℂ`.
  3. Exact affine coordinate-ring isomorphism: for every `c : ℂ`,
     `(MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {triPoly a g - MvPolynomial.C c}) ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ`.
- Part 3 (Smoothness / Singular-Fiber Obstruction & Non-Isomorphic Smooth Fiber `x₀ x₁ = 1`):
  1. Every polynomial `f : MvPolynomial (Fin 3) ℂ` homogeneous of degree `d ≥ 2`
     (`∀ m ∈ f.support, ∑ i : Fin 3, m i = d`) has a critical point at `0`:
     `∀ i : Fin 3, MvPolynomial.eval 0 (MvPolynomial.pderiv i f) = 0`.
  2. Unit rigidity of `ℂ[Y₀, ..., Y_{n-1}]`: every unit `u` of `MvPolynomial (Fin n) ℂ` is a
     nonzero constant `MvPolynomial.C c`.
  3. The smooth generic fiber `{x₀ x₁ = 1} ≅ ℂ* × ℂ` of `f = X₀ X₁` is NOT algebraically isomorphic
     to `ℂ²`: its coordinate ring `MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {X 0 * X 1 - 1}` is not
     `ℂ`-algebra isomorphic to `MvPolynomial (Fin 2) ℂ`.
- Part 4 (Direct-Product Cancellation Invariants — Addressing the MO 404085 Answer):
  For any commutative `ℂ`-algebra `A` such that `Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ`
  (the coordinate-ring formulation of `S × 𝔸¹ ≅ 𝔸³`):
  1. `A` is an integral domain (`IsDomain A`).
  2. Every unit of `A` is a nonzero scalar in `ℂ`:
     `∀ u : Aˣ, ∃ c : ℂ, c ≠ 0 ∧ (u : A) = algebraMap ℂ A c`.
  3. Every algebraic fiber over `c : ℂ` is isomorphic to `A`:
     `(Polynomial A ⧸ Ideal.span {Polynomial.X - Polynomial.C (algebraMap ℂ A c)}) ≃ₐ[ℂ] A`.
- Not formalized: the full Miyanishi–Sugie–Fujita cancellation theorem (`S × 𝔸¹ ≅ 𝔸³ → S ≅ 𝔸²`)
  and the Kaliman / Lin–Zaidenberg classification of arbitrary smooth contractible affine surfaces
  arising as fibers of `ℂ³ → ℂ`.
-/

namespace OMA.S_mo_404085

/-- Embed `ℂ[Y₀, Y₁]` into `ℂ[X₀, X₁, X₂]` via `Y₀ ↦ X₁`, `Y₁ ↦ X₂`. -/
noncomputable def lift23 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X (1 : Fin 3)
    | ⟨1, _⟩ => MvPolynomial.X (2 : Fin 3)

/-- A triangular (quasi-linear) polynomial `a * X₀ + g(X₁, X₂)` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def triPoly (a : ℂ) (g : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C a * MvPolynomial.X 0 + lift23 g

/-- Homogeneity of degree `d` for a polynomial in `ℂ[X₀, X₁, X₂]`. -/
def IsHomogDeg (d : ℕ) (f : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∀ m : Fin 3 →₀ ℕ, m ∈ f.support → ∑ i : Fin 3, m i = d

/-- Main theorem for MO 404085:
1. Topological contractibility of `ℂ³` and `ℂ`, and contractibility / path-connectedness /
   homeomorphism invariance of fibers in any globally trivial bundle with contractible total space.
2. Global trivialization and exact fiber isomorphism (both topological `≃ₜ (Fin 2 → ℂ)` and
   algebraic coordinate-ring `≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ`) for every quasi-linear polynomial
   `triPoly a g` (`a ≠ 0`).
3. Obstructions: critical point at `0` for all degree `≥ 2` homogeneous polynomials, unit rigidity
   of `MvPolynomial (Fin n) ℂ`, and non-isomorphism of the smooth fiber `X₀ X₁ = 1` with `ℂ²`.
4. Direct-product cancellation invariants for `Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ`:
   `IsDomain A`, unit rigidity `Aˣ = ℂˣ`, and algebraic fiber isomorphism with `A`. -/
theorem main :
    -- Part 1: Topological contractibility of ℂ³, ℂ, and fibers of globally trivial bundles
    ((ContractibleSpace (Fin 3 → ℂ) ∧ ContractibleSpace ℂ) ∧
     (∀ (E B F : Type) [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
        [ContractibleSpace E] (f : E → B) (e : E ≃ₜ B × F),
        (∀ x : E, (e x).1 = f x) →
        (∀ c : B, Nonempty ({x : E // f x = c} ≃ₜ F)) ∧
        (∀ c₁ c₂ : B, Nonempty ({x : E // f x = c₁} ≃ₜ {x : E // f x = c₂})) ∧
        (Nonempty B → ContractibleSpace F ∧ PathConnectedSpace F))) ∧
    -- Part 2: Global trivialization & exact ℂ² fiber isomorphism for quasi-linear morphisms
    (∀ (a : ℂ) (g : MvPolynomial (Fin 2) ℂ), a ≠ 0 →
      (∃ Φ : (Fin 3 → ℂ) ≃ₜ ℂ × (Fin 2 → ℂ),
        ∀ x : Fin 3 → ℂ, (Φ x).1 = MvPolynomial.eval x (triPoly a g)) ∧
      (∀ c : ℂ, Nonempty ({x : Fin 3 → ℂ // MvPolynomial.eval x (triPoly a g) = c} ≃ₜ (Fin 2 → ℂ))) ∧
      (∀ c : ℂ, Nonempty
        ((MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {triPoly a g - MvPolynomial.C c}) ≃ₐ[ℂ]
          MvPolynomial (Fin 2) ℂ))) ∧
    -- Part 3: Smoothness / critical-point obstruction, unit rigidity, and X₀ X₁ = 1 ≇ ℂ²
    ((∀ (d : ℕ) (f : MvPolynomial (Fin 3) ℂ), 2 ≤ d → IsHomogDeg d f →
        ∀ i : Fin 3, MvPolynomial.eval 0 (MvPolynomial.pderiv i f) = 0) ∧
     (∀ (n : ℕ) (u : (MvPolynomial (Fin n) ℂ)ˣ),
        ∃ c : ℂ, c ≠ 0 ∧ (u : MvPolynomial (Fin n) ℂ) = MvPolynomial.C c) ∧
     ¬ Nonempty
        ((MvPolynomial (Fin 3) ℂ ⧸
            Ideal.span {(MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) - 1 : MvPolynomial (Fin 3) ℂ)}) ≃ₐ[ℂ]
          MvPolynomial (Fin 2) ℂ)) ∧
    -- Part 4: Direct-product cancellation invariants for A[T] ≃ₐ[ℂ] ℂ[X₀, X₁, X₂]
    (∀ (A : Type) [CommRing A] [Algebra ℂ A],
      Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) →
      IsDomain A ∧
      (∀ u : Aˣ, ∃ c : ℂ, c ≠ 0 ∧ (u : A) = algebraMap ℂ A c) ∧
      (∀ c : ℂ, Nonempty
        ((Polynomial A ⧸ Ideal.span {Polynomial.X - Polynomial.C (algebraMap ℂ A c)}) ≃ₐ[ℂ] A))) := by
  sorry

end OMA.S_mo_404085
