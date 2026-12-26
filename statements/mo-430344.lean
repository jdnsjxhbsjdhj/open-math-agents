import Mathlib

/-!
# What finiteness theorems give of Hodge theory, and what they do not give

Source: https://mathoverflow.net/questions/430344

Condensed mathematics proves finiteness of coherent cohomology and duality without elliptic
operators. The question is whether it can also prove the Hodge decomposition. The theorem separates
the formal part of Hodge theory from the part which needs a further input.

1. For a complex of bounded operators between Hilbert spaces (for instance the de Rham or
   Dolbeault complex on Sobolev spaces) finite-dimensional cohomology alone implies that every
   class has a unique harmonic representative. No elliptic regularity is used.
2. For a filtration `F` on a finite-dimensional complex vector space with a conjugation, the Hodge
   decomposition of weight `n` is equivalent to `F` and its conjugate being `n`-opposed.
3. The numerical consequences of finiteness, duality and degeneration do not imply opposedness.
4. In weight one opposedness follows from the numerical condition and the positivity of the
   Riemann bilinear relations, so for `H¹` of a curve no harmonic theory is needed.
-/

namespace OMA.S_mo_430344

open ContinuousLinearMap

/-- The conjugate of a subspace under a conjugation `σ`. -/
def conjSub {V : Type} [AddCommGroup V] [Module ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V)
    (L : Submodule ℂ V) : Submodule ℂ V := L.comap σ

/-- The candidate `H^{p,n-p}`: the intersection of `F^p` with the conjugate of `F^{n-p}`. -/
def hodgePiece {V : Type} [AddCommGroup V] [Module ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V)
    (F : ℤ → Submodule ℂ V) (n p : ℤ) : Submodule ℂ V := F p ⊓ conjSub σ (F (n - p))

/-- A decreasing filtration which is everything in small degrees and zero in large degrees. -/
def IsFiltration {V : Type} [AddCommGroup V] [Module ℂ V] (F : ℤ → Submodule ℂ V) : Prop :=
  Antitone F ∧ (∃ a, F a = ⊤) ∧ ∃ b, F b = ⊥

/-- `F` and its conjugate are `n`-opposed. -/
def Opposed {V : Type} [AddCommGroup V] [Module ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V)
    (F : ℤ → Submodule ℂ V) (n : ℤ) : Prop :=
  ∀ p, IsCompl (F p) (conjSub σ (F (n + 1 - p)))

/-- The Hodge decomposition of weight `n`: the space is the direct sum of the pieces, conjugation
exchanges the pieces, and `F^p` is the sum of the pieces of index at least `p`. -/
def HodgeDecomposition {V : Type} [AddCommGroup V] [Module ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V)
    (F : ℤ → Submodule ℂ V) (n : ℤ) : Prop :=
  DirectSum.IsInternal (hodgePiece σ F n) ∧
    (∀ p, conjSub σ (hodgePiece σ F n p) = hodgePiece σ F n (n - p)) ∧
    ∀ p, F p = ⨆ r, ⨆ _ : p ≤ r, hodgePiece σ F n r

theorem main :
    -- 1. harmonic representatives from finiteness
    (∀ (E₀ E₁ E₂ : Type) [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
      [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
      [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
      (d₀ : E₀ →L[ℂ] E₁) (d₁ : E₁ →L[ℂ] E₂), (∀ x, d₁ (d₀ x) = 0) →
      FiniteDimensional ℂ (LinearMap.ker (d₁ : E₁ →ₗ[ℂ] E₂) ⧸
        (LinearMap.range (d₀ : E₀ →ₗ[ℂ] E₁)).submoduleOf (LinearMap.ker (d₁ : E₁ →ₗ[ℂ] E₂))) →
      IsClosed (Set.range d₀) ∧
      (∀ h, d₀ (adjoint d₀ h) + adjoint d₁ (d₁ h) = 0 ↔ adjoint d₀ h = 0 ∧ d₁ h = 0) ∧
      ∀ x, d₁ x = 0 → ∃! h, d₀ (adjoint d₀ h) + adjoint d₁ (d₁ h) = 0 ∧ ∃ y, x = h + d₀ y) ∧
    -- 2. the decomposition is equivalent to opposedness
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V),
      (∀ v, σ (σ v) = v) → ∀ F : ℤ → Submodule ℂ V, IsFiltration F → ∀ n : ℤ,
        (Opposed σ F n ↔ HodgeDecomposition σ F n)) ∧
    -- 3. all numerical conditions may hold without the decomposition
    (∃ (σ : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ)) (F : ℤ → Submodule ℂ (Fin 2 → ℂ)),
      (∀ v, σ (σ v) = v) ∧ IsFiltration F ∧
      (∀ p, Module.finrank ℂ (F p) + Module.finrank ℂ (F (1 + 1 - p)) = 2) ∧
      ¬ HodgeDecomposition σ F 1) ∧
    -- 4. positivity gives the decomposition in weight one
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (σ : V →ₛₗ[starRingEnd ℂ] V), (∀ v, σ (σ v) = v) →
      ∀ F : ℤ → Submodule ℂ V, Antitone F → F 0 = ⊤ → F 2 = ⊥ →
      2 * Module.finrank ℂ (F 1) = Module.finrank ℂ V →
      ∀ Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ, (∀ v ∈ F 1, ∀ w ∈ F 1, Q v w = 0) →
        (∀ v ∈ F 1, v ≠ 0 → 0 < (Complex.I * Q v (σ v)).re) →
        HodgeDecomposition σ F 1) := by
  sorry

end OMA.S_mo_430344
