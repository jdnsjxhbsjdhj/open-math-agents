import Mathlib

/-!
# Poincaré lemma for locally integrable weakly divergence-free vector fields on convex domains

Source: https://mathoverflow.net/questions/245089

Seewoo Lee asked about generalizing the Poincaré / de Rham lemma on a contractible domain
`Ω ⊆ ℝ³` to non-smooth vector fields: given a non-smooth divergence-free vector field `f`,
when is `f = ∇ × g`?

This file formalizes the positive weak-sense answer on open convex domains `Ω ⊆ ℝ³`:
every locally integrable, weakly divergence-free vector field `f : ℝ³ → ℝ³` on `Ω` is the weak
curl of some locally integrable vector field `g : ℝ³ → ℝ³` on `Ω`.
-/

namespace OMA.S_mo_245089

/-- Pointwise partial derivative in coordinate direction `i : Fin 3`. -/
noncomputable def partialDeriv (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Standard dot product on `ℝ³`. -/
def dot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Gradient of a scalar field on `ℝ³`. -/
noncomputable def grad (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => partialDeriv i φ x

/-- Curl of a vector field on `ℝ³`. -/
noncomputable def curl (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv 1 (fun y => Φ y 2) x - partialDeriv 2 (fun y => Φ y 1) x,
    partialDeriv 2 (fun y => Φ y 0) x - partialDeriv 0 (fun y => Φ y 2) x,
    partialDeriv 0 (fun y => Φ y 1) x - partialDeriv 1 (fun y => Φ y 0) x]

/-- A vector field `f` is weakly divergence-free on `Ω` if `∫ x in Ω, ⟨f x, ∇φ x⟩ = 0`
for every smooth compactly supported scalar test function `φ` with `tsupport φ ⊆ Ω`. -/
def IsWeaklyDivFree (Ω : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ φ : (Fin 3 → ℝ) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, dot (f x) (grad φ x) = 0

/-- `g` is a weak curl potential of `f` on `Ω` if `∫ x in Ω, ⟨f x, Φ x⟩ = ∫ x in Ω, ⟨g x, ∇×Φ x⟩`
for every smooth compactly supported vector test field `Φ` with `tsupport Φ ⊆ Ω`. -/
def IsWeakCurlOf (Ω : Set (Fin 3 → ℝ)) (g f : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ Φ : (Fin 3 → ℝ) → Fin 3 → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) Φ →
    HasCompactSupport Φ →
    tsupport Φ ⊆ Ω →
    ∫ x in Ω, dot (f x) (Φ x) = ∫ x in Ω, dot (g x) (curl Φ x)

/-- On any open convex set `Ω ⊆ ℝ³`, every locally integrable weakly divergence-free
vector field is the weak curl of a locally integrable vector field. -/
theorem main :
    ∀ Ω : Set (Fin 3 → ℝ),
      IsOpen Ω →
      Convex ℝ Ω →
      ∀ f : (Fin 3 → ℝ) → Fin 3 → ℝ,
        MeasureTheory.LocallyIntegrableOn f Ω →
        IsWeaklyDivFree Ω f →
        ∃ g : (Fin 3 → ℝ) → Fin 3 → ℝ,
          MeasureTheory.LocallyIntegrableOn g Ω ∧ IsWeakCurlOf Ω g f := by
  sorry

end OMA.S_mo_245089
