import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Hilbert Modular Surface: Eigenfunctions of The Laplacian

Source: https://mathoverflow.net/questions/259311

Let `K` be a real quadratic number field with distinct real embeddings `σ₁, σ₂ : K →+* ℝ`, ring of
integers `𝓞 K`, and let `Γ` be a finite-index subgroup of `SL₂(𝓞 K)` acting on the product `ℍ × ℍ`
of two upper half-planes by componentwise fractional linear transformations via `σ₁` and `σ₂`, with
product hyperbolic measure `(y₁⁻² dx₁ dy₁) ⊗ (y₂⁻² dx₂ dy₂)` and Laplace-Beltrami operator
`Δ = -y₁²(∂²/∂x₁² + ∂²/∂y₁²) - y₂²(∂²/∂x₂² + ∂²/∂y₂²)`.

The question asks whether every `L²` eigenfunction of the Laplacian on the Hilbert modular surface
`Γ \ (ℍ × ℍ)` with eigenvalue `λ ≥ 1/4` also belongs to `Lᵖ` for some `p > 2`.
-/

namespace OMA.S_mo_259311

open scoped ContDiff NumberField

/-- The product `ℍ × ℍ` of two copies of the complex upper half-plane. -/
def H2 : Set (ℂ × ℂ) :=
  {z | 0 < z.1.im ∧ 0 < z.2.im}

/-- Fractional linear (Möbius) action of a real `2 × 2` matrix on `ℂ`. -/
noncomputable def mobius (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

/-- Componentwise action of `SL₂(𝓞 K)` on `ℂ × ℂ` via two real embeddings `σ₁, σ₂ : K →+* ℝ`. -/
noncomputable def hilbertAct {K : Type*} [Field K] [NumberField K] (σ₁ σ₂ : K →+* ℝ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) (z : ℂ × ℂ) : ℂ × ℂ :=
  (mobius (γ.1.map (σ₁ ∘ algebraMap (𝓞 K) K)) z.1,
   mobius (γ.1.map (σ₂ ∘ algebraMap (𝓞 K) K)) z.2)

/-- The hyperbolic area measure `y⁻² dx dy` supported on the upper half-plane `ℍ ⊂ ℂ`. -/
noncomputable def hypMeasure : MeasureTheory.Measure ℂ :=
  MeasureTheory.volume.withDensity
    (fun z => if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0)

/-- The invariant product hyperbolic volume measure on `ℍ × ℍ`. -/
noncomputable def hypMeasureH2 : MeasureTheory.Measure (ℂ × ℂ) :=
  hypMeasure.prod hypMeasure

/-- A measurable fundamental domain `D ⊆ ℍ × ℍ` for the action of `Γ ≤ SL₂(𝓞 K)`. -/
def IsFundamentalDomain {K : Type*} [Field K] [NumberField K] (σ₁ σ₂ : K →+* ℝ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))) (D : Set (ℂ × ℂ)) : Prop :=
  MeasurableSet D ∧ D ⊆ H2 ∧
    (∀ᵐ z ∂hypMeasureH2, ∃ γ ∈ Γ, hilbertAct σ₁ σ₂ γ z ∈ D) ∧
    ∀ γ ∈ Γ, γ ≠ 1 → γ ≠ -1 →
      hypMeasureH2 (D ∩ (fun z => hilbertAct σ₁ σ₂ γ z) ⁻¹' D) = 0

/-- `Γ`-invariance of a function `f : ℂ × ℂ → ℂ` on `ℍ × ℍ`. -/
def IsAutomorphic {K : Type*} [Field K] [NumberField K] (σ₁ σ₂ : K →+* ℝ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))) (f : ℂ × ℂ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ z ∈ H2, f (hilbertAct σ₁ σ₂ γ z) = f z

/-- The positive hyperbolic Laplace-Beltrami operator `-y² (∂²f/∂x² + ∂²f/∂y²)` on `ℍ`. -/
noncomputable def hypLaplacian1 (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((z.im ^ 2 : ℝ) : ℂ) *
    (deriv (fun x : ℝ => deriv (fun x' : ℝ => f ((x' : ℂ) + (z.im : ℂ) * Complex.I)) x) z.re +
     deriv (fun y : ℝ => deriv (fun y' : ℝ => f ((z.re : ℂ) + (y' : ℂ) * Complex.I)) y) z.im)

/-- The positive product hyperbolic Laplace-Beltrami operator `Δ₁ + Δ₂` on `ℍ × ℍ`. -/
noncomputable def hypLaplacianH2 (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  hypLaplacian1 (fun z₁ => f (z₁, z.2)) z.1 + hypLaplacian1 (fun z₂ => f (z.1, z₂)) z.2

/-- Every smooth `L²` eigenfunction of the Laplacian with eigenvalue `λ ≥ 1/4` on a Hilbert
modular surface `Γ \ (ℍ × ℍ)` belongs to `Lᵖ(Γ \ (ℍ × ℍ))` for some `p > 2`. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 →
      ∀ (σ₁ σ₂ : K →+* ℝ), σ₁ ≠ σ₂ →
      ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))),
        Γ.FiniteIndex →
      ∀ (D : Set (ℂ × ℂ)), IsFundamentalDomain σ₁ σ₂ Γ D →
      ∀ (f : ℂ × ℂ → ℂ) (lam : ℝ),
        (1 : ℝ) / 4 ≤ lam →
        ContDiffOn ℝ ∞ f H2 →
        IsAutomorphic σ₁ σ₂ Γ f →
        (∀ z ∈ H2, hypLaplacianH2 f z = (lam : ℂ) * f z) →
        MeasureTheory.MemLp f 2 (hypMeasureH2.restrict D) →
        ∃ p : ℝ, 2 < p ∧
          MeasureTheory.MemLp f (ENNReal.ofReal p) (hypMeasureH2.restrict D) := by
  sorry

end OMA.S_mo_259311
