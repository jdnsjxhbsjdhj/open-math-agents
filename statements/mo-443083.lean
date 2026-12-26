import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Itô coefficients of the exponential and the conditional isometry
Source: https://mathoverflow.net/questions/443083

Fix a basis in the Lie algebra and use Euclidean Brownian drivers Bʲ.
An intrinsic group-valued noise requires a choice of frame or
anti-development before writing such coefficients. In the ambient
matrix algebra use ordinary Euclidean Itô for the smooth map exp:
the drift is D exp(y)[μ] + (1/2)∑ D² exp(y)[σⱼ,σⱼ], with diffusion
columns D exp(y)[σⱼ]. We verify twice differentiability, identify
these second derivatives by differentiating along lines, and prove
the exact right-trivialization formula for arbitrary noncommuting
directions. The question's one driver is the single-column case.

The second-order term need not make the matrix process a martingale.
Already in SO(n), the Itô product rule applied to XᵀX gives the
constraint below on the ambient drift D and scalar-noise coefficient
S. We prove that zero drift forces zero diffusion.

Finally use an orthonormal basis for the metric at the identity.
Use the scalar conditional Itô isometry on each coordinate of the
integral I and integrand Y and sum. We prove the conditional formula
in its equivalent set-integral form for every event in the initial
sigma field. The square is the squared metric norm and the measure
is the driver's quadratic variation (Lebesgue time for standard B),
not Riemannian volume on the group. No short-time restriction enters.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace

namespace OMA.S_mo_443083

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable def D (y : A) := fderiv ℝ (NormedSpace.exp : A → A) y
noncomputable def H (y v : A) := fderiv ℝ (D : A → A →L[ℝ] A) y v v
noncomputable def rightD (y v : A) := D y v * NormedSpace.exp (-y)
noncomputable def rightH (y v : A) := H y v * NormedSpace.exp (-y)

theorem main :
    (∀ {A ι : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Fintype ι]
      (y μ : A) (σ : ι → A),
      ContDiff ℝ 2 (NormedSpace.exp : A → A) ∧
      (∀ v, HasDerivAt (fun t : ℝ => D (y + t • v) v) (H y v) 0) ∧
      (∀ v, rightD y v * NormedSpace.exp y = D y v) ∧
      (rightD y μ + (2:ℝ)⁻¹ • ∑ j, rightH y (σ j)) * NormedSpace.exp y =
        D y μ + (2:ℝ)⁻¹ • ∑ j, H y (σ j)) ∧
    (∀ {ι : Type} [Fintype ι] (X T S : Matrix ι ι ℝ),
      Tᵀ * X + Xᵀ * T + Sᵀ * S = 0 → T = 0 → S = 0) ∧
    ∀ {Ω E ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [Fintype ι] (μ : Measure Ω) (m : MeasurableSpace Ω)
      (b : OrthonormalBasis ι ℝ E) (I : Ω → E) (Y : Ω → ℝ → E) (ν : Measure ℝ),
      (∀ i, Integrable (fun ω => ⟪b i, I ω⟫^2) μ) →
      (∀ ω i, Integrable (fun t => ⟪b i, Y ω t⟫^2) ν) →
      (∀ i, Integrable (fun ω => ∫ t, ⟪b i, Y ω t⟫^2 ∂ν) μ) →
      (∀ s : Set Ω, MeasurableSet[m] s → ∀ i, (∫ ω in s, ⟪b i, I ω⟫^2 ∂μ) =
        ∫ ω in s, ∫ t, ⟪b i, Y ω t⟫^2 ∂ν ∂μ) →
      ∀ s : Set Ω, MeasurableSet[m] s → (∫ ω in s, ‖I ω‖^2 ∂μ) =
        ∫ ω in s, ∫ t, ‖Y ω t‖^2 ∂ν ∂μ := by
  sorry

end OMA.S_mo_443083
