import Mathlib

/-!
# Localization dichotomy, finite second moment implies Chern triviality

Lu & Stubbs, arXiv:2107.10699v2, Definition 2, Definition 3 and the
Localization Dichotomy Conjecture, implication (b) → (c).
https://lefttosolve.com/chemistry/p/finite-second-moment-wannier-basis-chern-trivial

The Chern marker is encoded by the integral over the four independent
variables in the trace of χ_L P [[X,P],[Y,P]] P χ_L. For an exponentially
decaying kernel, χ_L P and P χ_L are Hilbert–Schmidt, and the two
commutators are bounded (their kernels gain only a coordinate difference).
The trace of the product is the integral of the cyclic product of
kernels. The exponential bound and finite box guarantee absolute
integrability. This avoids relying on a totalized diagonal value of a
measurable kernel, which need not be defined on the diagonal.
The integrals below use Lebesgue measure; norm and distance are Euclidean.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace OMA.S_finite_second_moment_wannier_basis_chern_trivial

abbrev E := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev H := Lp ℂ 2 (volume : Measure E)

/-- The integral operator associated to K is an orthogonal projection.
Self-adjointness is expressed via the Hilbert-space inner product. -/
def KernelProjection (K : E → E → ℂ) (P : H →L[ℂ] H) : Prop :=
  (∀ f : H, P (P f) = P f) ∧
  (∀ f g : H, inner ℂ (P f) g = inner ℂ f (P g)) ∧
  (∀ f : H, ∀ᵐ x ∂(volume : Measure E),
      P f x = ∫ y, K x y * f y)

/-- The kernel satisfies an exponential estimate almost everywhere in
the product Lebesgue measure. -/
def ExpLocalized (K : E → E → ℂ) : Prop :=
  AEStronglyMeasurable (fun p : E × E => K p.1 p.2) (volume : Measure (E × E)) ∧
  ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ᵐ p : E × E ∂volume, ‖K p.1 p.2‖ ≤ C * Real.exp (-γ * dist p.1 p.2)

/-- An orthonormal family in the range whose closed linear span equals
the range of the projection. The index type has no geometric constraint. -/
def WannierBasis {ι : Type*} (P : H →L[ℂ] H) (ψ : ι → H) (μ : ι → E) : Prop :=
  Orthonormal ℂ ψ ∧
  (Submodule.span ℂ (Set.range ψ)).topologicalClosure = P.toLinearMap.range ∧
  ∃ M : ℝ, 0 < M ∧ ∀ a : ι,
    Integrable (fun x : E => (1 + dist x (μ a) ^ 2) * ‖ψ a x‖ ^ 2) volume ∧
    (∫ x : E, (1 + dist x (μ a) ^ 2) * ‖ψ a x‖ ^ 2) ≤ M

/-- The square used in the Chern marker. -/
def box (L : ℝ) : Set E :=
  {x | ∀ i : Fin 2, -L ≤ x i ∧ x i < L}

/-- Kernel of the commutator [X_i,P]. -/
noncomputable def coordComm (K : E → E → ℂ) (i : Fin 2) (x y : E) : ℂ :=
  ((x i - y i : ℝ) : ℂ) * K x y

/-- Product of kernels in the trace, with the diagonal formed only
after the compositions: x → y → z → w → x. -/
noncomputable def traceIntegrand (K : E → E → ℂ) (x y z w : E) : ℂ :=
  K x y *
    (coordComm K 0 y z * coordComm K 1 z w -
     coordComm K 1 y z * coordComm K 0 z w) *
  K w x

/-- The finite-window Chern marker. Its normalization is the one in the
source and χ_L occurs twice but is an indicator, so χ_L² = χ_L. -/
noncomputable def marker (K : E → E → ℂ) (L : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * Complex.I / ((4 * L ^ 2 : ℝ) : ℂ) *
    ∫ x in box L, ∫ y : E, ∫ z : E, ∫ w : E, traceIntegrand K x y z w

/-- Exactly the s = 1 implication: no periodicity, no higher moments. -/
theorem main :
    ∀ (K : E → E → ℂ) (P : H →L[ℂ] H) (ι : Type) (ψ : ι → H) (μ : ι → E),
      KernelProjection K P → ExpLocalized K → WannierBasis P ψ μ →
      Tendsto (marker K) atTop (𝓝 0) := by
  sorry

end OMA.S_finite_second_moment_wannier_basis_chern_trivial
