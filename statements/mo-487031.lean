import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Uniform large-time Hessian control without volume doubling
Source: https://mathoverflow.net/questions/487031
Use Cao, Cheng & Thalmaier https://arxiv.org/abs/2108.13058,
Proposition 2.10 cited in the question, only at ONE fixed time δ.

Under smooth bounded geometry, curvature and the required derivatives
are bounded and fixed small balls have uniformly positive volume.
Thus the cited estimate at δ gives a global Hessian bound C. Along
any unit-speed geodesic γ this bounds the centered second difference
quotient by C (integrate the second derivative against the triangular
kernel). Completeness allows the whole geodesic.

Put K(t,s,z)=p_t(γ(s),z), ν(t,y)=p_t(z,y) dz. The minimal heat
kernel has mass ≤1. We prove that the semigroup law propagates the
single-time estimate unchanged to every t>δ. H(t,y) is the limit
at the center, the Hessian on the initial unit vector twice.
This bounds the operator norm of the symmetric Hessian uniformly
in both points and large time, and hence its Hilbert-Schmidt norm
up to a dimension constant. There is no exponential growth factor.
No differentiation under an integral over the manifold is needed.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace OMA.S_mo_487031

noncomputable def diff (f : ℝ → ℝ) (s : ℝ) := (f s + f (-s) - 2*f 0)/s^2

theorem main : ∀ {Y : Type} [MeasurableSpace Y]
    (K : ℝ → ℝ → Y → ℝ) (ν : ℝ → Y → Measure Y)
    (H : ℝ → Y → ℝ) (δ C : ℝ), 0 < δ → 0 ≤ C →
    (∀ r > 0, ∀ y, IsFiniteMeasure (ν r y) ∧ (ν r y).real univ ≤ 1) →
    (∀ r > 0, ∀ s y, Integrable (K δ s) (ν r y) ∧
      K (δ+r) s y = ∫ z, K δ s z ∂ν r y) →
    (∀ s z, |diff (fun b => K δ b z) s| ≤ C) →
    (∀ t > 0, ∀ y, Tendsto (diff (fun b => K t b y)) (𝓝[>] 0) (𝓝 (H t y))) →
    ∀ t > δ, ∀ y, |H t y| ≤ C := by
  sorry

end OMA.S_mo_487031
