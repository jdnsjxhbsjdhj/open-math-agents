import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Dirichlet heat flow from the stopped path
Source: https://mathoverflow.net/questions/325591
See also the reference in the comments to Yong and Zhou, Stochastic
Controls, chapter 7, for the bounded Euclidean domain case.

Use Brownian motion of generator A = -Δ with the positive Laplacian
convention (twice the usual Brownian clock). M includes its boundary,
D is the interior. Use the standard space-time martingale problem
as the specification of the diffusion. Its local tests are functions
smooth in the open cylinder, and the compensator for a test f at
backward time T-s integrates A f - ∂ₜ f. This formulation also covers
other generators. No global derivative bounds on the solution at
the spatial boundary or at initial time are required.

τ is the first boundary time capped at T. The localizing stops σₙ
approach τ from below, for example by exhaustion in space and time.
We prove the representation for a continuous classical solution:
on exit before T sample the boundary value at the *remaining* time,
otherwise sample the initial value at the endpoint. This includes
contact exactly at T, where the compatible data agree.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace OMA.S_mo_325591

noncomputable def testProcess {M Ω : Type} (T : ℝ) (X : Ω → ℝ → M)
    (A : (M → ℝ) → M → ℝ) (σ : Ω → ℝ) (f : ℝ × M → ℝ)
    (t : Icc (0:ℝ) T) (ω : Ω) : ℝ :=
  let v := min t.val (σ ω)
  f (T-v, X ω v) - ∫ s in Ioo (0:ℝ) v,
    (A (fun x => f (T-s,x)) (X ω s) - deriv (fun r => f (r, X ω s)) (T-s))

theorem main : ∀ {M Ω : Type} [TopologicalSpace M] [CompactSpace M] [m : MeasurableSpace Ω]
    (T : ℝ) (hT : 0 ≤ T) (D : Set M) (x : M) (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration (Icc (0:ℝ) T) m) (X : Ω → ℝ → M) (τ : Ω → ℝ) (σ : ℕ → Ω → ℝ)
    (A : (M → ℝ) → M → ℝ) (tests : Set (ℝ × M → ℝ)),
    (∀ ω, Continuous (X ω) ∧ X ω 0 = x) →
    (∀ ω, τ ω ∈ Icc 0 T ∧ (τ ω < T → X ω (τ ω) ∉ D) ∧
      ∀ s ∈ Ioo 0 (τ ω), X ω s ∈ D) →
    (∀ n ω, σ n ω ∈ Icc 0 (τ ω)) → (∀ ω, Tendsto (fun n => σ n ω) atTop (𝓝 (τ ω))) →
    (∀ n f, f ∈ tests → Martingale (testProcess T X A (σ n) f) ℱ P) →
    ∀ (u : ℝ × M → ℝ) (φ : M → ℝ) (g : ℝ → M → ℝ),
    u ∈ tests → ContinuousOn u (Icc 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ y ∈ D,
      HasDerivAt (fun r => u (r,y)) (A (fun z => u (t,z)) y) t) →
    (∀ y, u (0,y) = φ y) → (∀ t ∈ Icc 0 T, ∀ y ∉ D, u (t,y) = g t y) →
    u (T,x) = ∫ ω, if τ ω < T then g (T-τ ω) (X ω (τ ω)) else φ (X ω T) ∂P := by
  sorry

end OMA.S_mo_325591
