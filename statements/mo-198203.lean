import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mixed boundary data via stopped reflected Brownian motion
Source: https://mathoverflow.net/questions/198203

Use the reflected Itô martingale problem on the closed ball E, with
A = Δ/2 and outward derivative dn. Reflection is inward, i.e. *minus*
the outward normal cone. τ is first contact with D (the Dirichlet part),
or none if there is no hit. We assume finite hits occur in D, as for a
closed D. The boundary regulator ℓ is continuous, supported before
stopping on N, the Neumann part. In particular open time intervals
in the regulator integral do not lose any mass at endpoints.

The probabilistic input is the discounted Itô formula for arbitrary
smooth tests, stopped at n ∧ τ, sampled on integer times. The opposite
signs in the two compensators reflect the inward push. We derive the
representation for a bounded classical test solution with bounded
source (the PDE extends by continuity to the closed ball). We prove
the infinite horizon passage, including zero terminal payoff on paths
that never hit D. There is no assumption of finite mean hitting time.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace OMA.S_mo_198203

noncomputable def cap (n : ℕ) : Option ℝ → ℝ
  | none => n
  | some t => min (n : ℝ) t

noncomputable def ito {E Ω : Type} (r : ℝ) (X : Ω → ℝ → E) (τ : Ω → Option ℝ)
    (ℓ : Ω → Measure ℝ) (A dn : (E → ℝ) → E → ℝ) (v : E → ℝ) (n : ℕ) (ω : Ω) :=
  let t := cap n (τ ω)
  Real.exp (-r*t) * v (X ω t) -
    (∫ s in Ioc (0:ℝ) t, Real.exp (-r*s) * (A v (X ω s) - r * v (X ω s))) +
    ∫ s in Ioo (0:ℝ) t, Real.exp (-r*s) * dn v (X ω s) ∂ℓ ω

noncomputable def payoff {E : Type} (r : ℝ) (X : ℝ → E) (f g : E → ℝ) : Option ℝ → ℝ
  | some t => Real.exp (-r*t) * g (X t) + ∫ s in Ioc (0:ℝ) t, Real.exp (-r*s) * f (X s)
  | none => ∫ s in Ioi (0:ℝ), Real.exp (-r*s) * f (X s)

theorem main : ∀ {E Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) (x : E) (r : ℝ) (D N : Set E)
    (X : Ω → ℝ → E) (τ : Ω → Option ℝ) (ℓ : Ω → Measure ℝ)
    (A dn : (E → ℝ) → E → ℝ) (tests : Set (E → ℝ)),
    0 < r → (∀ ω, X ω 0 = x) →
    (∀ ω t, τ ω = some t → 0 ≤ t ∧ X ω t ∈ D) →
    (∀ ω n, ∀ᵐ s ∂ℓ ω, s ∈ Ioo 0 (cap n (τ ω)) → X ω s ∈ N) →
    (∀ v ∈ tests, Martingale (ito r X τ ℓ A dn v) ℱ P) →
    ∀ (u f g : E → ℝ) (C : ℝ), u ∈ tests →
    (∀ y, ‖u y‖ ≤ C ∧ ‖f y‖ ≤ C) → (∀ ω, Measurable (fun s => f (X ω s))) →
    (∀ y, r * u y - A u y = f y) →
    (∀ y ∈ D, u y = g y) → (∀ y ∈ N, dn u y = 0) →
    u x = ∫ ω, payoff r (X ω) f g (τ ω) ∂P := by
  sorry

end OMA.S_mo_198203
