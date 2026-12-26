import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!
# Box counting on a sampled trajectory

Source: https://mathoverflow.net/questions/302523
Argument and formalization by @siddsg7.

At any fixed mesh let B index the finitely many target boxes. For the
Rössler question a visit means that the sampled Rössler state belongs
to the box. The pathwise result needs no assumption about the return
map. The count stabilizes after finitely many observations at precisely
the number of boxes ever visited. In particular convergence to the true
count is equivalent to eventually being exactly right. A nonzero
asymptotic power or logarithmic tail for a single fixed grid is therefore
the wrong target. Density guarantees visits to relatively open cells
meeting the attractor, but merely touching a cell boundary need not.

For a quantitative alternative use many initial conditions sampled from
an invariant law. Let A b i denote a visit to box b at time i. Estimate
the one-time mass p and the row sums of return covariances below. For
stationary data, C = 1 + 2 Σ_{k≥1} max(0, P(A_k | A_0) − p) suffices
when finite, by grouping the two time directions. The result gives a
certificate on the expected number of missing boxes (sum of their miss
probabilities) and the risk of missing any. With n samples each upper
term is C/(C+n p). No independence is used. A finite-time choice of C
also works. Bounds require control of the rare boxes and correlations,
not just the shape of a marginal density. Identical observations at all
times preserve any marginal and can prevent coverage forever.

This answers the request for a way to proceed. No mixing rate or invariant
law for a particular parameter choice is presumed. No parameters or time
step are specified in the question. For varying meshes apply the bounds
separately at each mesh before using the counts in a slope estimate.
-/
namespace OMA.S_mo_302523
noncomputable section
open MeasureTheory Set Filter

variable {B Ω : Type}
def missed (A : ℕ → Set Ω) (n : ℕ) := (⋃ i ∈ Finset.range n, A i)ᶜ

def Rows [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Set Ω) (n : ℕ) (p C : ℝ) : Prop :=
  ∀ i ∈ Finset.range n,
    (∑ j ∈ Finset.range n, (μ.real (A i ∩ A j) - p^2)) ≤ C*p

def Claim : Prop :=
  (∀ {B : Type} [Fintype B] (hit : B → ℕ → Prop),
    ∀ᶠ n : ℕ in atTop, ∀ b, (∃ i < n, hit b i) ↔ ∃ i, hit b i) ∧
  ∀ {B Ω : Type} [Fintype B] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : B → ℕ → Set Ω) (p C : B → ℝ) (n : ℕ), 0 < n →
    (∀ b, 0 < p b) → (∀ b, 0 ≤ C b) →
    (∀ b i, MeasurableSet (A b i)) → (∀ b i, μ.real (A b i) = p b) →
    (∀ b, Rows μ (A b) n (p b) (C b)) →
    (∀ b, max 0 (1 - n*p b) ≤ μ.real (missed (A b) n) ∧
      μ.real (missed (A b) n) ≤ C b / (C b + n*p b)) ∧
    (∑ b, μ.real (missed (A b) n)) ≤ ∑ b, C b / (C b + n*p b) ∧
    μ.real (⋃ b, missed (A b) n) ≤ ∑ b, C b / (C b + n*p b)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_302523
