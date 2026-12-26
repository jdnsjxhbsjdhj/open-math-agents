import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
/-!
# A stationary tangent law on radial sceneries without doubling

Source: https://mathoverflow.net/questions/291226
Construction and formalization by @siddsg7.

Use the question's ball masses and normalize by the current ball,
retaining all successive ratios at radii exp(−n). This gives a discrete
logarithmic, radial tangent distribution. It records the entire nested
mass profile, since a product of k ratios gives the relative mass at
the kth smaller scale. It does not retain angular information.

Fix any center x. At radius exp(−n) write m n for the mass of the
ball clipped to [0,1]. This interval has length at least exp(−n).
So the posted lower power bound gives −log(m n) ≤ C + a n with
C = log c. This and positivity and nesting are all that are needed,
path by path. We do not need a doubling bound, exact scaling or
independence. The result also works for the one-sided scenery at 0.

Weak subsequential limits exist, and each is stationary for the shift.
At every coordinate the expected logarithmic loss truncated at any
height is at most a. Thus even in the limit no finite zoom loses all
the mass almost surely. As in the question's limit-point formulation,
neither uniqueness nor convergence of the full sequence is asserted.
-/

namespace OMA.S_mo_291226
noncomputable section
open MeasureTheory Real Filter Set Topology
open scoped BoundedContinuousFunction

abbrev Profile := ℕ → Icc (0:ℝ) 1

def shift (p : Profile) : Profile := fun i => p (i+1)

def viewAt (m : ℕ → ℝ) (hp : ∀ n, 0 < m n) (hd : Antitone m) (n : ℕ) : Profile :=
  fun i => ⟨m (n+i+1)/m (n+i), div_nonneg (hp _).le (hp _).le,
    (div_le_one (hp _)).mpr (hd (Nat.le_succ _))⟩

def mean (x : ℕ → Profile) (f : Profile →ᵇ ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n+1), f (x i)) / ((n:ℝ)+1)

def Tangent (x : ℕ → Profile) (P : ProbabilityMeasure Profile) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ f : Profile →ᵇ ℝ,
    Tendsto (fun n => mean x f (u n)) atTop (𝓝 (∫ p, f p ∂(P : Measure Profile)))

def Claim : Prop :=
  ∀ (m : ℕ → ℝ) (hp : ∀ n, 0 < m n) (hd : Antitone m) (C a : ℝ),
    (∀ n, -log (m n) ≤ C + a*n) →
    let x := viewAt m hp hd
    (∃ P, Tangent x P) ∧
    ∀ P, Tangent x P →
      (∀ f : Profile →ᵇ ℝ, (∫ p, f (shift p) ∂(P : Measure Profile)) =
        ∫ p, f p ∂(P : Measure Profile)) ∧
      (∀ (i : ℕ) (L : ℝ), 0 ≤ L →
        (∫ p, -log (max (p i : ℝ) (exp (-L))) ∂(P : Measure Profile)) ≤ a) ∧
      ∀ᵐ p ∂(P : Measure Profile), ∀ i, (p i : ℝ) ≠ 0

theorem main : Claim := by
  sorry
end
end OMA.S_mo_291226
