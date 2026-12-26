import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two-sided mixing estimates by keeping the rejection atom

Source: https://mathoverflow.net/questions/262366
Credit: @siddsg7. Background: Metropolis–Hastings and minorization.

Split an atomless target into regions with masses p and conditional laws μ.
Bound rejection from below by rᵢ and the accepted kernel from below by
a mixture of μⱼ with coefficients wᵢⱼ. For a proposal density q relative
to the target use pⱼ times a lower bound for min(q(x,y),q(y,x)) on
rectangle i,j. The operator inequality below is exactly the one-step
lower certificate tested against measurable functions into [0,1].

From a fixed point x propagate two quantities. Keep the unrefreshed
point mass separate. Once refreshed, move region masses by w+diag(r).
At every time n we give both a bound on every measurable event and a
specific event witnessing a lower bound. The gap between the resulting
total variation bounds is precisely the unaccounted probability.
In particular this is exact when all rows account for all mass.
For a stationary target, an upper bound below tolerance certifies
mixing by n. A witness above tolerance certifies it takes longer.
For worst-case mixing take the maximum over starting regions.

Example: on [0,1] with a uniform target, propose a uniform refresh
with probability 1/4, otherwise stay. With one cell, r=3/4 and w=1/4,
both bounds give (3/4)^n, including at n=0. The atom matters even when
the regional histogram already agrees with the target.
-/
namespace OMA.S_mo_262366
open MeasureTheory ProbabilityTheory
noncomputable section
variable {X : Type} [MeasurableSpace X] {m : ℕ}
abbrev Row (m : ℕ) := Fin m → ℝ
def Test (f : X → ℝ) : Prop := Measurable f ∧ ∀ x, f x ∈ Set.Icc 0 1
def T (K : Kernel X X) (f : X → ℝ) (x : X) : ℝ := ∫ y, f y ∂K x
def avg (μ : Fin m → Measure X) (b : Row m) (g : X → ℝ) :=
  ∑ i, b i * ∫ y, g y ∂μ i

def flow (r : Row m) (w : Fin m → Row m) (s : Fin m) : ℕ → Row m
  | 0 => fun _ => 0
  | n+1 => fun j => r s ^ n * w s j + flow r w s n j * r j +
      ∑ i, flow r w s n i * w i j

def Claim : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X]
    (π : Measure X) [IsProbabilityMeasure π] (K : Kernel X X) [IsMarkovKernel K]
    (m : ℕ) (mode : X → Fin m) (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (p r : Row m) (w : Fin m → Row m),
    Measurable mode → (∀ i, ∀ᵐ x ∂μ i, mode x = i) →
    (∀ i, 0 ≤ r i) → (∀ i j, 0 ≤ w i j) →
    (∀ f, Test f → (∫ x, f x ∂π) = avg μ p f) →
    (∀ f, Test f → ∀ x, r (mode x) * f x + avg μ (w (mode x)) f ≤ T K f x) →
    ∀ x : X, (∀ i, ∀ᵐ y ∂μ i, y ≠ x) → ∀ n : ℕ,
    let b := flow r w (mode x) n
    let a := r (mode x)^n
    let U := ∑ j, max (p j - b j) 0
    let L := a + ∑ j, max (b j - p j) 0
    let err := fun E : Set X => (T K)^[n] (E.indicator (fun _ => 1)) x - π.real E
    (∀ E, MeasurableSet E → |err E| ≤ U) ∧
      (∃ E, MeasurableSet E ∧ L ≤ err E) ∧ U - L = 1 - (a + ∑ j, b j)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_262366
