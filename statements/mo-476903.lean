import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Smooth Karhunen–Loève truncation in an Itô equation
Source: https://mathoverflow.net/questions/476903

A consistency obstruction, even with exact ODE solves. Use the standard
test equation dX = X dW, X(0) = 1, whose Itô target at T is exp(W(T)-T/2).
Finite Brownian KL sine sums extend smoothly to the whole line and vanish
at zero. Grant convergence at the single time T in probability, as follows
for KL from mean-square convergence there. The result holds for *every*
such smooth approximation, irrespective of how quickly its tail decays.
It gives both the incorrect limit and a drift correction that works.
The explicit Itô benchmark is used as the target definition.
-/

open Filter MeasureTheory Real Topology

namespace OMA.S_mo_476903

def Solves (w y : ℝ → ℝ) (c : ℝ) : Prop :=
  y 0 = 1 ∧ ∀ t, HasDerivAt y (y t * (deriv w t - c)) t

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) (W : Ω → ℝ) (w : ℕ → Ω → ℝ → ℝ),
    0 < T → (∀ n ω, w n ω 0 = 0) → (∀ n ω, Differentiable ℝ (w n ω)) →
    (∀ n, Measurable (fun ω => w n ω T)) →
    TendstoInMeasure P (fun n ω => w n ω T) atTop W →
    (∀ c : ℝ, ∀ n ω, ∃! y, Solves (w n ω) y c) ∧
    (∀ c : ℝ, ∀ y : ℕ → Ω → ℝ → ℝ, (∀ n ω, Solves (w n ω) (y n ω) c) →
      TendstoInMeasure P (fun n ω => y n ω T) atTop (fun ω => exp (W ω - c*T)) ∧
      (TendstoInMeasure P (fun n ω => y n ω T) atTop (fun ω => exp (W ω - T/2)) ↔
        c = 1/2)) := by
  sorry

end OMA.S_mo_476903
