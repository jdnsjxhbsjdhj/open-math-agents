/-
Formal power series with zero radius of convergence vs analytic disks

Source: https://mathoverflow.net/questions/144438
Given a formal deformation X -> Spec C[[t]] of a complex algebraic surface X_0,
the question asks when it can be recovered from an analytic degeneration
Y -> Delta over the complex unit disk Delta = {z in C : |z| < 1}. Comments
point out that in general one cannot specialize a formal power series over C
because a typical element of C[[t]] has radius of convergence 0.

We formalize this exact obstruction using Euler's factorial series
F(t) = sum_{n >= 0} n! t^n in C[[t]]:
1. Define eulerSeries : PowerSeries C with coeff n eulerSeries = (n! : C).
2. Zero radius of convergence: for every nonzero z : C, the term norm
   ‖(n! : C) * z^n‖ does not tend to 0 (in fact it is unbounded below on tails:
   for N = ceil(2 * ‖z‖⁻¹) + 1 and all m : Nat,
     ‖((N + m)! : C) * z^(N + m)‖ >= 2^m * ‖(N! : C) * z^N‖),
   hence the series sum_{n >= 0} n! z^n is NOT Summable at any z != 0.
   In particular, there is NO radius r > 0 such that eulerSeries converges on
   the open disk {z : C | ‖z‖ < r}.
3. Formal differential equation: eulerSeries satisfies Euler's formal ODE
     X^2 * F'(X) + (X - 1) * F(X) + 1 = 0
   in PowerSeries C (showing a genuinely formal/D-finite power series still
   fails to converge on any analytic disk).
4. Contrast with polynomial families over C[t]: every polynomial p : Polynomial C
   maps into PowerSeries C via Polynomial.toPowerSeries with everywhere
   summable specialization sum_{n >= 0} p.coeff n * z^n for all z : C, and
   eulerSeries is NOT in the image of Polynomial.toPowerSeries.

Not formalized: Artin approximation / convergent power-series deformations of
polarized algebraic surfaces over complex analytic disks.

Conventions: Complex coefficients use C with standard norm.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_144438

/-- Euler's formal power series sum_{n >= 0} n! t^n in C[[t]]. -/
noncomputable def eulerSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)

/-- Formal derivative d/dt of a complex power series. -/
noncomputable def formalDeriv (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) f

theorem main : (∀ n : ℕ, PowerSeries.coeff n eulerSeries = (n.factorial : ℂ)) ∧ (∀ z : ℂ, z ≠ 0 → ¬ Summable (fun n : ℕ => (n.factorial : ℂ) * z ^ n)) ∧ (¬ ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → Summable (fun n : ℕ => (n.factorial : ℂ) * z ^ n)) ∧ (PowerSeries.X ^ 2 * formalDeriv eulerSeries + (PowerSeries.X - 1) * eulerSeries + 1 = 0) ∧ (∀ p : Polynomial ℂ, ∀ z : ℂ, Summable (fun n : ℕ => p.coeff n * z ^ n)) ∧ (¬ ∃ p : Polynomial ℂ, (p : PowerSeries ℂ) = eulerSeries) := by sorry

end OMA.S_mo_144438
