import Mathlib

/-!
# Dwork trick: a Frobenius structure forces convergence on the whole open unit disc

Source: https://mathoverflow.net/questions/489345

The question asks where the better convergence of Frobenius structures on Picard-Fuchs
connections comes from. The classical mechanism is the Dwork trick: pulling back along the
Frobenius lift t to t^p turns convergence on a disc of radius r into convergence on the disc
of radius r^(1/p), so a Frobenius structure that is analytic on the open unit disc forces
every formal horizontal section to converge on the whole open unit disc, although the
connection alone only gives a small radius of convergence.

This file states the rank one case over Q_p, in the coordinate t of an open unit disc with
Frobenius lift t to t^p. Power series are given by coefficient sequences. The connection is
d + a dt on the trivial line bundle, its pullback along the Frobenius lift is
d + p t^(p-1) a(t^p) dt, a Frobenius structure is multiplication by a series phi with
phi(0) nonzero which is horizontal, phi' = (p t^(p-1) a(t^p) - a) phi, and a formal
horizontal section y with y(0) = 1 satisfies y' = -a y.

Part one: if a and phi are analytic on the open unit disc, then y is analytic on the open
unit disc. Part two: without a Frobenius structure this fails already for the analytic
connection d - dt, whose horizontal section exp(t) is not analytic on the open unit disc.
-/

namespace OMA.S_mo_489345

/-- Coefficients of the product of two power series. -/
def cauchyMul {K : Type*} [CommRing K] (f g : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

/-- Coefficients of the derivative of a power series. -/
def serDeriv {K : Type*} [CommRing K] (f : ℕ → K) (n : ℕ) : K :=
  ((n : K) + 1) * f (n + 1)

/-- Coefficients of f(t^p), the pullback of a function along t to t^p. -/
def frobPull {K : Type*} [CommRing K] (p : ℕ) (f : ℕ → K) (n : ℕ) : K :=
  if p ∣ n then f (n / p) else 0

/-- Coefficients of p t^(p-1) a(t^p), the pullback of the form a dt along t to t^p. -/
def formPull {K : Type*} [CommRing K] (p : ℕ) (a : ℕ → K) (n : ℕ) : K :=
  if p ∣ n + 1 then (p : K) * a ((n + 1) / p - 1) else 0

/-- The power series with coefficients f converges on the open unit disc. -/
def DiscAnalytic (p : ℕ) [Fact p.Prime] (f : ℕ → ℚ_[p]) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → BddAbove (Set.range fun n => ‖f n‖ * ρ ^ n)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (a φ y : ℕ → ℚ_[p]),
      DiscAnalytic p a → DiscAnalytic p φ → φ 0 ≠ 0 →
      (∀ n, serDeriv φ n = cauchyMul (fun k => formPull p a k - a k) φ n) →
      y 0 = 1 → (∀ n, serDeriv y n = - cauchyMul a y n) →
      DiscAnalytic p y) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      DiscAnalytic p (fun k => if k = 0 then (-1 : ℚ_[p]) else 0) ∧
      ∀ y : ℕ → ℚ_[p], y 0 = 1 →
        (∀ n, serDeriv y n = - cauchyMul (fun k => if k = 0 then (-1 : ℚ_[p]) else 0) y n) →
        ¬ DiscAnalytic p y) := by
  sorry

end OMA.S_mo_489345
