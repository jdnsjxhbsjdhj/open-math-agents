import Mathlib

/-!
# One-loop renormalization of the quartic scalar theory on the noncommutative four-torus

Source: https://mathoverflow.net/questions/254063

The question asks whether the quartic scalar theory on the noncommutative torus with
deformation matrix Θ is renormalizable. On the torus the momenta are k in ℤ^4 and the Fourier
modes braid with the phase exp (2 π i k·Θp). Of the six Wick contractions of the star-quartic
vertex contributing to the one-loop two-point function, four are planar and two are nonplanar;
hence, up to the coupling, the amplitude at external momentum p is the sum over k of
(2 + cos (2 π k·Θp)) / (|k|^2 + m^2). It is regularized by an arbitrary family of summable
nonnegative weights tending pointwise to one (sharp cutoffs, heat-kernel cutoffs, and so on).

The theorem decides exactly when the two counterterms already present in the action (mass and
wave function) make the one-loop two-point function finite at every external momentum: this
happens if and only if all entries of Θ are integers, that is, only when the torus is
commutative. For every other Θ, rational or irrational, some further counterterm is needed.
Higher loops, the four-point function and extra nonlocal counterterms are not treated.
-/

namespace OMA.S_mo_254063

open Filter Topology

/-- Momenta on the four-torus. -/
abbrev Mode := Fin 4 → ℤ

/-- The square of the Euclidean length of a momentum. -/
noncomputable def normSq (k : Mode) : ℝ := ∑ i, (k i : ℝ) ^ 2

/-- The braiding phase 2 π k·Θp of the Fourier modes with momenta k and p. -/
noncomputable def braid (Θ : Matrix (Fin 4) (Fin 4) ℝ) (k p : Mode) : ℝ :=
  2 * Real.pi * ∑ i, ∑ j, (k i : ℝ) * Θ i j * (p j : ℝ)

/-- An ultraviolet regulator: summable nonnegative weights on momenta tending to one. -/
structure IsRegulator (w : ℕ → Mode → ℝ) : Prop where
  nonneg : ∀ n k, 0 ≤ w n k
  summable : ∀ n, Summable (w n)
  tendsto_one : ∀ k, Tendsto (fun n => w n k) atTop (𝓝 1)

/-- The regularized one-loop self-energy, planar plus nonplanar, at external momentum p. -/
noncomputable def selfEnergy (Θ : Matrix (Fin 4) (Fin 4) ℝ) (m g : ℝ) (w : ℕ → Mode → ℝ)
    (n : ℕ) (p : Mode) : ℝ :=
  g * ∑' k : Mode, w n k * ((2 + Real.cos (braid Θ k p)) / (normSq k + m ^ 2))

/-- Mass and wave-function counterterms, depending only on the regulator, make the one-loop
two-point function converge at every external momentum. -/
def OneLoopRenormalizable (Θ : Matrix (Fin 4) (Fin 4) ℝ) (m g : ℝ) (w : ℕ → Mode → ℝ) : Prop :=
  ∃ δm δZ : ℕ → ℝ, ∀ p : Mode, ∃ Γ : ℝ,
    Tendsto (fun n => normSq p + m ^ 2 + δm n + δZ n * normSq p + selfEnergy Θ m g w n p)
      atTop (𝓝 Γ)

theorem main :
    ∀ Θ : Matrix (Fin 4) (Fin 4) ℝ, Θ.transpose = -Θ →
      ∀ m g : ℝ, 0 < m → 0 < g → ∀ w : ℕ → Mode → ℝ, IsRegulator w →
        (OneLoopRenormalizable Θ m g w ↔ ∀ i j, ∃ z : ℤ, Θ i j = z) := by
  sorry

end OMA.S_mo_254063
