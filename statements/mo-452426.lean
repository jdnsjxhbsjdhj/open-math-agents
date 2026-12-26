import Mathlib

/-!
# Why a hyperbolic orbit has multiplicity at most one in embedded contact homology

Source: https://mathoverflow.net/questions/452426

A simple orbit has a linearized return map A in SL(2, R), and its m-fold iterate has fixed point index equal to the sign of det(1 - A^m). The local
Lefschetz zeta function F of the orbit is the power series with F(0) = 1 and F prime equal to F times the sum of index(m) t^(m-1). It equals the
sum of all powers of t for an elliptic orbit, 1 - t for a positive hyperbolic orbit and 1 + t for a negative hyperbolic orbit. Hence the coefficient
of t^n in the product over finitely many orbits counts the multiplicity functions of total n in which hyperbolic orbits occur at most once, each with
sign (-1) to the number of positive hyperbolic orbits used. These are the ECH orbit sets with their mod 2 grading.
-/

namespace OMA.S_mo_452426

open PowerSeries Matrix

/-- The fixed point index of the m-th iterate, for a nondegenerate return map. -/
noncomputable def index (A : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) : ℚ :=
  if 0 < (1 - A ^ m).det then 1 else -1

/-- F is the local Lefschetz zeta function of the return map A. -/
def IsZeta (A : Matrix (Fin 2) (Fin 2) ℝ) (F : PowerSeries ℚ) : Prop :=
  constantCoeff F = 1 ∧ PowerSeries.derivative ℚ F = F * PowerSeries.mk (fun n => index A (n + 1))

/-- A return map of determinant one all of whose iterates are nondegenerate. -/
def NondegenerateReturn (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.det = 1 ∧ ∀ m : ℕ, 1 ≤ m → (1 - A ^ m).det ≠ 0

theorem main :
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, NondegenerateReturn A → ∀ F : PowerSeries ℚ, IsZeta A F →
      (|A.trace| < 2 → F = PowerSeries.mk (fun _ => 1)) ∧ (2 < A.trace → F = 1 - X) ∧ (A.trace < -2 → F = 1 + X)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, NondegenerateReturn A → ∃ F : PowerSeries ℚ, IsZeta A F) ∧
    (∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (A : ι → Matrix (Fin 2) (Fin 2) ℝ) (F : ι → PowerSeries ℚ),
      (∀ i ∈ s, NondegenerateReturn (A i) ∧ |(A i).trace| ≠ 2 ∧ IsZeta (A i) (F i)) → ∀ n : ℕ,
        coeff n (∏ i ∈ s, F i) =
          ∑ m ∈ (s.finsuppAntidiag n).filter (fun m => ∀ i ∈ s, 2 < |(A i).trace| → m i ≤ 1),
            (-1 : ℚ) ^ (s.filter (fun i => 2 < (A i).trace ∧ m i = 1)).card) := by
  sorry

end OMA.S_mo_452426
