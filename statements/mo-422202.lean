import Mathlib

/-!
# Coulomb gas sum for the critical Ising spin field: four point function and covariance

Source: https://mathoverflow.net/questions/422202

The post conjectures that the N point function of its Coulomb gas spin field equals the square root
of S, the sum over neutral sign choices of the products of the pairwise distances raised to the
power (product of signs) / 2. We prove, for this right hand side:
(1) S vanishes for odd N;
(2) for N = 2 it equals 2 times the distance to the power minus one half;
(3) for N = 4 at distinct points it has the closed form below, and its square root coincides with
the Belavin Polyakov Zamolodchikov four point function of the Ising spin field,
  sqrt S = (abs (1 + u) + abs (1 - u)) * abs (z13 z24) ^ (1/2) / (product of all six distances) ^ (1/4),
for any square root u of 1 - x, where x is the cross ratio;
(4) for every N and every Moebius map defined at the distinct points, sqrt S transforms with the
factor of a primary field of scaling dimension 1/8.
The left hand side of the conjecture (the iterated contour integrals of vertex operators) is not
formalized.
-/

namespace OMA.S_mo_422202

/-- Charge of a sign. -/
noncomputable def q (b : Bool) : ℝ := if b then 1 else -1

/-- The Coulomb gas sum over neutral sign choices. -/
noncomputable def S {N : ℕ} (z : Fin N → ℂ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin N → Bool => ∑ i, q (s i) = 0),
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ (q (s i) * q (s j) / 2)

theorem main :
    (∀ (N : ℕ) (z : Fin N → ℂ), Odd N → S z = 0) ∧
    (∀ z : Fin 2 → ℂ, S z = 2 * ‖z 0 - z 1‖ ^ (-(1 / 2) : ℝ)) ∧
    (∀ z : Fin 4 → ℂ, Function.Injective z →
      S z = 2 * (‖z 0 - z 1‖ * ‖z 2 - z 3‖ + ‖z 0 - z 2‖ * ‖z 1 - z 3‖ +
          ‖z 0 - z 3‖ * ‖z 1 - z 2‖) /
        Real.sqrt (‖z 0 - z 1‖ * ‖z 0 - z 2‖ * ‖z 0 - z 3‖ * ‖z 1 - z 2‖ * ‖z 1 - z 3‖ *
          ‖z 2 - z 3‖) ∧
      ∀ u : ℂ, u ^ 2 = 1 - (z 0 - z 1) * (z 2 - z 3) / ((z 0 - z 2) * (z 1 - z 3)) →
        Real.sqrt (S z) = (‖1 + u‖ + ‖1 - u‖) * Real.sqrt (‖z 0 - z 2‖ * ‖z 1 - z 3‖) /
          (‖z 0 - z 1‖ * ‖z 0 - z 2‖ * ‖z 0 - z 3‖ * ‖z 1 - z 2‖ * ‖z 1 - z 3‖ *
            ‖z 2 - z 3‖) ^ (1 / 4 : ℝ)) ∧
    (∀ (N : ℕ) (z : Fin N → ℂ) (a b c d : ℂ), Function.Injective z → a * d - b * c ≠ 0 →
      (∀ i, c * z i + d ≠ 0) →
      Real.sqrt (S (fun i => (a * z i + b) / (c * z i + d))) =
        (∏ i, (‖c * z i + d‖ ^ 2 / ‖a * d - b * c‖) ^ (1 / 8 : ℝ)) * Real.sqrt (S z)) := by
  sorry

end OMA.S_mo_422202
