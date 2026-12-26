import Mathlib

/- Modularity of the affine sl2 characters at every level.

theta k m is the level k theta function, the sum over n of exp (2 pi i k (tau s^2 + z s)) with
s = n + m / (2 k). alt k m is its odd part in m. The character of the integrable highest weight module of
affine sl2 with level k and highest weight l is given by the Weyl and Kac formula
chi k l = alt (k + 2) (l + 1) / alt 2 1.

Part 1: the S transformation of theta functions, which is Poisson summation on a lattice.
Part 2: the T transformation of theta functions.
Part 3: the characters of level k are permuted linearly by S, with the Kac and Peterson matrix
sqrt (2 / (k + 2)) sin (pi (l + 1) (j + 1) / (k + 2)).
Part 4: T acts diagonally on the characters.
Part 5: the common denominator alt 2 1 is not identically zero. -/
namespace OMA.S_mo_16425

open Complex

noncomputable def theta (k : ℕ) (m : ℤ) (τ z : ℂ) : ℂ :=
  ∑' n : ℤ, exp (2 * Real.pi * I * k *
    (τ * ((n : ℂ) + (m : ℂ) / (2 * k)) ^ 2 + z * ((n : ℂ) + (m : ℂ) / (2 * k))))

noncomputable def alt (k : ℕ) (m : ℤ) (τ z : ℂ) : ℂ := theta k m τ z - theta k (-m) τ z

noncomputable def chi (k l : ℕ) (τ z : ℂ) : ℂ :=
  alt (k + 2) ((l : ℤ) + 1) τ z / alt 2 1 τ z

theorem main :
    (∀ (k : ℕ), 0 < k → ∀ (m : ℤ) (τ z : ℂ), 0 < τ.im →
      theta k m (-1 / τ) (z / τ)
        = (-I * τ / (2 * k)) ^ (1 / 2 : ℂ) * exp (Real.pi * I * k * z ^ 2 / (2 * τ)) *
          ∑ j ∈ Finset.range (2 * k), exp (-(Real.pi * I * m * j / k)) * theta k j τ z) ∧
    (∀ (k : ℕ), 0 < k → ∀ (m : ℤ) (τ z : ℂ),
      theta k m (τ + 1) z = exp (Real.pi * I * m ^ 2 / (2 * k)) * theta k m τ z) ∧
    (∀ (k l : ℕ), l ≤ k → ∀ (τ z : ℂ), 0 < τ.im →
      chi k l (-1 / τ) (z / τ)
        = exp (Real.pi * I * k * z ^ 2 / (2 * τ)) *
          ∑ j ∈ Finset.range (k + 1),
            (Real.sqrt (2 / (k + 2)) * Real.sin (Real.pi * (l + 1) * (j + 1) / (k + 2)) : ℝ) *
              chi k j τ z) ∧
    (∀ (k l : ℕ) (τ z : ℂ),
      chi k l (τ + 1) z
        = exp (2 * Real.pi * I * (((l : ℂ) + 1) ^ 2 / (4 * (k + 2)) - 1 / 8)) * chi k l τ z) ∧
    (∀ t : ℝ, 0 < t → alt 2 1 (I * t) (1 / 2) ≠ 0) := by
  sorry

end OMA.S_mo_16425
