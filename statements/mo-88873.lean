import Mathlib

/-!
# From 26 = 25 + 1 dimensions to 24: the null vector (0, 1, 2, ..., 24 | 70) and the Leech lattice

Source: https://mathoverflow.net/questions/88873
Credit: @Kay0k1

The post asks how the signature (25, 1), the lattice II(25, 1), the 24 dimensions of the Leech lattice and the ℤ/2 of the
orbifold are related, and whether the ℤ/2 acts on one space and one time direction.  main proves the lattice part.

* InII v says that v is in the even Lorentzian lattice II(25, 1): all 26 coordinates are integers or all are half of an odd
  integer, and the sum of the 25 space coordinates minus the time coordinate, which is the last one, is an even integer.
* form is the Lorentzian form of signature (25, 1).
* weyl is the vector (0, 1, 2, ..., 24 | 70).

One space and one time direction are removed by passing from the lattice to weylᗮ / weyl, which has rank 26 - 2 = 24.
-/

namespace OMA.S_mo_88873

/-- v is a vector of the lattice II(25, 1). -/
def InII (v : Fin 26 → ℚ) : Prop :=
  ((∀ i, ∃ n : ℤ, v i = n) ∨ (∀ i, ∃ n : ℤ, v i = n + 1 / 2)) ∧
    ∃ k : ℤ, (∑ i : Fin 25, v i.castSucc) - v (Fin.last 25) = 2 * k

/-- The Lorentzian form of signature (25, 1). -/
def form (v u : Fin 26 → ℚ) : ℚ :=
  (∑ i : Fin 25, v i.castSucc * u i.castSucc) - v (Fin.last 25) * u (Fin.last 25)

/-- The vector (0, 1, 2, ..., 24 | 70). -/
def weyl : Fin 26 → ℚ := Fin.snoc (fun i : Fin 25 => ((i : ℕ) : ℚ)) 70

theorem main :
    -- the vector is a null vector of the lattice, since 1 + 4 + 9 + ... + 24² = 70²
    (InII weyl ∧ form weyl weyl = 0) ∧
    -- the lattice is even
    (∀ v, InII v → ∃ k : ℤ, form v v = 2 * k) ∧
    -- on the orthogonal complement of weyl the form is positive semidefinite
    (∀ v, form v weyl = 0 → 0 ≤ form v v) ∧
    -- and the lattice vectors of norm 0 there are the integer multiples of weyl, so weylᗮ / weyl is positive definite
    (∀ v, InII v → form v weyl = 0 → form v v = 0 → ∃ n : ℤ, v = (n : ℚ) • weyl) ∧
    -- weylᗮ / weyl has no vector of norm 2, so its nonzero vectors have norm at least 4
    (∀ v, InII v → form v weyl = 0 → (∀ n : ℤ, v ≠ (n : ℚ) • weyl) → 4 ≤ form v v) ∧
    -- the norm 4 occurs
    (∃ v, InII v ∧ form v weyl = 0 ∧ form v v = 4) ∧
    -- the reflection v ↦ -v of weylᗮ / weyl fixes only 0: it acts by -1 on all 24 directions
    (∀ v, InII v → form v weyl = 0 → (∃ n : ℤ, v - (-v) = (n : ℚ) • weyl) → ∃ n : ℤ, v = (n : ℚ) • weyl) := by
  sorry

end OMA.S_mo_88873
