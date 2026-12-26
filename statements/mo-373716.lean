import Mathlib

/-!
# Algebraic Properties of Inverting `p` for Formal Schemes (`R[1/p]`)

Source: https://mathoverflow.net/questions/373716 (question body on the
nearby cycles map `Ru^* ℤ/p` and `RΓ_et(Spec R[1/p], ℤ/p)` for an affine
`p`-adic formal scheme `Spf R`).

For any commutative ring `R` and prime/natural number `p : ℕ`, let
`S := Localization.Away (p : R)` (representing `R[1/p]`):
1. `(p : R)` maps to a unit in `S`.
2. Universal property: every ring homomorphism `f : R →+* T` such that
   `IsUnit (f (p : R))` factors uniquely through `algebraMap R S : R →+* S`.
3. `p`-power torsion vanishing: if `∃ k : ℕ, (p : R) ^ k = 0`, then `S` is a
   `Subsingleton` (so `Spec R[1/p]` is empty).
4. The special fiber `S ⧸ Ideal.span {(p : S)}` is a `Subsingleton`.

What is not formalized: adic spaces `X_η`, nearby cycles `Ru^* ℤ/p`, or
étale cohomology comparison with prismatic cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_373716

theorem main : ∀ (R : Type) [CommRing R] (p : ℕ), let S := Localization.Away (p : R); IsUnit (algebraMap R S (p : R)) ∧ (∀ (T : Type) [CommRing T] (f : R →+* T), IsUnit (f (p : R)) → ∃! g : S →+* T, g.comp (algebraMap R S) = f) ∧ ((∃ k : ℕ, (p : R) ^ k = 0) → Subsingleton S) ∧ Subsingleton (S ⧸ Ideal.span {algebraMap R S (p : R)}) := by sorry

end OMA.S_mo_373716
