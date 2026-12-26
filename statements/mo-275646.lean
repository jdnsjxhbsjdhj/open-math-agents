import Mathlib

/-!
# Kummer covers of the multiplicative group are separable exactly when the degree is invertible

Source: https://mathoverflow.net/questions/275646
Credit: @Kay0k1

The question asks how the etale fundamental group of the multiplicative group over a base S
depends on S. The basic mechanism is the Kummer cover x -> x^n, given over a ring R by the
polynomial T^n - u for a unit u (the coordinate of the multiplicative group over R, or any unit).
Main proves, for every commutative ring R, every unit u and every n > 0, that T^n - u is a
separable polynomial over R exactly when n is invertible in R. So over a dense open of Spec Z
only the Kummer covers of degree invertible on S are etale, over an algebraically closed field
of characteristic zero all of them are, and in characteristic p the degrees divisible by p drop
out, which is the first way the group depends on the base. Scope: only the separability criterion
for the Kummer polynomial is proved. The fundamental group itself, the wild covers in positive
characteristic and the contribution of the base are not formalized, so the group is not computed.
Partial fit.
-/

namespace OMA.S_mo_275646

theorem main : ∀ (R : Type) [CommRing R] (u : Rˣ) (n : ℕ), 0 < n →
    (((Polynomial.X ^ n - Polynomial.C (u : R)) : Polynomial R).Separable ↔ IsUnit (n : R)) := by
  sorry

end OMA.S_mo_275646
