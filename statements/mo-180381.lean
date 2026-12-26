import Mathlib

/-!
# Integration of Weierstrass elliptic functions

Source: https://mathoverflow.net/questions/180381
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

## The question
Is there a way to integrate `∫ dt / (℘(t; g₂, g₃) - c)`, where `℘` is the Weierstrass elliptic
function and `g₂, g₃, c` are (real) constants?

## The answer formalized here
Mathlib's `℘` (`PeriodPair.weierstrassP`) is attached to a period lattice `L`; the function
`℘(t; g₂, g₃)` of the question is `℘` of the lattice whose invariants `L.g₂`, `L.g₃` are `g₂`, `g₃`.
We quantify over all lattices and all complex constants `c` (this contains the real case).
We define the Weierstrass functions `ζ` and `σ` of `L` (lattice sum and lattice product) and give
the classical antiderivative, writing `c = ℘(a)`:
* if `℘'(a) ≠ 0`: `∫ dt / (℘(t) - ℘(a)) = (2 ζ(a) t + log (σ(t - a) / σ(t + a))) / ℘'(a)`;
* if `℘'(a) = 0` (`c` is one of `e₁, e₂, e₃`): `∫ dt / (℘(t) - ℘(a)) = - (ζ(t + a) + ℘(a) t) / (3 ℘(a)² - g₂ / 4)`.
`main` states: (1) every constant `c` is a value `℘(a)`, `a ∉ L`, so the two formulas cover every `c`;
(2), (3) these explicit functions have derivative `1 / (℘(t) - c)` at every point `t` where the
integrand and the (principal branch of the) formula are defined.
-/

namespace OMA.S_mo_180381

/-- The Weierstrass zeta function of the lattice `L`:
`ζ(z) = 1/z + ∑_{l ∈ L, l ≠ 0} (1/(z - l) + 1/l + z/l²)`. -/
noncomputable def zeta (L : PeriodPair) (z : ℂ) : ℂ :=
  1 / z + ∑' l : L.lattice, if (l : ℂ) = 0 then 0 else (1 / (z - l) + 1 / l + z / l ^ 2)

/-- The Weierstrass sigma function of the lattice `L`:
`σ(z) = z ∏_{l ∈ L, l ≠ 0} (1 - z/l) exp(z/l + z²/(2 l²))`. -/
noncomputable def sigma (L : PeriodPair) (z : ℂ) : ℂ :=
  z * ∏' l : L.lattice,
    if (l : ℂ) = 0 then 1 else (1 - z / l) * Complex.exp (z / l + z ^ 2 / (2 * l ^ 2))

/-- Antiderivative of `1 / (℘(t) - ℘(a))` when `℘'(a) ≠ 0`:
`(2 ζ(a) t + log (σ(t - a) / σ(t + a))) / ℘'(a)`. -/
noncomputable def antiderivGeneric (L : PeriodPair) (a t : ℂ) : ℂ :=
  (2 * zeta L a * t + Complex.log (sigma L (t - a) / sigma L (t + a))) / L.derivWeierstrassP a

/-- Antiderivative of `1 / (℘(t) - ℘(a))` when `℘'(a) = 0`:
`- (ζ(t + a) + ℘(a) t) / (3 ℘(a)² - g₂ / 4)`. -/
noncomputable def antiderivHalfPeriod (L : PeriodPair) (a t : ℂ) : ℂ :=
  -(zeta L (t + a) + L.weierstrassP a * t) / (3 * L.weierstrassP a ^ 2 - L.g₂ / 4)

theorem main :
    (∀ (L : PeriodPair) (c : ℂ), ∃ a : ℂ, a ∉ L.lattice ∧ L.weierstrassP a = c) ∧
    (∀ (L : PeriodPair) (a : ℂ), a ∉ L.lattice → L.derivWeierstrassP a ≠ 0 →
      ∀ t : ℂ, t ∉ L.lattice → sigma L (t - a) / sigma L (t + a) ∈ Complex.slitPlane →
        HasDerivAt (antiderivGeneric L a) (1 / (L.weierstrassP t - L.weierstrassP a)) t) ∧
    (∀ (L : PeriodPair) (a : ℂ), a ∉ L.lattice → L.derivWeierstrassP a = 0 →
      ∀ t : ℂ, t ∉ L.lattice → t + a ∉ L.lattice →
        HasDerivAt (antiderivHalfPeriod L a) (1 / (L.weierstrassP t - L.weierstrassP a)) t) := by
  sorry

end OMA.S_mo_180381
