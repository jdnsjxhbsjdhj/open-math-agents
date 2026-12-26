import Mathlib

/-!
# The mu-invariant of a Z_p-extension: what mu = 0 means for Iwasawa modules

Source: https://mathoverflow.net/questions/315187
Credit: @Kay0k1

For a Z_p-extension K_infinity / K, the p-parts of the class groups of the layers assemble into
a finitely generated torsion module X over the Iwasawa algebra Lam = Z_p[[T]], and the
mu-invariant of K_infinity / K is the mu-invariant of a characteristic power series f of X.
The question asks when one can expect mu = 0.

This file formalizes, for a cyclic Iwasawa module Lam / (f), the structure theory that turns
mu = 0 into a statement one can test.

* Iwasawa structure of a characteristic power series: every nonzero f factors as
  p ^ mu * P * U with P a distinguished polynomial and U a unit of Lam.
* mu(f) = 0 (some coefficient of f is a p-adic unit) holds if and only if Lam / (f) is a
  finitely generated Z_p-module (the form of mu = 0 proved by Ferrero and Washington for the
  cyclotomic Z_p-extension of an abelian field).
* In that case Lam / (f) is a free Z_p-module whose rank is the lambda-invariant, the index of
  the first unit coefficient of f.
-/

namespace OMA.S_mo_315187

/-- mu(f) = 0: some coefficient of f is not divisible by p. -/
def MuZero (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p]) : Prop :=
  ∃ n, ¬ (p : ℤ_[p]) ∣ PowerSeries.coeff n f

theorem main : ∀ (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p]),
    (Module.Finite ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}) ↔ MuZero p f) ∧
    (∀ l : ℕ, ¬ (p : ℤ_[p]) ∣ PowerSeries.coeff l f →
      (∀ n < l, (p : ℤ_[p]) ∣ PowerSeries.coeff n f) →
      Module.Free ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}) ∧
      Module.finrank ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}) = l) ∧
    (f ≠ 0 → ∃ (μ : ℕ) (P : Polynomial ℤ_[p]) (U : PowerSeries ℤ_[p]),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit U ∧
      f = (p : PowerSeries ℤ_[p]) ^ μ * ((P : PowerSeries ℤ_[p]) * U)) := by
  sorry

end OMA.S_mo_315187
