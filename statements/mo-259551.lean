import Mathlib

/-!
# Valuations of torsion points of the Lubin-Tate series pi X + X^q

Source: https://mathoverflow.net/questions/259551

The post computes the different of a cyclic subgroup G of E[p^n] from the valuations of the torsion
points of the Lubin-Tate series [p](X) = p X + X^q with q = p^2: a point of exact order p^r has
valuation v(p) / (q^r - q^(r-1)), and the p^r - p^(r-1) such points of G contribute
v(p) / ((p + 1) p^(r-1)) in total, which is the factor the post wants to understand.
Here K is any field with a nonarchimedean absolute value abv and pi any element with
0 < abv pi < 1. The valuation statement v(x) = v(pi) / (q^r (q - 1)) is written multiplicatively
as abv x ^ (q^r (q - 1)) = abv pi, with r + 1 the exact order of x under the series.
The first part of main is the Newton polygon computation for an arbitrary q at least 2.
The second part takes q = p^2 and any set S of p^r (p - 1) points of exact order r + 1,
and shows that their product has valuation v(pi) / ((p + 1) p^r).
-/

namespace OMA.S_mo_259551

/-- The Lubin-Tate series pi X + X^q as a self-map of K. -/
def ltSeries {K : Type} [Field K] (pi : K) (q : ℕ) (x : K) : K := pi * x + x ^ q

theorem main :
    ∀ (K : Type) [Field K] (abv : AbsoluteValue K ℝ),
      (∀ x y : K, abv (x + y) ≤ max (abv x) (abv y)) →
      ∀ pi : K, 0 < abv pi → abv pi < 1 →
      (∀ q : ℕ, 2 ≤ q → ∀ (r : ℕ) (x : K),
          (ltSeries pi q)^[r + 1] x = 0 → (ltSeries pi q)^[r] x ≠ 0 →
          abv x ^ (q ^ r * (q - 1)) = abv pi) ∧
      (∀ p : ℕ, 2 ≤ p → ∀ (r : ℕ) (S : Finset K), S.card = p ^ r * (p - 1) →
          (∀ x ∈ S, (ltSeries pi (p ^ 2))^[r + 1] x = 0 ∧ (ltSeries pi (p ^ 2))^[r] x ≠ 0) →
          abv (∏ x ∈ S, x) ^ ((p + 1) * p ^ r) = abv pi) := by
  sorry

end OMA.S_mo_259551
