import Mathlib

namespace OMA.S_mo_292862

/- For the additive formal group over a characteristic zero field, degree-one cocycles with trivial coefficients are precisely linear series. Coefficient extraction and the linear series construction are inverse, giving the degree-one comparison with the one-dimensional abelian Lie algebra. No higher cohomology or general algebroids are treated. -/
def linearSeries {K : Type} [Field K] (a : K) (n : ℕ) : K :=
  if n = 1 then a else 0

-- Coefficients of f(X + Y) = f(X) + f(Y).
def cocycle {K : Type} [Field K] (f : ℕ → K) : Prop :=
  ∀ i j : ℕ, (Nat.choose (i + j) i : K) * f (i + j) =
    (if j = 0 then f i else 0) + (if i = 0 then f j else 0)

theorem main : ∀ (K : Type) [Field K] [CharZero K],
    (∀ f : ℕ → K, cocycle f → linearSeries (f 1) = f) ∧
    (∀ a : K, cocycle (linearSeries a) ∧ linearSeries a 1 = a) := by sorry

end OMA.S_mo_292862
