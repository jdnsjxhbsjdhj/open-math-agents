import Mathlib

/-!
# Integral Monoids, Groupification, and the `ℙ¹` Chart Compactification

Source: https://mathoverflow.net/questions/297156 (question body on Shiho's
compactification conjecture for fine log schemes over a log point `(Spec k, ℕ)`).

Algebraic core of fine (integral) log charts and compactifying `𝔾_m` to `ℙ¹`:
1. For any commutative cancellative additive monoid `P`, the canonical map
   `Algebra.GrothendieckAddGroup.of : P →+ Algebra.GrothendieckAddGroup P` is
   injective, and `Algebra.GrothendieckAddGroup.lift` provides a bijection
   `(P →+ G) ≃ (GrothendieckAddGroup P →+ G)` for every additive abelian group `G`.
2. In the Laurent polynomial ring `K[T;T⁻¹]` over a field `K` (coordinate ring
   of `𝔾_m = Spec K[ℕ^{gp}]`), every monomial `T n` (`n : ℤ`) is a unit, and a
   Laurent polynomial lies simultaneously in the nonnegative chart `K[T]` (all
   negative coefficients vanish) and the nonpositive chart `K[T⁻¹]` (all
   positive coefficients vanish) if and only if it is a constant `C a`
   (computing `H⁰(ℙ¹, O_{ℙ¹}) = K`).

What is not formalized: Shiho's general conjecture on fine log compactifications
over a log point or Nagata's compactification theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_297156

theorem main : (∀ (P : Type) [AddCommMonoid P] [IsCancelAdd P], Function.Injective (Algebra.GrothendieckAddGroup.of (M := P)) ∧ (∀ (G : Type) [AddCommGroup G] (f : P →+ G), ∃! g : Algebra.GrothendieckAddGroup P →+ G, g.comp Algebra.GrothendieckAddGroup.of = f)) ∧ (∀ (K : Type) [Field K], (∀ n : ℤ, IsUnit (LaurentPolynomial.T n : LaurentPolynomial K)) ∧ (∀ f : LaurentPolynomial K, ((∀ n : ℤ, n < 0 → f.coeff n = 0) ∧ (∀ n : ℤ, 0 < n → f.coeff n = 0)) ↔ ∃ a : K, f = LaurentPolynomial.C a)) := by sorry

end OMA.S_mo_297156
