import Mathlib

/-!
# Arakelov Product Formula on `Spec ℤ`: Degree Zero of Principal Divisors

Source: https://mathoverflow.net/questions/455603 (question body on the
relation between Arakelov geometry and Berkovich spaces over `ℤ`, uniting
Archimedean and non-Archimedean places).

For any positive natural numbers `a, b : ℕ` (`a ≠ 0`, `b ≠ 0`) representing the
nonzero rational `q = a / b ∈ ℚˣ`, its Archimedean valuation `log |a / b|_∞`
and non-Archimedean prime valuations `v_p(a)` and `v_p(b)` satisfy the exact
Arakelov product formula (degree `0` of the principal Arakelov divisor `div(a / b)`):
`log (a / b) + (∑ p ∈ a.primeFactors, -(a.factorization p * log p)) + (∑ p ∈ b.primeFactors, b.factorization p * log p) = 0`.

What is not formalized: constructing Berkovich analytifications over `ℤ` or
relating their hybrid norms to Arakelov intersection theory.

Credit: @yhay81
-/

namespace OMA.S_mo_455603

theorem main : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → Real.log ((a : ℝ) / (b : ℝ)) + (∑ p ∈ a.primeFactors, -((a.factorization p : ℝ) * Real.log (p : ℝ))) + (∑ p ∈ b.primeFactors, (b.factorization p : ℝ) * Real.log (p : ℝ)) = 0 := by sorry

end OMA.S_mo_455603
