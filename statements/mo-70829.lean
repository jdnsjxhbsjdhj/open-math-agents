import Mathlib

/-!
# Shintani Domains: Totally Positive Unit Action and Log Hyperplane Embedding

Source: https://mathoverflow.net/questions/70829 (question body on Shintani
fundamental domains for the action of totally positive norm-1 units on
`(ℝ⁺)^n`, citing the quintic subfield of `ℚ(ζ₁₁)`).

1. Totally positive orthant action: on `(ℝ⁺)^n := {x : Fin n → ℝ | ∀ i, 0 < x i}`,
   any totally positive vector `u` (`∀ i, 0 < u i`) preserves positivity under
   componentwise multiplication `x ↦ (fun i ↦ u i * x i)`, and preserves the
   norm `∏ i, x i` whenever `∏ i, u i = 1`.
2. Logarithmic straightening: applying `Real.log` coordinatewise sends the
   positive orthant bijectively onto `Fin n → ℝ`, sends multiplication by a
   totally positive norm-`1` unit `u` to **translation** by `i ↦ Real.log (u i)`,
   and maps the norm-`1` locus `{∏ x_i = 1}` into the trace-zero hyperplane
   `{y | ∑ y_i = 0}`!
3. Quintic subfield of `ℚ(ζ₁₁)`: `Nat.totient 11 / 2 = 5` and unit rank `5 - 1 = 4`.

What is not formalized: an algorithm constructing Shintani simplicial cone
decompositions in arbitrary degree `n`.

Credit: @yhay81
-/

namespace OMA.S_mo_70829

theorem main : (∀ (n : ℕ) (u x : Fin n → ℝ), (∀ i, 0 < u i) → (∀ i, 0 < x i) → (∀ i, 0 < u i * x i) ∧ (∏ i, u i = 1 → (∏ i, u i * x i) = ∏ i, x i) ∧ (∀ i, Real.log (u i * x i) = Real.log (u i) + Real.log (x i)) ∧ (∏ i, u i = 1 → ∑ i, Real.log (u i) = 0)) ∧ (Nat.totient 11 / 2 = 5 ∧ Nat.totient 11 / 2 - 1 = 4) := by sorry

end OMA.S_mo_70829
