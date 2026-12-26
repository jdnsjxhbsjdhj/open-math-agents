import Mathlib

/-!
# Kloosterman Sums: Symmetry, Real-Valuedness, and Trivial Bound `|S(a,b;c)| ≤ φ(c)`

Source: https://mathoverflow.net/questions/483177 (question body on the
Voronoi formula on `GL₄` with ramification, recalling the `GL₃` Voronoi formula
involving Kloosterman sums `S(a, m₂; c/m₁)`).

For any `c ≥ 1` and `a, b : ℤ`, define the classical Kloosterman sum:
`S(a, b; c) := ∑ x : (ZMod c)ˣ, Complex.exp (2 * π * I * ((a * (x : ZMod c).val + b * ((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ) / c))`.
1. Symmetry: `S(a, b; c) = S(b, a; c)`.
2. Real-valuedness: `starRingEnd ℂ (S(a, b; c)) = S(a, b; c)`.
3. Trivial bound: `‖S(a, b; c)‖ ≤ (Nat.totient c : ℝ)`.

What is not formalized: the Voronoi summation formula on `GL₄` with ramification
or Weil's bound `|S(a, b; c)| ≤ τ(c) gcd(a, b, c)^{1/2} c^{1/2}`.

Credit: @yhay81
-/

namespace OMA.S_mo_483177

theorem main : ∀ (c : ℕ) [NeZero c] (a b : ℤ), let S : ℤ → ℤ → ℂ := fun u v ↦ ∑ x : (ZMod c)ˣ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u : ℝ) * ((x : ZMod c).val : ℝ) + (v : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ))); S a b = S b a ∧ starRingEnd ℂ (S a b) = S a b ∧ ‖S a b‖ ≤ (Nat.totient c : ℝ) := by sorry

end OMA.S_mo_483177
