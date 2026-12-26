import Mathlib

/-!
# Euler Characteristic of Dual Complexes and Homology Spheres

Source: https://mathoverflow.net/questions/439987 (question body and comment
[2] noting that K3 degenerations have dual complex a point, a line segment, or
`S²`, and in dimension `n`, an `n`-dimensional homology sphere).

This statement formalizes:
1. Type I (`V = 1, E = 0, F = 0`): `V - E + F = 1`. Type II chain of `k` segments
   (`V = k + 1, E = k, F = 0`): `V - E + F = 1`.
2. Type III triangulated `S²` (`V - E + F = 2`, `3 * F = 2 * E`): `F` is even,
   `2 * V = F + 4`, `E = 3 * V - 6`, and `4 ≤ V` (whenever `3 ≤ F`, excluding the degenerate `2`-triangle pillow `V = 3, E = 3, F = 2`).
3. Homology `n`-sphere Euler characteristic (`n ≥ 1`): with `b 0 = 1`, `b n = 1`,
   and `b i = 0` for `0 < i < n`, the alternating sum
   `∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (b i : ℤ)` equals `1 + (-1 : ℤ) ^ n`
   (`2` if `n` is even, `0` if `n` is odd).

What is not formalized: toric or snc degenerations of Calabi–Yau varieties or
whether dual complexes of dimension `n` are homeomorphic to `S^n`.

Credit: @yhay81
-/

namespace OMA.S_mo_439987

theorem main : ((1 : ℤ) - 0 + 0 = 1 ∧ ∀ k : ℕ, ((k + 1 : ℕ) : ℤ) - (k : ℤ) + 0 = 1) ∧ (∀ V E F : ℕ, (V : ℤ) - E + F = 2 → 3 * F = 2 * E → 3 ≤ F → Even F ∧ 2 * V = F + 4 ∧ E + 6 = 3 * V ∧ 4 ≤ V) ∧ (∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (if i = 0 ∨ i = n then (1 : ℤ) else 0)) = 1 + (-1 : ℤ) ^ n ∧ (Even n → (1 + (-1 : ℤ) ^ n) = 2) ∧ (Odd n → (1 + (-1 : ℤ) ^ n) = 0)) := by sorry

end OMA.S_mo_439987
