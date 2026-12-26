import Mathlib

/-!
# Kontsevich's Recursion and Genus-1 Plane Curve Point Counts

Source: https://mathoverflow.net/questions/306577 (question body citing
Getzler's `alg-geom/9612004` Table 1 and asking about rational and elliptic
plane curve counts `N⁰_n, N¹_n`).

For any sequence `N0 : ℕ → ℤ` satisfying Kontsevich's recursion (`N0 0 = 0`,
`N0 1 = 1`, and for `d ≥ 2`:
`N0 d = ∑_{d₁=1}^{d-1} N0 d₁ * N0 (d - d₁) * (d₁² (d - d₁)² C(3d-4, 3d₁-2) - d₁³ (d - d₁) C(3d-4, 3d₁-1))`):
1. Exact values matching Getzler's Table 1: `N0 1 = 1`, `N0 2 = 1`,
   `N0 3 = 12`, `N0 4 = 620`, `N0 5 = 87304`.
2. Boundary binomial index bounds: for `1 ≤ d₁ < d`, both `3d₁ - 2 ≤ 3d - 4`
   and `3d₁ - 1 ≤ 3d - 4`.
3. Genus-1 point condition count: for every degree `d ≥ 3`, the projective
   plane curve parameter count minus the node count `(d-1)(d-2)/2 - 1` equals
   `3d` (and for `d = 1, 2` the arithmetic genus `(d-1)(d-2)/2` is `0 < 1`,
   matching `N¹_1 = N¹_2 = 0`; for `d = 3`, `C(5, 2) - 1 = 9`, matching `N¹_3 = 1`).

What is not formalized: intersection theory on `M̄_{1,4}` or proving Getzler's
codimension-2 cycle relation and genus-1 counts `N¹_d`.

Credit: @yhay81
-/

namespace OMA.S_mo_306577

theorem main : ∀ (N0 : ℕ → ℤ), N0 0 = 0 → N0 1 = 1 → (∀ d : ℕ, 2 ≤ d → N0 d = ∑ d1 ∈ Finset.Ico 1 d, N0 d1 * N0 (d - d1) * ((d1 : ℤ) ^ 2 * ((d - d1 : ℕ) : ℤ) ^ 2 * (Nat.choose (3 * d - 4) (3 * d1 - 2) : ℤ) - (d1 : ℤ) ^ 3 * ((d - d1 : ℕ) : ℤ) * (Nat.choose (3 * d - 4) (3 * d1 - 1) : ℤ))) → N0 1 = 1 ∧ N0 2 = 1 ∧ N0 3 = 12 ∧ N0 4 = 620 ∧ N0 5 = 87304 ∧ (∀ d d₁ : ℕ, 1 ≤ d₁ → d₁ < d → 3 * d₁ - 2 ≤ 3 * d - 4 ∧ 3 * d₁ - 1 ≤ 3 * d - 4) ∧ (∀ d : ℕ, 3 ≤ d → Nat.choose (d + 2) 2 - 1 - ((d - 1) * (d - 2) / 2 - 1) = 3 * d) ∧ ((1 - 1) * (1 - 2) / 2 = 0 ∧ (2 - 1) * (2 - 2) / 2 = 0 ∧ Nat.choose 5 2 - 1 = 9) := by sorry

end OMA.S_mo_306577
