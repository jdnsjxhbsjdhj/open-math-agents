import Mathlib

/-!
# Triple-Product `p`-Adic `L`-Functions: Balanced vs. Unbalanced Weight Regions

Source: https://mathoverflow.net/questions/284314 (question body on diagonal
cycles `Δ(F, G, H)` and the three unbalanced triple-product `p`-adic
`L`-functions `L_p^f(F,G,H)`, `L_p^g(F,G,H)`, `L_p^h(F,G,H)`).

For any triple of positive integer weights `(k, l, m) ∈ ℕ³` (`1 ≤ k, l, m`),
define the four weight regions:
- `f`-dominant: `l + m ≤ k`,
- `g`-dominant: `k + m ≤ l`,
- `h`-dominant: `k + l ≤ m`,
- balanced: `k < l + m ∧ l < k + m ∧ m < k + l`.
Then:
1. The four regions are **mutually disjoint** and **cover** all positive weight
   triples `(k, l, m)`.
2. In the `f`-dominant region with even weight sum `k + l + m = 2 * c`, the
   central critical value satisfies `l + m ≤ c` and `c ≤ k`.

What is not formalized: constructing the Hida-family `p`-adic `L`-functions
`L_p^f`, `L_p^g`, `L_p^h` or proving the Perrin-Riou explicit reciprocity law
for diagonal cycles.

Credit: @yhay81
-/

namespace OMA.S_mo_284314

theorem main : ∀ (k l m : ℕ), 1 ≤ k → 1 ≤ l → 1 ≤ m → ((l + m ≤ k) ∨ (k + m ≤ l) ∨ (k + l ≤ m) ∨ (k < l + m ∧ l < k + m ∧ m < k + l)) ∧ ¬ (l + m ≤ k ∧ k + m ≤ l) ∧ ¬ (l + m ≤ k ∧ k + l ≤ m) ∧ ¬ (k + m ≤ l ∧ k + l ≤ m) ∧ (l + m ≤ k → ∀ c : ℕ, k + l + m = 2 * c → l + m ≤ c ∧ c ≤ k) := by sorry

end OMA.S_mo_284314
