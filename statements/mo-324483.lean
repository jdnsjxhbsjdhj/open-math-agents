import Mathlib

/-!
# Canonical-Bundle Trichotomy and Birational Invariance of Plurigenera

Source: https://mathoverflow.net/questions/324483 (question body and comments
on the Kodaira dimension of hypersurfaces `X_d ⊂ ℙ^{n+1}` and its birational
invariance via plurigenera of a resolution of singularities).

By adjunction, a smooth hypersurface `X_d ⊂ ℙ^{n+1}` has canonical twist
`k := (d : ℤ) - (n + 2)`. This statement proves:
1. Exact trichotomy for `d, n : ℕ`:
   - `d < n + 2` (Fano): `∀ m ≥ 1, m * k < 0` (so `P_m = 0`, `κ = -∞`).
   - `d = n + 2` (Calabi–Yau): `∀ m ≥ 1, m * k = 0` (so `P_m = 1`, `κ = 0`).
   - `d > n + 2` (general type): `∀ m ≥ 1, 0 < m * k` (so `κ = n`).
2. Birational invariance of Kodaira type: if two varieties have identical
   plurigenera (`∀ m ≥ 1, P₁ m = P₂ m`), then the vanishing condition
   (`∀ m ≥ 1, P m = 0`), the boundedness condition (`∃ C, ∀ m ≥ 1, P m ≤ C`),
   and polynomial growth of degree `r` (`∃ c > 0, ∀ m ≥ 1, c * m^r ≤ P m`)
   all agree for `P₁` and `P₂`.

What is not formalized: Hironaka's resolution of singularities or canonical
singularities of hypersurfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_324483

theorem main : (∀ (d n : ℕ), let k : ℤ := (d : ℤ) - (n + 2); (d < n + 2 → ∀ m : ℕ, 1 ≤ m → (m : ℤ) * k < 0) ∧ (d = n + 2 → ∀ m : ℕ, 1 ≤ m → (m : ℤ) * k = 0) ∧ (n + 2 < d → ∀ m : ℕ, 1 ≤ m → 0 < (m : ℤ) * k)) ∧ (∀ P₁ P₂ : ℕ → ℕ, (∀ m : ℕ, 1 ≤ m → P₁ m = P₂ m) → ((∀ m : ℕ, 1 ≤ m → P₁ m = 0) ↔ (∀ m : ℕ, 1 ≤ m → P₂ m = 0)) ∧ ((∃ C : ℕ, ∀ m : ℕ, 1 ≤ m → P₁ m ≤ C) ↔ (∃ C : ℕ, ∀ m : ℕ, 1 ≤ m → P₂ m ≤ C)) ∧ (∀ r : ℕ, (∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * m ^ r ≤ P₁ m) ↔ (∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * m ^ r ≤ P₂ m))) := by sorry

end OMA.S_mo_324483
