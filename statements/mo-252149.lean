import Mathlib

/-!
# Stability, Euler Characteristic, and Codimension of Attaching Maps on `M̄_{g,n}`

Source: https://mathoverflow.net/questions/252149 (question body on attaching
maps of moduli spaces of stable pointed curves `M̄_{g,n}` and whether they
descend to `ℤ`).

For the two Knudsen boundary attaching maps
- separating gluing `(g₁, n₁ + 1), (g₂, n₂ + 1) ↦ (g₁ + g₂, n₁ + n₂)`, and
- non-separating self-gluing `(g, n + 2) ↦ (g + 1, n)`,
define the negative Euler characteristic `χbar g n := 2 * (g : ℤ) - 2 + (n : ℤ)`
(so a curve is stable iff `0 < χbar g n`) and the moduli dimension
`dimM g n := 3 * (g : ℤ) - 3 + (n : ℤ)`. This statement formalizes:
1. **Separating gluing:** stability of `(g₁, n₁ + 1)` and `(g₂, n₂ + 1)`
   implies stability of `(g₁ + g₂, n₁ + n₂)`, exact additivity
   `χbar (g₁ + g₂) (n₁ + n₂) = χbar g₁ (n₁ + 1) + χbar g₂ (n₂ + 1)`, and
   boundary-divisor codimension `1`:
   `dimM g₁ (n₁ + 1) + dimM g₂ (n₂ + 1) + 1 = dimM (g₁ + g₂) (n₁ + n₂)`.
2. **Non-separating self-gluing:** stability of `(g, n + 2)` implies
   stability of `(g + 1, n)`, exact invariance
   `χbar (g + 1) n = χbar g (n + 2)`, and boundary-divisor codimension `1`:
   `dimM g (n + 2) + 1 = dimM (g + 1) n`.
3. **Positivity of moduli dimension:** whenever `0 < χbar g n`, we have
   `0 ≤ dimM g n` (with equality precisely for `(g, n) = (0, 3)`).

What is not formalized: Deligne–Mumford stacks `M̄_{g,n}` over `ℤ` or the
scheme-theoretic descent of Knudsen's clutching morphisms.

Credit: @yhay81
-/

namespace OMA.S_mo_252149

theorem main : let χbar : ℕ → ℕ → ℤ := fun g n ↦ 2 * (g : ℤ) - 2 + (n : ℤ); let dimM : ℕ → ℕ → ℤ := fun g n ↦ 3 * (g : ℤ) - 3 + (n : ℤ); (∀ g₁ g₂ n₁ n₂ : ℕ, 0 < χbar g₁ (n₁ + 1) → 0 < χbar g₂ (n₂ + 1) → 0 < χbar (g₁ + g₂) (n₁ + n₂) ∧ χbar (g₁ + g₂) (n₁ + n₂) = χbar g₁ (n₁ + 1) + χbar g₂ (n₂ + 1) ∧ dimM g₁ (n₁ + 1) + dimM g₂ (n₂ + 1) + 1 = dimM (g₁ + g₂) (n₁ + n₂)) ∧ (∀ g n : ℕ, 0 < χbar g (n + 2) → 0 < χbar (g + 1) n ∧ χbar (g + 1) n = χbar g (n + 2) ∧ dimM g (n + 2) + 1 = dimM (g + 1) n) ∧ (∀ g n : ℕ, 0 < χbar g n → 0 ≤ dimM g n ∧ (dimM g n = 0 ↔ g = 0 ∧ n = 3)) := by sorry

end OMA.S_mo_252149
