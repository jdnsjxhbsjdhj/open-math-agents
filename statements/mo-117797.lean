import Mathlib

/-!
# Dimensions and Codimensions of the Hyperelliptic Locus `H_g ⊂ M_g ⊂ A_g`

Source: https://mathoverflow.net/questions/117797 (question body and comments
discussing the hyperelliptic locus `H_g` inside the moduli space `A_g` of
principally polarized abelian varieties, noting codimension `3` for `g = 4`).

Using the standard moduli dimensions for genus `g ≥ 2`:
`dim A_g = g(g + 1) / 2`, `dim M_g = 3g - 3`, `dim H_g = 2g - 1`,
this statement verifies:
1. `dim H_g ≤ dim M_g ≤ dim A_g` for all `g ≥ 2`.
2. Exact codimensions: `dim M_g - dim H_g = g - 2`,
   `dim A_g - dim H_g = (g - 1)(g - 2) / 2`, and
   `dim A_g - dim M_g = (g - 2)(g - 3) / 2`.
3. Special values: at `g = 2`, `(dim H, dim M, dim A) = (3, 3, 3)`;
   at `g = 3`, `(5, 6, 6)`; at `g = 4`, `(7, 9, 10)` with `codim(H_4, A_4) = 3`.
4. Uniqueness of codimension `3`: for `g ≥ 2`, `dim A_g - dim H_g = 3 ↔ g = 4`.

What is not formalized: the Torelli morphism, theta-null characterizations by
Mumford and Thomae, or intersection criteria for curves in `A_4`.

Credit: @yhay81
-/

namespace OMA.S_mo_117797

theorem main : let dimA := fun g : ℕ ↦ g * (g + 1) / 2; let dimM := fun g : ℕ ↦ 3 * g - 3; let dimH := fun g : ℕ ↦ 2 * g - 1; (∀ g : ℕ, 2 ≤ g → dimH g ≤ dimM g ∧ dimM g ≤ dimA g ∧ dimM g - dimH g = g - 2 ∧ dimA g - dimH g = (g - 1) * (g - 2) / 2 ∧ dimA g - dimM g = (g - 2) * (g - 3) / 2) ∧ (dimH 2 = 3 ∧ dimM 2 = 3 ∧ dimA 2 = 3) ∧ (dimH 3 = 5 ∧ dimM 3 = 6 ∧ dimA 3 = 6) ∧ (dimH 4 = 7 ∧ dimM 4 = 9 ∧ dimA 4 = 10 ∧ dimA 4 - dimH 4 = 3) ∧ (∀ g : ℕ, 2 ≤ g → (dimA g - dimH g = 3 ↔ g = 4)) := by sorry

end OMA.S_mo_117797
