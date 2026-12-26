import Mathlib

/-!
# Fontaine–Lafaille Hodge–Tate Weight Window and Filtration Dimension Sum

Source: https://mathoverflow.net/questions/473865 (question body noting that
Fontaine–Lafaille theory restricts the Hodge–Tate weights to an interval of
length at most `p - 2`).

1. Fontaine–Lafaille weight window arithmetic: for any prime `p` and integers
   `a ≤ b` satisfying `b - a ≤ p - 2`:
   - The number of weights satisfies `b - a + 1 ≤ p - 1 < p`.
   - At `p = 2`, only a single weight is permitted (`b = a`).
   - For every prime `p ≥ 3`, the elliptic-curve / ordinary weight pair
     `[0, 1]` fits inside the window (`1 - 0 ≤ p - 2`).
2. Telescoping Hodge–Tate graded piece dimension sum: for any finite-dimensional
   `K`-vector space `V` and monotone filtration `F : Fin (n + 1) → Submodule K V`
   with `F 0 = ⊥` and `F (Fin.last n) = ⊤`,
   `∑ i : Fin n, (Module.finrank K ↥(F i.succ) - Module.finrank K ↥(F i.castSucc)) = Module.finrank K V`.

What is not formalized: Bhatt–Morrow–Scholze integral `p`-adic Hodge theory,
prismatic cohomology, or modularity lifting theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_473865

theorem main : (∀ (p a b : ℕ), p.Prime → a ≤ b → b - a ≤ p - 2 → b - a + 1 ≤ p - 1 ∧ b - a + 1 < p ∧ (p = 2 → b = a) ∧ (3 ≤ p → 1 ≤ p - 2)) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ) (F : Fin (n + 1) → Submodule K V), Monotone F → F 0 = ⊥ → F (Fin.last n) = ⊤ → ∑ i : Fin n, (Module.finrank K ↥(F i.succ) - Module.finrank K ↥(F i.castSucc)) = Module.finrank K V) := by sorry

end OMA.S_mo_473865
