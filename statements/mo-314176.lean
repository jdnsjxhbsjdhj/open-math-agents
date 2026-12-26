import Mathlib

/-!
# Parshin's Finite-to-One Cardinality Bound and Riemann–Hurwitz Genus Growth

Source: https://mathoverflow.net/questions/314176 (question body on Parshin's
construction mapping `(X, P)` of genus `g ≥ 2` to covering curves `X'` of
genus `g'`, giving a finite-to-one reduction in Faltings's proof of Mordell).

This statement formalizes two exact pillars of Parshin's construction:
1. **Finite-to-one cardinality bound:** for any function `f : α → β` with
   `[Finite β]` and `B : ℕ`, if every fiber `{a : α | f a = b}` is finite with
   `Nat.card {a : α // f a = b} ≤ B`, then `Finite α` and
   `Nat.card α ≤ B * Nat.card β`.
2. **Riemann–Hurwitz genus growth:** for integers `g g' d : ℕ` and ramification
   data `e : Fin r → ℕ` (`∀ i, 1 ≤ e i`) satisfying
   `2 * (g' : ℤ) - 2 = (d : ℤ) * (2 * (g : ℤ) - 2) + ∑ i : Fin r, ((e i : ℤ) - 1)`,
   whenever `2 ≤ g` and `1 ≤ d`, we have `g ≤ g'`, and if moreover `2 ≤ d` or
   `∃ i, 2 ≤ e i`, then strictly `g < g'`.

What is not formalized: the construction of the ramified cover `Z_P → Z` via
the Jacobian, good reduction outside `S'`, or Shafarevich's finiteness theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_314176

theorem main : (∀ (α β : Type) [Finite β] (f : α → β) (B : ℕ), (∀ b : β, Finite {a : α // f a = b} ∧ Nat.card {a : α // f a = b} ≤ B) → Finite α ∧ Nat.card α ≤ B * Nat.card β) ∧ (∀ (g g' d r : ℕ) (e : Fin r → ℕ), 2 ≤ g → 1 ≤ d → (∀ i : Fin r, 1 ≤ e i) → 2 * (g' : ℤ) - 2 = (d : ℤ) * (2 * (g : ℤ) - 2) + ∑ i : Fin r, ((e i : ℤ) - 1) → g ≤ g' ∧ ((2 ≤ d ∨ ∃ i : Fin r, 2 ≤ e i) → g < g')) := by sorry

end OMA.S_mo_314176
