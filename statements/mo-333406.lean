import Mathlib

/-!
# Rank-Zero Mordell–Weil Groups: Torsion and Finiteness Equivalence

Source: https://mathoverflow.net/questions/333406 (question body and comments
asking whether every global field `K` admits an abelian variety `A` with
rank-`0` Mordell–Weil group `A(K)`).

For any finitely generated abelian group `A` (modeling `A(K)` via the
Mordell–Weil / Lang–Néron theorem):
1. `A` is finite if and only if every element of `A` is torsion
   (`∀ P : A, ∃ n : ℕ, 0 < n ∧ n • P = 0`).
2. Closure under products and quotients: if `A₁` and `A₂` are finite, so is
   `A₁ × A₂`; if `f : A →+ B` is surjective and `A` is finite, so is `B`.
3. Triviality of homomorphisms to torsion-free groups: if `A` is finite, then
   every `φ : A →+ ℤ` is `0` (hence `Hom(A, ℤ) = 0`, matching `rank = 0`).

What is not formalized: the Mordell–Weil theorem, the Mazur–Rubin theorem for
number fields, or constructing rank-`0` isotrivial abelian varieties over
global function fields.

Credit: @yhay81
-/

namespace OMA.S_mo_333406

theorem main : (∀ (A : Type) [AddCommGroup A] [AddGroup.FG A], Finite A ↔ ∀ P : A, ∃ n : ℕ, 0 < n ∧ n • P = 0) ∧ (∀ (A₁ A₂ : Type) [AddCommGroup A₁] [AddCommGroup A₂], Finite A₁ → Finite A₂ → Finite (A₁ × A₂)) ∧ (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B), Function.Surjective f → Finite A → Finite B) ∧ (∀ (A : Type) [AddCommGroup A], Finite A → ∀ φ : A →+ ℤ, φ = 0) := by sorry

end OMA.S_mo_333406
