import Mathlib

/-!
# Power-Bounded Elements `A°` Form a Subring of a Non-Archimedean Normed Ring

Source: https://mathoverflow.net/questions/323423 (question body recalling
uniform Tate `k`-algebras: the set of power-bounded elements `A°` is bounded).

Let `A` be a commutative normed ring (`NormedCommRing A`) whose norm is
non-Archimedean (`∀ a b : A, ‖a + b‖ ≤ max ‖a‖ ‖b‖`) and satisfies `‖(1 : A)‖ ≤ 1`.
Define the power-bounded elements:
`A° := {a : A | ∃ C : ℝ, ∀ n : ℕ, ‖a ^ n‖ ≤ C}`.
Then `A°` is a `Subring A` (closed under `0, 1, +, -, *`, using the binomial
expansion and the ultrametric bound `‖m • x‖ ≤ ‖x‖`!).

What is not formalized: Huber's theorem or Buzzard–Verberkmoes–Mihailescu
results on locality of perfectoidness for uniform complete affinoid algebras.

Credit: @yhay81
-/

namespace OMA.S_mo_323423

theorem main : ∀ (A : Type) [NormedCommRing A], (∀ a b : A, ‖a + b‖ ≤ max ‖a‖ ‖b‖) → ‖(1 : A)‖ ≤ 1 → ∃ S : Subring A, ∀ a : A, a ∈ S ↔ ∃ C : ℝ, ∀ n : ℕ, ‖a ^ n‖ ≤ C := by sorry

end OMA.S_mo_323423
