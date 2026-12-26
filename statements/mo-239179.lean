import Mathlib

/-!
# The Multiplicative Formal Group Law over `ℤ_p` and `[p](x) ≡ x^p (mod p)`

Source: https://mathoverflow.net/questions/239179 (question body on the formal
group of an elliptic curve over a `p`-adically complete ring and Katz's
canonical subgroup construction).

Define the multiplicative formal group law `F(x, y) := x + y + x * y` on the
open unit ball `𝔪 := {x : ℤ_[p] | ‖x‖ < 1}` over `ℤ_[p]` (`[Fact p.Prime]`)
and its multiplication-by-`p` endomorphism `mulP(x) := (1 + x) ^ p - 1`.
This statement formalizes:
1. **Formal group axioms on `𝔪`:** `0 ∈ 𝔪`, `F` is closed on `𝔪`,
   commutative, associative, has identity `0`, and every `x ∈ 𝔪` has an
   inverse `y ∈ 𝔪` with `F(x, y) = 0`.
2. **Endomorphism `[p]`:** `mulP` maps `𝔪` into `𝔪` and satisfies
   `mulP (F(x, y)) = F (mulP x) (mulP y)` for all `x, y : ℤ_[p]`.
3. **Frobenius congruence `[p](x) ≡ x^p (mod p)`:** for every `x : ℤ_[p]`,
   `(p : ℤ_[p]) ∣ ((1 + x) ^ p - 1) - x ^ p`, equivalently
   `‖((1 + x) ^ p - 1) - x ^ p‖ ≤ ‖(p : ℤ_[p])‖`.

What is not formalized: formal groups of arbitrary elliptic curves, Hodge
height bounds for Katz's canonical subgroup, or Tate's equivalence for
`p`-divisible groups over general `p`-adically complete rings.

Credit: @yhay81
-/

namespace OMA.S_mo_239179

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)], let F : ℤ_[p] → ℤ_[p] → ℤ_[p] := fun x y ↦ x + y + x * y; let mulP : ℤ_[p] → ℤ_[p] := fun x ↦ (1 + x) ^ p - 1; (0 : ℤ_[p]) ∈ {x : ℤ_[p] | ‖x‖ < 1} ∧ (∀ x y : ℤ_[p], ‖x‖ < 1 → ‖y‖ < 1 → ‖F x y‖ < 1) ∧ (∀ x y : ℤ_[p], F x y = F y x) ∧ (∀ x y z : ℤ_[p], F (F x y) z = F x (F y z)) ∧ (∀ x : ℤ_[p], F x 0 = x) ∧ (∀ x : ℤ_[p], ‖x‖ < 1 → ∃ y : ℤ_[p], ‖y‖ < 1 ∧ F x y = 0) ∧ (∀ x y : ℤ_[p], mulP (F x y) = F (mulP x) (mulP y)) ∧ (∀ x : ℤ_[p], ‖x‖ < 1 → ‖mulP x‖ < 1) ∧ (∀ x : ℤ_[p], (p : ℤ_[p]) ∣ mulP x - x ^ p ∧ ‖mulP x - x ^ p‖ ≤ ‖(p : ℤ_[p])‖) := by sorry

end OMA.S_mo_239179
