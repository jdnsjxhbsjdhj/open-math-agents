import Mathlib

/-!
# Positive Multiple Landing in the Identity Component of a Néron Model

Source: https://mathoverflow.net/questions/404621 (question body explaining
that since the component group `𝒩_k / 𝒩_k^0` of a Néron model is finite, every
rational point `P ∈ A(K)` has a positive multiple `n • P` extending to the
identity component `𝒜(S)`).

For any additive commutative group `N` (modeling `𝒩(S)`) and additive subgroup
`A : AddSubgroup N` (modeling `𝒜(S)`) such that the component group `N ⧸ A` is
finite (`Finite (N ⧸ A)`):
1. For the uniform positive integer `n := Nat.card (N ⧸ A)`, we have `0 < n`
   and `n • P ∈ A` for every `P : N`.
2. For every `P : N`, the order of its image in `N ⧸ A` divides `Nat.card (N ⧸ A)`,
   and under any homomorphism `ι : N →+ G`, `n • ι P ∈ A.map ι`.
3. In particular, there exists `n : ℕ` with `0 < n` such that `∀ P : N, n • P ∈ A`.

What is not formalized: the existence of Néron models over DVRs or an
elementary proof without Néron models or rigid uniformizations.

Credit: @yhay81
-/

namespace OMA.S_mo_404621

theorem main : ∀ (N : Type) [AddCommGroup N] (A : AddSubgroup N), Finite (N ⧸ A) → let n := Nat.card (N ⧸ A); 0 < n ∧ (∀ P : N, n • P ∈ A) ∧ (∀ P : N, addOrderOf (QuotientAddGroup.mk P : N ⧸ A) ∣ n) ∧ (∀ (G : Type) [AddCommGroup G] (ι : N →+ G) (P : N), n • ι P ∈ A.map ι) := by sorry

end OMA.S_mo_404621
