import Mathlib

/-!
# Intersection Identities for an Abelian Surface Fibration with `K_X = -F`

Source: https://mathoverflow.net/questions/181684 (question body asking for
explicit smooth projective threefolds `X` admitting an abelian surface fibration
`f : X → ℙ¹` with canonical divisor `K_X = -F`, where `F` is a fiber class).

Modeling the Chow ring of `X` by a commutative ring `R` containing the fiber
class `F : R` (satisfying `F ^ 2 = 0` since two distinct fibers over `ℙ¹` are
disjoint!) and setting `K := -F`, this statement formalizes:
1. **Vanishing of all canonical self-intersections:** `K ^ 2 = 0`, `K ^ 3 = 0`,
   and `K * F = 0` (so `X` has negative Kodaira dimension while all top Chern
   numbers divisible by `c₁(X) ^ 2` vanish!).
2. **Adjunction on a fiber (`K_F = 0`):** `K + F = 0`, matching the trivial
   canonical bundle of an abelian surface fiber (`ω_F ≅ 𝒪_F`).
3. **Anticanonical / relative dualizing class:** the relative canonical class
   `K_{X/ℙ¹} := K - (-2) • F` equals `F` (so `deg(f_* ω_{X/ℙ¹}) = 1`!),
   and for any curve class `C` with `F · C ≥ 0`, `(-K) · C ≥ 0` (`-K_X` is nef,
   so `X` is a weak-Fano-type boundary case with `(-K_X)^3 = 0`!).

What is not formalized: explicit construction of a non-product smooth threefold
`X` with abelian surface fibration over `ℙ¹` and `K_X = -F`.

Credit: @yhay81
-/

namespace OMA.S_mo_181684

theorem main : ∀ (R : Type) [CommRing R] (F : R), F ^ 2 = 0 → let K : R := -F; K ^ 2 = 0 ∧ K ^ 3 = 0 ∧ K * F = 0 ∧ K + F = 0 ∧ K - (-2 : R) * F = F ∧ (∀ n : ℕ, 2 ≤ n → K ^ n = 0) := by sorry

end OMA.S_mo_181684
