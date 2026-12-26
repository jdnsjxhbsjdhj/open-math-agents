import Mathlib

/-!
# Deligne Cohomology `dlog : 𝒪_X* → Ω¹_X`: Homomorphism and Horizontal Units

Source: https://mathoverflow.net/questions/458414 (question body recalling
`H²_𝒟(X, ℤ(2)) ≅ ℍ¹(X, 𝒪_X* →[dlog] Ω¹_X)` and asking for a geometric
interpretation of syntomic cohomology).

Model a commutative `K`-algebra `A` with a derivation `D : Derivation K A A`
(representing `d : 𝒪_X → Ω¹_X`). Define the logarithmic derivative
`dlog : Aˣ → A` by `dlog u := (u⁻¹ : Aˣ).val * D u.val`. Then:
1. `dlog 1 = 0`.
2. `dlog (u * v) = dlog u + dlog v` (making `dlog` a group homomorphism
   `Aˣ →+ Additive A`!).
3. `dlog (u⁻¹) = -dlog u` and `dlog (u ^ n) = n • dlog u` for all `n : ℕ`.
4. `dlog u = 0 ↔ D u.val = 0` (the kernel consists of horizontal units!).

What is not formalized: syntomic cohomology or Gajer's classifying-space
interpretation of higher Deligne cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_458414

theorem main : ∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A), let dlog : Aˣ → A := fun u ↦ u.inv * D u.val; dlog 1 = 0 ∧ (∀ u v : Aˣ, dlog (u * v) = dlog u + dlog v) ∧ (∀ u : Aˣ, dlog u⁻¹ = -dlog u) ∧ (∀ (n : ℕ) (u : Aˣ), dlog (u ^ n) = n • dlog u) ∧ (∀ u : Aˣ, dlog u = 0 ↔ D u.val = 0) := by sorry

end OMA.S_mo_458414
