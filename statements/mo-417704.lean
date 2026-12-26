import Mathlib

/-!
# Square-Zero Thickenings and the Derivation–Section Correspondence

Source: https://mathoverflow.net/questions/417704 (question body on the
relative cotangent complex `L_{R/k}` and infinitesimal deformations).

For any commutative `K`-algebra `A`, consider the ring of dual numbers
`DualNumber A` (modeling the square-zero thickening `A[ε] / (ε²)`):
1. The augmentation `DualNumber.fst : DualNumber A →ₐ[K] A` is surjective and
   its kernel is square-zero (`∀ u v, u.fst = 0 → v.fst = 0 → u * v = 0`).
2. `K`-algebra sections of `π` (`s : A →ₐ[K] DualNumber A` with
   `∀ a, (s a).fst = a`) are in exact bijection with `Derivation K A A`,
   via `s ↦ (a ↦ (s a).snd)` and `D ↦ (a ↦ (a, D a))`!

What is not formalized: animated rings or the homotopy groups `π_i(L_{R/k})`
of the derived cotangent complex.

Credit: @yhay81
-/

namespace OMA.S_mo_417704

theorem main : ∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A], (∀ u v : TrivSqZeroExt A A, u.fst = 0 → v.fst = 0 → u * v = 0) ∧ Nonempty ({s : A →ₐ[K] TrivSqZeroExt A A // ∀ a : A, (s a).fst = a} ≃ Derivation K A A) := by sorry

end OMA.S_mo_417704
