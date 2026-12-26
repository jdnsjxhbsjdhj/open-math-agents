import Mathlib

/-!
# Automatic Flatness of Rank-One Distributions and `G`-Invariant Differential Subrings

Source: https://mathoverflow.net/questions/265479 (question body noting that
on a curve, a `1`-dimensional subbundle spanned by a derivation `∂` is
automatically closed under Lie bracket, and defining a principal `G`-bundle
with flat connection as a `𝒟_X`-algebra with `G`-action by `𝒟_X`-algebra
automorphisms).

Over a commutative ring `R` and commutative `R`-algebra `A`:
1. Automatic flatness in dimension `1`: for any derivation `∂ : Derivation R A A`
   and any `a, b : A`, the commutator `[a • ∂, b • ∂]` equals
   `(a * ∂ b - b * ∂ a) • ∂` (still in the `A`-span of `∂`!).
2. Differential `G`-invariants: if a group `G` acts on `A` by `R`-algebra
   automorphisms `ρ : G →* (A ≃ₐ[R] A)` commuting with `∂` (`∀ g x, ρ g (∂ x) = ∂ (ρ g x)`),
   then the invariant subalgebra `A^G := {x | ∀ g, ρ g x = x}` is closed under `∂`
   (making `A^G` a differential subalgebra of `A`!).

What is not formalized: the category of quasi-coherent `𝒟_X`-modules on a
smooth curve or the global Picard–Vessiot Galois correspondence.

Credit: @yhay81
-/

namespace OMA.S_mo_265479

theorem main : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A), (∀ (a b x : A), (a • D) ((b • D) x) - (b • D) ((a • D) x) = ((a * D b - b * D a) • D) x) ∧ (∀ (G : Type) [Group G] (ρ : G →* (A ≃ₐ[R] A)), (∀ (g : G) (x : A), ρ g (D x) = D (ρ g x)) → let invA : Subalgebra R A := { carrier := {x | ∀ g : G, ρ g x = x}, mul_mem' := fun hx hy g ↦ by rw [map_mul, hx g, hy g], one_mem' := fun g ↦ map_one (ρ g), add_mem' := fun hx hy g ↦ by rw [map_add, hx g, hy g], zero_mem' := fun g ↦ map_zero (ρ g), algebraMap_mem' := fun r g ↦ (ρ g).commutes r }; ∀ x ∈ invA, D x ∈ invA) := by sorry

end OMA.S_mo_265479
