import Mathlib

/-!
# Galois Fixed Subrings and Invariants under `G_K`-Equivariant Restriction

Source: https://mathoverflow.net/questions/416304 (question body on whether
`H⁰(U, 𝒪_{Y_{FF}})^{G_K} = K₀` for a connected `G_K`-stable open affinoid `U`,
recalling `B_I^{G_K} = K₀` and `Frac(B_I)^{G_K} = K₀`).

This statement formalizes three exact ring-theoretic facts for `G`-invariants:
1. **Fixed subring and fixed subfield:** for any group `G` acting by ring
   automorphisms on a commutative ring `R`, `R^G := {x : R | ∀ g : G, g • x = x}`
   is a `Subring R`; and if `F` is a field with a `G`-action by ring
   automorphisms, `F^G` is a `Subfield F`.
2. **Injective equivariant pullback:** if `ι : R →+* F` is an injective
   `G`-equivariant ring homomorphism (`∀ g x, ι (g • x) = g • ι x`), then
   `∀ x : R, x ∈ R^G ↔ ι x ∈ F^G` (hence if `K₀ ⊆ R^G` and `ι⁻¹(F^G) ⊆ K₀`,
   then `R^G = K₀`, mirroring `B_I ↪ Frac(B_I)`).
3. **Nested open restriction:** given a chain of `G`-equivariant inclusions
   `K₀ →+* R_V →+* R_U` with `R_U` admitting a `G`-equivariant inclusion into
   a field `F` satisfying `F^G = range(K₀ → F)`, we get `R_U^G = range(K₀ → R_U)`
   and `R_V^G = range(K₀ → R_V)` (all fixed rings collapse to `K₀`).

What is not formalized: the Fargues–Fontaine analytic curves `Y_{FF}, X_{FF}`,
period rings `B_I`, or Fargues–Fontaine Proposition 10.2.7.

Credit: @yhay81
-/

namespace OMA.S_mo_416304

theorem main : (∀ (G R : Type) [Group G] [CommRing R] [MulSemiringAction G R], let RG : Set R := {x | ∀ g : G, g • x = x}; (0 : R) ∈ RG ∧ (1 : R) ∈ RG ∧ (∀ x ∈ RG, ∀ y ∈ RG, x + y ∈ RG ∧ x * y ∈ RG) ∧ (∀ x ∈ RG, -x ∈ RG)) ∧ (∀ (G F : Type) [Group G] [Field F] [MulSemiringAction G F], ∀ x : F, x ≠ 0 → (∀ g : G, g • x = x) → ∀ g : G, g • x⁻¹ = x⁻¹) ∧ (∀ (G R F : Type) [Group G] [CommRing R] [CommRing F] [MulSemiringAction G R] [MulSemiringAction G F] (ι : R →+* F), Function.Injective ι → (∀ (g : G) (x : R), ι (g • x) = g • ι x) → ∀ x : R, (∀ g : G, g • x = x) ↔ (∀ g : G, g • ι x = ι x)) ∧ (∀ (G K₀ R F : Type) [Group G] [CommRing K₀] [CommRing R] [CommRing F] [MulSemiringAction G R] [MulSemiringAction G F] (α : K₀ →+* R) (ι : R →+* F), Function.Injective ι → (∀ (g : G) (c : K₀), g • α c = α c) → (∀ (g : G) (x : R), ι (g • x) = g • ι x) → (∀ y : F, (∀ g : G, g • y = y) → ∃ c : K₀, ι (α c) = y) → {x : R | ∀ g : G, g • x = x} = Set.range α) := by sorry

end OMA.S_mo_416304
