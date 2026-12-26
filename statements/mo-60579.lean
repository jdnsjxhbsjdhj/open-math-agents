import Mathlib

/-!
# A quantum product on the ordinary cohomology of a quotient Y/G

Source: https://mathoverflow.net/questions/60579

The question asks whether one can define a quantum multiplication on the ordinary cohomology of a variety X with quotient
singularities (not the orbifold quantum cohomology). `main` treats global quotients X = Y/G, with G finite, where
H^*(X) = H^*(Y)^G, on the level of the algebra of three-point invariants. A `QuantumSystem` on H with curve classes in E
consists of a nondegenerate pairing, three-point invariants <a,b,c>_β, the product they determine, a unit, and
associativity for each class β. Given a G-invariant system for Y and a map π from curve classes of Y to curve classes of X
which is constant on G-orbits, has finite fibres, and sends only 0 to 0, there is exactly one system on H^*(Y)^G with the
same unit, the pairing (1/|G|) (a,b) and the invariants <a,b,c>_β' = (1/|G|) sum of <a,b,c>_β over π β = β'. Its product is
the sum over π β = β' of the products of Y, and its degree 0 part is the ordinary product.
This is a definition through Y, for even classes. The moduli of stable maps to X is not considered.
-/

namespace OMA.S_mo_60579

open Finset

/-- Three-point invariants on `H` with curve classes in `E`, and the associated quantum product. -/
structure QuantumSystem (K H E : Type) [Field K] [AddCommGroup H] [Module K H] [AddCommMonoid E]
    [HasAntidiagonal E] where
  pairing : H →ₗ[K] H →ₗ[K] K
  inv : E → H →ₗ[K] H →ₗ[K] H →ₗ[K] K
  prod : E → H →ₗ[K] H →ₗ[K] H
  one : H
  pairing_symm : ∀ a b, pairing a b = pairing b a
  pairing_nondeg : ∀ a, (∀ b, pairing a b = 0) → a = 0
  inv_swap_left : ∀ β a b c, inv β a b c = inv β b a c
  inv_swap_right : ∀ β a b c, inv β a b c = inv β a c b
  pairing_prod : ∀ β a b c, pairing (prod β a b) c = inv β a b c
  one_prod : ∀ a, prod 0 one a = a
  one_prod_pos : ∀ β a, β ≠ 0 → prod β one a = 0
  assoc : ∀ β a b c, ∑ x ∈ antidiagonal β, prod x.2 (prod x.1 a b) c = ∑ x ∈ antidiagonal β, prod x.1 a (prod x.2 b c)

theorem main : ∀ (K H E E' G : Type) [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    [AddCommMonoid E] [HasAntidiagonal E] [AddCommMonoid E'] [HasAntidiagonal E'] [Group G] [Fintype G]
    [DistribMulAction G E] (ρ : Representation K G H) (D : QuantumSystem K H E) (π : E →+ E')
    (hfin : ∀ β' : E', {β : E | π β = β'}.Finite),
    (∀ g, ρ g D.one = D.one) → (∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b) →
    (∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c) →
    (∀ (g : G) (β : E), π (g • β) = π β) → (∀ β, π β = 0 → β = 0) →
    (∃! D' : QuantumSystem K ρ.invariants E', (D'.one : H) = D.one ∧
      (∀ a b : ρ.invariants, D'.pairing a b = (Fintype.card G : K)⁻¹ * D.pairing a b) ∧
      (∀ (β' : E') (a b c : ρ.invariants),
        D'.inv β' a b c = (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c)) ∧
    (∀ D' : QuantumSystem K ρ.invariants E',
      (∀ a b : ρ.invariants, D'.pairing a b = (Fintype.card G : K)⁻¹ * D.pairing a b) →
      (∀ (β' : E') (a b c : ρ.invariants),
        D'.inv β' a b c = (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c) →
      (∀ (β' : E') (a b : ρ.invariants), (D'.prod β' a b : H) = ∑ β ∈ (hfin β').toFinset, D.prod β a b) ∧
      ∀ a b : ρ.invariants, (D'.prod 0 a b : H) = D.prod 0 a b) := by
  sorry

end OMA.S_mo_60579
