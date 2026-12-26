import Mathlib

/-!
# Integral Poincare duality for motivic cohomology

Source: https://mathoverflow.net/questions/288943

Question (1.1) asks for a perfect pairing of abelian groups
H^i(X, Z(j)) x H^(2d-i)(X, Z(d-j)) -> Z for X regular projective (or smooth projective) over a Dedekind ring, (1.2) asks
the same with Borel--Moore homology as the second factor, and (2.1) asks whether the multiplication
Z(i) tensor Z(j) -> Z(i+j) is an isomorphism in the derived category.

The answers proved here are negative, through the known low weight groups
H^1(X, Z(1)) = units of Gamma(X, O_X), H^2(Spec R, Z(1)) = Pic(R), H^1(k, Z(1)) = units of k and
H^2(k, Z(2)) = K_2^M(k).

* Weight one, degree one: if the scheme X has a point of residue characteristic different from 2, then no abelian group B
  whatsoever has a bilinear pairing H^1(X, Z(1)) x B -> Z which is nondegenerate on the left. So (1.1) fails for i = j = 1
  in every relative dimension, for smooth X as well, and replacing the second group by Borel--Moore homology of any degree
  and weight does not help.
* Weight one, degree two: the same for the Picard group of a Dedekind domain with a nontrivial torsion ideal class.
* The multiplication map of (2.1) for X = Spec k, i = j = 1, is in the top degree 2 the quotient map from the tensor
  square of the units of k to K_2^M(k). It is not injective for k = Q, nor for any finite field with more than two elements.

The identifications of the motivic groups with units, Picard group and Milnor K-theory are quoted, not formalized.
-/

open AlgebraicGeometry TensorProduct

namespace OMA.S_mo_288943

/-- The group H^1(X, Z(1)): global units, written additively. -/
abbrev HOneOne (X : Scheme.{0}) : Type := Additive Γ(X, ⊤)ˣ

/-- The group H^2(Spec R, Z(1)) for a Dedekind domain R: the ideal class group, written additively. -/
abbrev HTwoOne (R : Type) [CommRing R] [IsDomain R] : Type := Additive (ClassGroup R)

/-- The tensor square of the units of a field: H^2 of Z(1) tensor Z(1) over Spec k. -/
abbrev UnitsSquare (k : Type) [Field k] : Type := Additive kˣ ⊗[ℤ] Additive kˣ

/-- The Steinberg relations a tensor b with a + b = 1. -/
def steinberg (k : Type) [Field k] : AddSubgroup (UnitsSquare k) :=
  AddSubgroup.closure {z | ∃ a b : kˣ, (a : k) + b = 1 ∧ z = Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b}

/-- Milnor's K_2, that is H^2(k, Z(2)). -/
abbrev MilnorK2 (k : Type) [Field k] : Type := UnitsSquare k ⧸ steinberg k

theorem main :
    (∀ (X : Scheme.{0}) (x : X), (2 : X.residueField x) ≠ 0 →
      ∀ (B : Type) [AddCommGroup B] (p : HOneOne X →ₗ[ℤ] B →ₗ[ℤ] ℤ),
        ¬ Function.Injective p ∧ ¬ p.IsPerfPair) ∧
    (∀ (R : Type) [CommRing R] [IsDedekindDomain R] (c : ClassGroup R), c ≠ 1 → IsOfFinOrder c →
      ∀ (B : Type) [AddCommGroup B] (p : HTwoOne R →ₗ[ℤ] B →ₗ[ℤ] ℤ),
        ¬ Function.Injective p ∧ ¬ p.IsPerfPair) ∧
    ¬ Function.Injective (QuotientAddGroup.mk : UnitsSquare ℚ → MilnorK2 ℚ) ∧
    (∀ (k : Type) [Field k] [Finite k], 2 < Nat.card k →
      ¬ Function.Injective (QuotientAddGroup.mk : UnitsSquare k → MilnorK2 k)) := by
  sorry

end OMA.S_mo_288943
