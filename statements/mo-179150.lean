import Mathlib

/- A constraint on the lowest homotopy groups of any Picard groupoid target of an extended invertible field theory. With skeletal data given by objects A = pi 0, automorphisms B = pi 1, an associator omega and a symmetric braiding beta, the self braiding q x = beta x x is a group homomorphism from A to B with 2 q = 0. So the first k invariant is a map from pi 0 mod 2 to the two torsion of pi 1. It vanishes when pi 0 is two divisible, takes only the values 1 and -1 when pi 1 is the nonzero complex numbers, and is realised nontrivially by super lines. Higher homotopy groups are not treated. -/
namespace OMA.S_mo_179150

/-- Symmetric abelian 3 cocycle: the associator and braiding of a skeletal Picard groupoid. -/
structure SymmData (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  ω : A → A → A → B
  β : A → A → B
  pentagon : ∀ x y z w, ω y z w - ω (x + y) z w + ω x (y + z) w - ω x y (z + w) + ω x y z = 0
  hexagon : ∀ x y z, ω x y z + β x (y + z) + ω y z x = β x y + ω y x z + β x z
  symm : ∀ x y, β x y + β y x = 0

theorem main : (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (P : SymmData A B),
      (∀ x y, P.β (x + y) (x + y) = P.β x x + P.β y y) ∧
      (∀ x, 2 • P.β x x = 0) ∧
      (∀ y, P.β (2 • y) (2 • y) = 0)) ∧
    (∀ (A : Type) [AddCommGroup A] (P : SymmData A (Additive ℂˣ)) (x : A),
      ((Additive.toMul (P.β x x) : ℂˣ) : ℂ) = 1 ∨ ((Additive.toMul (P.β x x) : ℂˣ) : ℂ) = -1) ∧
    (∃ P : SymmData (ZMod 2) (Additive ℂˣ), ((Additive.toMul (P.β 1 1) : ℂˣ) : ℂ) = -1) := by
  sorry

end OMA.S_mo_179150
