import Mathlib

/- Algebraic obstruction to parameterizing Gal(Qbar/Q)-conjugates of CM elliptic curves
   solely by an abelian group such as the idele class group of Q. For a finite abelian
   class group C with complex conjugation acting by inversion, the semidirect product
   C rtimes Z/2Z is non-abelian whenever C has an element of order greater than 2
   (modeled here by Z/3Z, corresponding to Cl(Q(sqrt(-23))) of order 3, giving S_3).
   Consequently no abelian group can surject onto it. Also verifies that inversion
   on Z/3Z swaps the two non-principal elements and fixes the identity.
   Scope caveat: this formalizes the finite group-theoretic semidirect-product and
   non-abelianity obstruction; it does not formalize elliptic curves over C,
   lattices, or global class field theory. -/
namespace OMA.S_mo_261730

def dihMul (p q : ZMod 3 × ZMod 2) : ZMod 3 × ZMod 2 :=
  (p.1 + (if p.2 = 0 then q.1 else -q.1), p.2 + q.2)

theorem main : ∀ (A : Type) [CommGroup A] (φ : A → ZMod 3 × ZMod 2),
    (∀ a b, φ (a * b) = dihMul (φ a) (φ b)) →
    ¬ Function.Surjective φ ∧
    (∃ x y : ZMod 3 × ZMod 2, dihMul x y ≠ dihMul y x) ∧
    (∀ c : ZMod 3, c ≠ 0 → -c ≠ c) ∧
    dihMul (0, 1) (1, 0) = (2, 1) := by
  sorry

end OMA.S_mo_261730
