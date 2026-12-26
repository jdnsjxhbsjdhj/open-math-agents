import Mathlib

/- When is a symmetry invisible to the category it acts on. Algebraic model of the question about a
symplectomorphism acting trivially on a Fukaya category presented as modules over a ring A: the pullback
functor of a ring automorphism on all A modules is naturally isomorphic to the identity if and only if
the automorphism is inner. Consequences: over a commutative ring only the identity automorphism is
invisible, while two by two rational matrices have a nontrivial invisible automorphism. This does not
construct any Fukaya category or symplectomorphism, and it treats abelian module categories, not
A infinity or derived autoequivalences. -/
namespace OMA.S_mo_263604

open CategoryTheory

theorem main :
    (∀ (A : Type) [Ring A] (φ : A ≃+* A),
      Nonempty (ModuleCat.restrictScalars.{0} φ.toRingHom ≅ 𝟭 (ModuleCat.{0} A)) ↔
        ∃ u : Aˣ, ∀ a, φ a = (u : A) * a * (↑u⁻¹ : A)) ∧
    (∀ (A : Type) [CommRing A] (φ : A ≃+* A),
      Nonempty (ModuleCat.restrictScalars.{0} φ.toRingHom ≅ 𝟭 (ModuleCat.{0} A)) ↔
        ∀ a, φ a = a) ∧
    (∃ φ : Matrix (Fin 2) (Fin 2) ℚ ≃+* Matrix (Fin 2) (Fin 2) ℚ,
      (∃ x, φ x ≠ x) ∧
      Nonempty (ModuleCat.restrictScalars.{0} φ.toRingHom ≅
        𝟭 (ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℚ)))) := by
  sorry

end OMA.S_mo_263604
