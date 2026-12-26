import Mathlib

/-!
# Condensed sets as functors on commutative unital C*-algebras

Source: https://mathoverflow.net/questions/443059

By Gelfand duality a condensed set (a sheaf on compact Hausdorff spaces) is a covariant functor X from commutative unital C*-algebras to sets.
The post asks how the sheaf condition reads on this side (Questions 0 and 1): is it enough to ask that X preserves finite products and that for every
monomorphism A -> B, with i0, i1 the two canonical maps from B to the pushout of B with itself over A, the set X(A) is in bijection with
the elements x of X(B) such that X(i0)(x) = X(i1)(x)?

The theorem says yes. It contains:
1. Gelfand duality: S ↦ C(S, ℂ) is an equivalence from the opposite of compact Hausdorff spaces to commutative unital C*-algebras.
2. A morphism of commutative unital C*-algebras is a monomorphism if and only if it is injective, and all pushouts exist.
3. Question 1: S ↦ X(C(S, ℂ)) is a sheaf for the coherent topology if and only if X preserves finite products and satisfies the gluing axiom of the post.
4. Hence the category of condensed sets is equivalent to the category of functors on commutative unital C*-algebras with these two properties.

The relative tensor product of the post is expressed by its universal property, as a pushout square in the category of commutative unital C*-algebras.
The noncommutative version (Question 2 of the post) is not part of the statement.
-/

open CategoryTheory Limits Opposite

namespace OMA.S_mo_443059

universe w u

/-- Commutative unital complex C*-algebras. -/
structure CommCStar : Type (u + 1) where
  carrier : Type u
  [str : CommCStarAlgebra carrier]

instance (A : CommCStar.{u}) : CommCStarAlgebra A.carrier := A.str

/-- Morphisms are unital star homomorphisms. -/
instance : Category.{u} CommCStar.{u} where
  Hom A B := A.carrier →⋆ₐ[ℂ] B.carrier
  id A := StarAlgHom.id ℂ A.carrier
  comp f g := StarAlgHom.comp g f

/-- The functor S ↦ C(S, ℂ). -/
noncomputable def functions : CompHaus.{u}ᵒᵖ ⥤ CommCStar.{u} where
  obj S := ⟨C(S.unop, ℂ)⟩
  map f := ContinuousMap.compStarAlgHom' ℂ ℂ f.unop.hom.hom

/-- The gluing axiom of the post: for a monomorphism f : A -> B and a pushout square with legs i₀, i₁ : B -> P (so P is the tensor product of B with
itself over A), restriction along f is a bijection from X(A) to the elements of X(B) equalized by X(i₀) and X(i₁). -/
def Gluing (X : CommCStar.{u} ⥤ Type w) : Prop :=
  ∀ (A B P : CommCStar.{u}) (f : A ⟶ B) (i₀ i₁ : B ⟶ P), Mono f → IsPushout f f i₀ i₁ →
    Set.BijOn (X.map f) Set.univ {x | X.map i₀ x = X.map i₁ x}

/-- Functors on commutative unital C*-algebras which preserve finite products and satisfy the gluing axiom. -/
def IsCondensed : ObjectProperty (CommCStar.{u} ⥤ Type w) := fun X => PreservesFiniteProducts X ∧ Gluing X

theorem main :
    functions.{u}.IsEquivalence ∧
    (∀ (A B : CommCStar.{u}) (f : A ⟶ B), Mono f ↔ Function.Injective (show A.carrier →⋆ₐ[ℂ] B.carrier from f)) ∧
    HasPushouts CommCStar.{u} ∧
    (∀ X : CommCStar.{u} ⥤ Type w, Presheaf.IsSheaf (coherentTopology CompHaus.{u}) (functions ⋙ X) ↔ PreservesFiniteProducts X ∧ Gluing X) ∧
    ∃ e : CondensedSet.{u} ≌ IsCondensed.{u + 1, u}.FullSubcategory,
      ∀ Y : CondensedSet.{u}, Nonempty (functions ⋙ (e.functor.obj Y).obj ≅ Y.obj) := by
  sorry

end OMA.S_mo_443059
