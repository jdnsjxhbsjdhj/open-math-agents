import Mathlib

/-!
Source: https://mathoverflow.net/questions/450749
Credit: @Kay0k1

Do nearby cycles of a constant sheaf satisfy the projection formula
RΨ(M) = RΨ(Λ) ⊗ᴸ M for every Λ-module M?

Universal coefficient theorem behind the question. Let F and G be triangulated functors from the
derived category of Λ-modules to the derived category of an abelian category B, and let τ : F ⟶ G
be a natural transformation compatible with shifts. In the intended application B is the category
of Λ-sheaves on the geometric special fibre with continuous Galois action, F is the functor
K ↦ RΨ(Λ) ⊗ᴸ K, G is the functor K ↦ RΨ(K) on constant coefficients, and τ is the projection map.
Assume that on modules both functors commute with direct sums and have cohomology vanishing
above a uniform degree. If τ is an isomorphism on Λ, it is an isomorphism on every module M.
Consequently F(M) has no negative cohomology as soon as G(M) has none.
-/

namespace OMA.S_mo_450749

open CategoryTheory CategoryTheory.Limits DerivedCategory

theorem main :
    ∀ (Λ : Type) [CommRing Λ] (B : Type 1) [Category.{0} B] [Abelian B]
      [HasDerivedCategory.{1} (ModuleCat.{0} Λ)] [HasDerivedCategory.{1} B]
      (F G : DerivedCategory (ModuleCat.{0} Λ) ⥤ DerivedCategory B)
      [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]
      (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] (d : ℤ),
      (∀ I : Type, PreservesColimitsOfShape (Discrete I)
        (singleFunctor (ModuleCat.{0} Λ) 0 ⋙ F)) →
      (∀ I : Type, PreservesColimitsOfShape (Discrete I)
        (singleFunctor (ModuleCat.{0} Λ) 0 ⋙ G)) →
      (∀ (M : ModuleCat.{0} Λ) (q : ℤ), d < q →
        IsZero ((homologyFunctor B q).obj (F.obj ((singleFunctor _ 0).obj M)))) →
      (∀ (M : ModuleCat.{0} Λ) (q : ℤ), d < q →
        IsZero ((homologyFunctor B q).obj (G.obj ((singleFunctor _ 0).obj M)))) →
      IsIso (τ.app ((singleFunctor _ 0).obj (ModuleCat.of Λ Λ))) →
      (∀ M : ModuleCat.{0} Λ, IsIso (τ.app ((singleFunctor _ 0).obj M))) ∧
      (∀ (M : ModuleCat.{0} Λ) (q : ℤ),
        IsZero ((homologyFunctor B q).obj (G.obj ((singleFunctor _ 0).obj M))) →
        IsZero ((homologyFunctor B q).obj (F.obj ((singleFunctor _ 0).obj M)))) := by
  sorry

end OMA.S_mo_450749
