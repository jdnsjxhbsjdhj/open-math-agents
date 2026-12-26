import Mathlib

/-!
# Derived categories do not glue, even on affine schemes

Source: https://mathoverflow.net/questions/407069

The post asks which points of Grothendieck duality become easier with stable infinity-categories, starting from the
statement that the main difficulty is that triangulated categories do not glue well, while the infinity-categorical
X -> D_qc(X) is a sheaf. This file proves the precise form of that difficulty in the smallest possible case.

Let R be a Noetherian domain and let f, g be coprime nonunits, so that Spec R is covered by the two proper open sets
D(f) and D(g). For example R = Z, f = 2, g = 3.

1. Modules glue: a morphism of R-modules which becomes zero over D(f) and over D(g) is zero.
2. Derived categories do not: there are R-modules M, N and a nonzero morphism M -> N[1] in D(R) which becomes zero in
   D(R_f) and in D(R_g). So morphisms in the triangulated categories D(U) do not form a sheaf, not even a separated
   presheaf, and a morphism (for instance a trace map or a base change map in duality) can not be defined or checked
   on an open cover.

The class is the extension 0 -> R -> R_f x R_g -> R_f + R_g -> 0 inside the fraction field: the Cech complex which computes
the infinity-categorical limit. It is the homotopy between two trivialisations over D(fg), forgotten by the triangulated
category, that produces it.
-/

open CategoryTheory

universe w₁ w₂ w₃ u

namespace OMA.S_mo_407069

/-- Restriction of modules from Spec R to the basic open set D(f), as an exact functor from R-modules to R_f-modules. -/
noncomputable abbrev res {R : Type u} [CommRing R] (f : R) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} (Localization (Submonoid.powers f)) :=
  ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers f)

theorem main :
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (f g : R), IsCoprime f g →
      (∀ (M N : ModuleCat.{u} R) (φ : M ⟶ N), (res f).map φ = 0 → (res g).map φ = 0 → φ = 0) ∧
      (¬ IsUnit f → ¬ IsUnit g →
        ∀ [HasDerivedCategory.{w₁} (ModuleCat.{u} R)]
          [HasDerivedCategory.{w₂} (ModuleCat.{u} (Localization (Submonoid.powers f)))]
          [HasDerivedCategory.{w₃} (ModuleCat.{u} (Localization (Submonoid.powers g)))],
        ∃ (M N : ModuleCat.{u} R)
          (φ : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M ⟶
            ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦(1 : ℤ)⟧),
          φ ≠ 0 ∧ (res f).mapDerivedCategory.map φ = 0 ∧ (res g).mapDerivedCategory.map φ = 0) := by
  sorry

end OMA.S_mo_407069
