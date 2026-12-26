import Mathlib

/- Why a conservative exact realization need not be faithful on the whole derived category. An exact functor of abelian categories detecting zero objects is faithful, which is the statement on the heart. Over rational polynomials there is nevertheless a nonzero morphism in the derived category, from a module in degree zero to the shift of a module, which every cohomology functor kills. This is the Ext phenomenon separating Chow motives, which do not lie in the heart, from their realizations. No category of motives is constructed and no motivic conjecture is proved. -/
namespace OMA.S_mo_418148

open CategoryTheory Limits

theorem main :
    (∀ (A B : Type 1) [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B]
      (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F],
      (∀ X : A, IsZero (F.obj X) → IsZero X) → F.Faithful) ∧
    (letI := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
     ∃ (M N : ModuleCat.{0} (Polynomial ℚ))
       (f : (DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).obj M ⟶
         ((DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).obj N)⟦(1 : ℤ)⟧),
       f ≠ 0 ∧ ∀ n : ℤ,
         (DerivedCategory.homologyFunctor (ModuleCat.{0} (Polynomial ℚ)) n).map f = 0) := by
  sorry

end OMA.S_mo_418148
