import Mathlib

/-!
# Atiyah duality from the formalism of six functors

Source: https://mathoverflow.net/questions/273241

The question asks how to make precise a proof of Atiyah and Poincare duality for a manifold X by sheaves, in which the
Thom object of the normal bundle appears as j^! of the constant sheaf and an orientation is a trivialization of it.

The theorem isolates what is needed from the six functors of f : X ⟶ pt and proves the duality from it. D stands for sheaves on the
point and C for sheaves on X. The input is: f^* is monoidal with a left adjoint f_♯ and a right adjoint f_*,
the canonical maps of the two projection formulas are invertible, and, for the second part, f_* = f_! has a right adjoint of the form
f^* ⊗ w with w invertible, w' being the inverse. The output is: the object of cochains f_* 1 is dual to the object of chains f_♯ 1, with an
explicit evaluation; the dual of f_♯ 1 is the Thom object f_♯ w'; and a trivialization of w' gives Poincare duality.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace OMA.S_mo_273241

variable {D C : Type 1} [Category.{0} D] [MonoidalCategory D] [Category.{0} C] [MonoidalCategory C]
  (Fu : D ⥤ C) [Fu.Monoidal] {L R : C ⥤ D} (adjL : L ⊣ Fu) (adjR : Fu ⊣ R)

/-- The unit 1 ⟶ f^* f_♯ 1. -/
def un : 𝟙_ C ⟶ Fu.obj (L.obj (𝟙_ C)) := adjL.unit.app (𝟙_ C)

/-- The counit f^* f_* 1 ⟶ 1. -/
def co : Fu.obj (R.obj (𝟙_ C)) ⟶ 𝟙_ C := adjR.counit.app (𝟙_ C)

/-- The canonical map f_♯ f^* A ⟶ f_♯ 1 ⊗ A of the projection formula for the left adjoint f_♯ of f^*. -/
def projL (A : D) : L.obj (Fu.obj A) ⟶ L.obj (𝟙_ C) ⊗ A :=
  (adjL.homEquiv _ _).symm ((λ_ (Fu.obj A)).inv ≫ un Fu adjL ▷ Fu.obj A ≫ μ Fu (L.obj (𝟙_ C)) A)

/-- The canonical map f_* 1 ⊗ B ⟶ f_* f^* B of the projection formula for the right adjoint f_* of f^*. -/
def projR (B : D) : R.obj (𝟙_ C) ⊗ B ⟶ R.obj (Fu.obj B) :=
  adjR.homEquiv _ _ (δ Fu (R.obj (𝟙_ C)) B ≫ co Fu adjR ▷ Fu.obj B ≫ (λ_ (Fu.obj B)).hom)

/-- The evaluation of cochains on chains before the projection formula: f_♯ f^* f_* 1 ⟶ f_♯ 1 = f_♯ f^* 1 ⟶ 1. -/
def preEval : L.obj (Fu.obj (R.obj (𝟙_ C))) ⟶ 𝟙_ D :=
  (adjL.homEquiv _ _).symm (co Fu adjR ≫ ε Fu)

theorem main : ∀ (D C : Type 1) [Category.{0} D] [MonoidalCategory D] [Category.{0} C] [MonoidalCategory C]
    -- f^* is monoidal and has a left adjoint f_♯ and a right adjoint f_*, both with the projection formula
    (Fu : D ⥤ C) [Fu.Monoidal] (L R : C ⥤ D) (adjL : L ⊣ Fu) (adjR : Fu ⊣ R),
    (∀ A, IsIso (projL Fu adjL A)) → (∀ B, IsIso (projR Fu adjR B)) →
    -- cochains f_* 1 are dual to chains f_♯ 1, with the evaluation given by the adjunctions
    (∃ E : ExactPairing (R.obj (𝟙_ C)) (L.obj (𝟙_ C)),
      projL Fu adjL (R.obj (𝟙_ C)) ≫ E.evaluation' = preEval Fu adjL adjR) ∧
    -- f_* = f_! has a right adjoint f^! = f^* ⊗ w with w invertible, with inverse w'
    ∀ (Sh : D ⥤ C) (adjS : R ⊣ Sh) (w w' : C) [ExactPairing w w'] [IsIso (η_ w w')] [IsIso (ε_ w w')],
      Nonempty (Sh ≅ Fu ⋙ tensorRight w) →
      -- the two pushforwards agree up to the twist by w
      Nonempty (L ≅ tensorRight w ⋙ R) ∧
      -- Atiyah duality: the dual of f_♯ 1 is the Thom object f_♯ w'
      Nonempty (R.obj (𝟙_ C) ≅ L.obj w') ∧ Nonempty (ExactPairing (L.obj w') (L.obj (𝟙_ C))) ∧
      -- Poincare duality: an orientation, that is, a trivialization of w', identifies cohomology with shifted homology
      ∀ S : D, Nonempty (w' ≅ Fu.obj S) → ∀ B : D, Nonempty (R.obj (Fu.obj B) ≅ (L.obj (𝟙_ C) ⊗ S) ⊗ B) := by
  sorry

end OMA.S_mo_273241
