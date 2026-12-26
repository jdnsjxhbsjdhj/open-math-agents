import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Composition of morphisms of 2-algebras

Source: https://mathoverflow.net/questions/492568 (Domenico Fiorenza, CC BY-SA 4.0)
Credit: @PianothShaveck. Theo Johnson-Freyd's comments on the question
suggested looking for a failure of the balanced colimit.
Conventions: Freed, Hopkins, Lurie and Teleman, arXiv:0905.0731, §7.

The proposed composition does not exist in general. Take both outer
algebras and both intervening module objects to be the ground field.
The middle 2-algebra is B = ℂ[ℤ] with diagonal coproduct and augmentation.
Its multiplication in Morita is B ⊗ B with left B-action by the diagonal,
its unit is the trivial representation. Both actions on vector spaces
are forgetful, represented by the right regular module B. No finiteness
or separability condition is imposed in the question.

Test the balanced tensor product in Morita against ℂ. A map out of
ℂ ⊗ ℂ is a vector space V. The balancing is a right B-linear isomorphism
β of V ⊗ B. In group basis coordinates this space is V[ℤ] (finite support).
Right linearity is translation on single terms. Write P_i(v) for the i-th
coefficient of β(v[0]). The unit and associativity diagrams on v[0] say
respectively that the sum of coefficients is v and that successive
application on two legs agrees with the diagonal [i] ↦ [i] ⊗ [i].
These coefficient equations suffice by right linearity. Intertwiners are
exactly the linear maps commuting with each coefficient.

If a composite algebra N existed, its bimodules to ℂ, i.e. left modules
over the opposite ring, would represent this test category. We rule out
even an ordinary equivalence with the module category of ANY unital ring.
-/

open CategoryTheory

namespace OMA.S_mo_492568

universe u

structure Bal where
  V : ModuleCat.{u} ℂ
  beta : (ℤ →₀ V) ≃ₗ[ℂ] (ℤ →₀ V)
  regular : ∀ (i j : ℤ) (x : V),
    beta (Finsupp.single i x) (j+i) = beta (Finsupp.single 0 x) j
  counit : ∀ x : V, (∑ i ∈ (beta (Finsupp.single 0 x)).support,
    beta (Finsupp.single 0 x) i) = x
  diagonal : ∀ (i j : ℤ) (x : V),
    beta (Finsupp.single 0 (beta (Finsupp.single 0 x) i)) j =
      if i = j then beta (Finsupp.single 0 x) i else 0

noncomputable def coeff (B : Bal) (i : ℤ) : B.V →ₗ[ℂ] B.V :=
  (Finsupp.lapply i).comp (B.beta.toLinearMap.comp (Finsupp.lsingle 0))

abbrev Intertwiner (B D : Bal.{u}) :=
  {f : B.V →ₗ[ℂ] D.V // ∀ (i : ℤ) (x : B.V), f (coeff B i x) = coeff D i (f x)}

instance : Category Bal.{u} where
  Hom := Intertwiner
  id B := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun i x => by
    change g.val (f.val _) = coeff _ i (g.val (f.val x))
    rw [f.property, g.property]⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

theorem main : ∀ (R : Type u) [Ring R], ¬ Nonempty (ModuleCat.{u} R ≌ Bal.{u}) := by
  sorry

end OMA.S_mo_492568
