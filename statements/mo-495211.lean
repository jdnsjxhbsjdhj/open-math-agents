import Mathlib

/-!
# A functor over a base from fibrewise left adjoints

Source: https://mathoverflow.net/questions/495211

The post asks why taking left Kan extensions separately on every fibre of a fibration over the category of spaces gives a functor of total categories.
The mechanism is that the restriction functor G in the other direction is defined globally, preserves Cartesian arrows, and has a left adjoint
on every fibre (the left Kan extension). Then the fibrewise left adjoints assemble, with no further choices, to a left adjoint of G over the base.
If in addition G is an equivalence on every fibre, it is an equivalence of total categories.

The theorem is the version for ordinary categories of the relative adjoint functor theorem [Lurie, Higher Algebra, 7.3.2.6]. Here p and q are fibered
categories over B in the sense of Mathlib, and fibres are the Mathlib fibre categories.
-/

open CategoryTheory

namespace OMA.S_mo_495211

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Category.{v₁} B] {E : Type u₂} [Category.{v₂} E] {F : Type u₃} [Category.{v₃} F]

/-- The functor induced by G on the fibres over b, for G over the base. -/
def onFiber (p : E ⥤ B) (q : F ⥤ B) (G : E ⥤ F) (h : G ⋙ q = p) (b : B) : p.Fiber b ⥤ q.Fiber b :=
  Functor.Fiber.inducedFunctor (F := Functor.Fiber.fiberInclusion ⋙ G)
    (by rw [Functor.assoc, h, Functor.Fiber.fiberInclusion_comp_eq_const])

/-- G sends Cartesian arrows to Cartesian arrows. -/
def PreservesCartesian (p : E ⥤ B) (q : F ⥤ B) (G : E ⥤ F) : Prop :=
  ∀ ⦃a b : B⦄ (f : a ⟶ b) ⦃x y : E⦄ (φ : x ⟶ y), p.IsCartesian f φ → q.IsCartesian f (G.map φ)

theorem main : ∀ {B : Type u₁} [Category.{v₁} B] {E : Type u₂} [Category.{v₂} E] {F : Type u₃} [Category.{v₃} F]
    (p : E ⥤ B) (q : F ⥤ B) [p.IsFibered] [q.IsFibered] (G : E ⥤ F) (h : G ⋙ q = p), PreservesCartesian p q G →
    ((∀ b, (onFiber p q G h b).IsRightAdjoint) →
      ∃ (Φ : F ⥤ E) (adj : Φ ⊣ G) (hΦ : Φ ⋙ p = q),
        (∀ y, q.IsHomLift (𝟙 (q.obj y)) (adj.unit.app y)) ∧
        (∀ b, Nonempty (onFiber q p Φ hΦ b ⊣ onFiber p q G h b)) ∧
        ∀ (Ψ : F ⥤ E), (Ψ ⊣ G) → Nonempty (Ψ ≅ Φ)) ∧
    ((∀ b, (onFiber p q G h b).IsEquivalence) → G.IsEquivalence) := by
  sorry

end OMA.S_mo_495211
