import Mathlib

/-!
# When is the etale topos of a fibre product the fibre product of the etale toposes?

Source: https://mathoverflow.net/questions/350310

Call f : Y -> X special if for every Z -> X the geometric morphism Et(Y x_X Z) -> Et(Y) x_{Et(X)} Et(Z) is an equivalence.
The question asks for a characterization of the special X-schemes, in particular over a Noetherian base.

An equivalence of toposes induces an equivalence of categories of points. A point of Et(Y) x_{Et(X)} Et(Z) is a point of Et(Y),
a point of Et(Z) and an isomorphism of their images in Et(X). A geometric point w of W = Y x_X Z gives the point of Et(W) whose
fibre functor sends an etale W-scheme V to the set of lifts of w to V (Scheme.pointSmallEtale in Mathlib). So if f is special,
then the following holds (ReflectsPoints f): if w, w' are geometric points of Y x_X Z and there are isomorphisms between the
fibre functors of their projections to Y and between those of their projections to Z which induce the same isomorphism of
fibre functors over X, then the fibre functors of w and w' are isomorphic.

The theorem shows how restrictive this is. If f satisfies ReflectsPoints, then every residue field extension k(y)/k(f(y)) is
algebraic; hence if f is locally of finite type (X arbitrary), then f is locally quasi-finite. So among the X-schemes locally of
finite type only the locally quasi-finite ones can be special; the affine line, or any morphism with a fibre of positive
dimension, is not. (Conversely, separated quasi-finite morphisms between qcqs schemes are, by Zariski's main theorem, open immersions
followed by finite morphisms, and these are the expected special morphisms; that direction is not formalized here.)
-/

open CategoryTheory Limits AlgebraicGeometry

namespace OMA.S_mo_350310

/-- The fibre functor on the small etale site of S of a geometric point s of S. -/
noncomputable abbrev Fib {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) : S.Etale ⥤ Type :=
  (Scheme.pointSmallEtale s).fiber

/-- The map on fibres over X induced by an isomorphism of fibre functors of two geometric points y, y' of Y: a lift t of f(y) to
an etale X-scheme U gives a lift (t, y) of y to the etale Y-scheme U x_X Y; apply the isomorphism, and project to U. -/
noncomputable def pushIso {X Y : Scheme.{0}} (f : Y ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω] {y y' : Spec (.of Ω) ⟶ Y}
    (α : Fib y ≅ Fib y') (U : X.Etale) (t : Spec (.of Ω) ⟶ U.left) (ht : t ≫ U.hom = y ≫ f) : Spec (.of Ω) ⟶ U.left :=
  (α.hom.app (Scheme.Etale.mk (pullback.snd U.hom f)) (Over.homMk (pullback.lift t y ht) (pullback.lift_snd _ _ _))).left ≫
    pullback.fst U.hom f

/-- The consequence for points of the etale toposes of Et(Y x_X Z) = Et(Y) x_{Et(X)} Et(Z) for all Z. -/
def ReflectsPoints {X Y : Scheme.{0}} (f : Y ⟶ X) : Prop :=
  ∀ (Z : Scheme.{0}) (g : Z ⟶ X) (Ω : Type) [Field Ω] [IsSepClosed Ω] (w w' : Spec (.of Ω) ⟶ pullback f g)
    (α : Fib (w ≫ pullback.fst f g) ≅ Fib (w' ≫ pullback.fst f g))
    (β : Fib (w ≫ pullback.snd f g) ≅ Fib (w' ≫ pullback.snd f g)),
    (∀ (U : X.Etale) (t : Spec (.of Ω) ⟶ U.left) (h₁ : t ≫ U.hom = (w ≫ pullback.fst f g) ≫ f)
      (h₂ : t ≫ U.hom = (w ≫ pullback.snd f g) ≫ g), pushIso f α U t h₁ = pushIso g β U t h₂) →
    Nonempty (Fib w ≅ Fib w')

theorem main :
    ∀ (X Y : Scheme.{0}) (f : Y ⟶ X), ReflectsPoints f →
      (∀ y : Y, (f.residueFieldMap y).hom.IsIntegral) ∧ (LocallyOfFiniteType f → LocallyQuasiFinite f) := by
  sorry

end OMA.S_mo_350310
