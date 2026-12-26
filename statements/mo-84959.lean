import Mathlib

/-!
# Obstructions to a cohesive topos for Berkovich analytic geometry

Source: https://mathoverflow.net/questions/84959

The post asks for a cohesive infinity-topos, or an infinity-cohesive site, for k-analytic geometry in the style of Berkovich, built from the local contractibility
of Berkovich spaces. The theorem isolates two obstructions, already visible on connected components, and the way around the first one.
1. The Berkovich spectrum of a finite field extension K of k is a single point, hence contractible. Suppose that the zero-dimensional k-analytic spaces are
   realized in a cohesive category H, compatibly with products and disjoint unions, and that each such one-point space has one piece. Then k is
   separably closed. So over any other field no cohesive site can contain these contractible spaces with their Berkovich shape.
2. For every k a cohesive realization exists in which the pieces of the spectrum of A are its geometric points Hom(A, k^alg); when k is separably closed
   each finite extension field has exactly one piece. So 1 is sharp, and the shape has to be taken geometrically.
3. If r > 0 is not a value of the norm of k, the annulus of radius r (functions T with |T| = r) is a nonempty Berkovich space, by the Gauss norm, but it has
   no k-point. In a cohesion where pieces have points, an object with these points has no piece at all. This applies also to algebraically closed fields such as C_p, so such
   annuli must be left out of the site or the axiom that pieces have points must be given up.
-/

namespace OMA.S_mo_84959

open CategoryTheory Limits
open scoped TensorProduct

universe v u

/-- Cohesion of a category H over sets: an adjoint string shape ⊣ disc ⊣ points ⊣ codisc with disc fully faithful, whose leftmost functor (connected
components) preserves binary products. For a cohesive ∞-topos the 0-truncated objects carry such a structure, with shape the connected components of the fundamental
∞-groupoid. -/
structure Cohesion (H : Type u) [Category.{v} H] where
  shape : H ⥤ Type
  disc : Type ⥤ H
  points : H ⥤ Type
  codisc : Type ⥤ H
  adj₁ : shape ⊣ disc
  adj₂ : disc ⊣ points
  adj₃ : points ⊣ codisc
  full : disc.Full
  faithful : disc.Faithful
  shape_prod : PreservesLimitsOfShape (Discrete WalkingPair) shape

/-- Every connected piece has a point: the canonical map from the points of X to the pieces of X is surjective. -/
def Cohesion.PiecesHavePoints {H : Type u} [Category.{v} H] (C : Cohesion H) : Prop :=
  ∀ X : H, Function.Surjective (C.shape.map (C.adj₂.counit.app X))

/-- Finite dimensional k-algebras. For a complete valued field k these are the zero-dimensional k-affinoid algebras; the category of zero-dimensional
k-analytic spaces is the opposite category. -/
abbrev FinAlg (k : Type) [Field k] := ObjectProperty.FullSubcategory (fun A : CommAlgCat.{0} k => Module.Finite k A)

section
variable (k : Type) [Field k]

/-- The spectrum of A as an object of the category of zero-dimensional spaces. -/
def spec (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] : (FinAlg k)ᵒᵖ := Opposite.op ⟨CommAlgCat.of k A, ‹_›⟩

variable {k} in
/-- The map of spectra given by an algebra homomorphism. -/
def specMap {A B : Type} [CommRing A] [Algebra k A] [Module.Finite k A] [CommRing B] [Algebra k B] [Module.Finite k B] (f : A →ₐ[k] B) :
    spec k B ⟶ spec k A := Quiver.Hom.op (ObjectProperty.homMk (CommAlgCat.ofHom f))

/-- A realization of the zero-dimensional k-analytic spaces in H: a functor that takes the products and disjoint unions of spaces, that is, the tensor
products and products of algebras, to products and coproducts in H. The Yoneda embedding into sheaves on any site containing these spaces is of
this kind as soon as disjoint unions are covers. -/
structure Realization (H : Type u) [Category.{v} H] where
  j : (FinAlg k)ᵒᵖ ⥤ H
  prod : ∀ (A B : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [CommRing B] [Algebra k B] [Module.Finite k B],
    Nonempty (IsLimit (BinaryFan.mk (j.map (specMap (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)))
      (j.map (specMap (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)))))
  coprod : ∀ (A B : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [CommRing B] [Algebra k B] [Module.Finite k B],
    Nonempty (IsColimit (BinaryCofan.mk (j.map (specMap (AlgHom.fst k A B))) (j.map (specMap (AlgHom.snd k A B)))))
end

theorem main :
    (∀ (k : Type) [Field k] (H : Type u) [Category.{v} H] (C : Cohesion H) (R : Realization k H),
      (∀ (K : Type) [Field K] [Algebra k K] [Module.Finite k K], Nonempty (Unique (C.shape.obj (R.j.obj (spec k K))))) → IsSepClosed k) ∧
    (∀ (k : Type) [Field k], ∃ (C : Cohesion Type) (R : Realization k Type), C.PiecesHavePoints ∧
      (∀ (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A], Nonempty (C.shape.obj (R.j.obj (spec k A)) ≃ (A →ₐ[k] AlgebraicClosure k))) ∧
      (IsSepClosed k → ∀ (K : Type) [Field K] [Algebra k K] [Module.Finite k K], Nonempty (Unique (C.shape.obj (R.j.obj (spec k K)))))) ∧
    (∀ (k : Type) [NormedField k] [IsUltrametricDist k] (r : ℝ), 0 < r → (∀ a : k, ‖a‖ ≠ r) →
      (∃ w : AbsoluteValue (Polynomial k) ℝ, IsNonarchimedean w ∧ (∀ a, w (Polynomial.C a) = ‖a‖) ∧ w Polynomial.X = r) ∧
      ∀ (H : Type u) [Category.{v} H] (C : Cohesion H), C.PiecesHavePoints → ∀ X : H, Nonempty (C.points.obj X ≃ {a : k // ‖a‖ = r}) →
        IsEmpty (C.shape.obj X)) := by
  sorry

end OMA.S_mo_84959
