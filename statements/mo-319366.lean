import Mathlib

/-!
# Unpointed schematic homotopy types: quantifying over global points is not enough

Source: https://mathoverflow.net/questions/319366

The post asks whether an unpointed schematic homotopy type over a field k should be defined as a simplicial presheaf F which is a pointed schematic homotopy type for any choice of a
point s : * -> F. The result below tests this definition on 1-truncated objects, that is, on nerves of presheaves of groupoids on affine k-schemes. For such an F and a point s,
the condition of the pointed theory says that F is connected locally for the faithfully flat topology and that the sheaf of automorphisms of s is an affine group scheme.

The definition with all global points fails for F without a global point, in both directions of what one would expect.

1. Let F be the presheaf of groupoids over the real numbers sending R to pairs (I, J) of 2 x 2 matrices over R with I^2 = J^2 = -1 and IJ = -JI, with conjugations as
morphisms (actions of the quaternions on R^2). It has no real point, so the condition for all points s : * -> F holds for no reason. However F is a reasonable unpointed type: over the complex numbers it has a point, and
F is a pointed schematic homotopy type there (it is the classifying stack of the multiplicative group). It is a nontrivial form of this stack.

2. Let F be the presheaf of sets represented by the complex numbers, as an algebra over the real numbers. It has no real point, so the condition for all points holds as well. But F is not connected and it is not a pointed schematic homotopy type
over any faithfully flat extension of the real numbers.

So the condition should be asked after a faithfully flat extension where F has a point. If F has a global point then the condition for all global points implies this local condition.

Every vector bundle over the spectrum of a field is trivial, so passing to the associated stack in 1 does not create a real point.
-/

open CategoryTheory Matrix

namespace OMA.S_mo_319366

section general
variable {k : Type} [Field k]

/-- Restriction of a presheaf of groupoids F on affine k-schemes along a map of k-algebras. -/
def res (F : CommAlgCat.{0} k ⥤ Grpd.{0, 0}) {A B : CommAlgCat.{0} k} (φ : A ⟶ B) : F.obj A ⥤ F.obj B := F.map φ

/-- Faithfully flat maps of k-algebras. -/
def IsCover {A B : CommAlgCat.{0} k} (φ : A ⟶ B) : Prop := φ.hom.toRingHom.FaithfullyFlat

/-- F is connected over A: over any A-algebra B two objects are isomorphic after a faithfully flat extension of B. -/
def LocallyConnected (F : CommAlgCat.{0} k ⥤ Grpd.{0, 0}) (A : CommAlgCat.{0} k) : Prop :=
  ∀ (B : CommAlgCat.{0} k) (_ : A ⟶ B) (x y : F.obj B), ∃ (B' : CommAlgCat.{0} k) (ψ : B ⟶ B'), IsCover ψ ∧ Nonempty ((res F ψ).obj x ⟶ (res F ψ).obj y)

/-- The group presheaf of automorphisms of the object s over A is an affine scheme over A: there is an A-algebra H and an automorphism u of s over H, such that
every automorphism of s over an A-algebra B is the image of u for a unique map of A-algebras from H to B. -/
def AffineAutomorphisms (F : CommAlgCat.{0} k ⥤ Grpd.{0, 0}) (A : CommAlgCat.{0} k) (s : F.obj A) : Prop :=
  ∃ (H : CommAlgCat.{0} k) (η : A ⟶ H) (u : (res F η).obj s ⟶ (res F η).obj s),
    ∀ (B : CommAlgCat.{0} k) (φ : A ⟶ B) (v : (res F φ).obj s ⟶ (res F φ).obj s),
      ∃! ψ : H ⟶ B, η ≫ ψ = φ ∧ ∃ e : (res F ψ).obj ((res F η).obj s) = (res F φ).obj s, (res F ψ).map u ≫ eqToHom e = eqToHom e ≫ v

/-- F with the point s over A is a pointed (1-truncated) schematic homotopy type over A. -/
def IsPointedType (F : CommAlgCat.{0} k ⥤ Grpd.{0, 0}) (A : CommAlgCat.{0} k) (s : F.obj A) : Prop :=
  LocallyConnected F A ∧ AffineAutomorphisms F A s

/-- The definition proposed in the post: the condition holds for every global point. -/
def ForAllPoints (F : CommAlgCat.{0} k ⥤ Grpd.{0, 0}) : Prop := ∀ s : F.obj (CommAlgCat.of k k), IsPointedType F _ s

/-- The local definition: the condition holds for some point over a faithfully flat extension of k. -/
def LocallyPointed (F : CommAlgCat.{0} k ⥤ Grpd.{0, 0}) : Prop :=
  ∃ (A : CommAlgCat.{0} k) (φ : CommAlgCat.of k k ⟶ A) (s : F.obj A), IsCover φ ∧ IsPointedType F A s
end general

/-- Actions of the quaternions on the free module B^2, given by the matrices of I and J. -/
structure Quat (B : Type) [CommRing B] where
  /-- the matrix of I -/
  I : Matrix (Fin 2) (Fin 2) B
  /-- the matrix of J -/
  J : Matrix (Fin 2) (Fin 2) B
  hI : I * I = -1
  hJ : J * J = -1
  hIJ : I * J = -(J * I)

/-- Isomorphisms of actions are invertible matrices commuting with the action. -/
instance (B : Type) [CommRing B] : Groupoid (Quat B) where
  Hom x y := {g : GL (Fin 2) B // g.1 * x.I = y.I * g.1 ∧ g.1 * x.J = y.J * g.1}
  id x := ⟨1, by simp, by simp⟩
  comp {x y z} f g := ⟨g.1 * f.1, by rw [Units.val_mul, mul_assoc, f.2.1, ← mul_assoc, g.2.1, mul_assoc],
    by rw [Units.val_mul, mul_assoc, f.2.2, ← mul_assoc, g.2.2, mul_assoc]⟩
  id_comp f := Subtype.ext (mul_one _)
  comp_id f := Subtype.ext (one_mul _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _).symm
  inv {x y} f := ⟨f.1⁻¹, by
    have h : (f.1⁻¹).1 * f.1.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h' : f.1.1 * (f.1⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    constructor
    · calc (f.1⁻¹).1 * y.I = (f.1⁻¹).1 * (y.I * f.1.1) * (f.1⁻¹).1 := by rw [mul_assoc, mul_assoc, h', mul_one]
        _ = x.I * (f.1⁻¹).1 := by rw [← f.2.1, ← mul_assoc, h, one_mul]
    · calc (f.1⁻¹).1 * y.J = (f.1⁻¹).1 * (y.J * f.1.1) * (f.1⁻¹).1 := by rw [mul_assoc, mul_assoc, h', mul_one]
        _ = x.J * (f.1⁻¹).1 := by rw [← f.2.2, ← mul_assoc, h, one_mul]⟩
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

/-- Extension of scalars of an action. -/
def Quat.map {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') : Quat B ⥤ Quat B' where
  obj x :=
    { I := φ.mapMatrix x.I
      J := φ.mapMatrix x.J
      hI := by rw [← map_mul, x.hI, map_neg, map_one]
      hJ := by rw [← map_mul, x.hJ, map_neg, map_one]
      hIJ := by rw [← map_mul, x.hIJ, map_neg, map_mul] }
  map {x y} f := ⟨Units.map (RingHom.mapMatrix (m := Fin 2) φ).toMonoidHom f.1,
    (map_mul φ.mapMatrix _ _).symm.trans ((congrArg φ.mapMatrix f.2.1).trans (map_mul φ.mapMatrix _ _)),
    (map_mul φ.mapMatrix _ _).symm.trans ((congrArg φ.mapMatrix f.2.2).trans (map_mul φ.mapMatrix _ _))⟩
  map_id x := Subtype.ext (map_one _)
  map_comp f g := Subtype.ext (map_mul _ _ _)

/-- The presheaf of groupoids of actions of the quaternions on free modules of rank 2. -/
def quatGerbe : CommAlgCat.{0} ℝ ⥤ Grpd.{0, 0} where
  obj B := Grpd.of (Quat B)
  map φ := Quat.map φ.hom.toRingHom
  map_id B := rfl
  map_comp f g := rfl

/-- The presheaf of sets represented by the real algebra of complex numbers. -/
noncomputable def specComplex : CommAlgCat.{0} ℝ ⥤ Grpd.{0, 0} where
  obj B := Grpd.of (Discrete (CommAlgCat.of ℝ ℂ ⟶ B))
  map φ := Discrete.functor fun f => ⟨f ≫ φ⟩
  map_id B := CategoryTheory.Functor.ext (fun f => rfl) (fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _))
  map_comp f g := CategoryTheory.Functor.ext (fun f => rfl) (fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _))

theorem main :
    (IsEmpty (quatGerbe.obj (CommAlgCat.of ℝ ℝ)) ∧ ForAllPoints quatGerbe ∧ LocallyPointed quatGerbe) ∧
    (IsEmpty (specComplex.obj (CommAlgCat.of ℝ ℝ)) ∧ ForAllPoints specComplex ∧ ¬ LocallyPointed specComplex) ∧
    (∀ (k : Type) [Field k] (F : CommAlgCat.{0} k ⥤ Grpd.{0, 0}), Nonempty (F.obj (CommAlgCat.of k k)) → ForAllPoints F → LocallyPointed F) := by
  sorry

end OMA.S_mo_319366
