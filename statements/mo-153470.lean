import Mathlib

/-!
# Existence of dg enhancements of subcategories of derived categories, and their uniqueness on projectives

Source: https://mathoverflow.net/questions/153470

The post asks (i) whether D^b(mod A), for a finite dimensional algebra A of finite global dimension, has a (unique) dg
enhancement, and (ii) whether admissible subcategories of D^b(X), for X smooth projective, have (unique) enhancements.

1. Existence, for both questions. Let 𝒜 be a k-linear abelian category with enough injectives. Every full subcategory P of
   the bounded below derived category of 𝒜 that is closed under isomorphisms has an enhancement, by K-injective complexes.
   If P is a triangulated subcategory, the enhancement is pretriangulated. This applies to D^b(mod A) in the derived category of all
   A-modules, to D^b(X) in the derived category of quasi-coherent sheaves, and to every admissible subcategory of these.
2. Uniqueness on a set S of objects without graded morphisms of nonzero degree: the full dg subcategories of any two
   enhancements on the objects in S are connected by a chain of quasi-equivalences.
3. In particular, any two enhancements of a full subcategory of the derived category of 𝒜, for instance of D^b(mod A), agree
   up to quasi-equivalence on the projective objects of 𝒜 that it contains.

The passage from the projectives, which generate D^b(mod A) for finite global dimension, to uniqueness of the enhancement of
the whole category is not part of the statement, and neither is uniqueness in question (ii).
-/

open CategoryTheory

namespace OMA.S_mo_153470

universe w u v u' v' u'' v''

/-- A dg category over k. Composition is written in the order of the arrows. -/
structure DGCat (k : Type w) [CommRing k] where
  Obj : Type u
  Hom : Obj → Obj → ℤ → Type v
  [grp : ∀ X Y n, AddCommGroup (Hom X Y n)]
  [mod : ∀ X Y n, Module k (Hom X Y n)]
  /-- the differential, zero unless m = n + 1 -/
  d : ∀ {X Y : Obj} (n m : ℤ), Hom X Y n →ₗ[k] Hom X Y m
  comp : ∀ {X Y Z : Obj} {a b c : ℤ} (_ : a + b = c), Hom X Y a →ₗ[k] Hom Y Z b →ₗ[k] Hom X Z c
  id : ∀ X, Hom X X 0
  d_shape : ∀ {X Y : Obj} (n m : ℤ) (f : Hom X Y n), n + 1 ≠ m → d n m f = 0
  d_d : ∀ {X Y : Obj} (n m p : ℤ) (f : Hom X Y n), d m p (d n m f) = 0
  assoc : ∀ {X Y Z T : Obj} {a b c ab bc abc : ℤ} (h₁ : a + b = ab) (h₂ : b + c = bc) (h₃ : ab + c = abc) (h₄ : a + bc = abc)
    (f : Hom X Y a) (g : Hom Y Z b) (e : Hom Z T c), comp h₃ (comp h₁ f g) e = comp h₄ f (comp h₂ g e)
  id_comp : ∀ {X Y : Obj} {n : ℤ} (f : Hom X Y n), comp (zero_add n) (id X) f = f
  comp_id : ∀ {X Y : Obj} {n : ℤ} (f : Hom X Y n), comp (add_zero n) f (id Y) = f
  leibniz : ∀ {X Y Z : Obj} {a b c : ℤ} (h : a + b = c) (h₁ : a + (b + 1) = c + 1) (h₂ : a + 1 + b = c + 1)
    (f : Hom X Y a) (g : Hom Y Z b),
    d c (c + 1) (comp h f g) = comp h₁ f (d b (b + 1) g) + b.negOnePow • comp h₂ (d a (a + 1) f) g

variable {k : Type w} [CommRing k]

instance (B : DGCat.{w, u, v} k) (X Y : B.Obj) (n : ℤ) : AddCommGroup (B.Hom X Y n) := B.grp X Y n
instance (B : DGCat.{w, u, v} k) (X Y : B.Obj) (n : ℤ) : Module k (B.Hom X Y n) := B.mod X Y n

/-- The closed morphisms of degree n. -/
def DGCat.cocycles (B : DGCat.{w, u, v} k) (X Y : B.Obj) (n : ℤ) : Submodule k (B.Hom X Y n) := LinearMap.ker (B.d n (n + 1))

/-- A morphism of degree n is a boundary. -/
def DGCat.IsBoundary (B : DGCat.{w, u, v} k) {X Y : B.Obj} {n : ℤ} (z : B.Hom X Y n) : Prop := ∃ w, B.d (n - 1) n w = z

/-- Two objects are isomorphic in the homotopy category. -/
def DGCat.HEquiv (B : DGCat.{w, u, v} k) (X Y : B.Obj) : Prop :=
  ∃ (f : B.Hom X Y 0) (g : B.Hom Y X 0), f ∈ B.cocycles X Y 0 ∧ g ∈ B.cocycles Y X 0 ∧
    B.IsBoundary (B.comp (add_zero 0) f g - B.id X) ∧ B.IsBoundary (B.comp (add_zero 0) g f - B.id Y)

/-- The full dg subcategory on a class of objects. -/
abbrev DGCat.full (B : DGCat.{w, u, v} k) (S : B.Obj → Prop) : DGCat.{w, u, v} k where
  Obj := {X // S X}
  Hom X Y n := B.Hom X.1 Y.1 n
  d := B.d
  comp := B.comp
  id X := B.id X.1
  d_shape := B.d_shape
  d_d := B.d_d
  assoc := B.assoc
  id_comp := B.id_comp
  comp_id := B.comp_id
  leibniz := B.leibniz

/-- Shifts of objects, and cones of closed morphisms of degree 0, exist in the dg category. -/
def DGCat.IsPretriangulated (B : DGCat.{w, u, v} k) : Prop :=
  (∀ (X : B.Obj) (n : ℤ), ∃ (Y : B.Obj) (f : B.Hom X Y n) (g : B.Hom Y X (-n)), f ∈ B.cocycles X Y n ∧ g ∈ B.cocycles Y X (-n) ∧
    B.comp (add_neg_cancel n) f g = B.id X ∧ B.comp (neg_add_cancel n) g f = B.id Y) ∧
  ∀ (X Y : B.Obj) (f : B.Hom X Y 0), f ∈ B.cocycles X Y 0 →
    ∃ (C : B.Obj) (i : B.Hom X C (-1)) (j : B.Hom Y C 0) (p : B.Hom C X 1) (q : B.Hom C Y 0),
      j ∈ B.cocycles Y C 0 ∧ p ∈ B.cocycles C X 1 ∧ B.d (-1) 0 i = B.comp (add_zero 0) f j ∧
      B.comp (neg_add_cancel 1) i p = B.id X ∧ B.comp (add_zero 0) j q = B.id Y ∧
      B.comp (add_zero (-1)) i q = 0 ∧ B.comp (zero_add 1) j p = 0 ∧
      B.comp (add_neg_cancel 1) p i + B.comp (add_zero 0) q j = B.id C

/-- A dg functor. -/
structure DGFunctor (B : DGCat.{w, u, v} k) (C : DGCat.{w, u', v'} k) where
  obj : B.Obj → C.Obj
  map : ∀ {X Y : B.Obj} (n : ℤ), B.Hom X Y n →ₗ[k] C.Hom (obj X) (obj Y) n
  map_d : ∀ {X Y : B.Obj} (n m : ℤ) (f : B.Hom X Y n), map m (B.d n m f) = C.d n m (map n f)
  map_id : ∀ X : B.Obj, map 0 (B.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : B.Obj} {a b c : ℤ} (h : a + b = c) (f : B.Hom X Y a) (g : B.Hom Y Z b),
    map c (B.comp h f g) = C.comp h (map a f) (map b g)

/-- A dg functor is a quasi-equivalence: it is bijective on the cohomology of the complexes of morphisms (injective, then
surjective), and essentially surjective on homotopy categories. -/
def DGFunctor.IsQuasiEquivalence {B : DGCat.{w, u, v} k} {C : DGCat.{w, u', v'} k} (F : DGFunctor B C) : Prop :=
  (∀ (X Y : B.Obj) (n : ℤ), ∀ z ∈ B.cocycles X Y n, C.IsBoundary (F.map n z) → B.IsBoundary z) ∧
  (∀ (X Y : B.Obj) (n : ℤ), ∀ z ∈ C.cocycles (F.obj X) (F.obj Y) n, ∃ y ∈ B.cocycles X Y n, C.IsBoundary (F.map n y - z)) ∧
  ∀ Y : C.Obj, ∃ X : B.Obj, C.HEquiv (F.obj X) Y

/-- An enhancement of the full subcategory of T on the objects satisfying P: a dg category B with an identification of its
graded homotopy category with that subcategory, with morphisms of all degrees X ⟶ Y⟦n⟧. -/
structure Enhancement (k : Type w) [CommRing k] {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T] [HasShift T ℤ]
    (P : ObjectProperty T) where
  B : DGCat.{w, u', v'} k
  obj : B.Obj → T
  prop : ∀ X, P (obj X)
  map : ∀ (X Y : B.Obj) (n : ℤ), B.cocycles X Y n →ₗ[k] (obj X ⟶ (obj Y)⟦n⟧)
  map_surjective : ∀ X Y n, Function.Surjective (map X Y n)
  map_eq_zero_iff : ∀ X Y n z, map X Y n z = 0 ↔ B.IsBoundary z.1
  map_id : ∀ (X : B.Obj) (h : B.id X ∈ B.cocycles X X 0), map X X 0 ⟨B.id X, h⟩ = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (obj X))
  map_comp : ∀ {X Y Z : B.Obj} {a b c : ℤ} (h : a + b = c) (f : B.cocycles X Y a) (g : B.cocycles Y Z b)
    (hfg : B.comp h f.1 g.1 ∈ B.cocycles X Z c),
    map X Z c ⟨B.comp h f.1 g.1, hfg⟩ = ShiftedHom.comp (map X Y a f) (map Y Z b g) ((add_comm b a).trans h)
  essSurj : ∀ Y, P Y → ∃ X, Nonempty (obj X ≅ Y)

section
variable {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T] [HasShift T ℤ] {P : ObjectProperty T}

/-- The full dg subcategories of two enhancements on the objects in S are connected by a chain of quasi-equivalences. -/
def AgreeOn (E₁ : Enhancement.{w, u, v, u', v'} k P) (E₂ : Enhancement.{w, u, v, u'', v''} k P) (S : ObjectProperty T) : Prop :=
  ∃ (C₁ : DGCat.{w, u', v'} k) (G : DGCat.{w, u, v} k) (C₂ : DGCat.{w, u'', v''} k)
    (F₁ : DGFunctor C₁ (E₁.B.full fun X => S (E₁.obj X))) (G₁ : DGFunctor C₁ G)
    (G₂ : DGFunctor C₂ G) (F₂ : DGFunctor C₂ (E₂.B.full fun X => S (E₂.obj X))),
    F₁.IsQuasiEquivalence ∧ G₁.IsQuasiEquivalence ∧ G₂.IsQuasiEquivalence ∧ F₂.IsQuasiEquivalence
end

/-- The objects of the derived category that are isomorphic to a projective object placed in degree 0. -/
def IsProj (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{v'} 𝒜] : ObjectProperty (DerivedCategory 𝒜) :=
  fun X => ∃ A : 𝒜, Projective A ∧ Nonempty (X ≅ (DerivedCategory.singleFunctor 𝒜 0).obj A)

theorem main :
    (∀ (k : Type w) [CommRing k] (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [Linear k 𝒜] [EnoughInjectives 𝒜]
      [HasDerivedCategory.{v'} 𝒜] (P : ObjectProperty (DerivedCategory 𝒜)) [P.IsClosedUnderIsomorphisms],
      P ≤ DerivedCategory.TStructure.t.plus →
      ∃ E : Enhancement.{w, max u v, v', max u v, v} k P, P.IsTriangulated → E.B.IsPretriangulated) ∧
    (∀ (k : Type w) [CommRing k] (T : Type u) [Category.{v} T] [Preadditive T] [Linear k T] [HasShift T ℤ]
      [∀ n : ℤ, (shiftFunctor T n).Additive] [∀ n : ℤ, (shiftFunctor T n).Linear k] (P S : ObjectProperty T)
      [S.IsClosedUnderIsomorphisms] (E₁ : Enhancement.{w, u, v, u', v'} k P) (E₂ : Enhancement.{w, u, v, u'', v''} k P), S ≤ P →
      (∀ (X Y : T) (n : ℤ), S X → S Y → n ≠ 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0) → AgreeOn E₁ E₂ S) ∧
    (∀ (k : Type w) [CommRing k] (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [Linear k 𝒜] [HasDerivedCategory.{v'} 𝒜]
      (P : ObjectProperty (DerivedCategory 𝒜)) [P.IsClosedUnderIsomorphisms]
      (E₁ : Enhancement.{w, max u v, v', u', v''} k P) (E₂ : Enhancement.{w, max u v, v', u'', v''} k P),
      AgreeOn E₁ E₂ (P ⊓ IsProj 𝒜)) := by
  sorry

end OMA.S_mo_153470
