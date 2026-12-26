import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open AlgebraicGeometry CategoryTheory Limits Pretriangulated

namespace OMA.S_mo_195102

universe u

/-- The projective line `Proj k[x_0, x_1]` over a field `k`. -/
noncomputable abbrev ProjectiveLine (k : Type u) [Field k] : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- The standard affine opens `D_+(x_0)` and `D_+(x_1)` of `P^1_k`. -/
noncomputable def stdOpen (k : Type u) [Field k] (i : Fin 2) : (ProjectiveLine k).Opens :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X i)

/-- The regular function `x_0 / x_1` on `D_+(x_1)`. -/
noncomputable def coordRatio (k : Type u) [Field k] :
    Γ(ProjectiveLine k, stdOpen k 1) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  (ProjectiveSpectrum.Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.X (1 : Fin 2))).hom
    (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.isHomogeneous_X k (1 : Fin 2)) 1 (MvPolynomial.X (0 : Fin 2))
      ((one_smul ℕ (1 : ℕ)).symm ▸ MvPolynomial.isHomogeneous_X k (0 : Fin 2)))

/-- The structure homomorphism `k -> Gamma(P^1_k, U)` induced via `P^1_k -> Spec k`. -/
noncomputable def baseScalar (k : Type u) [Field k] (U : (ProjectiveLine k).Opens) (c : k) :
    Γ(ProjectiveLine k, U) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  (ProjectiveLine k).presheaf.map (homOfLE le_top).op
    (((Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) k)).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (MvPolynomial.homogeneousSubmodule (Fin 2) k 0))).inv.hom
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩))

/-- Predicate asserting that `Linear k (P^1_k).Modules` is the canonical `k`-linear structure. -/
def IsCanonicalLinear (k : Type u) [Field k] [Linear k (ProjectiveLine k).Modules] : Prop :=
  ∀ {M N : (ProjectiveLine k).Modules} (c : k) (f : M ⟶ N) (U : (ProjectiveLine k).Opens)
    (m : Γ(M, U)), ((c • f).app U).hom m = baseScalar k U c • (f.app U).hom m

/-- Objects of `D(O_{P^1_k})` with bounded coherent cohomology, defining `D^b(P^1_k)`. -/
def isBoundedCoherent (k : Type u) [Field k]
    [HasDerivedCategory.{u + 1} (ProjectiveLine k).Modules] :
    ObjectProperty (DerivedCategory (ProjectiveLine k).Modules) :=
  fun E =>
    (∃ a b : ℤ, E.IsGE a ∧ E.IsLE b) ∧
    ∀ n : ℤ, ((DerivedCategory.homologyFunctor _ n).obj E).IsFinitePresentation

/-- Characterization of `(O_{P^1_k}(1), x_0 : O_{P^1_k} -> O_{P^1_k}(1))` on the standard cover. -/
def IsSerreTwistOneX0 (k : Type u) [Field k]
    (O1 : (ProjectiveLine k).Modules)
    (x0 : (SheafOfModules.unit (ProjectiveLine k).ringCatSheaf : (ProjectiveLine k).Modules) ⟶
      O1) : Prop :=
  let O0 : (ProjectiveLine k).Modules := SheafOfModules.unit (ProjectiveLine k).ringCatSheaf
  let r0 := Scheme.Modules.restrictFunctor (stdOpen k 0).ι
  let r1 := Scheme.Modules.restrictFunctor (stdOpen k 1).ι
  ∃ (e0 : r0.obj O1 ≅ r0.obj O0) (e1 : r1.obj O1 ≅ r1.obj O0),
    r0.map x0 ≫ e0.hom = 𝟙 (r0.obj O0) ∧
    ∀ (W : (stdOpen k 1).toScheme.Opens) (a : Γ(r1.obj O0, W)),
      ((r1.map x0 ≫ e1.hom).app W).hom a =
        ((stdOpen k 1).toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
          ((stdOpen k 1).topIso.inv.hom (coordRatio k))) • a

/-- The full subcategory predicate on three chosen objects `{A, B, C}`. -/
def tripleObjects {T : Type (u + 1)} [Category.{u + 1} T] (A B C : T) : ObjectProperty T :=
  fun X => X = A ∨ X = B ∨ X = C

/-- A `k`-linear differential graded category. -/
structure DGCategory (k : Type u) [Field k] where
  Obj : Type (u + 1)
  hom : Obj → Obj → CochainComplex (ModuleCat.{u} k) ℤ
  id : ∀ X : Obj, (hom X X).X 0
  d_id : ∀ X : Obj, ((hom X X).d 0 1).hom (id X) = 0
  comp : ∀ {X Y Z : Obj} {p q pq : ℤ}, p + q = pq →
    (hom Y Z).X p →ₗ[k] (hom X Y).X q →ₗ[k] (hom X Z).X pq
  id_comp : ∀ {X Y : Obj} {q : ℤ} (h : 0 + q = q) (f : (hom X Y).X q),
    comp h (id Y) f = f
  comp_id : ∀ {X Y : Obj} {p : ℤ} (h : p + 0 = p) (g : (hom X Y).X p),
    comp h g (id X) = g
  comp_assoc : ∀ {W X Y Z : Obj} {p q r pq qr pqr : ℤ}
    (hpq : p + q = pq) (hqr : q + r = qr) (h1 : p + qr = pqr) (h2 : pq + r = pqr)
    (h : (hom Y Z).X p) (g : (hom X Y).X q) (f : (hom W X).X r),
    comp h1 h (comp hqr g f) = comp h2 (comp hpq h g) f
  d_comp : ∀ {X Y Z : Obj} {p q pq p1 q1 pq1 : ℤ}
    (hpq : p + q = pq) (_ : p + 1 = p1) (_ : q + 1 = q1) (_ : pq + 1 = pq1)
    (hp1q : p1 + q = pq1) (hpq1' : p + q1 = pq1)
    (g : (hom Y Z).X p) (f : (hom X Y).X q),
    ((hom X Z).d pq pq1).hom (comp hpq g f) =
      comp hp1q (((hom Y Z).d p p1).hom g) f +
        p.negOnePow • comp hpq1' g (((hom X Y).d q q1).hom f)

/-- Degree-zero cocycles `Z^0(hom_A(X, Y))` in a dg-category. -/
def cocycle0 {k : Type u} [Field k] (A : DGCategory.{u} k) (X Y : A.Obj) :
    Submodule k ((A.hom X Y).X 0) :=
  LinearMap.ker ((A.hom X Y).d 0 1).hom

/-- Degree-zero coboundaries `B^0(hom_A(X, Y))` in a dg-category. -/
def coboundary0 {k : Type u} [Field k] (A : DGCategory.{u} k) (X Y : A.Obj) :
    Submodule k ((A.hom X Y).X 0) :=
  LinearMap.range ((A.hom X Y).d (-1) 0).hom

/-- A `k`-linear dg-functor between `k`-linear dg-categories. -/
structure DGFunctor {k : Type u} [Field k] (A B : DGCategory.{u} k) where
  obj : A.Obj → B.Obj
  map : ∀ X Y : A.Obj, A.hom X Y ⟶ B.hom (obj X) (obj Y)
  map_id : ∀ X : A.Obj, ((map X X).f 0).hom (A.id X) = B.id (obj X)
  map_comp : ∀ {X Y Z : A.Obj} {p q pq : ℤ} (h : p + q = pq)
    (g : (A.hom Y Z).X p) (f : (A.hom X Y).X q),
    ((map X Z).f pq).hom (A.comp h g f) =
      B.comp h (((map Y Z).f p).hom g) (((map X Y).f q).hom f)

/-- A pretriangulated `k`-linear dg-enhancement `H^0(A) ≃ T` of a `k`-linear triangulated
category `T`. -/
structure DGEnhancement (k : Type u) [Field k] (T : Type (u + 1)) [Category.{u + 1} T]
    [Preadditive T] [Linear k T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] where
  dg : DGCategory.{u} k
  zeroObj : dg.Obj
  hom_zero_subsingleton : ∀ (X : dg.Obj) (p : ℤ),
    Subsingleton ((dg.hom zeroObj X).X p) ∧ Subsingleton ((dg.hom X zeroObj).X p)
  shiftObj : dg.Obj → ℤ → dg.Obj
  shiftTo : ∀ (X : dg.Obj) (n : ℤ), (dg.hom X (shiftObj X n)).X (-n)
  shiftFrom : ∀ (X : dg.Obj) (n : ℤ), (dg.hom (shiftObj X n) X).X n
  d_shiftTo : ∀ (X : dg.Obj) (n : ℤ),
    ((dg.hom X (shiftObj X n)).d (-n) (-n + 1)).hom (shiftTo X n) = 0
  d_shiftFrom : ∀ (X : dg.Obj) (n : ℤ),
    ((dg.hom (shiftObj X n) X).d n (n + 1)).hom (shiftFrom X n) = 0
  shiftFrom_shiftTo : ∀ (X : dg.Obj) (n : ℤ),
    dg.comp (add_neg_cancel n) (shiftFrom X n) (shiftTo X n) = dg.id X
  shiftTo_shiftFrom : ∀ (X : dg.Obj) (n : ℤ),
    dg.comp (neg_add_cancel n) (shiftTo X n) (shiftFrom X n) = dg.id (shiftObj X n)
  toT : dg.Obj → T
  mapT : ∀ {X Y : dg.Obj}, cocycle0 dg X Y →ₗ[k] (toT X ⟶ toT Y)
  mapT_id : ∀ X : dg.Obj, mapT ⟨dg.id X, dg.d_id X⟩ = 𝟙 (toT X)
  mapT_comp : ∀ {X Y Z : dg.Obj} (g : cocycle0 dg Y Z) (f : cocycle0 dg X Y)
    (hgf : dg.comp (zero_add 0) g.1 f.1 ∈ cocycle0 dg X Z),
    mapT ⟨dg.comp (zero_add 0) g.1 f.1, hgf⟩ = mapT f ≫ mapT g
  mapT_surjective : ∀ {X Y : dg.Obj}, Function.Surjective (mapT (X := X) (Y := Y))
  mapT_eq_zero_iff : ∀ {X Y : dg.Obj} (f : cocycle0 dg X Y),
    mapT f = 0 ↔ f.1 ∈ coboundary0 dg X Y
  toT_essSurj : ∀ Z : T, ∃ X : dg.Obj, Nonempty (toT X ≅ Z)
  shiftIso : ∀ (X : dg.Obj) (n : ℤ), toT (shiftObj X n) ≅ (toT X)⟦n⟧
  shiftIso_natural : ∀ {X Y : dg.Obj} (n : ℤ) (f : cocycle0 dg X Y)
    (hfn : dg.comp (neg_add_cancel n) (shiftTo Y n)
      (dg.comp (zero_add n) f.1 (shiftFrom X n)) ∈ cocycle0 dg (shiftObj X n) (shiftObj Y n)),
    mapT ⟨_, hfn⟩ ≫ (shiftIso Y n).hom = (shiftIso X n).hom ≫ (mapT f)⟦n⟧'
  has_cone : ∀ {X Y : dg.Obj} (f : cocycle0 dg X Y),
    ∃ (C : dg.Obj) (iY : (dg.hom Y C).X 0) (pY : (dg.hom C Y).X 0)
      (iX : (dg.hom X C).X (-1)) (pX : (dg.hom C X).X 1)
      (hiY : iY ∈ cocycle0 dg Y C)
      (hw : dg.comp (neg_add_cancel 1) (shiftTo X 1) pX ∈ cocycle0 dg C (shiftObj X 1)),
      ((dg.hom C X).d 1 2).hom pX = 0 ∧
      ((dg.hom X C).d (-1) 0).hom iX = -dg.comp (zero_add 0) iY f.1 ∧
      ((dg.hom C Y).d 0 1).hom pY = dg.comp (zero_add 1) f.1 pX ∧
      dg.comp (zero_add 0) pY iY = dg.id Y ∧
      dg.comp (add_neg_cancel 1) pX iX = dg.id X ∧
      dg.comp (zero_add (-1)) pY iX = 0 ∧
      dg.comp (add_zero 1) pX iY = 0 ∧
      dg.comp (zero_add 0) iY pY + dg.comp (neg_add_cancel 1) iX pX = dg.id C ∧
      Triangle.mk (mapT f) (mapT ⟨iY, hiY⟩)
        (mapT ⟨_, hw⟩ ≫ (shiftIso X 1).hom) ∈ distTriang T

/-- An exact functor `F : T -> T'` comes from a `k`-linear dg-functor between the enhancements
`E` and `E'` if there is `Phi : E.dg -> E'.dg` with `E' o H^0(Phi) ≅ F o E` compatibly with
shifts. -/
def ComesFromDGFunctor {k : Type u} [Field k]
    {T : Type (u + 1)} [Category.{u + 1} T] [Preadditive T] [Linear k T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {T' : Type (u + 1)} [Category.{u + 1} T'] [Preadditive T'] [Linear k T'] [HasZeroObject T']
    [HasShift T' ℤ] [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']
    (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (F : T ⥤ T') [F.CommShift ℤ] [F.IsTriangulated] : Prop :=
  ∃ (Phi : DGFunctor E.dg E'.dg) (alpha : ∀ X : E.dg.Obj, E'.toT (Phi.obj X) ≅ F.obj (E.toT X)),
    (∀ {X Y : E.dg.Obj} (f : cocycle0 E.dg X Y)
      (hPf : ((Phi.map X Y).f 0).hom f.1 ∈ cocycle0 E'.dg (Phi.obj X) (Phi.obj Y)),
      E'.mapT ⟨_, hPf⟩ ≫ (alpha Y).hom = (alpha X).hom ≫ F.map (E.mapT f)) ∧
    (∀ (X : E.dg.Obj) (n : ℤ)
      (hs : E'.dg.comp (neg_add_cancel n) (E'.shiftTo (Phi.obj X) n)
        (((Phi.map (E.shiftObj X n) X).f n).hom (E.shiftFrom X n)) ∈
          cocycle0 E'.dg (Phi.obj (E.shiftObj X n)) (E'.shiftObj (Phi.obj X) n)),
      E'.mapT ⟨_, hs⟩ ≫ (E'.shiftIso (Phi.obj X) n).hom ≫ (alpha X).hom⟦n⟧' =
        (alpha (E.shiftObj X n)).hom ≫ F.map (E.shiftIso X n).hom ≫
          (F.commShiftIso n).hom.app (E.toT X))

theorem main :
    ∀ (k : Type u) [Field k]
      [Linear k (ProjectiveLine k).Modules],
      IsCanonicalLinear k →
      letI : HasDerivedCategory.{u + 1} (ProjectiveLine k).Modules :=
        HasDerivedCategory.standard (ProjectiveLine k).Modules
      ∀ [ObjectProperty.IsTriangulated (isBoundedCoherent k)]
        (O1 : (ProjectiveLine k).Modules)
        (x0 : (SheafOfModules.unit (ProjectiveLine k).ringCatSheaf :
          (ProjectiveLine k).Modules) ⟶ O1),
        IsSerreTwistOneX0 k O1 x0 →
        ∀ (hO0 : isBoundedCoherent k
            ((DerivedCategory.singleFunctor (ProjectiveLine k).Modules 0).obj
              (SheafOfModules.unit (ProjectiveLine k).ringCatSheaf)))
          (hO1 : isBoundedCoherent k
            ((DerivedCategory.singleFunctor (ProjectiveLine k).Modules 0).obj O1))
          (coneX0 : (isBoundedCoherent k).FullSubcategory)
          (q : (⟨_, hO1⟩ : (isBoundedCoherent k).FullSubcategory) ⟶ coneX0)
          (delta : coneX0 ⟶ (⟨_, hO0⟩ : (isBoundedCoherent k).FullSubcategory)⟦(1 : ℤ)⟧),
          Triangle.mk
            (ObjectProperty.homMk
              ((DerivedCategory.singleFunctor (ProjectiveLine k).Modules 0).map x0))
            q delta ∈ distTriang (isBoundedCoherent k).FullSubcategory →
          let j := (tripleObjects
            (⟨_, hO0⟩ : (isBoundedCoherent k).FullSubcategory) ⟨_, hO1⟩ coneX0).ι
          ∀ (T' : Type (u + 1)) [Category.{u + 1} T'] [Preadditive T'] [Linear k T']
            [HasZeroObject T'] [HasShift T' ℤ] [∀ n : ℤ, (shiftFunctor T' n).Additive]
            [Pretriangulated T'] [IsTriangulated T']
            (F G : (isBoundedCoherent k).FullSubcategory ⥤ T')
            [F.CommShift ℤ] [F.IsTriangulated] [F.Linear k]
            [G.CommShift ℤ] [G.IsTriangulated] [G.Linear k]
            (E : DGEnhancement k (isBoundedCoherent k).FullSubcategory)
            (E' : DGEnhancement k T'),
            ComesFromDGFunctor E E' F →
            ComesFromDGFunctor E E' G →
            ∀ (phi : j ⋙ F ⟶ j ⋙ G),
              ∃ (phiTilde : F ⟶ G), Functor.whiskerLeft j phiTilde = phi := by
  sorry

end OMA.S_mo_195102
