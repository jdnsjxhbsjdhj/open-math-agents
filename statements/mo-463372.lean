import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Category of vector bundles with connections and its K-theory

Source: https://mathoverflow.net/questions/463372

For a compact connected smooth manifold `X`, consider the category whose objects are triples
`(E, g^E, ∇^E)` consisting of a smooth finite-rank complex vector bundle `E` over `X`, a smooth
Hermitian metric `g^E` on `E`, and a smooth unitary connection `∇^E` on `(E, g^E)`, and whose
morphisms `T : (E, g^E, ∇^E) ⟶ (F, g^F, ∇^F)` are smooth complex vector bundle homomorphisms
`T : E → F` satisfying `g^E = T^* g^F` and `T (∇^E s) = ∇^F (T s)` for every smooth section
`s ∈ Γ(X, E)`. The question asks whether the `K`-theory group of this category is isomorphic to
the topological `K`-theory group `K^0(X)`.
-/

open CategoryTheory
open scoped Bundle ContDiff Manifold

namespace OMA.S_mo_463372

/-- A smooth Hermitian metric `g^E` on a smooth rank-`r` complex vector bundle `E` over a smooth
`n`-manifold `X`. -/
structure HermitianMetric (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (r : ℕ) (E : X → Type)
    [TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) E)] [∀ x, TopologicalSpace (E x)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [FiberBundle (Fin r → ℂ) E] where
  inner : ∀ x : X, E x → E x → ℂ
  add_left : ∀ x u₁ u₂ v, inner x (u₁ + u₂) v = inner x u₁ v + inner x u₂ v
  add_right : ∀ x u v₁ v₂, inner x u (v₁ + v₂) = inner x u v₁ + inner x u v₂
  smul_right : ∀ x (c : ℂ) u v, inner x u (c • v) = c * inner x u v
  conj_symm : ∀ x u v, inner x v u = starRingEnd ℂ (inner x u v)
  re_self_nonneg : ∀ x u, 0 ≤ (inner x u u).re
  eq_zero_of_self : ∀ x u, inner x u u = 0 → u = 0
  smooth :
    ∀ s₁ s₂ : ContMDiffSection (𝓡 n) (Fin r → ℂ) ∞ E,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ inner x (s₁ x) (s₂ x))

/-- A smooth unitary connection `∇^E` on a smooth rank-`r` complex vector bundle `E` over `X`
equipped with a smooth Hermitian metric `g`. -/
structure UnitaryConnection (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (r : ℕ) (E : X → Type)
    [TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) E)] [∀ x, TopologicalSpace (E x)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, IsScalarTower ℝ ℂ (E x)]
    [FiberBundle (Fin r → ℂ) E] [VectorBundle ℂ (Fin r → ℂ) E]
    [VectorBundle ℝ (Fin r → ℂ) E] [ContMDiffVectorBundle ∞ (Fin r → ℂ) E (𝓡 n)]
    (g : HermitianMetric n X r E) where
  covDeriv : ContMDiffSection (𝓡 n) (Fin r → ℂ) ∞ E → ∀ x : X, TangentSpace (𝓡 n) x → E x
  map_vec_add : ∀ s x v₁ v₂, covDeriv s x (v₁ + v₂) = covDeriv s x v₁ + covDeriv s x v₂
  map_vec_smul : ∀ s x (a : ℝ) v, covDeriv s x (a • v) = a • covDeriv s x v
  smooth :
    ∀ (s : ContMDiffSection (𝓡 n) (Fin r → ℂ) ∞ E)
      (V : ContMDiffSection (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞ (TangentSpace (𝓡 n))),
      ∃ t : ContMDiffSection (𝓡 n) (Fin r → ℂ) ∞ E, ∀ x, t x = covDeriv s x (V x)
  map_add : ∀ s₁ s₂ x v, covDeriv (s₁ + s₂) x v = covDeriv s₁ x v + covDeriv s₂ x v
  leibniz :
    ∀ (f : X → ℂ) (s s' : ContMDiffSection (𝓡 n) (Fin r → ℂ) ∞ E),
      ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f → (∀ y, s' y = f y • s y) →
      ∀ x v, covDeriv s' x v =
        (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f x v) • s x + f x • covDeriv s x v
  unitary :
    ∀ (s₁ s₂ : ContMDiffSection (𝓡 n) (Fin r → ℂ) ∞ E) x v,
      (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y ↦ g.inner y (s₁ y) (s₂ y)) x v) =
        g.inner x (covDeriv s₁ x v) (s₂ x) + g.inner x (s₁ x) (covDeriv s₂ x v)

/-- An object `(E, g^E, ∇^E)` of the category of smooth finite-rank complex Hermitian vector
bundles with unitary connections over `X`. -/
structure HermUnitaryConnBundle (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] where
  rank : ℕ
  Fiber : X → Type
  [topTotal : TopologicalSpace (Bundle.TotalSpace (Fin rank → ℂ) Fiber)]
  [topFiber : ∀ x, TopologicalSpace (Fiber x)]
  [addCommGroupFiber : ∀ x, AddCommGroup (Fiber x)]
  [moduleComplexFiber : ∀ x, Module ℂ (Fiber x)]
  [moduleRealFiber : ∀ x, Module ℝ (Fiber x)]
  [scalarTowerFiber : ∀ x, IsScalarTower ℝ ℂ (Fiber x)]
  [fiberBundle : FiberBundle (Fin rank → ℂ) Fiber]
  [vectorBundleComplex : VectorBundle ℂ (Fin rank → ℂ) Fiber]
  [vectorBundleReal : VectorBundle ℝ (Fin rank → ℂ) Fiber]
  [smoothVectorBundle : ContMDiffVectorBundle ∞ (Fin rank → ℂ) Fiber (𝓡 n)]
  metric : HermitianMetric n X rank Fiber
  connection : UnitaryConnection n X rank Fiber metric

section HermBundleInstances

variable {n : ℕ} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  (E : HermUnitaryConnBundle n X)

instance instHermTopTotal : TopologicalSpace (Bundle.TotalSpace (Fin E.rank → ℂ) E.Fiber) :=
  E.topTotal

instance instHermTopFiber (x : X) : TopologicalSpace (E.Fiber x) := E.topFiber x

instance instHermAddCommGroupFiber (x : X) : AddCommGroup (E.Fiber x) := E.addCommGroupFiber x

instance instHermModuleComplexFiber (x : X) : Module ℂ (E.Fiber x) := E.moduleComplexFiber x

instance instHermModuleRealFiber (x : X) : Module ℝ (E.Fiber x) := E.moduleRealFiber x

instance instHermScalarTowerFiber (x : X) : IsScalarTower ℝ ℂ (E.Fiber x) := E.scalarTowerFiber x

instance instHermFiberBundle : FiberBundle (Fin E.rank → ℂ) E.Fiber := E.fiberBundle

instance instHermVectorBundleComplex : VectorBundle ℂ (Fin E.rank → ℂ) E.Fiber :=
  E.vectorBundleComplex

instance instHermVectorBundleReal : VectorBundle ℝ (Fin E.rank → ℂ) E.Fiber := E.vectorBundleReal

instance instHermSmoothVectorBundle : ContMDiffVectorBundle ∞ (Fin E.rank → ℂ) E.Fiber (𝓡 n) :=
  E.smoothVectorBundle

end HermBundleInstances

/-- The space of global smooth sections `Γ(X, E)` of `E : HermUnitaryConnBundle n X`. -/
abbrev HermUnitaryConnBundle.Section {n : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (E : HermUnitaryConnBundle n X) : Type :=
  ContMDiffSection (𝓡 n) (Fin E.rank → ℂ) ∞ E.Fiber

/-- A morphism `T : (E, g^E, ∇^E) → (F, g^F, ∇^F)` of Hermitian vector bundles with unitary
connections: a smooth complex vector bundle homomorphism satisfying `g^E = T^* g^F` and
`T (∇^E s) = ∇^F (T s)` for every smooth section `s ∈ Γ(X, E)`. -/
structure HermUnitaryConnHom {n : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (E F : HermUnitaryConnBundle n X) where
  toFun : ∀ x : X, E.Fiber x →ₗ[ℂ] F.Fiber x
  map_section_smooth : ∀ s : E.Section, ∃ t : F.Section, ∀ x, t x = toFun x (s x)
  map_metric : ∀ x (u v : E.Fiber x),
    F.metric.inner x (toFun x u) (toFun x v) = E.metric.inner x u v
  map_conn : ∀ (s : E.Section) (t : F.Section), (∀ y, t y = toFun y (s y)) →
    ∀ x v, toFun x (E.connection.covDeriv s x v) = F.connection.covDeriv t x v

/-- Identity morphism in `HermUnitaryConnBundle n X`. -/
def HermUnitaryConnHom.id {n : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (E : HermUnitaryConnBundle n X) : HermUnitaryConnHom E E where
  toFun _ := LinearMap.id
  map_section_smooth s := ⟨s, fun _ ↦ rfl⟩
  map_metric _ _ _ := rfl
  map_conn s t ht x v :=
    congrArg (fun u ↦ E.connection.covDeriv u x v) (DFunLike.ext s t fun y ↦ (ht y).symm)

/-- Composition of morphisms in `HermUnitaryConnBundle n X`. -/
def HermUnitaryConnHom.comp {n : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    {E F G : HermUnitaryConnBundle n X}
    (T : HermUnitaryConnHom E F) (S : HermUnitaryConnHom F G) : HermUnitaryConnHom E G where
  toFun x := (S.toFun x).comp (T.toFun x)
  map_section_smooth s :=
    Exists.elim (T.map_section_smooth s) fun u hu ↦
      Exists.elim (S.map_section_smooth u) fun w hw ↦
        ⟨w, fun x ↦ Eq.trans (hw x) (congrArg (S.toFun x) (hu x))⟩
  map_metric x u v := Eq.trans (S.map_metric x (T.toFun x u) (T.toFun x v)) (T.map_metric x u v)
  map_conn s w hw x v :=
    Exists.elim (T.map_section_smooth s) fun u hu ↦
      Eq.trans (congrArg (S.toFun x) (T.map_conn s u hu x v))
        (S.map_conn u w (fun y ↦ Eq.trans (hw y) (congrArg (S.toFun y) (hu y).symm)) x v)

/-- The category of smooth finite-rank complex Hermitian vector bundles with unitary connections
over `X`, with metric-preserving and connection-intertwining smooth bundle homomorphisms. -/
instance instCategoryHermUnitaryConnBundle (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] :
    Category (HermUnitaryConnBundle n X) where
  Hom := HermUnitaryConnHom
  id := HermUnitaryConnHom.id
  comp := HermUnitaryConnHom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `E` is an orthogonal direct sum of `E₁` and `E₂` in `HermUnitaryConnBundle n X`: there are
morphisms `i₁ : E₁ ⟶ E` and `i₂ : E₂ ⟶ E` whose fiberwise images are orthogonal and span `E`. -/
def IsHermUnitaryDirectSum {n : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (E₁ E₂ E : HermUnitaryConnBundle n X) : Prop :=
  ∃ (i₁ : HermUnitaryConnHom E₁ E) (i₂ : HermUnitaryConnHom E₂ E),
    (∀ x (u : E₁.Fiber x) (v : E₂.Fiber x),
      E.metric.inner x (i₁.toFun x u) (i₂.toFun x v) = 0) ∧
    (∀ x (w : E.Fiber x), ∃ (u : E₁.Fiber x) (v : E₂.Fiber x),
      i₁.toFun x u + i₂.toFun x v = w)

/-- The subgroup of relations defining the Grothendieck `K`-theory group of
`HermUnitaryConnBundle n X`: isomorphism invariance and orthogonal direct-sum additivity. -/
def hermUnitaryConnK0Rel (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] :
    AddSubgroup (FreeAbelianGroup (HermUnitaryConnBundle n X)) :=
  AddSubgroup.closure
    ({z | ∃ E F : HermUnitaryConnBundle n X, Nonempty (E ≅ F) ∧
        z = FreeAbelianGroup.of E - FreeAbelianGroup.of F} ∪
     {z | ∃ E₁ E₂ E : HermUnitaryConnBundle n X, IsHermUnitaryDirectSum E₁ E₂ E ∧
        z = FreeAbelianGroup.of E - (FreeAbelianGroup.of E₁ + FreeAbelianGroup.of E₂)})

/-- The Grothendieck `K`-theory group `K_0` of the category `HermUnitaryConnBundle n X`. -/
def HermUnitaryConnK0 (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] :
    Type 1 :=
  FreeAbelianGroup (HermUnitaryConnBundle n X) ⧸ hermUnitaryConnK0Rel n X

noncomputable instance instAddCommGroupHermUnitaryConnK0 (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] :
    AddCommGroup (HermUnitaryConnK0 n X) :=
  QuotientAddGroup.Quotient.addCommGroup (hermUnitaryConnK0Rel n X)

/-- A continuous finite-rank complex vector bundle over a topological space `X`. -/
structure ComplexVectorBundle (X : Type) [TopologicalSpace X] where
  rank : ℕ
  Fiber : X → Type
  [topTotal : TopologicalSpace (Bundle.TotalSpace (Fin rank → ℂ) Fiber)]
  [topFiber : ∀ x, TopologicalSpace (Fiber x)]
  [addCommGroupFiber : ∀ x, AddCommGroup (Fiber x)]
  [moduleFiber : ∀ x, Module ℂ (Fiber x)]
  [fiberBundle : FiberBundle (Fin rank → ℂ) Fiber]
  [vectorBundle : VectorBundle ℂ (Fin rank → ℂ) Fiber]

section TopBundleInstances

variable {X : Type} [TopologicalSpace X] (E : ComplexVectorBundle X)

instance instTopBundleTotal : TopologicalSpace (Bundle.TotalSpace (Fin E.rank → ℂ) E.Fiber) :=
  E.topTotal

instance instTopBundleFiber (x : X) : TopologicalSpace (E.Fiber x) := E.topFiber x

instance instTopBundleAddCommGroup (x : X) : AddCommGroup (E.Fiber x) := E.addCommGroupFiber x

instance instTopBundleModule (x : X) : Module ℂ (E.Fiber x) := E.moduleFiber x

instance instTopBundleFiberBundle : FiberBundle (Fin E.rank → ℂ) E.Fiber := E.fiberBundle

instance instTopBundleVectorBundle : VectorBundle ℂ (Fin E.rank → ℂ) E.Fiber := E.vectorBundle

end TopBundleInstances

/-- A continuous complex vector bundle homomorphism `E → F` over `X`. -/
structure ComplexVectorBundleHom {X : Type} [TopologicalSpace X]
    (E F : ComplexVectorBundle X) where
  toFun : ∀ x : X, E.Fiber x →ₗ[ℂ] F.Fiber x
  continuous_toFun :
    Continuous (fun p : Bundle.TotalSpace (Fin E.rank → ℂ) E.Fiber ↦
      Bundle.TotalSpace.mk' (Fin F.rank → ℂ) p.proj (toFun p.proj p.snd))

/-- The category of continuous finite-rank complex vector bundles over `X`. -/
instance instCategoryComplexVectorBundle (X : Type) [TopologicalSpace X] :
    Category (ComplexVectorBundle X) where
  Hom := ComplexVectorBundleHom
  id _ := ⟨fun _ ↦ LinearMap.id, continuous_id⟩
  comp T S := ⟨fun x ↦ (S.toFun x).comp (T.toFun x), S.continuous_toFun.comp T.continuous_toFun⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `E` is a direct sum (biproduct) of `E₁` and `E₂` in `ComplexVectorBundle X`. -/
def IsTopologicalDirectSum {X : Type} [TopologicalSpace X]
    (E₁ E₂ E : ComplexVectorBundle X) : Prop :=
  ∃ (i₁ : ComplexVectorBundleHom E₁ E) (i₂ : ComplexVectorBundleHom E₂ E)
    (p₁ : ComplexVectorBundleHom E E₁) (p₂ : ComplexVectorBundleHom E E₂),
    (∀ x u, p₁.toFun x (i₁.toFun x u) = u) ∧
    (∀ x v, p₂.toFun x (i₂.toFun x v) = v) ∧
    (∀ x u, p₂.toFun x (i₁.toFun x u) = 0) ∧
    (∀ x v, p₁.toFun x (i₂.toFun x v) = 0) ∧
    (∀ x w, i₁.toFun x (p₁.toFun x w) + i₂.toFun x (p₂.toFun x w) = w)

/-- The subgroup of relations defining the topological `K`-theory group `K^0(X)`. -/
def topologicalK0Rel (X : Type) [TopologicalSpace X] :
    AddSubgroup (FreeAbelianGroup (ComplexVectorBundle X)) :=
  AddSubgroup.closure
    ({z | ∃ E F : ComplexVectorBundle X, Nonempty (E ≅ F) ∧
        z = FreeAbelianGroup.of E - FreeAbelianGroup.of F} ∪
     {z | ∃ E₁ E₂ E : ComplexVectorBundle X, IsTopologicalDirectSum E₁ E₂ E ∧
        z = FreeAbelianGroup.of E - (FreeAbelianGroup.of E₁ + FreeAbelianGroup.of E₂)})

/-- The topological `K`-theory group `K^0(X)` of a compact connected space `X`, defined as the
Grothendieck group of continuous finite-rank complex vector bundles over `X` under direct sum. -/
def TopologicalK0 (X : Type) [TopologicalSpace X] : Type 1 :=
  FreeAbelianGroup (ComplexVectorBundle X) ⧸ topologicalK0Rel X

noncomputable instance instAddCommGroupTopologicalK0 (X : Type) [TopologicalSpace X] :
    AddCommGroup (TopologicalK0 X) :=
  QuotientAddGroup.Quotient.addCommGroup (topologicalK0Rel X)

/-- Is the `K`-theory group of the category of smooth complex Hermitian vector bundles with
unitary connections (and metric-preserving, connection-intertwining morphisms) over every compact
connected smooth manifold `X` isomorphic to the topological `K`-theory group `K^0(X)`? -/
theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X],
      Nonempty (HermUnitaryConnK0 n X ≃+ TopologicalK0 X) := by
  sorry

end OMA.S_mo_463372
