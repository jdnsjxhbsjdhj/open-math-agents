import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1
import Mathlib

/-!
# Positive integral homology of a punctured homotopy sphere

The orientation cover has a section by simple connectivity. Gluing its local
generators on the compact manifold makes the map from top homology onto local
homology surjective. Both groups are infinite cyclic, so it is an isomorphism.
In the remaining positive degrees the sphere calculation and excision give
the two vanishings needed in the pair sequence. See `sphereOffTop` through
`puncture` below for this argument.

Credit: @wholien. Adapted the singular chains, support detection and sphere
calculation from @timlantin's merged smooth_known_cases.R1.H1, omitting the
noncompactness argument. The coefficient comparison is from the merged
PoincareConjecture R3.H1 via @senamakel (#5937). The sphere loop argument is
from the merged dimension_ge_five.R1.H3. The gluing and orientation cover
are adapted from IntegralSupportMayerVietoris, IntegralCompactGluing,
IntegralOrientationCover, IntegralConvexSupport and IntegralManifoldOrientation
in LehengChen/PoincareConjecture at 60de1a94ca7038d04ed123b490a3229f8aa5fa75,
generalizing the dimension-three orientation calculation to dimension k+2.

The singular homology infrastructure in smooth_known_cases.R1.H1 comes
from the merged Left to Solve proof
proofs/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H1.lean
(@ivillar, PR 6184; shortened by @ppleskov, PR 10851, and @Jakeybakeypants,
PR 34738). That file in turn joins the sphere and noncompact-manifold homology
calculations of the accepted steps R1.H1 and R1.H2 of the same Poincare problem,
formalized by @marcusbuffett (PRs 5271 and 5493), and is
adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and frenzymath/PoincareConjecture at
62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
-/
noncomputable section FzIntegralRelativeChains

/-
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/

section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace SmoothR1H1.Topology

abbrev integralCoefficient : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev integralChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    integralCoefficient

abbrev integralChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  integralChainsFunctor.obj (TopCat.of X)

abbrev integralHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (integralChains X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSubspaceChains (A : Set X) : integralChains A ⟶ integralChains X :=
  integralChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (integralSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (integralChainsFunctor.map i)
  infer_instance

abbrev integralRelativeChains (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralSubspaceChains A)

abbrev integralRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (integralRelativeChains A).homology n

abbrev integralRelativeProjection (A : Set X) :
    integralChains X ⟶ integralRelativeChains A :=
  cokernel.π (integralSubspaceChains A)

abbrev integralToRelativeHomology (A : Set X) (n : Nat) :
    integralHomology X n ⟶ integralRelativeHomology A n :=
  HomologicalComplex.homologyMap (integralRelativeProjection A) n

def integralRelativeMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : integralRelativeChains A ⟶ integralRelativeChains B :=
  cokernel.map (integralSubspaceChains A) (integralSubspaceChains B)
    (integralChainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (integralChainsFunctor.map (TopCat.ofHom f)) (by
      simp only [integralSubspaceChains, ← Functor.map_comp]
      rfl)

theorem integralRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (integralRelativeProjection A ) ( integralRelativeMap f hf)) =
      (CategoryStruct.comp (integralChainsFunctor.map (TopCat.ofHom f) ) ( integralRelativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev integralPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (integralSubspaceChains A)

theorem integralPairSequence_shortExact (A : Set X) :
    (integralPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (integralSubspaceChains A)
  mono_f := integralSubspaceChains_mono A

theorem integral_contractible_homology_isZero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (integralHomology X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (integralHomology (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n integralCoefficient (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (integralChainsFunctor.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (integralChainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (integralChainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end SmoothR1H1.Topology
end

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/

section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace SmoothR1H1.Topology

abbrev integralSimplex (n : Nat) := stdSimplex Real (Fin (n + 1))

def integralSimplexFace (n : Nat) (i : Fin (n + 2)) :
    C(integralSimplex n, integralSimplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSingularGenerator {n : Nat} (s : C(integralSimplex n, X)) :
    integralCoefficient.{u} ⟶ (integralChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def integralChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (integralChains X).X n ≃ₗ[Int]
      (C(integralSimplex n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
    integralChainCoordinates X n (integralSingularGenerator s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan integralCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (integralSingularGenerator s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (integralSingularGenerator s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(integralSimplex (n + 1), X)) :
    (CategoryStruct.comp (integralSingularGenerator s ) ( (integralChains X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        integralSingularGenerator (s.comp (integralSimplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex integralCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (integralSimplexFace n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := integralCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (integralSimplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(integralSimplex n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (integralSingularGenerator s ) (
      (integralChainsFunctor.map (TopCat.ofHom f)).f n)) =
        integralSingularGenerator (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (integralChains X).X n) :
    c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      ∀ s ∈ (integralChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(integralSimplex n, A) → C(integralSimplex n, X) := fun s => v.comp s
  let i := (integralSubspaceChains A).f n
  let EA := integralChainCoordinates A n
  let EX := integralChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(integralSimplex n, X) => k z) h
  have hgen (s : C(integralSimplex n, A)) :
      (CategoryStruct.comp (integralSingularGenerator s ) ( i)) = integralSingularGenerator (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = integralSingularGenerator s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (integralSingularGenerator s a) = integralSingularGenerator (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (integralChains A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(integralSimplex n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem integral_chain_finite_representation (n : Nat)
    (c : (integralChains X).X n) :
    c = ∑ s ∈ (integralChainCoordinates X n c).support,
      integralSingularGenerator s (integralChainCoordinates X n c s) := by
  apply (integralChainCoordinates X n).injective
  simp only [map_sum]
  calc
    integralChainCoordinates X n c =
        ∑ s ∈ (integralChainCoordinates X n c).support,
          Finsupp.single s (integralChainCoordinates X n c s) :=
      (Finsupp.sum_single (integralChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (integralChainCoordinates_generator s _).symm

end SmoothR1H1.Topology
end

end FzIntegralChainCoordinates

noncomputable section FzIntegralSmallChains

/-
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IntegralSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(integralSimplex n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def integralSmallChains (U : I → Set X) (n : Nat) :
    Submodule Int ((integralChains X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(integralSimplex n, X) //
    IntegralSmallSimplex U s} => integralSingularGenerator s.val (ULift.up 1)))

def integralSmallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : integralSmallChains U i) :
      (integralChains X).d i j c.val ∈ integralSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : integralSmallChains U (j + 1) ≤
          (integralSmallChains U j).comap ((integralChains X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralChains X).d (j + 1) j
          (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U j
        let ev : (integralCoefficient.{u} ⟶ (integralChains X).X j) →+
            (integralChains X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (integralChains X).d (j + 1) j
          (integralSingularGenerator s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (integralSmallChains U j).toAddSubgroup.zsmul_mem
        change integralSingularGenerator (s.val.comp (integralSimplexFace j k))
          (ULift.up 1) ∈ integralSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (integralSimplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨integralSimplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(integralChains X).shape i j hij]
      exact (integralSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    ModuleCat.of Int (integralSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (integralSmallChains U i) := (integralSmallChains U i).module
    letI : Module Int (integralSmallChains U j) := (integralSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U j)
      (((integralChains X).d i j).hom.domRestrict (integralSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (integralChains X).d i j c.val = 0
    rw [(integralChains X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (integralChains X).d j k ((integralChains X).d i j c.val) = 0
    exact congrArg (fun f : (integralChains X).X i ⟶ (integralChains X).X k =>
      f c.val) ((integralChains X).d_comp_d i j k)

def integralSmallChainInclusion (U : I → Set X) :
    integralSmallChainComplex U ⟶ integralChains X where
  f n := by
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (integralSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (integralSmallChainInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end SmoothR1H1.Topology
end

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace SmoothR1H1.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (integralChains X).X n) :
    integralChainCoordinates Y n ((integralChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (integralChainCoordinates X n c) := by
  let EX := integralChainCoordinates X n
  let EY := integralChainCoordinates Y n
  let q := (integralChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = integralSingularGenerator s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (integralSingularGenerator s a) = integralSingularGenerator (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(integralSimplex n, X)) (hs : IntegralSmallSimplex U s)
    (a : ULift.{u} Int) : integralSingularGenerator s a ∈ integralSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (integralChains X).X n)
    (hc : ∀ s ∈ (integralChainCoordinates X n c).support, IntegralSmallSimplex U s) :
    c ∈ integralSmallChains U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : integralSmallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply integralSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem integralSmallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (integralSmallChainInclusion U) := by
  have hdeg (n : Nat) : IsIso ((integralSmallChainInclusion U).f n) := by
    let : Mono ((integralSmallChainInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((integralSmallChainInclusion U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [integralSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((integralSubspaceChains A).f n).hom ≤ integralSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(integralSimplex n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    integralSingularGenerator s a ∈ LinearMap.range ((integralSubspaceChains A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_inf (A B : Set X) (n : Nat) :
    LinearMap.range ((integralSubspaceChains A).f n).hom ⊓
        LinearMap.range ((integralSubspaceChains B).f n).hom =
      LinearMap.range ((integralSubspaceChains (A ∩ B)).f n).hom := by
  ext c
  simp only [Submodule.mem_inf, integral_subspace_range_iff]
  constructor
  · rintro ⟨hA, hB⟩ s hs x hx
    exact ⟨hA s hs hx, hB s hs hx⟩
  · intro h
    exact ⟨fun s hs x hx => (h s hs hx).1, fun s hs x hx => (h s hs hx).2⟩

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (integralChains B).X n) :
    (integralSubspaceChains B).f n c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(integralSimplex n, B) → C(integralSimplex n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(integralSimplex n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains B).f n c) =
    Finsupp.mapDomain g (integralChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (integralChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (integralChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    integralSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((integralSubspaceChains A).f n).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (integralSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (integralSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact integralSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact integralSubspaceChains_range_le_small _ B false (fun _ h => h) n

end SmoothR1H1.Topology
end

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/

section
open scoped BigOperators

universe u v w

namespace SmoothR1H1.Topology

abbrev integralOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def integralOrderedBoundary (V : Type u) (k : Nat) :
    integralOrderedChains V (k + 1) →ₗ[Int] integralOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def integralOrderedCone {V : Type u} (k : Nat) (b : V) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def integralOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem integralOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    integralOrderedBoundary V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [integralOrderedBoundary, Finsupp.lmapDomain_apply]

theorem integralOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    integralOrderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [integralOrderedCone, Finsupp.lmapDomain_apply]

theorem integralOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    integralOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [integralOrderedMap, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : integralOrderedChains V 0) :
    integralOrderedBoundary V 0 (integralOrderedCone 0 b c) = c := by
  have h : (integralOrderedBoundary V 0).comp (integralOrderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedBoundary V 0 (integralOrderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V (k + 1) (integralOrderedCone (k + 1) b c) =
      c - integralOrderedCone k b (integralOrderedBoundary V k c) := by
  have h : (integralOrderedBoundary V (k + 1)).comp (integralOrderedCone (k + 1) b) =
      LinearMap.id - (integralOrderedCone k b).comp (integralOrderedBoundary V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedBoundary V (k + 1)
        (integralOrderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - integralOrderedCone k b
        (integralOrderedBoundary V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [integralOrderedCone_single, integralOrderedBoundary_single,
      integralOrderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, integralOrderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : integralOrderedChains V (k + 2)) :
    integralOrderedBoundary V k (integralOrderedBoundary V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 0).comp (integralOrderedBoundary V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change integralOrderedBoundary V 0
          (integralOrderedBoundary V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 1)).comp
          (integralOrderedBoundary V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change integralOrderedBoundary V (k + 1)
          (integralOrderedBoundary V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : integralOrderedChains V (k + 1)) :
    integralOrderedMap k f (integralOrderedBoundary V k c) =
      integralOrderedBoundary W k (integralOrderedMap (k + 1) f c) := by
  have h : (integralOrderedMap k f).comp (integralOrderedBoundary V k) =
      (integralOrderedBoundary W k).comp (integralOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap k f (integralOrderedBoundary V k (Finsupp.single v a)) =
      integralOrderedBoundary W k (integralOrderedMap (k + 1) f (Finsupp.single v a))
    rw [integralOrderedBoundary_single, map_sum, integralOrderedMap_single,
      integralOrderedBoundary_single]
    simp only [map_smul, integralOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedCone k b c) =
      integralOrderedCone k (f b) (integralOrderedMap k f c) := by
  have h : (integralOrderedMap (k + 1) f).comp (integralOrderedCone k b) =
      (integralOrderedCone k (f b)).comp (integralOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap (k + 1) f (integralOrderedCone k b (Finsupp.single v a)) =
      integralOrderedCone k (f b) (integralOrderedMap k f (Finsupp.single v a))
    rw [integralOrderedCone_single, integralOrderedMap_single,
      integralOrderedMap_single, integralOrderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end SmoothR1H1.Topology
end

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/

section
open scoped BigOperators

universe u v

namespace SmoothR1H1.Topology

def integralOrderedSubdivision {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V k :=
  Nat.rec (motive := fun k => integralOrderedChains V k →ₗ[Int] integralOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone k (b k v)
          (S (integralOrderedBoundary V k (Finsupp.single v 1)))))) k

def integralOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
            T (integralOrderedBoundary V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    integralOrderedSubdivision b 0 = LinearMap.id := rfl

theorem integralOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone k (b k v)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [integralOrderedSubdivision, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : integralOrderedPrism b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedPrism b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
          integralOrderedPrism b k
            (integralOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [integralOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedSubdivision b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedSubdivision b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change integralOrderedCone 0 (b 0 v)
    (integralOrderedBoundary V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [integralOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, integralOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [integralOrderedPrism_single_succ, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem integralOrderedSubdivision_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V k (integralOrderedSubdivision b (k + 1) c) =
      integralOrderedSubdivision b k (integralOrderedBoundary V k c) := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 0).comp (integralOrderedSubdivision b 1) =
          (integralOrderedSubdivision b 0).comp (integralOrderedBoundary V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V 0
          (integralOrderedSubdivision b 1 (Finsupp.single v 1)) =
            integralOrderedSubdivision b 0
              (integralOrderedBoundary V 0 (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 1)).comp
          (integralOrderedSubdivision b (k + 2)) =
          (integralOrderedSubdivision b (k + 1)).comp
            (integralOrderedBoundary V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V (k + 1)
          (integralOrderedSubdivision b (k + 2) (Finsupp.single v 1)) =
            integralOrderedSubdivision b (k + 1)
              (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_succ,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V (k + 1) (integralOrderedPrism b (k + 1) c) +
      integralOrderedPrism b k (integralOrderedBoundary V k c) =
        c - integralOrderedSubdivision b (k + 1) c := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 1).comp (integralOrderedPrism b 1) +
          (integralOrderedPrism b 0).comp (integralOrderedBoundary V 0) =
          LinearMap.id - integralOrderedSubdivision b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V 1
            (integralOrderedPrism b 1 (Finsupp.single v 1)) +
          integralOrderedPrism b 0 (integralOrderedBoundary V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - integralOrderedSubdivision b 1 (Finsupp.single v 1)
        rw [integralOrderedPrism_single_succ, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : integralOrderedBoundary V 0
            (Finsupp.single v 1 - integralOrderedSubdivision b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, integralOrderedSubdivision_boundary, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [integralOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 2)).comp
          (integralOrderedPrism b (k + 2)) +
          (integralOrderedPrism b (k + 1)).comp (integralOrderedBoundary V (k + 1)) =
          LinearMap.id - integralOrderedSubdivision b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V (k + 2)
            (integralOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          integralOrderedPrism b (k + 1)
            (integralOrderedBoundary V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - integralOrderedSubdivision b (k + 2) (Finsupp.single v 1)
        have ht := ih (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : integralOrderedBoundary V (k + 1)
            (Finsupp.single v 1 - integralOrderedSubdivision b (k + 2) (Finsupp.single v 1) -
              integralOrderedPrism b (k + 1)
                (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap k f (integralOrderedSubdivision b k c) =
      integralOrderedSubdivision bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (integralOrderedMap (k + 1) f).comp (integralOrderedSubdivision b (k + 1)) =
          (integralOrderedSubdivision bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 1) f
            (integralOrderedSubdivision b (k + 1) (Finsupp.single v 1)) =
          integralOrderedSubdivision bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedPrism b k c) =
      integralOrderedPrism bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (integralOrderedMap (k + 2) f).comp (integralOrderedPrism b (k + 1)) =
          (integralOrderedPrism bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 2) f
            (integralOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          integralOrderedPrism bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedPrism_single_succ, integralOrderedMap_cone,
          (integralOrderedMap (k + 1) f).map_sub,
          (integralOrderedMap (k + 1) f).map_sub,
          integralOrderedMap_single, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : integralOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (integralOrderedSubdivision b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (integralOrderedBoundary V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [integralOrderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • integralOrderedCone k (b k v)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end SmoothR1H1.Topology
end

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/

section
open scoped BigOperators

namespace SmoothR1H1.Topology

def integralSimplexVertices (n : Nat) : Fin (n + 1) → integralSimplex n :=
  fun i => stdSimplex.vertex (S := Real) i

def integralSimplexBarycenter (d n : Nat)
    (v : Fin (n + 1) → integralSimplex d) : integralSimplex d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def integralSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) :
    C(integralSimplex n, integralSimplex d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem integralSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → integralSimplex d) :
    (integralSimplexBarycenter d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → integralSimplex d) :
    integralSimplexBarycenter d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (x : integralSimplex n) :
    (integralSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (i : Fin (n + 1)) :
    integralSimplexAffine v (integralSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_vertices (n : Nat) :
    integralSimplexAffine (integralSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → integralSimplex d)
    (w : Fin (k + 1) → integralSimplex n) :
    (integralSimplexAffine v).comp (integralSimplexAffine w) =
      integralSimplexAffine (fun i => integralSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → integralSimplex d)
    (w : Fin (k + 1) → integralSimplex n) :
    integralSimplexAffine v (integralSimplexBarycenter n k w) =
      integralSimplexBarycenter d k (fun i => integralSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → integralSimplex d) (i : Fin (n + 2)) :
    (integralSimplexAffine v).comp (integralSimplexFace n i) =
      integralSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem integralSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : integralSimplex d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (integralSimplexBarycenter d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (integralSimplexBarycenter d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (integralSimplexBarycenter d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (integralSimplexBarycenter d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (integralSimplexBarycenter d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : integralSimplex n) : dist (integralSimplexAffine v x)
      (integralSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : integralSimplex n) :
      (integralSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [integralSimplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem integralSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → integralSimplex d)
    (hw : w ∈ (integralOrderedSubdivision (integralSimplexBarycenter d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [integralOrderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → integralSimplex d =>
          Fin.cons (α := fun _ : Fin (n + 2) => integralSimplex d)
            (integralSimplexBarycenter d (n + 1) v) t)
        (integralOrderedSubdivision (integralSimplexBarycenter d) (n + 1)
          (integralOrderedBoundary (integralSimplex d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [integralOrderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (integralSimplex d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → integralSimplex d)
          (hu : Set.range u ⊆ A) : integralSimplexBarycenter d m u ∈ A := by
        change (integralSimplexBarycenter d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [integralSimplexBarycenter_val, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : Int)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        integralOrderedSubdivision_support (integralSimplexBarycenter d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (integralSimplexBarycenter d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        integralSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem integralSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → integralSimplex d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → integralSimplex d)
    (hw : w ∈ (((integralOrderedSubdivision (integralSimplexBarycenter d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((integralOrderedSubdivision (integralSimplexBarycenter d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • integralOrderedCone n
        (integralSimplexBarycenter d n u)
        (integralOrderedSubdivision (integralSimplexBarycenter d) n
          (integralOrderedBoundary (integralSimplex d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (integralOrderedSubdivision (integralSimplexBarycenter d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end SmoothR1H1.Topology
end

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace SmoothR1H1.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def integralTupleRealization (d n : Nat) (s : C(integralSimplex d, X)) :
    integralOrderedChains (integralSimplex d) (n + 1) →ₗ[Int]
      (integralChains X).X n :=
  letI : MulAction Int ((integralChains X).X n) :=
    ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (integralChains X).X n) Int
    (fun v : Fin (n + 1) → integralSimplex d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (integralChains X).X n)
        (integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(integralSimplex d, X))
    (v : Fin (n + 1) → integralSimplex d) (a : Int) :
    integralTupleRealization d n s (Finsupp.single v a) =
      a • integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1) := by
  simp only [integralTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((integralChains X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(integralSimplex d, X))
    (c : integralOrderedChains (integralSimplex d) (n + 2)) :
    (integralChains X).d (n + 1) n (integralTupleRealization d (n + 1) s c) =
      integralTupleRealization d n s
        (integralOrderedBoundary (integralSimplex d) (n + 1) c) := by
  have h : ((integralChains X).d (n + 1) n).hom.comp
        (integralTupleRealization d (n + 1) s) =
      (integralTupleRealization d n s).comp
        (integralOrderedBoundary (integralSimplex d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (integralChains X).d (n + 1) n
        (integralTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      integralTupleRealization d n s
        (integralOrderedBoundary (integralSimplex d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
        (integralChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (integralSimplexAffine v)))
    rw [map_sum] at hg
    change (integralChains X).d (n + 1) n
      (integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (integralChains X).X n => ((-1 : Int) ^ i.val) • x)
    change integralSingularGenerator
        (s.comp ((integralSimplexAffine v).comp (integralSimplexFace n i)))
          (ULift.up 1) =
      integralSingularGenerator (s.comp (integralSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → integralSimplex e) (s : C(integralSimplex e, X))
    (c : integralOrderedChains (integralSimplex d) (n + 1)) :
    integralTupleRealization d n (s.comp (integralSimplexAffine v)) c =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) c) := by
  have h : integralTupleRealization d n (s.comp (integralSimplexAffine v)) =
      (integralTupleRealization e n s).comp
        (integralOrderedMap (n + 1) (integralSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change integralTupleRealization d n (s.comp (integralSimplexAffine v))
        (Finsupp.single w a) =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) (Finsupp.single w a))
    rw [integralOrderedMap_single, integralTupleRealization_single,
      integralTupleRealization_single]
    apply congrArg (fun x : (integralChains X).X n => a • x)
    change integralSingularGenerator
        (s.comp ((integralSimplexAffine v).comp (integralSimplexAffine w)))
          (ULift.up 1) =
      integralSingularGenerator
        (s.comp (integralSimplexAffine ((integralSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(integralSimplex d, X)) (hs : IntegralSmallSimplex U s)
    (c : integralOrderedChains (integralSimplex d) (n + 1)) :
    integralTupleRealization d n s c ∈ integralSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → integralSimplex d) (a : Int) :
      integralTupleRealization d n s (Finsupp.single v a) ∈
        integralSmallChains U n := by
    rw [integralTupleRealization_single]
    apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (integralSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨integralSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change integralTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ integralSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end SmoothR1H1.Topology
end

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/

section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace SmoothR1H1.Topology

def integralBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    integralChains X ⟶ integralChains X := by
  classical
  let R (n : Nat) (s : C(integralSimplex n, X)) :=
    integralTupleRealization n n s
      (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let F (n : Nat) : (integralChains X).X n ⟶ (integralChains X).X n :=
    letI : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (integralChains X).X n) Int
        (fun s : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X n) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
      F n (integralSingularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X n) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X n) (R n t)))
      (integralChainCoordinates X n (integralSingularGenerator s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((integralChains X).X n).isModule a.down _
  have hface (n : Nat) (s : C(integralSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) n s
          (integralOrderedSubdivision (integralSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → integralSimplex n) :
        integralSimplexAffine w (integralSimplexBarycenter n k v) =
          integralSimplexBarycenter (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (integralSimplexBarycenter n)
        (integralSimplexBarycenter (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(integralSimplex (n + 1), X)) :
      (integralChains X).d (n + 1) n
          (F (n + 1) (integralSingularGenerator s (ULift.up 1))) =
        F n ((integralChains X).d (n + 1) n
          (integralSingularGenerator s (ULift.up 1))) := by
    let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
        (integralChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (integralChains X).d (n + 1) n
      (integralSingularGenerator s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (integralSingularGenerator (s.comp (integralSimplexFace n i)))) =
        R n (s.comp (integralSimplexFace n i)) := by
      change F n (integralSingularGenerator (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (integralChains X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (integralSingularGenerator s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (integralChains X).d (j + 1) j))))) =
    (CategoryStruct.comp (integralSingularGenerator s ) ( ((CategoryStruct.comp ((integralChains X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (integralChains X).d (j + 1) j (F (j + 1) (integralSingularGenerator s a)) =
    F j ((integralChains X).d (j + 1) j (integralSingularGenerator s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (integralChains X).X j => a.down • c) (hunit j s)

def integralSubdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (integralChains X)) (integralBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(integralSimplex n, X)) :=
    integralTupleRealization n (n + 1) s
      (integralOrderedPrism (integralSimplexBarycenter n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let T (n : Nat) : (integralChains X).X n ⟶ (integralChains X).X (n + 1) :=
    letI : MulAction Int ((integralChains X).X (n + 1)) :=
      ((integralChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (integralChains X).X (n + 1)) Int
        (fun s : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X (n + 1)) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (integralChains X).X i ⟶ (integralChains X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (integralChains X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
      T n (integralSingularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((integralChains X).X (n + 1)) :=
      ((integralChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X (n + 1)) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X (n + 1)) (R n t)))
      (integralChainCoordinates X n (integralSingularGenerator s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((integralChains X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(integralSimplex n, X)) :
      (integralBarycentricSubdivision X).f n (integralSingularGenerator s (ULift.up 1)) =
        integralTupleRealization n n s
          (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1)) := by
    let Q (t : C(integralSimplex n, X)) :=
      integralTupleRealization n n t
        (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1))
    let : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X n) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X n) (Q t)))
      (integralChainCoordinates X n (integralSingularGenerator s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((integralChains X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(integralSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) (n + 1) s
          (integralOrderedPrism (integralSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → integralSimplex n) :
        integralSimplexAffine w (integralSimplexBarycenter n k v) =
          integralSimplexBarycenter (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (integralSimplexBarycenter n)
        (integralSimplexBarycenter (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(integralSimplex n, X)) :
      integralSingularGenerator s (ULift.up 1) =
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
          (integralSingularGenerator s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (integralSingularGenerator s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change integralSingularGenerator s (ULift.up 1) =
          0 + (integralChains X).d 1 0 (T 0 (integralSingularGenerator s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f 0 (integralSingularGenerator s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
            (integralChains X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (integralChains X).d (n + 1) n
          (integralSingularGenerator s (ULift.up 1)) = _ at hd
        have htd : T n ((integralChains X).d (n + 1) n
            (integralSingularGenerator s (ULift.up 1))) =
          integralTupleRealization (n + 1) (n + 1) s
            (integralOrderedPrism (integralSimplexBarycenter (n + 1)) (n + 1)
              (integralOrderedBoundary (integralSimplex (n + 1)) (n + 1)
                (Finsupp.single (integralSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (integralSingularGenerator (s.comp (integralSimplexFace n i)))) =
              R n (s.comp (integralSimplexFace n i)) := by
            change T n
              (integralSingularGenerator (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (integralChains X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (integralTupleRealization (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (integralSimplexBarycenter (n + 1))
            (n + 1) (Finsupp.single (integralSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change integralSingularGenerator s (ULift.up 1) =
          T n ((integralChains X).d (n + 1) n (integralSingularGenerator s (ULift.up 1))) +
            (integralChains X).d (n + 2) (n + 1)
              (T (n + 1) (integralSingularGenerator s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f (n + 1)
              (integralSingularGenerator s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [integralTupleRealization_boundary]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (integralSingularGenerator s ) ( 𝟙 ((integralChains X).X n))) =
      (CategoryStruct.comp (integralSingularGenerator s ) (
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change integralSingularGenerator s a =
      (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
        (integralSingularGenerator s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (integralChains X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    integralChains X ⟶ integralChains X :=
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (integralChains X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  let T := integralSubdivisionPrism X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((integralChains X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

theorem integralSubdivision_small (U : I → Set X) (n : Nat)
    (c : (integralChains X).X n) (hc : c ∈ integralSmallChains U n) :
    (integralBarycentricSubdivision X).f n c ∈ integralSmallChains U n := by
  have hle : integralSmallChains U n ≤
      (integralSmallChains U n).comap ((integralBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (integralBarycentricSubdivision X).f n
      (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U n
    have hS : (integralBarycentricSubdivision X).f n
        (integralSingularGenerator s.val (ULift.up 1)) =
      integralTupleRealization n n s.val
        (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1)) := by
      let Q (t : C(integralSimplex n, X)) :=
        integralTupleRealization n n t
          (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1))
      let : MulAction Int ((integralChains X).X n) :=
        ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (integralChains X).X n) Int
        (fun t : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X n) (Q t)))
        (integralChainCoordinates X n (integralSingularGenerator s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((integralChains X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (integralChains X).X i) (hc : c ∈ integralSmallChains U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ integralSmallChains U j := by
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (integralChains X).X n)
      (hc : c ∈ integralSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ integralSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (integralChains X).X a)
      (hc : c ∈ integralSmallChains U a) :
      (integralSubdivisionPrism X).hom a b c ∈ integralSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : integralSmallChains U a ≤ (integralSmallChains U (a + 1)).comap
          ((integralSubdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralSubdivisionPrism X).hom a (a + 1)
          (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U (a + 1)
        have hgen : (integralSubdivisionPrism X).hom a (a + 1)
            (integralSingularGenerator s.val (ULift.up 1)) =
          integralTupleRealization a (a + 1) s.val
            (integralOrderedPrism (integralSimplexBarycenter a) (a + 1)
              (Finsupp.single (integralSimplexVertices a) 1)) := by
          let Q (t : C(integralSimplex a, X)) :=
            integralTupleRealization a (a + 1) t
              (integralOrderedPrism (integralSimplexBarycenter a) (a + 1)
                (Finsupp.single (integralSimplexVertices a) 1))
          let : MulAction Int ((integralChains X).X (a + 1)) :=
            ((integralChains X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [integralSubdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (integralChains X).X (a + 1)) Int
            (fun t : C(integralSimplex a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (integralChains X).X (a + 1)) (Q t)))
            (integralChainCoordinates X a (integralSingularGenerator s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((integralChains X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(integralSubdivisionPrism X).zero a b hab]
      exact (integralSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (integralSubdivisionPrism X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (integralChains X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ integralSmallChains U n := by
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hS (m : Nat) (s : C(integralSimplex m, X)) :
      (integralBarycentricSubdivision X).f m (integralSingularGenerator s (ULift.up 1)) =
        integralTupleRealization m m s
          (integralOrderedSubdivision (integralSimplexBarycenter m) (m + 1)
            (Finsupp.single (integralSimplexVertices m) 1)) := by
    let Q (t : C(integralSimplex m, X)) :=
      integralTupleRealization m m t
        (integralOrderedSubdivision (integralSimplexBarycenter m) (m + 1)
          (Finsupp.single (integralSimplexVertices m) 1))
    let : MulAction Int ((integralChains X).X m) :=
      ((integralChains X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X m) Int
      (fun t : C(integralSimplex m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X m) (Q t)))
      (integralChainCoordinates X m (integralSingularGenerator s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((integralChains X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(integralSimplex d, X))
      (b : integralOrderedChains (integralSimplex d) (m + 1)) :
      (integralBarycentricSubdivision X).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1) b) := by
    have he : ((integralBarycentricSubdivision X).f m).hom.comp
          (integralTupleRealization d m s) =
        (integralTupleRealization d m s).comp
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (integralBarycentricSubdivision X).f m
          (integralTupleRealization d m s (Finsupp.single w 1)) =
        integralTupleRealization d m s
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → integralSimplex m) :
          integralSimplexAffine w (integralSimplexBarycenter m k v) =
            integralSimplexBarycenter d k (integralSimplexAffine w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : integralSimplexAffine w ∘ integralSimplexVertices m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (integralSimplexBarycenter m)
          (integralSimplexBarycenter d) (integralSimplexAffine w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(integralSimplex d, X))
      (b : integralOrderedChains (integralSimplex d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          ((integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (integralBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (integralChains X).X m)
      (hb : b ∈ integralSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ integralSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(integralSimplex n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (integralSingularGenerator s (ULift.up 1)) ∈ integralSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (integralSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : IntegralSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (integralSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change integralSingularGenerator s (ULift.up 1) ∈ integralSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (integralSimplex (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (integralOrderedSubdivision (integralSimplexBarycenter (m + 1))
          (m + 2) ^ r) (Finsupp.single (integralSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (integralSimplexVertices (m + 1) i)
              (integralSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (integralSimplexVertices (m + 1) i).property
            (integralSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → integralSimplex (m + 1)) (hw : w ∈ b.support) :
            IntegralSmallSimplex U (s.comp (integralSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (integralSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (integralSimplexAffine w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (integralSimplexVertices (m + 1) 0)
          rw [integralSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : integralTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (integralSimplexVertices (m + 1)) 1) =
              integralSingularGenerator s (ULift.up 1) := by
          rw [integralTupleRealization_single, one_smul,
            integralSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change integralTupleRealization (m + 1) (m + 1) s b ∈ integralSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change integralTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ integralSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [integralTupleRealization_single]
        apply (integralSmallChains U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (integralChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ integralSmallChains U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := integralChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (integralSingularGenerator s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end SmoothR1H1.Topology
end

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/

section
open CategoryTheory Limits

universe u v

namespace SmoothR1H1.Topology

private theorem integralHomologyπ_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem integralSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (integralChains X).X n)
    (hc : (integralChains X).d n (n - 1) c = 0)
    (hsmall : c ∈ integralSmallChains U n)
    (b : (integralChains X).X (n + 1))
    (hb : (integralChains X).d (n + 1) n b = c) :
    ∃ b' : (integralChains X).X (n + 1),
      b' ∈ integralSmallChains U (n + 1) ∧
      (integralChains X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := integralChains X
  let S := integralSubdivisionIterate X k
  let H := integralIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (integralSmallChains U (n + 1)).add_mem hk
      (integralIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small integral chains induces an isomorphism in every degree. -/
theorem integralSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSmallChainInclusion U) n) := by
  let K := integralChains X
  let L := integralSmallChainComplex U
  let f := integralSmallChainInclusion U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := integralSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (integralHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := integralSubdivisionIterate X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (integralIteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same integral homology. -/
theorem integralSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (integralSmallChainInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

end SmoothR1H1.Topology
end

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/

section
open CategoryTheory Limits

universe u v

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (integralChains A).X n)
    (hc : c ∈ integralSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (integralSubspaceChains A).f n c ∈ integralSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : integralSmallChains V n ≤
      (integralSmallChains U n).comap ((integralSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (integralSingularGenerator_map s.val v)
    change (integralSubspaceChains A).f n (integralSingularGenerator s.val (ULift.up 1)) =
      integralSingularGenerator (v.comp s.val) (ULift.up 1) at he
    change (integralSubspaceChains A).f n (integralSingularGenerator s.val (ULift.up 1))
      ∈ integralSmallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def integralSmallSubspaceChains (U : I → Set X) (A : Set X) :
    integralSmallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      integralSmallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (integralSmallChains V n) := (integralSmallChains V n).module
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U n)
      (((integralSubspaceChains A).f n).hom.domRestrict (integralSmallChains V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((integralSubspaceChains A).comm i j)

theorem integralSmallSubspaceChains_inclusion (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallSubspaceChains U A ) ( integralSmallChainInclusion U)) =
      (CategoryStruct.comp (integralSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        integralSubspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (integralSmallSubspaceChains U A) := by
  let : Mono (integralSubspaceChains A) := integralSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((integralSubspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev integralSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralSmallSubspaceChains U A)

abbrev integralSmallRelativeProjection (U : I → Set X) (A : Set X) :
    integralSmallChainComplex U ⟶ integralSmallRelativeChains U A :=
  cokernel.π (integralSmallSubspaceChains U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def integralSmallRelativeComparison (U : I → Set X) (A : Set X) :
    integralSmallRelativeChains U A ⟶ integralRelativeChains A :=
  cokernel.map (integralSmallSubspaceChains U A) (integralSubspaceChains A)
    (integralSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (integralSmallChainInclusion U) (integralSmallSubspaceChains_inclusion U A)

theorem integralSmallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallRelativeProjection U A ) ( integralSmallRelativeComparison U A)) =
      (CategoryStruct.comp (integralSmallChainInclusion U ) ( integralRelativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (integralSmallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (integralSmallSubspaceChains U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ integralPairSequence A :=
    { τ₁ := integralSmallChainInclusion V
      τ₂ := integralSmallChainInclusion U
      τ₃ := integralSmallRelativeComparison U A
      comm₁₂ := integralSmallSubspaceChains_inclusion U A
      comm₂₃ := (integralSmallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (integralPairSequence_shortExact A)
    (integralSmallChainInclusion_quasiIso V hV hcoverV)
    (integralSmallChainInclusion_quasiIso U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSmallRelativeComparison U A) n) := by
  let := integralSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end SmoothR1H1.Topology
end

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/

section
open CategoryTheory Limits

universe u

namespace SmoothR1H1.Topology

private theorem integralCokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)))
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : (CategoryStruct.comp (πf.f n ) ( r.f n)) = (CategoryStruct.comp (q.f n ) ( πg.f n)) :=
    congrArg (fun k => k.f n) (cokernel.π_desc f ((CategoryStruct.comp (q ) ( cokernel.π g))) _)
  have hker {C D : ChainComplex (ModuleCat.{u} Int) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Type u} [TopologicalSpace X]

/-- The canonical excision map for a two-member open cover is an integral
homology isomorphism, including degree zero. -/
theorem integral_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := integralSmallChainInclusion UA
  let jB := integralSmallChainInclusion UB
  let j := integralSmallChainInclusion U
  let : IsIso jA := integralSmallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := integralSmallChainInclusion_isIso_of_univ UB false hUB
  let f := integralSubspaceChains AB
  let g := integralSmallSubspaceChains U A
  let q := (CategoryStruct.comp (inv jB ) ( integralSmallSubspaceChains U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := integralChainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( integralSubspaceChains A)) :=
    integralSmallSubspaceChains_inclusion U A
  have hq : (CategoryStruct.comp (q ) ( j)) = integralSubspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, integralSmallSubspaceChains_inclusion U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( integralSubspaceChains B)) = (CategoryStruct.comp (t ) ( integralSubspaceChains A)) := by
    change (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _)) =
      (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := integralSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (integralChains B).X m) :
      j.f m (q.f m b) = (integralSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (integralSmallChainComplex UA).X m) :
      j.f m (g.f m a') = (integralSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (integralSmallChainComplex U).X m) :
      ∃ (b : (integralChains B).X m) (c : (integralSmallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((integralSubspaceChains A).f m).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f m).hom := by
      rw [← integralSmallChains_two_eq_sup A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [hqval, hgval]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (integralChains B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (integralSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := integralCokernelMap_isIso f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have hcoverU : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := integralSmallRelativeComparison U A
  have hr : (CategoryStruct.comp (integralRelativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( integralSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = integralRelativeMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (integralRelativeProjection AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      integralSmallRelativeComparison_projection, ← Category.assoc, hq]
    exact (integralRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    integralSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end SmoothR1H1.Topology
end

end FzIntegralExcision

noncomputable section FzIntegralMayerVietoris

/-
# Relative Mayer--Vietoris chain algebra

For two subsets `A,B` of a space, this file builds the actual intermediate
quotient

`C(B)/C(A ∩ B) -> C(X)/C(A) -> Q(A,B)`

and the signed map from the two relative complexes into `Q(A,B)`.  The
degreewise exactness is proved from the free singular-chain support
identities.  The subsequent comparison of `Q(A,B)` with the relative complex
of `A ∪ B` is an excision theorem and is deliberately kept separate.
-/

section
open CategoryTheory Limits HomologicalComplex

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

def integralNestedInclusion {A B : Set X} (h : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a => ⟨a.val, h a.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def integralNestedChains {A B : Set X} (h : A ⊆ B) :
    integralChains A ⟶ integralChains B :=
  integralChainsFunctor.map (integralNestedInclusion h)

@[simp]
theorem integralNestedChains_subspaceChains {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (integralNestedChains h ) ( integralSubspaceChains B)) = integralSubspaceChains A := by
  rw [integralNestedChains, integralSubspaceChains, ← integralChainsFunctor.map_comp]
  rfl

def integralRelativeRestriction {A B : Set X} (h : A ⊆ B) :
    integralRelativeChains A ⟶ integralRelativeChains B :=
  integralRelativeMap (ContinuousMap.id X) (show Set.MapsTo (ContinuousMap.id X) A B from
    fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)

@[simp]
theorem integralRelativeRestriction_projection {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (integralRelativeProjection A ) ( integralRelativeRestriction h)) =
      integralRelativeProjection B := by
  change (CategoryStruct.comp (integralRelativeProjection A ) (
    integralRelativeMap (ContinuousMap.id X) _)) = integralRelativeProjection B
  have hm := integralRelativeMap_projection (ContinuousMap.id X)
    (A := A) (B := B)
    (show Set.MapsTo (ContinuousMap.id X) A B from
      fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)
  rw [hm]
  change (CategoryStruct.comp (integralChainsFunctor.map (𝟙 (TopCat.of X)) ) ( integralRelativeProjection B)) = _
  simp

def integralPairInclusion (A B : Set X) :
    integralRelativeChains ((Subtype.val : B → X) ⁻¹' A) ⟶
      integralRelativeChains A :=
  integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
      (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)

@[simp]
theorem integralPairInclusion_projection (A B : Set X) :
    (CategoryStruct.comp (integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A) ) (
        integralPairInclusion A B)) =
      (CategoryStruct.comp (integralSubspaceChains B ) ( integralRelativeProjection A)) := by
  change (CategoryStruct.comp (integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A) ) (
    integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) _)) = _
  have hm := integralRelativeMap_projection
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
    (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)
  rw [hm]
  rfl

abbrev integralSumQuotient (A B : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralPairInclusion A B)

abbrev integralSumProjection (A B : Set X) :
    integralRelativeChains A ⟶ integralSumQuotient A B :=
  cokernel.π (integralPairInclusion A B)

def integralSumAmbientProjection (A B : Set X) :
    integralChains X ⟶ integralSumQuotient A B :=
  (CategoryStruct.comp (integralRelativeProjection A ) ( integralSumProjection A B))

@[simp]
theorem integralSubspace_sumAmbientProjection_left (A B : Set X) :
    (CategoryStruct.comp (integralSubspaceChains A ) ( integralSumAmbientProjection A B)) = 0 := by
  simp [integralSumAmbientProjection, ← Category.assoc]

@[simp]
theorem integralSubspace_sumAmbientProjection_right (A B : Set X) :
    (CategoryStruct.comp (integralSubspaceChains B ) ( integralSumAmbientProjection A B)) = 0 := by
  rw [integralSumAmbientProjection, ← Category.assoc,
    ← integralPairInclusion_projection, Category.assoc,
    cokernel.condition, comp_zero]

theorem integralProjection_surjective {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) :
    Function.Surjective ((cokernel.π f).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem integralProjection_eq_zero_iff
    {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) (x : D.X n) :
    (cokernel.π f).f n x = 0 ↔ ∃ y, f.f n y = x := by
  have h := (ShortComplex.cokernelSequence_exact f).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).mp h x
  · rintro ⟨y, rfl⟩
    exact congrArg (fun q => q.f n y) (cokernel.condition f)

theorem integralPairInclusion_injective (A B : Set X) (n : Nat) :
    Function.Injective ((integralPairInclusion A B).f n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨b, rfl⟩ := integralProjection_surjective
    (integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) n x
  have hn := congrArg (fun f => f.f n b) (integralPairInclusion_projection A B)
  change (integralPairInclusion A B).f n
      ((integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A)).f n b) =
    (integralRelativeProjection A).f n ((integralSubspaceChains B).f n b) at hn
  rw [hn] at hx
  obtain ⟨a, ha⟩ := (integralProjection_eq_zero_iff
    (integralSubspaceChains A) n _).mp hx
  have hb : (integralSubspaceChains B).f n b ∈
      LinearMap.range ((integralSubspaceChains A).f n).hom := ⟨a, ha⟩
  have hb' : b ∈ LinearMap.range
      ((integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom :=
    (integralSubspaceChains_range_preimage A B n b).mp hb
  exact (integralProjection_eq_zero_iff
    (integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) n _).mpr hb'

instance integralPairInclusion_mono (A B : Set X) :
    Mono (integralPairInclusion A B) :=
  HomologicalComplex.mono_of_mono_f _ (fun n =>
    (ModuleCat.mono_iff_injective _).mpr (integralPairInclusion_injective A B n))

theorem integralSumAmbientProjection_eq_zero_iff (A B : Set X) (n : Nat)
    (x : (integralChains X).X n) :
    (integralSumAmbientProjection A B).f n x = 0 ↔
      ∃ a : (integralChains A).X n, ∃ b : (integralChains B).X n,
        x = (integralSubspaceChains A).f n a +
          (integralSubspaceChains B).f n b := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (integralProjection_eq_zero_iff
      (integralPairInclusion A B) n _).mp hx
    obtain ⟨b, rfl⟩ := integralProjection_surjective
      (integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) n y
    have hn := congrArg (fun f => f.f n b) (integralPairInclusion_projection A B)
    change (integralPairInclusion A B).f n
        ((integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A)).f n b) =
      (integralRelativeProjection A).f n ((integralSubspaceChains B).f n b) at hn
    rw [hn] at hy
    have hz : (integralRelativeProjection A).f n
        (x - (integralSubspaceChains B).f n b) = 0 := by
      rw [map_sub, hy]
      exact sub_self _
    obtain ⟨a, ha⟩ := (integralProjection_eq_zero_iff
      (integralSubspaceChains A) n _).mp hz
    exact ⟨a, b, (sub_eq_iff_eq_add.mp ha.symm)⟩
  · rintro ⟨a, b, rfl⟩
    rw [map_add]
    have ha := congrArg (fun f => f.f n a)
      (integralSubspace_sumAmbientProjection_left A B)
    have hb := congrArg (fun f => f.f n b)
      (integralSubspace_sumAmbientProjection_right A B)
    exact (congrArg₂ (· + ·) ha hb).trans (zero_add 0)

def integralSumRightProjection (A B : Set X) :
    integralRelativeChains B ⟶ integralSumQuotient A B :=
  cokernel.desc (integralSubspaceChains B) (integralSumAmbientProjection A B)
    (integralSubspace_sumAmbientProjection_right A B)

@[simp]
theorem integralProjection_sumRightProjection (A B : Set X) :
    (CategoryStruct.comp (integralRelativeProjection B ) ( integralSumRightProjection A B)) =
      integralSumAmbientProjection A B :=
  cokernel.π_desc _ _ _

def integralUnionRestriction (A B : Set X) :
    integralRelativeChains (A ∩ B) ⟶
      integralRelativeChains A ⊞ integralRelativeChains B :=
  biprod.lift
    (integralRelativeRestriction (Set.inter_subset_left : A ∩ B ⊆ A))
    (integralRelativeRestriction (Set.inter_subset_right : A ∩ B ⊆ B))

def integralSumDifference (A B : Set X) :
    integralRelativeChains A ⊞ integralRelativeChains B ⟶
      integralSumQuotient A B :=
  biprod.desc (integralSumProjection A B) (-integralSumRightProjection A B)

theorem integralUnionRestriction_sumDifference (A B : Set X) :
    (CategoryStruct.comp (integralUnionRestriction A B ) ( integralSumDifference A B)) = 0 := by
  rw [integralUnionRestriction, integralSumDifference, biprod.lift_desc,
    Preadditive.comp_neg, ← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  apply (cancel_epi (integralRelativeProjection (A ∩ B))).mp
  simp only [← Category.assoc, integralRelativeRestriction_projection,
    integralProjection_sumRightProjection]
  rfl

def integralRelativeMayerVietoris (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (integralUnionRestriction A B) (integralSumDifference A B)
    (integralUnionRestriction_sumDifference A B)

theorem integralBiprod_component_ext {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    {n : Nat} {x y : (C ⊞ D).X n}
    (h₁ : (biprod.fst : C ⊞ D ⟶ C).f n x =
      (biprod.fst : C ⊞ D ⟶ C).f n y)
    (h₂ : (biprod.snd : C ⊞ D ⟶ D).f n x =
      (biprod.snd : C ⊞ D ⟶ D).f n y) :
    x = y := by
  have ht (z : (C ⊞ D).X n) := congrArg (fun f => f z) (biprod_total_f C D n)
  exact (ht x).symm.trans ((congrArg₂ (· + ·)
    (congrArg ((biprod.inl : C ⟶ C ⊞ D).f n) h₁)
    (congrArg ((biprod.inr : D ⟶ C ⊞ D).f n) h₂)).trans (ht y))

theorem integralSumDifference_apply (A B : Set X) (n : Nat)
    (y : (integralRelativeChains A ⊞ integralRelativeChains B).X n) :
    (integralSumDifference A B).f n y =
      (integralSumProjection A B).f n
        ((biprod.fst : integralRelativeChains A ⊞ integralRelativeChains B ⟶
          integralRelativeChains A).f n y) -
      (integralSumRightProjection A B).f n
        ((biprod.snd : integralRelativeChains A ⊞ integralRelativeChains B ⟶
          integralRelativeChains B).f n y) := by
  have h : integralSumDifference A B =
      (CategoryStruct.comp (biprod.fst ) ( integralSumProjection A B)) -
        (CategoryStruct.comp (biprod.snd ) ( integralSumRightProjection A B)) := by
    apply biprod.hom_ext' <;> simp [integralSumDifference, Preadditive.comp_sub]
  exact congrArg (fun f => f.f n y) h

theorem integralUnionRestriction_injective (A B : Set X) (n : Nat) :
    Function.Injective ((integralUnionRestriction A B).f n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨c, rfl⟩ := integralProjection_surjective
    (integralSubspaceChains (A ∩ B)) n x
  have hA : (integralRelativeProjection A).f n c = 0 := by
    have h := congrArg (fun f => f.f n c)
      (show (CategoryStruct.comp (integralRelativeProjection (A ∩ B) ) ( (CategoryStruct.comp (integralUnionRestriction A B ) (
        biprod.fst)))) = integralRelativeProjection A by
        rw [integralUnionRestriction, biprod.lift_fst,
          integralRelativeRestriction_projection])
    exact h.symm.trans ((congrArg
      ((biprod.fst : integralRelativeChains A ⊞ integralRelativeChains B ⟶
        integralRelativeChains A).f n) hx).trans (map_zero _))
  have hB : (integralRelativeProjection B).f n c = 0 := by
    have h := congrArg (fun f => f.f n c)
      (show (CategoryStruct.comp (integralRelativeProjection (A ∩ B) ) ( (CategoryStruct.comp (integralUnionRestriction A B ) (
        biprod.snd)))) = integralRelativeProjection B by
        rw [integralUnionRestriction, biprod.lift_snd,
          integralRelativeRestriction_projection])
    exact h.symm.trans ((congrArg
      ((biprod.snd : integralRelativeChains A ⊞ integralRelativeChains B ⟶
        integralRelativeChains B).f n) hx).trans (map_zero _))
  obtain ⟨a, ha⟩ := (integralProjection_eq_zero_iff
    (integralSubspaceChains A) n _).mp hA
  obtain ⟨b, hb⟩ := (integralProjection_eq_zero_iff
    (integralSubspaceChains B) n _).mp hB
  have hc : c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ⊓
      LinearMap.range ((integralSubspaceChains B).f n).hom :=
    ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [integralSubspaceChains_range_inf] at hc
  exact (integralProjection_eq_zero_iff
    (integralSubspaceChains (A ∩ B)) n c).mpr hc

theorem integralRelativeMayerVietoris_shortExact (A B : Set X) :
    (integralRelativeMayerVietoris A B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    let y' : (integralRelativeChains A ⊞ integralRelativeChains B).X n := y
    obtain ⟨u, hu⟩ := integralProjection_surjective
      (integralSubspaceChains A) n
      ((biprod.fst : integralRelativeChains A ⊞ integralRelativeChains B ⟶
        integralRelativeChains A).f n y')
    obtain ⟨v, hv⟩ := integralProjection_surjective
      (integralSubspaceChains B) n
      ((biprod.snd : integralRelativeChains A ⊞ integralRelativeChains B ⟶
        integralRelativeChains B).f n y')
    have hdiff : (integralSumAmbientProjection A B).f n (u - v) = 0 := by
      change (integralSumDifference A B).f n y' = 0 at hy
      have happly := integralSumDifference_apply A B n y'
      rw [happly, ← hu, ← hv] at hy
      have hA : (integralSumProjection A B).f n
          ((integralRelativeProjection A).f n u) =
          (integralSumAmbientProjection A B).f n u := rfl
      have hB := congrArg (fun f => f.f n v)
        (integralProjection_sumRightProjection A B)
      change (integralSumRightProjection A B).f n
          ((integralRelativeProjection B).f n v) =
        (integralSumAmbientProjection A B).f n v at hB
      rw [map_sub, ← hA, ← hB]
      exact hy
    obtain ⟨a, b, hab⟩ :=
      (integralSumAmbientProjection_eq_zero_iff A B n (u - v)).mp hdiff
    let w := u - (integralSubspaceChains A).f n a
    have hw : w = v + (integralSubspaceChains B).f n b := by
      dsimp [w]
      rw [sub_eq_iff_eq_add.mp hab]
      abel
    refine ⟨(integralRelativeProjection (A ∩ B)).f n w, ?_⟩
    apply integralBiprod_component_ext
    · have h := congrArg (fun f => f.f n w)
        (show (CategoryStruct.comp (integralRelativeProjection (A ∩ B) ) ( (CategoryStruct.comp (integralUnionRestriction A B ) (
          biprod.fst)))) = integralRelativeProjection A by
          rw [integralUnionRestriction, biprod.lift_fst,
            integralRelativeRestriction_projection])
      change (biprod.fst : integralRelativeChains A ⊞ integralRelativeChains B ⟶
        integralRelativeChains A).f n
        ((integralUnionRestriction A B).f n
          ((integralRelativeProjection (A ∩ B)).f n w)) = _
      refine h.trans ?_
      change (integralRelativeProjection A).f n
        (u - (integralSubspaceChains A).f n a) = _
      rw [map_sub,
        (integralProjection_eq_zero_iff (integralSubspaceChains A) n _).mpr ⟨a, rfl⟩,
        sub_zero, hu]
    · have h := congrArg (fun f => f.f n w)
        (show (CategoryStruct.comp (integralRelativeProjection (A ∩ B) ) ( (CategoryStruct.comp (integralUnionRestriction A B ) (
          biprod.snd)))) = integralRelativeProjection B by
          rw [integralUnionRestriction, biprod.lift_snd,
            integralRelativeRestriction_projection])
      change (biprod.snd : integralRelativeChains A ⊞ integralRelativeChains B ⟶
        integralRelativeChains B).f n
        ((integralUnionRestriction A B).f n
          ((integralRelativeProjection (A ∩ B)).f n w)) = _
      refine h.trans ?_
      rw [hw, map_add,
        (integralProjection_eq_zero_iff (integralSubspaceChains B) n _).mpr ⟨b, rfl⟩,
        add_zero, hv]
  · exact (ModuleCat.mono_iff_injective _).mpr
      (integralUnionRestriction_injective A B n)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨a, rfl⟩ := integralProjection_surjective (integralPairInclusion A B) n z
    refine ⟨(biprod.inl : integralRelativeChains A ⟶ _).f n a, ?_⟩
    exact congrArg (fun f => f.f n a)
      (show (CategoryStruct.comp (biprod.inl ) ( integralSumDifference A B)) = integralSumProjection A B by
        simp [integralSumDifference])

def integralSumComparison (A B : Set X) :
    integralSumQuotient A B ⟶ integralRelativeChains (A ∪ B) :=
  cokernel.desc (integralPairInclusion A B)
    (integralRelativeRestriction (Set.subset_union_left : A ⊆ A ∪ B)) (by
      apply (cancel_epi
        (integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A))).mp
      rw [← Category.assoc, integralPairInclusion_projection, Category.assoc,
        integralRelativeRestriction_projection,
        ← integralNestedChains_subspaceChains
          (Set.subset_union_right : B ⊆ A ∪ B), Category.assoc,
        cokernel.condition]
      simp
    )

@[simp]
theorem integralSumProjection_comparison (A B : Set X) :
    (CategoryStruct.comp (integralSumProjection A B ) ( integralSumComparison A B)) =
      integralRelativeRestriction (Set.subset_union_left : A ⊆ A ∪ B) :=
  cokernel.π_desc _ _ _

end SmoothR1H1.Topology
end

end FzIntegralMayerVietoris

noncomputable section FzIntegralMayerVietorisExcision

/-
# The nested relative short exact sequence

For `A ⊆ B ⊆ X`, the actual relative chains of `B` modulo the chains in `A`
map into `C(X)/C(A)`, followed by the identity-induced map to `C(X)/C(B)`.
This sequence is proved degreewise from singular-chain representatives.
-/

section
open CategoryTheory Limits HomologicalComplex

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

def integralNestedRelativePairSequence (A B : Set X) (h : A ⊆ B) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (integralPairInclusion A B) (integralRelativeRestriction h)
    (by
      apply (cancel_epi
        (integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A))).mp
      rw [← Category.assoc, integralPairInclusion_projection, Category.assoc,
        integralRelativeRestriction_projection,
        cokernel.condition]
      simp)

theorem integralNestedRelativePairSequence_shortExact
    (A B : Set X) (h : A ⊆ B) :
    (integralNestedRelativePairSequence A B h).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    obtain ⟨c, hc⟩ := integralProjection_surjective
      (integralSubspaceChains A) n y
    have hz : (integralRelativeProjection B).f n c = 0 := by
      have hp := congrArg (fun f => f.f n c)
        (integralRelativeRestriction_projection h)
      change (integralRelativeRestriction h).f n
          ((integralRelativeProjection A).f n c) =
        (integralRelativeProjection B).f n c at hp
      rw [hc] at hp
      exact hp.symm.trans (by
        change (integralRelativeRestriction h).f n y = 0 at hy
        exact hy)
    obtain ⟨b, hb⟩ := (integralProjection_eq_zero_iff
      (integralSubspaceChains B) n c).mp hz
    refine ⟨(integralRelativeProjection
      ((Subtype.val : B → X) ⁻¹' A)).f n b, ?_⟩
    · have hp := congrArg (fun f => f.f n b)
        (integralPairInclusion_projection A B)
      change (integralPairInclusion A B).f n
          ((integralRelativeProjection
            ((Subtype.val : B → X) ⁻¹' A)).f n b) = y
      change (integralPairInclusion A B).f n
          ((integralRelativeProjection
            ((Subtype.val : B → X) ⁻¹' A)).f n b) =
        (integralRelativeProjection A).f n ((integralSubspaceChains B).f n b) at hp
      rw [hp, hb]
      exact hc
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact integralPairInclusion_injective A B n
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨c, hc⟩ := integralProjection_surjective
      (integralSubspaceChains B) n y
    refine ⟨(integralRelativeProjection A).f n c, ?_⟩
    have hp := congrArg (fun f => f.f n c)
      (integralRelativeRestriction_projection h)
    change (integralRelativeRestriction h).f n
        ((integralRelativeProjection A).f n c) =
      (integralRelativeProjection B).f n c at hp
    exact hp.trans hc

def integralUnionMemberHomeomorph (A B : Set X) :
    B ≃ₜ ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) where
  toFun b := ⟨⟨b.val, Or.inr b.property⟩, b.property⟩
  invFun b := ⟨b.val.val, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def integralUnionIntersectionHomeomorph (A B : Set X) :
    ((Subtype.val : B → X) ⁻¹' A) ≃ₜ
      ((Subtype.val : ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) → ↥(A ∪ B)) ⁻¹'
        ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A)) where
  toFun a := ⟨integralUnionMemberHomeomorph A B a.val, a.property⟩
  invFun a := ⟨(integralUnionMemberHomeomorph A B).symm a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((integralUnionMemberHomeomorph A B).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((integralUnionMemberHomeomorph A B).symm.continuous.comp
    continuous_subtype_val).subtype_mk _

def integralUnionExcisionSourceIso (A B : Set X) :
    integralRelativeChains ((Subtype.val : B → X) ⁻¹' A) ≅
      integralRelativeChains
        ((Subtype.val : ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) → ↥(A ∪ B)) ⁻¹'
          ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A)) :=
  cokernel.mapIso _ _
    (integralChainsFunctor.mapIso
      (TopCat.isoOfHomeo (integralUnionIntersectionHomeomorph A B)))
    (integralChainsFunctor.mapIso
      (TopCat.isoOfHomeo (integralUnionMemberHomeomorph A B))) (by
      simp only [Functor.mapIso_hom, integralSubspaceChains, ← Functor.map_comp]
      rfl)

def integralUnionLeftComparison (A B : Set X) :
    integralRelativeChains ((Subtype.val : B → X) ⁻¹' A) ⟶
      integralRelativeChains ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) :=
  integralRelativeMap
    (⟨fun b => ⟨b.val, Or.inr b.property⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(B, ↥(A ∪ B)))
    (show Set.MapsTo _ ((Subtype.val : B → X) ⁻¹' A)
      ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) from fun _ hx => hx)

@[simp]
theorem integralUnionLeftComparison_projection (A B : Set X) :
    (CategoryStruct.comp (integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A) ) (
      integralUnionLeftComparison A B)) =
        (CategoryStruct.comp (integralNestedChains (Set.subset_union_right : B ⊆ A ∪ B) ) (
          integralRelativeProjection ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A))) := by
  exact integralRelativeMap_projection _ _

theorem integralUnionLeftComparison_toRelative (A B : Set X) :
    (CategoryStruct.comp (integralUnionLeftComparison A B ) ( integralPairInclusion A (A ∪ B))) =
      integralPairInclusion A B := by
  apply (cancel_epi (integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A))).mp
  rw [← Category.assoc, integralUnionLeftComparison_projection,
    Category.assoc, integralPairInclusion_projection,
    ← Category.assoc, integralNestedChains_subspaceChains,
    integralPairInclusion_projection]

theorem integralUnionLeftComparison_homology_isIso
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralUnionLeftComparison A B) n) := by
  let UA : Set ↥(A ∪ B) := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A
  let UB : Set ↥(A ∪ B) := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B
  let e := integralPairInclusion UA UB
  have hcover : UA ∪ UB = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    exact x.property
  let : IsIso (HomologicalComplex.homologyMap e n) :=
    integral_open_cover_excision UA UB (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val) hcover n
  have hfactor : (CategoryStruct.comp ((integralUnionExcisionSourceIso A B).hom ) ( e)) =
      integralUnionLeftComparison A B := by
    apply (cancel_epi
      (integralRelativeProjection ((Subtype.val : B → X) ⁻¹' A))).mp
    simp only [integralUnionExcisionSourceIso, cokernel.mapIso_hom, cokernel.map,
      cokernel.π_desc_assoc, Functor.mapIso_hom]
    dsimp only [e, UA, UB]
    rw [Category.assoc, integralPairInclusion_projection,
      integralUnionLeftComparison_projection, ← Category.assoc]
    dsimp only [integralSubspaceChains]
    rw [← integralChainsFunctor.map_comp]
    rfl
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

def integralSumComparisonDiagram (A B : Set X) :
    ShortComplex.cokernelSequence (integralPairInclusion A B) ⟶
      integralNestedRelativePairSequence A (A ∪ B) Set.subset_union_left where
  τ₁ := integralUnionLeftComparison A B
  τ₂ := 𝟙 _
  τ₃ := integralSumComparison A B
  comm₁₂ := by
    change (CategoryStruct.comp (integralUnionLeftComparison A B ) ( integralPairInclusion A (A ∪ B))) =
      (CategoryStruct.comp (integralPairInclusion A B ) ( 𝟙 _))
    rw [Category.comp_id, integralUnionLeftComparison_toRelative]
  comm₂₃ := by
    change (CategoryStruct.comp (𝟙 _ ) ( integralRelativeRestriction Set.subset_union_left)) =
      (CategoryStruct.comp (integralSumProjection A B ) ( integralSumComparison A B))
    rw [Category.id_comp, integralSumProjection_comparison]

/-- The intermediate quotient computes the relative homology of the union. -/
theorem integralSumComparison_quasiIso
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (integralSumComparison A B) := by
  have hS : (ShortComplex.cokernelSequence (integralPairInclusion A B)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralPairInclusion_mono A B }
  have hleft : QuasiIso (integralUnionLeftComparison A B) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact integralUnionLeftComparison_homology_isIso A B hA hB n
  have hid : QuasiIso (𝟙 (integralRelativeChains A)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (integralSumComparisonDiagram A B) hS
    (integralNestedRelativePairSequence_shortExact A (A ∪ B) Set.subset_union_left)
    hleft hid

theorem integralSumComparison_homology_isIso
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSumComparison A B) n) := by
  let := integralSumComparison_quasiIso A B hA hB
  infer_instance

end SmoothR1H1.Topology
end

end FzIntegralMayerVietorisExcision

noncomputable section FzIntegralSupportMayerVietoris

/-
# Integral relative homology with closed supports

The support restriction maps are induced by the identity of the ambient
space.  The intermediate relative chain sequence and the canonical excision
comparison give the Mayer--Vietoris exactness used to glue support classes.
-/

section
open CategoryTheory Limits HomologicalComplex

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

abbrev integralSupportChains (K : Set X) := integralRelativeChains Kᶜ

abbrev integralSupportHomology (K : Set X) (n : Nat) :=
  integralRelativeHomology Kᶜ n

def integralSupportRestriction {K L : Set X} (h : K ⊆ L) :
    integralSupportChains L ⟶ integralSupportChains K :=
  integralRelativeRestriction (Set.compl_subset_compl.mpr h)

@[simp]
theorem integralSupportRestriction_projection {K L : Set X} (h : K ⊆ L) :
    (CategoryStruct.comp (integralRelativeProjection Lᶜ ) ( integralSupportRestriction h)) =
      integralRelativeProjection Kᶜ :=
  integralRelativeRestriction_projection _

@[simp]
theorem integralSupportRestriction_comp {K L D : Set X}
    (hKL : K ⊆ L) (hLD : L ⊆ D) :
    (CategoryStruct.comp (integralSupportRestriction hLD ) ( integralSupportRestriction hKL)) =
      integralSupportRestriction (hKL.trans hLD) := by
  apply (cancel_epi (integralRelativeProjection Dᶜ)).mp
  simp only [← Category.assoc, integralSupportRestriction_projection]

def integralSupportHomologyRestriction {K L : Set X} (h : K ⊆ L) (n : Nat) :
    integralSupportHomology L n ⟶ integralSupportHomology K n :=
  homologyMap (integralSupportRestriction h) n

@[simp]
theorem integralSupportHomologyRestriction_comp {K L D : Set X}
    (hKL : K ⊆ L) (hLD : L ⊆ D) (n : Nat) :
    (CategoryStruct.comp (integralSupportHomologyRestriction hLD n ) ( integralSupportHomologyRestriction hKL n)) =
      integralSupportHomologyRestriction (hKL.trans hLD) n := by
  rw [integralSupportHomologyRestriction, integralSupportHomologyRestriction,
    ← homologyMap_comp, integralSupportRestriction_comp]
  rfl

def integralRelativeSetIso {A B : Set X} (h : A = B) :
    integralRelativeChains A ≅ integralRelativeChains B :=
  eqToIso (congrArg integralRelativeChains h)

@[simp]
theorem integralRelativeSetIso_projection {A B : Set X} (h : A = B) :
    (CategoryStruct.comp (integralRelativeProjection A ) ( (integralRelativeSetIso h).hom)) =
      integralRelativeProjection B := by
  subst B
  simp [integralRelativeSetIso]

def integralSupportUnionMap (K L : Set X) :
    integralSupportChains (K ∪ L) ⟶ integralSupportChains K ⊞ integralSupportChains L :=
  biprod.lift (integralSupportRestriction (Set.subset_union_left : K ⊆ K ∪ L))
    (integralSupportRestriction (Set.subset_union_right : L ⊆ K ∪ L))

def integralSupportIntermediateSequence (K L : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (integralSupportUnionMap K L) (integralSumDifference Kᶜ Lᶜ) (by
    rw [integralSupportUnionMap, integralSumDifference, biprod.lift_desc,
      Preadditive.comp_neg, ← sub_eq_add_neg]
    apply sub_eq_zero.mpr
    apply (cancel_epi (integralRelativeProjection (K ∪ L)ᶜ)).mp
    simp only [← Category.assoc, integralSupportRestriction_projection,
      integralProjection_sumRightProjection]
    rfl)

def integralSupportIntermediateSequenceIso (K L : Set X) :
    integralRelativeMayerVietoris Kᶜ Lᶜ ≅ integralSupportIntermediateSequence K L :=
  ShortComplex.isoMk (integralRelativeSetIso (Set.compl_union K L).symm)
    (Iso.refl _) (Iso.refl _) (by
      change (CategoryStruct.comp ((integralRelativeSetIso (Set.compl_union K L).symm).hom ) (
          integralSupportUnionMap K L)) = (CategoryStruct.comp (integralUnionRestriction Kᶜ Lᶜ ) ( 𝟙 _))
      rw [Category.comp_id]
      apply (cancel_epi (integralRelativeProjection (Kᶜ ∩ Lᶜ))).mp
      apply biprod.hom_ext
      · simp only [Category.assoc, integralUnionRestriction,
          integralSupportUnionMap, biprod.lift_fst, integralRelativeRestriction_projection]
        rw [← Category.assoc, integralRelativeSetIso_projection,
          integralSupportRestriction_projection]
      · simp only [Category.assoc, integralUnionRestriction,
          integralSupportUnionMap, biprod.lift_snd, integralRelativeRestriction_projection]
        rw [← Category.assoc, integralRelativeSetIso_projection,
          integralSupportRestriction_projection]) (by
      simp [integralSupportIntermediateSequence, integralRelativeMayerVietoris])

theorem integralSupportIntermediateSequence_shortExact (K L : Set X) :
    (integralSupportIntermediateSequence K L).ShortExact :=
  ShortComplex.shortExact_of_iso (integralSupportIntermediateSequenceIso K L)
    (integralRelativeMayerVietoris_shortExact Kᶜ Lᶜ)

def integralSupportIntersectionHomologyIso
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat) :
    (integralSumQuotient Kᶜ Lᶜ).homology n ≅ integralSupportHomology (K ∩ L) n := by
  let : IsIso (homologyMap (integralSumComparison Kᶜ Lᶜ) n) :=
    integralSumComparison_homology_isIso Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl n
  exact asIso (homologyMap (integralSumComparison Kᶜ Lᶜ) n) ≪≫
    (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
      (integralRelativeSetIso (Set.compl_inter K L).symm)

theorem integralHomologyBiprod_ext
    (C D : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat)
    {a b : (C ⊞ D).homology n}
    (h₁ : homologyMap (biprod.fst : C ⊞ D ⟶ C) n a =
      homologyMap (biprod.fst : C ⊞ D ⟶ C) n b)
    (h₂ : homologyMap (biprod.snd : C ⊞ D ⟶ D) n a =
      homologyMap (biprod.snd : C ⊞ D ⟶ D) n b) : a = b := by
  have ht : (CategoryStruct.comp (homologyMap (biprod.fst : C ⊞ D ⟶ C) n ) ( homologyMap biprod.inl n)) +
      (CategoryStruct.comp (homologyMap (biprod.snd : C ⊞ D ⟶ D) n ) ( homologyMap biprod.inr n)) = 𝟙 _ := by
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add,
      biprod.total, homologyMap_id]
  have he : homologyMap (biprod.inl : C ⟶ C ⊞ D) n
        (homologyMap (biprod.fst : C ⊞ D ⟶ C) n a) +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) n
        (homologyMap (biprod.snd : C ⊞ D ⟶ D) n a) = a :=
    congrArg (fun f => f a) ht
  have hf : homologyMap (biprod.inl : C ⟶ C ⊞ D) n
        (homologyMap (biprod.fst : C ⊞ D ⟶ C) n b) +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) n
        (homologyMap (biprod.snd : C ⊞ D ⟶ D) n b) = b :=
    congrArg (fun f => f b) ht
  rw [h₁, h₂] at he
  exact he.symm.trans hf

@[simp]
theorem integralSupportUnionMap_homology_fst (K L : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (integralSupportUnionMap K L) n ) ( homologyMap biprod.fst n)) =
      integralSupportHomologyRestriction (Set.subset_union_left : K ⊆ K ∪ L) n := by
  rw [← homologyMap_comp, integralSupportUnionMap, biprod.lift_fst]
  rfl

@[simp]
theorem integralSupportUnionMap_homology_snd (K L : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (integralSupportUnionMap K L) n ) ( homologyMap biprod.snd n)) =
      integralSupportHomologyRestriction (Set.subset_union_right : L ⊆ K ∪ L) n := by
  rw [← homologyMap_comp, integralSupportUnionMap, biprod.lift_snd]
  rfl

theorem integralSupportUnionMap_homology_mono
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (integralSupportHomology (K ∩ L) (n + 1))) :
    Mono (homologyMap (integralSupportUnionMap K L) n) := by
  have hQ : IsZero ((integralSumQuotient Kᶜ Lᶜ).homology (n + 1)) :=
    IsZero.of_iso hI (integralSupportIntersectionHomologyIso K L hK hL (n + 1))
  exact ((integralSupportIntermediateSequence_shortExact K L).homology_exact₁
    (n + 1) n rfl).mono_g (hQ.eq_zero_of_src _)

theorem integralSupportHomology_union_ext
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (integralSupportHomology (K ∩ L) (n + 1)))
    {a b : integralSupportHomology (K ∪ L) n}
    (h₁ : integralSupportHomologyRestriction (Set.subset_union_left : K ⊆ K ∪ L) n a =
      integralSupportHomologyRestriction (Set.subset_union_left : K ⊆ K ∪ L) n b)
    (h₂ : integralSupportHomologyRestriction (Set.subset_union_right : L ⊆ K ∪ L) n a =
      integralSupportHomologyRestriction (Set.subset_union_right : L ⊆ K ∪ L) n b) : a = b := by
  let := integralSupportUnionMap_homology_mono K L hK hL n hI
  apply (ModuleCat.mono_iff_injective (homologyMap (integralSupportUnionMap K L) n)).mp
    inferInstance
  apply integralHomologyBiprod_ext
  · simpa only [← ConcreteCategory.comp_apply,
      integralSupportUnionMap_homology_fst] using h₁
  · simpa only [← ConcreteCategory.comp_apply,
      integralSupportUnionMap_homology_snd] using h₂

theorem integralSupportHomology_union_isZero
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (integralSupportHomology (K ∩ L) (n + 1)))
    (hK₀ : IsZero (integralSupportHomology K n))
    (hL₀ : IsZero (integralSupportHomology L n)) :
    IsZero (integralSupportHomology (K ∪ L) n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => integralSupportHomology_union_ext K L hK hL n hI ?_ ?_⟩
  · exact (ModuleCat.isZero_iff_subsingleton.mp hK₀).elim _ _
  · exact (ModuleCat.isZero_iff_subsingleton.mp hL₀).elim _ _

end SmoothR1H1.Topology
end

end FzIntegralSupportMayerVietoris

noncomputable section FzIntegralChartSupport

/-
# Transporting integral support homology through an open chart

The chart's source and target homeomorphism gives an isomorphism of actual
relative chain complexes. Open excision compares each of these pairs with
its ambient space. These comparisons commute with support restriction.
-/

section
open CategoryTheory Limits HomologicalComplex

universe u

namespace SmoothR1H1.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralOpenSupportMap (K U : Set X) :
    integralRelativeChains ((Subtype.val : U → X) ⁻¹' Kᶜ) ⟶ integralSupportChains K :=
  integralPairInclusion Kᶜ U

theorem integralOpenSupportMap_homology_isIso
    (K U : Set X) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : Nat) :
    IsIso (homologyMap (integralOpenSupportMap K U) n) := by
  apply integral_open_cover_excision Kᶜ U hK.isOpen_compl hU ?_ n
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases hx : x ∈ K
  · exact Or.inr (hKU hx)
  · exact Or.inl hx

def integralOpenSupportHomologyIso
    (K U : Set X) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : Nat) :
    integralRelativeHomology ((Subtype.val : U → X) ⁻¹' Kᶜ) n ≅
      integralSupportHomology K n := by
  let := integralOpenSupportMap_homology_isIso K U hK hU hKU n
  exact asIso (homologyMap (integralOpenSupportMap K U) n)

theorem integralOpenSupportMap_naturality
    {K L : Set X} (hLK : L ⊆ K) (U : Set X) :
    (CategoryStruct.comp (integralOpenSupportMap K U ) ( integralSupportRestriction hLK)) =
      (CategoryStruct.comp (integralRelativeRestriction
        (Set.preimage_mono (Set.compl_subset_compl.mpr hLK)) ) ( integralOpenSupportMap L U)) := by
  apply (cancel_epi (integralRelativeProjection ((Subtype.val : U → X) ⁻¹' Kᶜ))).mp
  rw [← Category.assoc, integralOpenSupportMap, integralPairInclusion_projection,
    Category.assoc, integralSupportRestriction_projection,
    ← Category.assoc, integralRelativeRestriction_projection,
    integralOpenSupportMap, integralPairInclusion_projection]

def integralRelativeHomeomorphIso (e : X ≃ₜ Y) (A : Set X) (B : Set Y)
    (h : ∀ x, x ∈ A ↔ e x ∈ B) : integralRelativeChains A ≅ integralRelativeChains B :=
  cokernel.mapIso _ _
    (integralChainsFunctor.mapIso (TopCat.isoOfHomeo (e.subtype h)))
    (integralChainsFunctor.mapIso (TopCat.isoOfHomeo e)) (by
      simp only [Functor.mapIso_hom, integralSubspaceChains, ← Functor.map_comp]
      rfl)

@[simp]
theorem integralRelativeHomeomorphIso_projection
    (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) :
    (CategoryStruct.comp (integralRelativeProjection A ) ( (integralRelativeHomeomorphIso e A B h).hom)) =
      (CategoryStruct.comp (integralChainsFunctor.map (TopCat.ofHom (e : C(X, Y))) ) (
        integralRelativeProjection B)) := by
  simp only [integralRelativeHomeomorphIso, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc, Functor.mapIso_hom]
  rfl

theorem integralRelativeHomeomorphIso_naturality
    (e : X ≃ₜ Y) {A A' : Set X} {B B' : Set Y}
    (h : ∀ x, x ∈ A ↔ e x ∈ B) (h' : ∀ x, x ∈ A' ↔ e x ∈ B')
    (hA : A ⊆ A') (hB : B ⊆ B') :
    (CategoryStruct.comp ((integralRelativeHomeomorphIso e A B h).hom ) ( integralRelativeRestriction hB)) =
      (CategoryStruct.comp (integralRelativeRestriction hA ) ( (integralRelativeHomeomorphIso e A' B' h').hom)) := by
  apply (cancel_epi (integralRelativeProjection A)).mp
  rw [← Category.assoc, integralRelativeHomeomorphIso_projection,
    Category.assoc, integralRelativeRestriction_projection,
    ← Category.assoc, integralRelativeRestriction_projection,
    integralRelativeHomeomorphIso_projection]

def integralChartRelativeChainsIso (e : OpenPartialHomeomorph X Y)
    (K : Set X) (hK : K ⊆ e.source) :
    integralRelativeChains ((Subtype.val : e.source → X) ⁻¹' Kᶜ) ≅
      integralRelativeChains ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ) :=
  integralRelativeHomeomorphIso e.toHomeomorphSourceTarget _ _ (by
    intro p
    change p.val ∉ K ↔ e p.val ∉ e '' K
    constructor
    · intro hp he
      obtain ⟨k, hk, hkp⟩ := he
      exact hp ((e.injOn (hK hk) p.property hkp) ▸ hk)
    · intro hp hk
      exact hp ⟨p.val, hk, rfl⟩)

@[simp]
theorem integralChartRelativeChainsIso_naturality
    (e : OpenPartialHomeomorph X Y) {K L : Set X}
    (hK : K ⊆ e.source) (hL : L ⊆ e.source) (hLK : L ⊆ K) :
    (CategoryStruct.comp ((integralChartRelativeChainsIso e K hK).hom ) (
        integralRelativeRestriction
          (Set.preimage_mono (Set.compl_subset_compl.mpr (Set.image_mono hLK))))) =
      (CategoryStruct.comp (integralRelativeRestriction
        (Set.preimage_mono (Set.compl_subset_compl.mpr hLK)) ) (
          (integralChartRelativeChainsIso e L hL).hom)) :=
  integralRelativeHomeomorphIso_naturality _ _ _ _ _

def integralChartSupportHomologyIso [T2Space X] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) (K : Set X)
    (hK : IsCompact K) (hKs : K ⊆ e.source) (n : Nat) :
    integralSupportHomology K n ≅ integralSupportHomology (e '' K) n :=
  (integralOpenSupportHomologyIso K e.source hK.isClosed e.open_source hKs n).symm ≪≫
    (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
      (integralChartRelativeChainsIso e K hKs) ≪≫
    integralOpenSupportHomologyIso (e '' K) e.target
      (hK.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed e.open_target
      (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hKs hx)) n

theorem integralChartSupportHomologyIso_naturality [T2Space X] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) {K L : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (hKs : K ⊆ e.source)
    (hLs : L ⊆ e.source) (hLK : L ⊆ K) (n : Nat) :
    (CategoryStruct.comp ((integralChartSupportHomologyIso e K hK hKs n).hom ) (
        integralSupportHomologyRestriction (Set.image_mono hLK) n)) =
      (CategoryStruct.comp (integralSupportHomologyRestriction hLK n ) (
        (integralChartSupportHomologyIso e L hL hLs n).hom)) := by
  let SK := integralOpenSupportHomologyIso K e.source hK.isClosed e.open_source hKs n
  let SL := integralOpenSupportHomologyIso L e.source hL.isClosed e.open_source hLs n
  let TK := integralOpenSupportHomologyIso (e '' K) e.target
    (hK.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed e.open_target
    (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hKs hx)) n
  let TL := integralOpenSupportHomologyIso (e '' L) e.target
    (hL.image_of_continuousOn (e.continuousOn.mono hLs)).isClosed e.open_target
    (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hLs hx)) n
  let f := homologyMap (integralChartRelativeChainsIso e K hKs).hom n
  let g := homologyMap (integralChartRelativeChainsIso e L hLs).hom n
  let r := homologyMap (integralRelativeRestriction
    (Set.preimage_mono (f := (Subtype.val : e.source → X))
      (Set.compl_subset_compl.mpr hLK))) n
  let s := homologyMap (integralRelativeRestriction
    (Set.preimage_mono (f := (Subtype.val : e.target → Y))
      (Set.compl_subset_compl.mpr (Set.image_mono (f := e) hLK)))) n
  have hS : (CategoryStruct.comp (SK.hom ) ( integralSupportHomologyRestriction hLK n)) = (CategoryStruct.comp (r ) ( SL.hom)) := by
    change (CategoryStruct.comp (homologyMap (integralOpenSupportMap K e.source) n ) (
        homologyMap (integralSupportRestriction hLK) n)) =
      (CategoryStruct.comp (homologyMap (integralRelativeRestriction
        (Set.preimage_mono (Set.compl_subset_compl.mpr hLK))) n ) (
        homologyMap (integralOpenSupportMap L e.source) n))
    rw [← homologyMap_comp, ← homologyMap_comp, integralOpenSupportMap_naturality]
  have hT : (CategoryStruct.comp (TK.hom ) ( integralSupportHomologyRestriction (Set.image_mono hLK) n)) =
      (CategoryStruct.comp (s ) ( TL.hom)) := by
    change (CategoryStruct.comp (homologyMap (integralOpenSupportMap (e '' K) e.target) n ) (
        homologyMap (integralSupportRestriction (Set.image_mono hLK)) n)) =
      (CategoryStruct.comp (homologyMap (integralRelativeRestriction
        (Set.preimage_mono (Set.compl_subset_compl.mpr (Set.image_mono hLK)))) n ) (
        homologyMap (integralOpenSupportMap (e '' L) e.target) n))
    rw [← homologyMap_comp, ← homologyMap_comp, integralOpenSupportMap_naturality]
  have hchart : (CategoryStruct.comp (f ) ( s)) = (CategoryStruct.comp (r ) ( g)) := by
    dsimp only [f, g, s, r]
    rw [← homologyMap_comp, ← homologyMap_comp,
      integralChartRelativeChainsIso_naturality e hKs hLs hLK]
  change (CategoryStruct.comp (((CategoryStruct.comp (SK.inv ) ( (CategoryStruct.comp (f ) ( TK.hom))))) ) ( _)) = (CategoryStruct.comp (_ ) ( ((CategoryStruct.comp (SL.inv ) ( (CategoryStruct.comp (g ) ( TL.hom)))))))
  apply (cancel_epi SK.hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc SK.hom, hS]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hT, ← Category.assoc f, hchart, Category.assoc]

end SmoothR1H1.Topology
end

end FzIntegralChartSupport

noncomputable section FzIntegralFiniteSupport

/-
# Finite unions of supports

Mayer--Vietoris transfers simultaneous higher-degree vanishing from all
finite intersections to their union.  The same induction detects a top
class by its restrictions to points once the intersection groups above
that degree vanish.
-/

section
open CategoryTheory Limits HomologicalComplex

universe u v

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSupportHomology_empty_isZero (n : Nat) :
    IsZero (integralSupportHomology (∅ : Set X) n) := by
  let e : TopCat.of (Set.univ : Set X) ≅ TopCat.of X :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  have : IsIso (integralSubspaceChains (Set.univ : Set X)) := by
    change IsIso (integralChainsFunctor.map e.hom)
    infer_instance
  change IsZero ((integralRelativeChains (∅ : Set X)ᶜ).homology n)
  rw [Set.compl_empty]
  exact (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).map_isZero
    (isZero_cokernel_of_epi (integralSubspaceChains (Set.univ : Set X)))

theorem integralSupportHomology_finset_union_isZero
    {ι : Type v} (s : Finset ι) (F : ι → Set X) (d : Nat)
    (hF : ∀ i ∈ s, IsClosed (F i))
    (hI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (integralSupportHomology (⋂ i ∈ t, F i) (n + d))) :
    ∀ n : Nat, IsZero (integralSupportHomology (⋃ i ∈ s, F i) (n + d)) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
      intro n
      simpa using (integralSupportHomology_empty_isZero (X := X) (n + d))
  | @insert a s ha ih =>
      intro n
      have hrest : ∀ i ∈ s, IsClosed (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hrestI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ m : Nat,
          IsZero (integralSupportHomology (⋂ i ∈ t, F i) (m + d)) :=
        fun t ht htn m => hI t (ht.trans (Finset.subset_insert a s)) htn m
      have hG : ∀ i ∈ s, IsClosed (F a ∩ F i) :=
        fun i hi => (hF a (Finset.mem_insert_self a s)).inter (hrest i hi)
      have hGI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ m : Nat,
          IsZero (integralSupportHomology (⋂ i ∈ t, F a ∩ F i) (m + d)) := by
        intro t ht htn m
        have h := hI (insert a t) (Finset.insert_subset_insert a ht)
          (Finset.insert_nonempty a t) m
        rw [Finset.set_biInter_insert] at h
        have he : (⋂ i ∈ t, F a ∩ F i) = F a ∩ ⋂ i ∈ t, F i :=
          Set.inter_biInter htn.to_set F (F a)
        rw [he]
        exact h
      have hoverlap : IsZero
          (integralSupportHomology (F a ∩ ⋃ i ∈ s, F i) ((n + d) + 1)) := by
        have h := ih (fun i => F a ∩ F i) hG hGI (n + 1)
        simpa only [Set.inter_iUnion, Nat.add_right_comm n 1 d] using h
      have ha₀ : IsZero (integralSupportHomology (F a) (n + d)) := by
        simpa using hI {a} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a s))
          (Finset.singleton_nonempty a) n
      rw [Finset.set_biUnion_insert]
      exact integralSupportHomology_union_isZero (F a) (⋃ i ∈ s, F i)
        (hF a (Finset.mem_insert_self a s)) (isClosed_biUnion_finset hrest) (n + d)
        hoverlap ha₀ (ih F hrest hrestI n)

theorem integralSupportHomology_finset_union_detected
    {ι : Type v} (s : Finset ι) (F : ι → Set X) (d : Nat)
    (hF : ∀ i ∈ s, IsClosed (F i))
    (hI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (integralSupportHomology (⋂ i ∈ t, F i) (n + (d + 1))))
    (hD : ∀ i ∈ s, ∀ a : integralSupportHomology (F i) d,
      (∀ x : X, ∀ hx : x ∈ F i,
        integralSupportHomologyRestriction (Set.singleton_subset_iff.mpr hx) d a = 0) →
      a = 0)
    (a : integralSupportHomology (⋃ i ∈ s, F i) d)
    (ha : ∀ x : X, ∀ hx : x ∈ ⋃ i ∈ s, F i,
      integralSupportHomologyRestriction (Set.singleton_subset_iff.mpr hx) d a = 0) :
    a = 0 := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
      have h := integralSupportHomology_empty_isZero (X := X) d
      have h' : IsZero (integralSupportHomology (⋃ i ∈ (∅ : Finset ι), F i) d) := by
        simpa using h
      exact (ModuleCat.isZero_iff_subsingleton.mp h').elim _ _
  | @insert i s hi ih =>
      revert a
      rw [Finset.set_biUnion_insert]
      intro a ha
      have hrest : ∀ j ∈ s, IsClosed (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
      have hrestI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
          IsZero (integralSupportHomology (⋂ j ∈ t, F j) (n + (d + 1))) :=
        fun t ht htn n => hI t (ht.trans (Finset.subset_insert i s)) htn n
      have hG : ∀ j ∈ s, IsClosed (F i ∩ F j) :=
        fun j hj => (hF i (Finset.mem_insert_self i s)).inter (hrest j hj)
      have hGI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
          IsZero (integralSupportHomology (⋂ j ∈ t, F i ∩ F j) (n + (d + 1))) := by
        intro t ht htn n
        have h := hI (insert i t) (Finset.insert_subset_insert i ht)
          (Finset.insert_nonempty i t) n
        rw [Finset.set_biInter_insert] at h
        have he : (⋂ j ∈ t, F i ∩ F j) = F i ∩ ⋂ j ∈ t, F j :=
          Set.inter_biInter htn.to_set F (F i)
        rw [he]
        exact h
      have hoverlap : IsZero
          (integralSupportHomology (F i ∩ ⋃ j ∈ s, F j) (d + 1)) := by
        have h := integralSupportHomology_finset_union_isZero s
          (fun j => F i ∩ F j) (d + 1) hG hGI 0
        simpa only [Set.inter_iUnion, Nat.zero_add] using h
      apply integralSupportHomology_union_ext (F i) (⋃ j ∈ s, F j)
        (hF i (Finset.mem_insert_self i s)) (isClosed_biUnion_finset hrest) d hoverlap
      · rw [map_zero]
        apply hD i (Finset.mem_insert_self i s)
        intro x hx
        rw [← ConcreteCategory.comp_apply, integralSupportHomologyRestriction_comp]
        exact ha x (Set.mem_union_left _ hx)
      · rw [map_zero]
        apply ih F hrest hrestI (fun j hj => hD j (Finset.mem_insert_of_mem hj))
        intro x hx
        rw [← ConcreteCategory.comp_apply, integralSupportHomologyRestriction_comp]
        exact ha x (Set.mem_union_right _ hx)

end SmoothR1H1.Topology
end

end FzIntegralFiniteSupport

noncomputable section FzIntegralCompactGluing

/-
# Compact support detection and gluing

Finite closed refinements of a neighborhood cover transfer local support
calculations to a compact set. Compatible locally represented families of
point classes then glue by the actual support Mayer--Vietoris sequence.
-/

section
open CategoryTheory Limits HomologicalComplex Set

universe u v

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

def IntegralSupportDetected (K : Set X) (d : Nat) : Prop :=
  ∀ a : integralSupportHomology K d,
    (∀ x : X, ∀ hx : x ∈ K,
      integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) d a = 0) → a = 0

theorem exists_finite_compact_support_refinement [T2Space X] [RegularSpace X]
    (K : Set X) (hK : IsCompact K) (U : K → Set X)
    (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x : K, (x : X) ∈ U x) :
    ∃ s : Finset K, ∃ F : K → Set X,
      (∀ x, IsCompact (F x) ∧ F x ⊆ K ∩ U x) ∧ (⋃ x ∈ s, F x) = K := by
  have hN : ∀ x : K, ∃ N : Set X,
      N ∈ nhds (x : X) ∧ IsClosed N ∧ N ⊆ U x :=
    fun x => exists_mem_nhds_isClosed_subset ((hU x).mem_nhds (hxU x))
  choose N hxN hNclosed hNU using hN
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (N x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hxN ⟨x, hx⟩)⟩)
  refine ⟨s, fun x => K ∩ N x,
    (fun x => ⟨hK.inter_right (hNclosed x), inter_subset_inter_right K (hNU x)⟩), ?_⟩
  apply subset_antisymm (iUnion₂_subset (fun _ _ => inter_subset_left))
  intro y hy
  obtain ⟨x, hxs, hyN⟩ := mem_iUnion₂.mp (hs hy)
  exact mem_iUnion₂.mpr ⟨x, hxs, hy, interior_subset hyN⟩

/-- Higher-degree vanishing and point detection on local compact supports
imply the corresponding statements on a compact union. -/
theorem integralCompactSupport_local_to_global [T2Space X] [RegularSpace X]
    (K : Set X) (hK : IsCompact K) (d : Nat)
    (hlocal : ∀ x : X, x ∈ K → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ L : Set X, IsCompact L → L ⊆ U →
        (∀ n : Nat, IsZero (integralSupportHomology L (n + (d + 1)))) ∧
          IntegralSupportDetected L d) :
    (∀ n : Nat, IsZero (integralSupportHomology K (n + (d + 1)))) ∧
      IntegralSupportDetected K d := by
  classical
  choose U hU hxU hcalc using fun x : K => hlocal x x.property
  obtain ⟨s, F, hF, hFK⟩ := exists_finite_compact_support_refinement K hK U hU hxU
  have hclosed : ∀ x ∈ s, IsClosed (F x) := fun x _ => (hF x).1.isClosed
  have hI : ∀ t : Finset K, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (integralSupportHomology (⋂ x ∈ t, F x) (n + (d + 1))) := by
    intro t ht htn n
    obtain ⟨x, hxt⟩ := htn
    have hcompact : IsCompact (⋂ y ∈ t, F y) :=
      (hF x).1.of_isClosed_subset
        (isClosed_iInter (fun y => isClosed_iInter (fun _ => (hF y).1.isClosed)))
        (fun z hz => mem_iInter.mp (mem_iInter.mp hz x) hxt)
    have hsub : (⋂ y ∈ t, F y) ⊆ U x := fun z hz =>
      ((hF x).2 (mem_iInter.mp (mem_iInter.mp hz x) hxt)).2
    exact (hcalc x _ hcompact hsub).1 n
  constructor
  · intro n
    simpa only [hFK] using
      integralSupportHomology_finset_union_isZero s F (d + 1) hclosed hI n
  · have hd : IntegralSupportDetected (⋃ x ∈ s, F x) d := by
      intro a ha
      apply integralSupportHomology_finset_union_detected s F d hclosed hI ?_ a ha
      intro x hx
      exact (hcalc x (F x) (hF x).1 (fun z hz => ((hF x).2 hz).2)).2
    simpa only [hFK] using hd

end SmoothR1H1.Topology
end

end FzIntegralCompactGluing

noncomputable section FzSphereOpenCover

/-
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/

section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace SmoothR1H1.Topology

/-- Radial normalization gives an equivalence with punctured space. -/
def puncturedSpaceSphereHomotopyEquiv
    (E : Type u) [NormedAddCommGroup E] [NormedSpace Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

/-- A punctured sphere chart sends the antipodal point to zero. -/
theorem exists_sphere_puncture_homeomorph
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

/-- The two punctured charts cover a sphere and intersect in a smaller sphere up to homotopy. -/
theorem exists_sphere_contractible_open_cover (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace Real (Fin (n + 1))) 1) := by
  let E := EuclideanSpace Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := exists_sphere_puncture_homeomorph (n + 1) p
  obtain ⟨hB, _⟩ := exists_sphere_puncture_homeomorph (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (n + 1))))⟩

end SmoothR1H1.Topology
end

end FzSphereOpenCover

noncomputable section FzClosedBallComplement

/-
# A closed-ball complement and its center puncture

Radial interpolation stays outside the closed ball because its endpoint
radii are both larger than the ball radius. The resulting equivalence has
the literal inclusion into the center puncture as its forward map.
-/

open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace SmoothR1H1.Topology

section
variable {E : Type u} [NormedAddCommGroup E]

variable [NormedSpace Real E]

def punctureTranslationHomeomorph (c : E) :
    ({c}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) := by
  have hf (x : ({c}ᶜ : Set E)) : x.val - c ∈ ({0}ᶜ : Set E) :=
    sub_ne_zero.mpr x.property
  have hg (x : ({0}ᶜ : Set E)) : c + x.val ∈ ({c}ᶜ : Set E) := by
    intro h
    have he : c + x.val = c := h
    exact x.property (add_left_cancel (he.trans (add_zero c).symm))
  exact {
    toFun := fun x => ⟨x.val - c, hf x⟩
    invFun := fun x => ⟨c + x.val, hg x⟩
    left_inv := fun x => Subtype.ext (by dsimp; abel)
    right_inv := fun x => Subtype.ext (by dsimp; abel)
    continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk hf
    continuous_invFun := (continuous_const.add continuous_subtype_val).subtype_mk hg }

end

end SmoothR1H1.Topology

end FzClosedBallComplement

noncomputable section FzCompactConvexComplement

/-
# Complements of compact convex sets

The literal inclusion of the complement of a compact convex set into the
puncture at any of its points is a homotopy equivalence. The inverse expands
radially past a bounding sphere. Outward radial motion cannot enter the
convex set, including when that set has empty interior.
-/

section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace SmoothR1H1.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]

theorem convex_complement_outward (K : Set E) (hK : Convex Real K)
    (x : E) (hx : x ∈ K) (y : E) (hy : y ∉ K) (a : Real) (ha : 1 ≤ a) :
    x + a • (y - x) ∉ K := by
  intro h
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hm := hK.add_smul_sub_mem hx h
    (show a⁻¹ ∈ Icc (0 : Real) 1 from
      ⟨inv_nonneg.mpr ha0.le, inv_le_one_of_one_le₀ ha⟩)
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul,
    add_sub_cancel] at hm
  exact hy hm

def compactConvexComplementInclusion (K : Set E) (x : E) (hx : x ∈ K) :
    C((Kᶜ : Set E), ({x}ᶜ : Set E)) :=
  ⟨fun y => ⟨y.val, fun h => y.property (h ▸ hx)⟩,
    continuous_subtype_val.subtype_mk _⟩

def compactConvexComplementPunctureHomotopyEquiv
    (K : Set E) (hK : IsCompact K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) : (Kᶜ : Set E) ≃ₕ ({x}ᶜ : Set E) := by
  let R := (hK.isBounded.subset_ball_lt 0 x).choose
  have hKR : K ⊆ ball x R := (hK.isBounded.subset_ball_lt 0 x).choose_spec.2
  let P : Set E := {x}ᶜ
  let O : Set E := Kᶜ
  have hn (y : P) : ‖y.val - x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.property)
  have hnpos (y : P) : 0 < ‖y.val - x‖ := lt_of_le_of_ne (norm_nonneg _) (hn y).symm
  let alpha : C(P, Real) :=
    ⟨fun y => max 1 (R / ‖y.val - x‖),
      continuous_const.max
        (continuous_const.div (continuous_subtype_val.sub continuous_const).norm hn)⟩
  have ha (y : P) : 1 ≤ alpha y := le_max_left _ _
  have hj (y : P) : x + alpha y • (y.val - x) ∈ O := by
    intro hy
    have hnorm : ‖x + alpha y • (y.val - x) - x‖ < R := by
      simpa only [mem_ball, dist_eq_norm] using hKR hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (ha y))]
      at hnorm
    have hle : R ≤ alpha y * ‖y.val - x‖ :=
      (div_le_iff₀ (hnpos y)).mp (le_max_right 1 _)
    exact (not_lt_of_ge hle) hnorm
  let j : C(P, O) :=
    ⟨fun y => ⟨x + alpha y • (y.val - x), hj y⟩,
      (continuous_const.add (alpha.continuous.smul
        (continuous_subtype_val.sub continuous_const))).subtype_mk hj⟩
  let i : C(O, P) := compactConvexComplementInclusion K x hx
  let beta (z : unitInterval × P) : Real :=
    AffineMap.lineMap (alpha z.2) 1 (z.1 : Real)
  have hbeta : Continuous beta := by
    dsimp [beta]
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop
  have hb (z : unitInterval × P) : 1 ≤ beta z :=
    (convex_Ici (1 : Real)).lineMap_mem (ha z.2)
      (show (1 : Real) ∈ Ici 1 from by simp) z.1.property
  let H : C(unitInterval × P, E) :=
    ⟨fun z => x + beta z • (z.2.val - x),
      continuous_const.add (hbeta.smul
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
  have hHP (z : unitInterval × P) : H z ∈ P := by
    intro h
    have hzero : beta z • (z.2.val - x) = 0 := by
      have he : x + beta z • (z.2.val - x) = x := h
      exact add_left_cancel (he.trans (add_zero x).symm)
    have hb0 : beta z ≠ 0 := (zero_lt_one.trans_le (hb z)).ne'
    exact (sub_ne_zero.mpr z.2.property) ((smul_eq_zero.mp hzero).resolve_left hb0)
  have hHO (t : unitInterval) (y : O) : H (t, i y) ∈ O :=
    convex_complement_outward K hconv x hx y.val y.property (beta (t, i y)) (hb _)
  have hH0 (y : P) : H (0, y) = (j y).val := by
    change x + AffineMap.lineMap (alpha y) 1 0 • (y.val - x) =
      x + alpha y • (y.val - x)
    rw [AffineMap.lineMap_apply_zero]
  have hH1 (y : P) : H (1, y) = y.val := by
    change x + AffineMap.lineMap (alpha y) 1 1 • (y.val - x) = y.val
    rw [AffineMap.lineMap_apply_one, one_smul, add_sub_cancel]
  let HO : (j.comp i).Homotopy (ContinuousMap.id O) :=
    { toFun := fun z => ⟨H (z.1, i z.2), hHO z.1 z.2⟩
      continuous_toFun :=
        (H.continuous.comp (continuous_fst.prodMk
          (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left y := Subtype.ext (hH0 (i y))
      map_one_left y := Subtype.ext (hH1 (i y)) }
  let HP : (i.comp j).Homotopy (ContinuousMap.id P) :=
    { toFun := fun z => ⟨H z, hHP z⟩
      continuous_toFun := H.continuous.subtype_mk hHP
      map_zero_left y := Subtype.ext (hH0 y)
      map_one_left y := Subtype.ext (hH1 y) }
  exact ⟨i, j, ⟨HO⟩, ⟨HP⟩⟩

end SmoothR1H1.Topology
end

end FzCompactConvexComplement

noncomputable section FzIntegralCoverHomology

/-
# Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/

section
open CategoryTheory Limits

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  change HomologicalComplex.homologyMap (integralChainsFunctor.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (integralChainsFunctor.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem integralToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (integralToRelativeHomology A (n + 1)) := by
  let S := integralPairSequence_shortExact A
  have hA := integral_contractible_homology_isZero A (n + 1) (by omega)
  let : Mono (integralToRelativeHomology A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n) :=
    integralSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (integralToRelativeHomology A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def integralContractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    integralHomology X (n + 2) ≅
      integralHomology ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (integralToRelativeHomology A (n + 2)) :=
    integralToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    integral_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (integralToRelativeHomology A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (integralPairSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (integral_contractible_homology_isZero B (n + 2) (by omega))
      (integral_contractible_homology_isZero B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero integral homology. -/
def integralContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    integralHomology X 1 ≅ kernel (HomologicalComplex.homologyMap
      (integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (integralToRelativeHomology A 1) :=
    integralToRelativeHomology_isIso_of_contractible A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    integral_open_cover_excision A B hA hB hcover 1
  let S := integralPairSequence_shortExact AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (integral_contractible_homology_isZero B 1 (by omega))
  exact asIso (integralToRelativeHomology A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end SmoothR1H1.Topology
end

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-
# Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/

section
open CategoryTheory
open scoped ContinuousMap

universe u

namespace SmoothR1H1.Topology

def integralHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : integralHomology X n ≅ integralHomology Y n where
  hom := HomologicalComplex.homologyMap
    (integralChainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (integralChainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor integralCoefficient n

end SmoothR1H1.Topology
end

end FzIntegralHomologyEquiv

noncomputable section FzIntegralSphereHomology

/-
# Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/

section
open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace SmoothR1H1.Topology

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual top-degree recurrence for spheres of dimension at least two. -/
def integralSphereHomologySuccIso (n : Nat) :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin (n + 3))) 1) (n + 2) ≅
      integralHomology (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨integralContractibleCoverHomologyIso A B hA hB hcover n ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

end SmoothR1H1.Topology
end

end FzIntegralSphereHomology

noncomputable section FzIntegralAmbientRelative

/-
# Relative homology of a contractible ambient space

The connecting map in the integral pair sequence identifies the positive
relative groups of a contractible ambient space with the homology of the
subspace. This is the algebraic local-homology shift used for punctured
Euclidean neighborhoods.
-/

section
open CategoryTheory

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

def integralContractibleAmbientRelativeBoundaryIso
    (A : Set X) [ContractibleSpace X] (n : Nat) :
    integralRelativeHomology A (n + 2) ≅ integralHomology A (n + 1) := by
  let S := integralPairSequence_shortExact A
  exact S.δIso (n + 2) (n + 1) rfl
    (integral_contractible_homology_isZero X (n + 2) (by omega))
    (integral_contractible_homology_isZero X (n + 1) (by omega))

end SmoothR1H1.Topology
end

end FzIntegralAmbientRelative

noncomputable section GnIntegralSphereVanishing

/-
# Integral homology above the dimension of the two-sphere

Two contractible sphere covers reduce degree three on the two-sphere to
positive-degree homology of the finite zero-sphere. The relative connecting
isomorphism then gives degree-four vanishing for punctured Euclidean space.
-/

open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

namespace SmoothR1H1.Topology

section
private theorem zeroSphere_positive_homology_isZero (n : Nat) (hn : n ≠ 0) :
    IsZero (integralHomology (sphere (0 : EuclideanSpace Real (Fin 1)) 1) n) := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  have hfinite : (sphere (0 : Real) 1).Finite := by
    rw [Real.sphere_eq_pair 0 (by norm_num)]
    exact Set.toFinite _
  let : Fintype (sphere (0 : Real) 1) := hfinite.fintype
  let : Finite (sphere (0 : EuclideanSpace Real (Fin 1)) 1) :=
    Finite.of_equiv (sphere (0 : Real) 1) eS.symm
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat Int) n integralCoefficient
      (TopCat.of (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) hn

def sphereHomologyDegreeShiftIso (m n : Nat) :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin (m + 2))) 1) (n + 2) ≅
      integralHomology (sphere (0 : EuclideanSpace Real (Fin (m + 1))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover m
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨integralContractibleCoverHomologyIso A B hA hB hcover n ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

theorem sphereHomologyAbove_isZero (k n : Nat) :
    IsZero (integralHomology (sphere (0 : EuclideanSpace Real (Fin (k + 1))) 1) (n + k + 1)) := by
  induction k with
  | zero => exact zeroSphere_positive_homology_isZero (n + 1) (by omega)
  | succ k ih => exact ih.of_iso (sphereHomologyDegreeShiftIso k (n + k))

end

end SmoothR1H1.Topology

end GnIntegralSphereVanishing

noncomputable section GnIntegralConvexSupport

/-
# Integral homology supported on a compact convex set

The canonical restriction to any point of a compact convex set is a
quasi-isomorphism. In Euclidean three-space this computes the top support
group and proves vanishing in every larger degree, including for convex
sets with empty interior.
-/

section
open CategoryTheory Limits HomologicalComplex

universe u

namespace SmoothR1H1.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]

theorem integralCompactConvexSupportRestriction_quasiIso
    (K : Set E) (hK : IsCompact K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) :
    QuasiIso (integralSupportRestriction (Set.singleton_subset_iff.mpr hx)) := by
  let O : Set E := Kᶜ
  let P : Set E := {x}ᶜ
  let incl : integralChains O ⟶ integralChains P := integralChainsFunctor.map
    (TopCat.ofHom (compactConvexComplementInclusion K x hx))
  have hI : QuasiIso incl := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (integralHomologyIsoOfHomotopyEquiv
      (compactConvexComplementPunctureHomotopyEquiv K hK hconv x hx) n).hom
    infer_instance
  let F : integralPairSequence O ⟶ integralPairSequence P :=
    { τ₁ := incl
      τ₂ := 𝟙 (integralChains E)
      τ₃ := integralSupportRestriction (Set.singleton_subset_iff.mpr hx)
      comm₁₂ := by
        change (CategoryStruct.comp (incl ) ( integralSubspaceChains P)) = (CategoryStruct.comp (integralSubspaceChains O ) ( 𝟙 _))
        rw [Category.comp_id]
        dsimp only [incl, integralSubspaceChains]
        rw [← Functor.map_comp]
        rfl
      comm₂₃ := by
        change (CategoryStruct.comp (𝟙 _ ) ( integralRelativeProjection P)) =
          (CategoryStruct.comp (integralRelativeProjection O ) ( integralSupportRestriction _))
        rw [Category.id_comp, integralSupportRestriction_projection] }
  exact HomologySequence.quasiIso_τ₃ F
    (integralPairSequence_shortExact O) (integralPairSequence_shortExact P) hI
      (by change QuasiIso (𝟙 (integralChains E)); infer_instance)

theorem integralCompactConvexSupportRestriction_homology_isIso
    (K : Set E) (hK : IsCompact K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) (n : Nat) :
    IsIso (integralSupportHomologyRestriction (Set.singleton_subset_iff.mpr hx) n) := by
  let := integralCompactConvexSupportRestriction_quasiIso K hK hconv x hx
  change IsIso (homologyMap (integralSupportRestriction _) n)
  infer_instance

theorem integralEuclideanCompactConvexSupportAbove_isZero {k : Nat}
    (K : Set (EuclideanSpace Real (Fin (k + 1)))) (hK : IsCompact K)
    (hconv : Convex Real K) (x : EuclideanSpace Real (Fin (k + 1))) (hx : x ∈ K) (n : Nat) :
    IsZero (integralSupportHomology K (n + (k + 2))) :=
  (sphereHomologyAbove_isZero k n).of_iso
    (integralContractibleAmbientRelativeBoundaryIso Kᶜ (n + k) ≪≫
      integralHomologyIsoOfHomotopyEquiv
        ((compactConvexComplementPunctureHomotopyEquiv K hK hconv x hx).trans
          ((punctureTranslationHomeomorph x).toHomotopyEquiv.trans
            (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (k + 1)))))) (n + k + 1))

end SmoothR1H1.Topology
end

end GnIntegralConvexSupport

noncomputable section FzIntegralSupportLocalization

/-
# Localization of relative singular homology near a point

The finitely many simplex images in a singular chain form a compact set.
In a Hausdorff space, a chain vanishing relative to a puncture therefore
vanishes relative to the complement of an open neighborhood of that point.
Lifting a relative boundary to ambient chains gives the corresponding
statement for actual relative homology classes, in every degree.
-/

section
open CategoryTheory Limits HomologicalComplex

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

@[simp]
theorem integralRelativeRestriction_comp {A B D : Set X}
    (hAB : A ⊆ B) (hBD : B ⊆ D) :
    (CategoryStruct.comp (integralRelativeRestriction hAB ) ( integralRelativeRestriction hBD)) =
      integralRelativeRestriction (hAB.trans hBD) := by
  apply (cancel_epi (integralRelativeProjection A)).mp
  rw [← Category.assoc, integralRelativeRestriction_projection,
    integralRelativeRestriction_projection, integralRelativeRestriction_projection]

theorem exists_open_integralRelativeProjection_eq_zero [T2Space X]
    (n : Nat) (c : (integralChains X).X n) (x : X)
    (hc : (integralRelativeProjection ({x}ᶜ : Set X)).f n c = 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (integralRelativeProjection Uᶜ).f n c = 0 := by
  classical
  let F := (integralChainCoordinates X n c).support
  let S : Set X := ⋃ s ∈ F, Set.range s
  have hS : IsCompact S :=
    F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have hr : c ∈ LinearMap.range
      ((integralSubspaceChains ({x}ᶜ : Set X)).f n).hom :=
    (integralProjection_eq_zero_iff (integralSubspaceChains ({x}ᶜ : Set X)) n c).mp hc
  have hs := (integral_subspace_range_iff ({x}ᶜ : Set X) n c).mp hr
  refine ⟨Sᶜ, hS.isClosed.isOpen_compl, ?_, ?_⟩
  · intro hx
    obtain ⟨s, hsf, hx⟩ := Set.mem_iUnion₂.mp hx
    exact hs s hsf hx rfl
  · rw [compl_compl]
    apply (integralProjection_eq_zero_iff (integralSubspaceChains S) n c).mpr
    apply (integral_subspace_range_iff S n c).mpr
    intro s hsf y hy
    exact Set.mem_iUnion₂.mpr ⟨s, hsf, hy⟩

private theorem homologyClass_zero_iff_boundary
    (C : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : C.cycles n) :
    C.homologyπ n z = 0 ↔
      ∃ b : C.X (n + 1), C.d (n + 1) n b = C.iCycles n z := by
  let S := ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n)
    (C.toCycles_comp_homologyπ (n + 1) n)
  have hS : S.Exact := S.exact_of_g_is_cokernel
    (C.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS z hz
    refine ⟨b, ?_⟩
    have he := congrArg (C.iCycles n) hb
    simpa only [S, ← ConcreteCategory.comp_apply, toCycles_i] using he
  · rintro ⟨b, hb⟩
    have he : C.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, toCycles_i] using hb
    rw [← he]
    exact congrArg (fun f => f b) (C.toCycles_comp_homologyπ (n + 1) n)

/-- A class trivial at a point is trivial after restriction to a neighborhood
of that point inside its original support. -/
theorem exists_open_integralRelativeHomology_restriction_eq_zero [T2Space X]
    (K : Set X) (n : Nat) (a : integralRelativeHomology Kᶜ n)
    (x : X) (hx : x ∈ K)
    (ha : homologyMap (integralRelativeRestriction
      (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))) n a = 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      homologyMap (integralRelativeRestriction
        (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K))) n a = 0 := by
  let C := integralChains X
  let R := integralRelativeChains Kᶜ
  let P := integralRelativeChains ({x}ᶜ : Set X)
  let f : R ⟶ P := integralRelativeRestriction
    (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ n)).mp inferInstance a
  obtain ⟨c, hc⟩ := integralProjection_surjective (integralSubspaceChains Kᶜ) n
    (R.iCycles n z)
  have hlocal : P.homologyπ n (cyclesMap f n z) = 0 := by
    have he := congrArg (fun g => g z) (homologyπ_naturality (φ := f) (i := n))
    change homologyMap f n (R.homologyπ n z) = P.homologyπ n (cyclesMap f n z) at he
    rw [hz] at he
    exact he.symm.trans ha
  obtain ⟨b, hb⟩ := (homologyClass_zero_iff_boundary P n _).mp hlocal
  obtain ⟨d, hd⟩ := integralProjection_surjective
    (integralSubspaceChains ({x}ᶜ : Set X)) (n + 1) b
  have hp : (integralRelativeProjection ({x}ᶜ : Set X)).f n c =
      P.iCycles n (cyclesMap f n z) := by
    have he := congrArg (fun g => g.f n c)
      (integralRelativeRestriction_projection
        (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)))
    change f.f n ((integralRelativeProjection Kᶜ).f n c) =
      (integralRelativeProjection ({x}ᶜ : Set X)).f n c at he
    rw [hc] at he
    exact he.symm.trans
      (congrArg (fun g => g z) (cyclesMap_i f n)).symm
  have hres : (integralRelativeProjection ({x}ᶜ : Set X)).f n
      (c - C.d (n + 1) n d) = 0 := by
    rw [map_sub, hp]
    have he := congrArg (fun g => g d)
      ((integralRelativeProjection ({x}ᶜ : Set X)).comm (n + 1) n)
    change P.d (n + 1) n ((integralRelativeProjection ({x}ᶜ : Set X)).f (n + 1) d) =
      (integralRelativeProjection ({x}ᶜ : Set X)).f n (C.d (n + 1) n d) at he
    rw [hd, hb] at he
    exact sub_eq_zero.mpr he
  obtain ⟨U, hU, hxU, hresU⟩ :=
    exists_open_integralRelativeProjection_eq_zero n (c - C.d (n + 1) n d) x hres
  refine ⟨U, hU, hxU, ?_⟩
  let Q := integralRelativeChains (K ∩ U)ᶜ
  let g : R ⟶ Q := integralRelativeRestriction
    (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K))
  have hresQ : (integralRelativeProjection (K ∩ U)ᶜ).f n
      (c - C.d (n + 1) n d) = 0 := by
    have he := congrArg (fun k => k.f n (c - C.d (n + 1) n d))
      (integralRelativeRestriction_projection
        (Set.compl_subset_compl.mpr (Set.inter_subset_right : K ∩ U ⊆ U)))
    change (integralRelativeRestriction
        (Set.compl_subset_compl.mpr (Set.inter_subset_right : K ∩ U ⊆ U))).f n
        ((integralRelativeProjection Uᶜ).f n (c - C.d (n + 1) n d)) =
      (integralRelativeProjection (K ∩ U)ᶜ).f n
        (c - C.d (n + 1) n d) at he
    rw [hresU, map_zero] at he
    exact he.symm
  have hboundary : Q.homologyπ n (cyclesMap g n z) = 0 := by
    apply (homologyClass_zero_iff_boundary Q n _).mpr
    refine ⟨(integralRelativeProjection (K ∩ U)ᶜ).f (n + 1) d, ?_⟩
    have hdQ := congrArg (fun k => k d)
      ((integralRelativeProjection (K ∩ U)ᶜ).comm (n + 1) n)
    change Q.d (n + 1) n ((integralRelativeProjection (K ∩ U)ᶜ).f (n + 1) d) =
      (integralRelativeProjection (K ∩ U)ᶜ).f n (C.d (n + 1) n d) at hdQ
    rw [hdQ]
    rw [map_sub, sub_eq_zero] at hresQ
    rw [← hresQ]
    have he := congrArg (fun k => k.f n c)
      (integralRelativeRestriction_projection
        (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K)))
    change g.f n ((integralRelativeProjection Kᶜ).f n c) =
      (integralRelativeProjection (K ∩ U)ᶜ).f n c at he
    rw [hc] at he
    exact he.symm.trans
      (congrArg (fun k => k z) (cyclesMap_i g n)).symm
  have he := congrArg (fun k => k z) (homologyπ_naturality (φ := g) (i := n))
  change homologyMap g n (R.homologyπ n z) = Q.homologyπ n (cyclesMap g n z) at he
  rw [hz] at he
  exact he.trans hboundary

end SmoothR1H1.Topology
end

end FzIntegralSupportLocalization

noncomputable section FzIntegralSupportContinuity

/-
# Enlarging the support of a relative singular class

Every relative class lifts to an open neighborhood of its support. An ambient
representative has a boundary with finitely many simplex images outside that
support. Their closed union can be removed, so the same representative is
already a relative cycle on an open neighborhood. No compactness assumption
on the original support is needed.
-/

section
open CategoryTheory Limits HomologicalComplex

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

theorem exists_open_integralRelativeProjection_support [T2Space X]
    (K : Set X) (n : Nat) (c : (integralChains X).X n)
    (hc : (integralRelativeProjection Kᶜ).f n c = 0) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      (integralRelativeProjection Uᶜ).f n c = 0 := by
  classical
  let F := (integralChainCoordinates X n c).support
  let S : Set X := ⋃ s ∈ F, Set.range s
  have hS : IsCompact S :=
    F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have hr : c ∈ LinearMap.range ((integralSubspaceChains Kᶜ).f n).hom :=
    (integralProjection_eq_zero_iff (integralSubspaceChains Kᶜ) n c).mp hc
  have hs := (integral_subspace_range_iff Kᶜ n c).mp hr
  refine ⟨Sᶜ, hS.isClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx hxS
    obtain ⟨s, hsf, hxs⟩ := Set.mem_iUnion₂.mp hxS
    exact hs s hsf hxs hx
  · rw [compl_compl]
    apply (integralProjection_eq_zero_iff (integralSubspaceChains S) n c).mpr
    apply (integral_subspace_range_iff S n c).mpr
    intro s hsf y hy
    exact Set.mem_iUnion₂.mpr ⟨s, hsf, hy⟩

/-- A relative class is the restriction of a class with open support. -/
theorem exists_open_integralRelativeHomology_lift [T2Space X]
    (K : Set X) (n : Nat) (a : integralRelativeHomology Kᶜ n) :
    ∃ U : Set X, IsOpen U ∧ ∃ hKU : K ⊆ U,
      ∃ b : integralRelativeHomology Uᶜ n,
        homologyMap (integralRelativeRestriction (Set.compl_subset_compl.mpr hKU)) n b = a := by
  let C := integralChains X
  let R := integralRelativeChains Kᶜ
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ n)).mp inferInstance a
  obtain ⟨c, hc⟩ := integralProjection_surjective (integralSubspaceChains Kᶜ) n
    (R.iCycles n z)
  let m := (ComplexShape.down Nat).next n
  have hdc : (integralRelativeProjection Kᶜ).f m (C.d n m c) = 0 := by
    have he := congrArg (fun g => g c) ((integralRelativeProjection Kᶜ).comm n m)
    change R.d n m ((integralRelativeProjection Kᶜ).f n c) =
      (integralRelativeProjection Kᶜ).f m (C.d n m c) at he
    rw [hc] at he
    exact he.symm.trans (congrArg (fun g => g z) (R.iCycles_d n m))
  obtain ⟨U, hU, hKU, hdU⟩ :=
    exists_open_integralRelativeProjection_support K m (C.d n m c) hdc
  let Q := integralRelativeChains Uᶜ
  let f : Q ⟶ R := integralRelativeRestriction (Set.compl_subset_compl.mpr hKU)
  let q : Q.X n := (integralRelativeProjection Uᶜ).f n c
  have hq : (Q.sc n).g q = 0 := by
    have he := congrArg (fun g => g c) ((integralRelativeProjection Uᶜ).comm n m)
    change Q.d n m q = (integralRelativeProjection Uᶜ).f m (C.d n m c) at he
    exact he.trans hdU
  let w : Q.cycles n := (Q.sc n).cyclesMk q hq
  have hw : Q.iCycles n w = q := (Q.sc n).i_cyclesMk q hq
  have hwz : cyclesMap f n w = z := by
    apply (ModuleCat.mono_iff_injective (R.iCycles n)).mp inferInstance
    have hi := congrArg (fun g => g w) (cyclesMap_i f n)
    change R.iCycles n (cyclesMap f n w) = f.f n (Q.iCycles n w) at hi
    rw [hi, hw]
    have hp := congrArg (fun g => g.f n c)
      (integralRelativeRestriction_projection (Set.compl_subset_compl.mpr hKU))
    change f.f n q = (integralRelativeProjection Kᶜ).f n c at hp
    exact hp.trans hc
  refine ⟨U, hU, hKU, Q.homologyπ n w, ?_⟩
  have he := congrArg (fun g => g w) (homologyπ_naturality (φ := f) (i := n))
  change homologyMap f n (Q.homologyπ n w) = R.homologyπ n (cyclesMap f n w) at he
  rw [hwz, hz] at he
  exact he

/-- Every intermediate support in a sufficiently small open neighborhood
admits a class restricting to the given class. -/
theorem exists_open_integralRelativeHomology_lift_forall [T2Space X]
    (K : Set X) (n : Nat) (a : integralRelativeHomology Kᶜ n) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ (L : Set X) (hKL : K ⊆ L), L ⊆ U →
        ∃ b : integralRelativeHomology Lᶜ n,
          homologyMap (integralRelativeRestriction
            (Set.compl_subset_compl.mpr hKL)) n b = a := by
  obtain ⟨U, hU, hKU, b, hb⟩ := exists_open_integralRelativeHomology_lift K n a
  refine ⟨U, hU, hKU, ?_⟩
  intro L hKL hLU
  refine ⟨homologyMap (integralRelativeRestriction (Set.compl_subset_compl.mpr hLU)) n b, ?_⟩
  have hc : (CategoryStruct.comp (integralRelativeRestriction (Set.compl_subset_compl.mpr hLU) ) (
      integralRelativeRestriction (Set.compl_subset_compl.mpr hKL))) =
        integralRelativeRestriction (Set.compl_subset_compl.mpr hKU) := by
    rw [integralRelativeRestriction_comp]
  have he := congrArg (fun g : integralRelativeChains Uᶜ ⟶ integralRelativeChains Kᶜ =>
    homologyMap g n b) hc
  rw [homologyMap_comp] at he
  exact he.trans hb

end SmoothR1H1.Topology
end

end FzIntegralSupportContinuity

noncomputable section GnIntegralCompactSupport

/-
# Integral homology supported on compact Euclidean sets

Compact supports admit finite closed-ball neighborhoods.  Outward continuity
of relative cycles and the finite Mayer--Vietoris induction therefore pass
the convex calculations to arbitrary compact subsets of Euclidean space.
-/

section
open CategoryTheory Limits HomologicalComplex Metric Set

universe u v

namespace SmoothR1H1.Topology

theorem exists_finite_closedBall_support_neighborhood
    {X : Type u} [PseudoMetricSpace X]
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : Real, 0 < r ∧ ∃ s : Finset K,
      K ⊆ interior (⋃ x ∈ s, closedBall (x : X) r) ∧
      (⋃ x ∈ s, closedBall (x : X) r) ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) r)
    (fun _ => isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr⟩)
  refine ⟨r, hr, s, ?_, ?_⟩
  · apply hs.trans
    apply (isOpen_biUnion (fun x _ => isOpen_ball)).subset_interior_iff.mpr
    exact iUnion₂_mono (fun _ _ => ball_subset_closedBall)
  · exact iUnion₂_subset (fun x _ => (closedBall_subset_cthickening x.property r).trans hrU)

variable {k : Nat}

private theorem euclidean_compact_convex_above
    (K : Set (EuclideanSpace Real (Fin (k + 1)))) (hK : IsCompact K)
    (hc : Convex Real K) (n : Nat) :
    IsZero (integralSupportHomology K (n + (k + 2))) := by
  rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact integralSupportHomology_empty_isZero (n + (k + 2))
  · exact integralEuclideanCompactConvexSupportAbove_isZero K hK hc x hx n

private theorem euclidean_convex_intersection_above
    {ι : Type v} (s : Finset ι) (F : ι → Set (EuclideanSpace Real (Fin (k + 1))))
    (hs : s.Nonempty) (hF : ∀ i ∈ s, IsCompact (F i))
    (hc : ∀ i ∈ s, Convex Real (F i)) (n : Nat) :
    IsZero (integralSupportHomology (⋂ i ∈ s, F i) (n + (k + 2))) := by
  obtain ⟨j, hj⟩ := hs
  apply euclidean_compact_convex_above
  · exact (hF j hj).of_isClosed_subset
      (isClosed_iInter (fun i => isClosed_iInter (fun hi => (hF i hi).isClosed)))
      (fun x hx => mem_iInter.mp (mem_iInter.mp hx j) hj)
  · exact convex_iInter (fun i => convex_iInter (fun hi => hc i hi))

theorem integralEuclideanFiniteConvexSupportAbove_isZero
    {ι : Type v} (s : Finset ι) (F : ι → Set (EuclideanSpace Real (Fin (k + 1))))
    (hF : ∀ i ∈ s, IsCompact (F i)) (hc : ∀ i ∈ s, Convex Real (F i)) (n : Nat) :
    IsZero (integralSupportHomology (⋃ i ∈ s, F i) (n + (k + 2))) := by
  apply integralSupportHomology_finset_union_isZero s F (k + 2) (fun i hi => (hF i hi).isClosed)
  intro t ht htn m
  exact euclidean_convex_intersection_above t F htn
    (fun i hi => hF i (ht hi)) (fun i hi => hc i (ht hi)) m

theorem integralEuclideanFiniteConvexSupportTop_detected
    {ι : Type v} (s : Finset ι) (F : ι → Set (EuclideanSpace Real (Fin (k + 1))))
    (hF : ∀ i ∈ s, IsCompact (F i)) (hc : ∀ i ∈ s, Convex Real (F i))
    (a : integralSupportHomology (⋃ i ∈ s, F i) (k + 1))
    (ha : ∀ x, ∀ hx : x ∈ ⋃ i ∈ s, F i,
      integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) (k + 1) a = 0) :
    a = 0 := by
  apply integralSupportHomology_finset_union_detected s F (k + 1)
    (fun i hi => (hF i hi).isClosed) ?_ ?_ a ha
  · intro t ht htn n
    exact euclidean_convex_intersection_above t F htn
      (fun i hi => hF i (ht hi)) (fun i hi => hc i (ht hi)) n
  · intro i hi b hb
    rcases (F i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hz : IsZero (integralSupportHomology (F i) (k + 1)) := by
        rw [h]
        exact integralSupportHomology_empty_isZero (k + 1)
      exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
    · let := integralCompactConvexSupportRestriction_homology_isIso
        (F i) (hF i hi) (hc i hi) x hx (k + 1)
      apply (ModuleCat.mono_iff_injective
        (integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) (k + 1))).mp inferInstance
      rw [map_zero]
      exact hb x hx

/-- Relative integral homology above the dimension vanishes for every
compact support in Euclidean space. -/
theorem integralEuclideanCompactSupportAbove_isZero
    (K : Set (EuclideanSpace Real (Fin (k + 1)))) (hK : IsCompact K) (n : Nat) :
    IsZero (integralSupportHomology K (n + (k + 2))) := by
  have hz : ∀ a : integralSupportHomology K (n + (k + 2)), a = 0 := by
    intro a
    obtain ⟨U, hU, hKU, hlift⟩ := exists_open_integralRelativeHomology_lift_forall K (n + (k + 2)) a
    obtain ⟨r, hr, s, hKs, hsU⟩ :=
      exists_finite_closedBall_support_neighborhood K U hK hU hKU
    let L := ⋃ x ∈ s, closedBall (x : EuclideanSpace Real (Fin (k + 1))) r
    have hKL : K ⊆ L := hKs.trans interior_subset
    obtain ⟨b, hb⟩ := hlift L hKL hsU
    have hb₀ : b = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp
        (integralEuclideanFiniteConvexSupportAbove_isZero s
          (fun x : K => closedBall (x : EuclideanSpace Real (Fin (k + 1))) r)
          (fun _ _ => isCompact_closedBall _ _) (fun _ _ => convex_closedBall _ _) n)).elim _ _
    rw [hb₀, map_zero] at hb
    exact hb.symm
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- A top-degree class with compact Euclidean support is determined by its
restrictions at all points of that support. -/
theorem integralEuclideanCompactSupportTop_detected
    (K : Set (EuclideanSpace Real (Fin (k + 1)))) (hK : IsCompact K)
    (a : integralSupportHomology K (k + 1))
    (ha : ∀ x, ∀ hx : x ∈ K,
      integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) (k + 1) a = 0) :
    a = 0 := by
  obtain ⟨U, hU, hKU, b, hb⟩ := exists_open_integralRelativeHomology_lift K (k + 1) a
  change integralSupportHomologyRestriction hKU (k + 1) b = a at hb
  have hlocal : ∀ x : K,
      integralSupportHomologyRestriction
        (singleton_subset_iff.mpr (hKU x.property)) (k + 1) b = 0 := by
    intro x
    have he := congrArg (fun f => f b)
      (integralSupportHomologyRestriction_comp
        (singleton_subset_iff.mpr x.property) hKU (k + 1))
    change integralSupportHomologyRestriction (singleton_subset_iff.mpr x.property) (k + 1)
        (integralSupportHomologyRestriction hKU (k + 1) b) =
      integralSupportHomologyRestriction
        (singleton_subset_iff.mpr (hKU x.property)) (k + 1) b at he
    rw [hb] at he
    exact he.symm.trans (ha x x.property)
  have hnear : ∀ x : K, ∃ V : Set (EuclideanSpace Real (Fin (k + 1))),
      IsOpen V ∧ (x : EuclideanSpace Real (Fin (k + 1))) ∈ V ∧
        integralSupportHomologyRestriction (inter_subset_left : U ∩ V ⊆ U) (k + 1) b = 0 := by
    intro x
    exact exists_open_integralRelativeHomology_restriction_eq_zero
      U (k + 1) b x (hKU x.property) (hlocal x)
  choose V hV hxV hbV using hnear
  let W := U ∩ ⋃ x : K, V x
  have hW : IsOpen W := hU.inter (isOpen_iUnion hV)
  have hKW : K ⊆ W := fun x hx => ⟨hKU hx, mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩⟩
  have hWlocal : ∀ y, ∀ hy : y ∈ W,
      integralSupportHomologyRestriction (singleton_subset_iff.mpr hy.1) (k + 1) b = 0 := by
    intro y hy
    obtain ⟨x, hyV⟩ := mem_iUnion.mp hy.2
    have hsmall : {y} ⊆ U ∩ V x := singleton_subset_iff.mpr ⟨hy.1, hyV⟩
    have he := congrArg (fun f => f b)
      (integralSupportHomologyRestriction_comp hsmall inter_subset_left (k + 1))
    change integralSupportHomologyRestriction hsmall (k + 1)
        (integralSupportHomologyRestriction inter_subset_left (k + 1) b) =
      integralSupportHomologyRestriction (singleton_subset_iff.mpr hy.1) (k + 1) b at he
    rw [hbV x, map_zero] at he
    exact he.symm
  obtain ⟨r, hr, s, hKs, hsW⟩ :=
    exists_finite_closedBall_support_neighborhood K W hK hW hKW
  let L := ⋃ x ∈ s, closedBall (x : EuclideanSpace Real (Fin (k + 1))) r
  have hKL : K ⊆ L := hKs.trans interior_subset
  have hLU : L ⊆ U := hsW.trans inter_subset_left
  let c : integralSupportHomology L (k + 1) := integralSupportHomologyRestriction hLU (k + 1) b
  have hc : c = 0 := by
    apply integralEuclideanFiniteConvexSupportTop_detected s
      (fun x : K => closedBall (x : EuclideanSpace Real (Fin (k + 1))) r)
      (fun _ _ => isCompact_closedBall _ _) (fun _ _ => convex_closedBall _ _)
    intro y hy
    have he := congrArg (fun f => f b)
      (integralSupportHomologyRestriction_comp (singleton_subset_iff.mpr hy) hLU (k + 1))
    change integralSupportHomologyRestriction (singleton_subset_iff.mpr hy) (k + 1) c =
      integralSupportHomologyRestriction (singleton_subset_iff.mpr (hLU hy)) (k + 1) b at he
    exact he.trans (hWlocal y (hsW hy))
  have hca : integralSupportHomologyRestriction hKL (k + 1) c = a := by
    dsimp only [c]
    rw [← ConcreteCategory.comp_apply, integralSupportHomologyRestriction_comp]
    exact hb
  rw [hc, map_zero] at hca
  exact hca.symm

end SmoothR1H1.Topology
end

end GnIntegralCompactSupport

noncomputable section GnIntegralManifoldSupport

/-
# Compact support homology on three-manifolds

Open charts transport the Euclidean compact-support calculation, including
its singleton restriction maps. Finite compact support gluing then proves
higher-degree vanishing and top-degree point detection on the manifold.
-/

section
open CategoryTheory Limits
open Set

universe u

namespace SmoothR1H1.Topology

variable {k : Nat}

theorem integralManifoldCompactSupport
    {M : Type} [TopologicalSpace M] [T2Space M] [RegularSpace M]
    [ChartedSpace (EuclideanSpace Real (Fin (k + 1))) M]
    (K : Set M) (hK : IsCompact K) :
    (∀ n : Nat, IsZero (integralSupportHomology K (n + (k + 2)))) ∧
      IntegralSupportDetected K (k + 1) := by
  apply integralCompactSupport_local_to_global K hK (k + 1)
  intro x hx
  let e := chartAt (EuclideanSpace Real (Fin (k + 1))) x
  refine ⟨e.source, e.open_source, mem_chart_source _ x, ?_⟩
  intro L hL hLs
  have himage : IsCompact (e '' L) :=
    hL.image_of_continuousOn (e.continuousOn.mono hLs)
  constructor
  · intro n
    let E := (integralChartSupportHomologyIso e L hL hLs (n + (k + 2))).toLinearEquiv
    have hz := ModuleCat.isZero_iff_subsingleton.mp
      (integralEuclideanCompactSupportAbove_isZero (e '' L) himage n)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun a b => E.injective (hz.elim (E a) (E b))⟩
  · intro a ha
    let E := (integralChartSupportHomologyIso e L hL hLs (k + 1)).toLinearEquiv
    apply E.injective
    rw [map_zero]
    apply integralEuclideanCompactSupportTop_detected (e '' L) himage (E a)
    rintro y ⟨z, hz, rfl⟩
    have he := (ConcreteCategory.congr_hom (integralChartSupportHomologyIso_naturality e hL isCompact_singleton hLs
      (singleton_subset_iff.mpr (hLs hz)) (singleton_subset_iff.mpr hz) (k + 1)) a).symm
    change (integralChartSupportHomologyIso e {z} isCompact_singleton _ (k + 1)).hom
      (integralSupportHomologyRestriction (singleton_subset_iff.mpr hz) (k + 1) a) =
      integralSupportHomologyRestriction (Set.image_mono (f := e) (singleton_subset_iff.mpr hz)) (k + 1) (E a) at he
    rw [ha z hz, map_zero] at he
    have himg : e '' ({z} : Set M) = ({e z} : Set (EuclideanSpace Real (Fin (k + 1)))) :=
      Set.image_singleton
    have hs : ({e z} : Set (EuclideanSpace Real (Fin (k + 1)))) ⊆ e '' ({z} : Set M) := by
      rw [himg]
    have hm := congrArg (fun f => f (E a))
      (integralSupportHomologyRestriction_comp hs
        (Set.image_mono (f := e) (singleton_subset_iff.mpr hz)) (k + 1))
    change integralSupportHomologyRestriction hs (k + 1)
        (integralSupportHomologyRestriction
          (Set.image_mono (f := e) (singleton_subset_iff.mpr hz)) (k + 1) (E a)) =
      integralSupportHomologyRestriction
        (hs.trans (Set.image_mono (f := e) (singleton_subset_iff.mpr hz))) (k + 1) (E a) at hm
    rw [← he, map_zero] at hm
    exact hm.symm

end SmoothR1H1.Topology
end

end GnIntegralManifoldSupport

noncomputable section FzIntegralSupportUniv

/-
# Absolute homology as homology supported on the whole space

The singular chains of the empty subspace vanish in every degree. Thus the
actual quotient projection for the pair with empty subspace is an isomorphism.
-/

section
open CategoryTheory Limits HomologicalComplex Set

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSubspaceChains_empty : integralSubspaceChains (∅ : Set X) = 0 := by
  classical
  have hzero (n : Nat) (a : (integralChains (∅ : Set X)).X n) : a = 0 := by
    apply (integralChainCoordinates (∅ : Set X) n).injective
    ext s
    exact (s ⟨Pi.single (0 : Fin (n + 1)) 1, single_mem_stdSimplex Real 0⟩).property.elim
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rw [hzero n a]
  simp

theorem integralRelativeProjection_empty_isIso :
    IsIso (integralRelativeProjection (∅ : Set X)) := by
  change IsIso (cokernel.π (integralSubspaceChains (∅ : Set X)))
  rw [integralSubspaceChains_empty]
  infer_instance

end SmoothR1H1.Topology
end

end FzIntegralSupportUniv
noncomputable section FzIntegralHomologyZero

/-
# The augmentation of integral homology in degree zero

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace SmoothR1H1.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralHomologyZeroAugmentation (X : Type u) [TopologicalSpace X] :
    integralHomology X 0 ⟶ integralCoefficient :=
  (TopCat.of X).singularHomology₀ε integralCoefficient

def integralPointClass (x : X) : integralCoefficient ⟶ integralHomology X 0 :=
  (CategoryStruct.comp ((integralChains X).liftCycles
    (integralSingularGenerator (ContinuousMap.const (integralSimplex 0) x))
    0 (by simp) (by simp) ) ( (integralChains X).homologyπ 0))

theorem integralPointClass_augmentation (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( integralHomologyZeroAugmentation X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    integralCoefficient _

theorem integralHomologyZero_hom_ext {M : ModuleCat.{u} Int}
    (f g : integralHomology X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (integralPointClass x ) ( f)) = (CategoryStruct.comp (integralPointClass x ) ( g))) : f = g := by
  let K := integralChains X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (integralSimplex 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (integralSingularGenerator s ) ( e.inv)) =
      K.liftCycles (integralSingularGenerator s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (integralSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (integralSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (integralSingularGenerator s), hl,
    ← Category.assoc (integralSingularGenerator s), hl, hs]
  exact h (s default)

theorem integralPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( HomologicalComplex.homologyMap
        (integralChainsFunctor.map (TopCat.ofHom f)) 0)) = integralPointClass (f x) := by
  let F := integralChainsFunctor.map (TopCat.ofHom f)
  let sx := integralSingularGenerator (ContinuousMap.const (integralSimplex 0) x)
  let sy := integralSingularGenerator (ContinuousMap.const (integralSimplex 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact integralSingularGenerator_map (ContinuousMap.const (integralSimplex 0) x) f
  have hl : (integralChains Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (integralChains Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((integralChains Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((integralChains X).liftCycles sx 0 (by simp) (by simp) ) (
      (integralChains X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((integralChains Y).liftCycles sy 0 (by simp) (by simp) ) (
      (integralChains Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem integralHomologyZeroAugmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom f)) 0 ) (
      integralHomologyZeroAugmentation Y)) = integralHomologyZeroAugmentation X := by
  apply integralHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, integralPointClass_map,
    integralPointClass_augmentation, integralPointClass_augmentation]

theorem integralHomologyZeroAugmentation_isIso (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (integralHomologyZeroAugmentation X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε integralCoefficient)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def integralHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom f)) 0) ≅
      kernel (integralHomologyZeroAugmentation X) := by
  let := integralHomologyZeroAugmentation_isIso Y
  exact (kernelCompMono _ (integralHomologyZeroAugmentation Y)).symm ≪≫
    kernelIsoOfEq (integralHomologyZeroAugmentation_natural f)

end SmoothR1H1.Topology

end FzIntegralHomologyZero

noncomputable section FzIntegralZeroSphere

/-
# The integral reduced homology of the zero-sphere

The two point classes give two free integral coordinates. Augmentation is
their sum, whose kernel is the integral module generated by their difference.
-/

open CategoryTheory Limits

universe u

namespace SmoothR1H1.Topology

private def integralPairSum :
    ModuleCat.of Int (Bool → ULift.{u} Int) ⟶ integralCoefficient :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} Int) →ₗ[Int] ULift.{u} Int) +
      LinearMap.proj true)

private def integralPairSumKernelIso : kernel integralPairSum.{u} ≅ integralCoefficient := by
  let e : LinearMap.ker integralPairSum.{u}.hom ≃ₗ[Int] ULift.{u} Int :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0
        exact add_neg_cancel a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          have ht : z.val true = -z.val false := by
            simpa using congrArg (fun a => a - z.val false) hz
          exact ht.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer integralPairSum ≪≫ e.toModuleIso

/-- A space with exactly two path components has augmentation kernel `Z`. -/
def integralTwoComponentsAugmentationKernelIso
    (X : Type u) [TopologicalSpace X] (e : ZerothHomotopy X ≃ Bool) :
    kernel (integralHomologyZeroAugmentation X) ≅ integralCoefficient := by
  classical
  let Q : ZerothHomotopy X → ModuleCat.{u} Int := fun _ => integralCoefficient
  let eS : (∐ Q) ≅ ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (ZerothHomotopy X)⟩
  let eF : ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) ≅
      ModuleCat.of Int (Bool → ULift.{u} Int) :=
    ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e).trans
      (Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso integralCoefficient
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : (CategoryStruct.comp (eS.hom ) ( (CategoryStruct.comp (eF.hom ) ( integralPairSum)))) = Limits.Sigma.desc (fun _ => 𝟙 integralCoefficient) := by
    apply Sigma.hom_ext
    intro i
    have hi : (CategoryStruct.comp (Sigma.ι Q i ) ( eS.hom)) =
        ModuleCat.ofHom (Finsupp.lsingle i (R := Int) (M := ULift.{u} Int)) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : (CategoryStruct.comp (integralHomologyZeroAugmentation X ) ( (Iso.refl integralCoefficient).hom)) =
      (CategoryStruct.comp (E.hom ) ( integralPairSum)) := by
    rw [Iso.refl_hom, Category.comp_id]
    change integralHomologyZeroAugmentation X = (CategoryStruct.comp (((CategoryStruct.comp (eH.hom ) ( (CategoryStruct.comp (eS.hom ) ( eF.hom))))) ) ( integralPairSum))
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id integralCoefficient).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ integralPairSumKernelIso

private def integralZerothHomotopyEquivOfTotallyDisconnected
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    ZerothHomotopy X ≃ X where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have h := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using h)
  invFun := ZerothHomotopy.mk
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  right_inv := fun _ => rfl

private def integralRealUnitSphereEquivBool : Metric.sphere (0 : Real) 1 ≃ Bool where
  toFun x := if x.val = 1 then true else false
  invFun b := ⟨if b then 1 else -1, by cases b <;> simp⟩
  left_inv x := by
    have hxnorm : |x.val| = 1 := by
      have hx : dist x.val (0 : Real) = 1 := x.property
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
    apply Subtype.ext
    rcases hx with hx | hx <;> norm_num [hx]
  right_inv b := by cases b <;> norm_num

private def integralZeroSphereEquivBool :
    Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans integralRealUnitSphereEquivBool

/-- The zero-sphere supplies the explicit integral base of sphere homology. -/
def integralZeroSphereAugmentationKernelIso :
    kernel (integralHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) ≅ integralCoefficient := by
  let S := Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool integralZeroSphereEquivBool.symm
  exact integralTwoComponentsAugmentationKernelIso S
    ((integralZerothHomotopyEquivOfTotallyDisconnected S).trans integralZeroSphereEquivBool)

end SmoothR1H1.Topology

end FzIntegralZeroSphere

noncomputable section FzIntegralSphereBase

/-
# The first integral sphere homology groups

The contractible two-chart cover of the circle reduces its degree-one group
to the reduced degree-zero group of the zero-sphere. The higher displayed
groups then follow by the closed sphere recurrence.
-/

open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

universe u

namespace SmoothR1H1.Topology

def integralSphereH1Iso :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin 2)) 1) 1 ≅
      integralCoefficient := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover 0
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : EuclideanSpace Real (Fin 2)) 1) ⁻¹' A
  let eCover := integralContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ sphere (0 : EuclideanSpace Real (Fin 1)) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := integralHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := integralHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (integralHomologyZeroAugmentation AB) ≅
        kernel (integralHomologyZeroAugmentation
          (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) := by
    apply kernel.mapIso (integralHomologyZeroAugmentation AB)
      (integralHomologyZeroAugmentation
      (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) eH0 (Iso.refl _)
    change (CategoryStruct.comp (integralHomologyZeroAugmentation AB ) ( 𝟙 _)) = _
    rw [Category.comp_id]
    exact (integralHomologyZeroAugmentation_natural eInter.toFun).symm
  exact ⟨eCover ≪≫ eKernelB ≪≫ eKernelS ≪≫
    integralZeroSphereAugmentationKernelIso⟩

end SmoothR1H1.Topology

end FzIntegralSphereBase

open CategoryTheory SmoothR1H1.Topology
noncomputable section
namespace SmoothR1H1.SphereTop
def sphereIso (k : ℕ) :
    integralHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+2))) 1) (k+1) ≅ integralCoefficient := by
  induction k with
  | zero => exact integralSphereH1Iso
  | succ k ih => exact integralSphereHomologySuccIso k ≪≫ ih
end SmoothR1H1.SphereTop
noncomputable section CoeffBridge

open CategoryTheory Limits AlgebraicTopology
section
namespace IntegralComparison
abbrev U := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
abbrev R := ModuleCat.of ℤ (ULift.{0} ℤ)
abbrev coeff : U.obj R ≅ AddCommGrpCat.of ℤ := (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso

def freeIso : sigmaConst.{0}.obj (U.obj R) ≅ sigmaConst.obj R ⋙ U := by
  refine NatIso.ofComponents (fun I => (PreservesCoproduct.iso U (fun _ : I => R)).symm) ?_
  intro I J f
  apply Sigma.hom_ext
  intro i
  change (CategoryStruct.comp (Sigma.ι _ i) (CategoryStruct.comp (Sigma.map' f (fun _ => 𝟙 _))
    (sigmaComparison U (fun _ : J => R)))) = CategoryStruct.comp (Sigma.ι _ i)
    (CategoryStruct.comp (sigmaComparison U (fun _ : I => R)) (U.map (Sigma.map' f (fun _ => 𝟙 _))))
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
    ← U.map_comp, Sigma.ι_comp_map', Category.id_comp]

def chainIso (X : TopCat.{0}) :
    ((singularChainComplexFunctor AddCommGrpCat).obj (U.obj R)).obj X ≅
    (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X) := by
  let S := TopCat.toSSet.obj X
  let A := S ⋙ sigmaConst.obj R
  let e := (alternatingFaceMapComplex AddCommGrpCat).mapIso (Functor.isoWhiskerLeft S freeIso)
  have q := Functor.congr_obj (map_alternatingFaceMapComplex U) A
  exact e ≪≫ (eqToIso q).symm
end IntegralComparison
end

end CoeffBridge

end
section

/-
The unit sphere in EuclideanSpace R (Fin (m + 3)) is simply connected. Approximate a based loop
by a Bernstein polynomial in ambient space, radially project it and the straight-line homotopy;
the projected loop omits a point (a nonzero coordinate polynomial has finitely many zeros), and
stereographic projection contracts the loop in the punctured sphere.
-/

-- Credit: adapted from the merged proof proofs/PoincareConjecture.poincare_conjecture.variants.
-- dimension_two.R1.H3.lean by @dk8827 (PR #1958), generalized from Fin 3 to Fin (m + 3).

open Metric Filter Set Polynomial
open scoped unitInterval BigOperators

namespace P5SphereLoops

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 2 + 1))
private abbrev S (m : ℕ) := sphere (0 : E m) 1

private def i0 (m : ℕ) : Fin (m + 2 + 1) := ⟨0, by omega⟩
private def i1 (m : ℕ) : Fin (m + 2 + 1) := ⟨1, by omega⟩
private def i2 (m : ℕ) : Fin (m + 2 + 1) := ⟨2, by omega⟩

private noncomputable def radial {m : ℕ} (y : E m) : E m := ‖y‖⁻¹ • y

private theorem radial_mem {m : ℕ} (y : E m) (hy : y ≠ 0) : radial y ∈ sphere (0 : E m) 1 := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  change dist (radial y) 0 = 1
  rw [dist_zero_right, radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hn.ne']

private theorem radial_fixed {m : ℕ} (x : S m) : radial (x : E m) = x := by
  rw [radial, norm_eq_of_mem_sphere x, inv_one, one_smul]

private theorem radial_continuous {m : ℕ} : ContinuousOn (radial (m := m)) ({0}ᶜ : Set (E m)) := by
  exact (continuous_norm.continuousOn.inv₀
    (fun _ hy => norm_ne_zero_iff.2 (by simpa using hy))).smul continuous_id.continuousOn

private theorem bernstein_coord {m : ℕ} (n : ℕ) (f : C(I, E m)) :
    ∃ P : ℝ[X], ∀ t : I, P.eval (t : ℝ) = bernsteinApproximation n f t (i0 m) := by
  let l : E m →L[ℝ] ℝ := EuclideanSpace.proj (i0 m)
  refine ⟨∑ k : Fin (n + 1), C (l (f (bernstein.z k))) *
    bernsteinPolynomial ℝ n k, fun t => ?_⟩
  change _ = l (bernsteinApproximation n f t)
  rw [bernsteinApproximation.apply, map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp [bernstein, Polynomial.toContinuousMapOn, Polynomial.toContinuousMap, mul_comm]

private theorem radial_ratio {m : ℕ} (u : E m) (hu : u ≠ 0) :
    radial u (i2 m) / radial u (i1 m) = u (i2 m) / u (i1 m) := by
  change ((‖u‖ : ℝ)⁻¹ * u (i2 m)) / ((‖u‖ : ℝ)⁻¹ * u (i1 m)) = _
  exact mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 hu))

private theorem omits_point {m : ℕ} (g : C(I, E m)) (hn : ∀ t, g t ≠ 0)
    (P : ℝ[X]) (hP : ∀ t : I, P.eval (t : ℝ) = g t (i0 m)) :
    ∃ y : S m, ∀ t : I, radial (g t) ≠ (y : E m) := by
  classical
  have h01 : i0 m ≠ i1 m := by simp [i0, i1]
  have h02 : i0 m ≠ i2 m := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 m ≠ i2 m := by simp [i1, i2, Fin.ext_iff]
  by_cases h : P = 0
  · let w : E m := WithLp.toLp 2 (fun i => if i = i0 m then 1 else 0)
    have hw0 : w (i0 m) = 1 := by simp [w]
    have hw : w ≠ 0 := by
      intro he
      have h0 := congrArg (fun x : E m => x (i0 m)) he
      simp only [hw0] at h0
      norm_num at h0
    refine ⟨⟨radial w, radial_mem w hw⟩, fun t he => ?_⟩
    have h0 : g t (i0 m) = 0 := by simp [← hP t, h]
    have he0 := congrArg (fun x : E m => x (i0 m)) he
    change ‖g t‖⁻¹ * g t (i0 m) = ‖w‖⁻¹ * w (i0 m) at he0
    have hp : 0 < (‖w‖ : ℝ)⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
    rw [h0, mul_zero, hw0, mul_one] at he0
    exact hp.ne' he0.symm
  · have ht : Set.Finite {t : I | P.eval (t : ℝ) = 0} :=
      (Polynomial.finite_setOfPred_isRoot h).preimage Subtype.val_injective.injOn
    let ratio (t : I) := g t (i2 m) / g t (i1 m)
    obtain ⟨r, hr⟩ := (ht.image ratio).exists_notMem
    let w : E m := WithLp.toLp 2 (fun i => if i = i1 m then 1 else if i = i2 m then r else 0)
    have hw0 : w (i0 m) = 0 := by simp [w, h01, h02]
    have hw1 : w (i1 m) = 1 := by simp [w]
    have hw2 : w (i2 m) = r := by simp [w, h12.symm]
    have hw : w ≠ 0 := by
      intro he
      have h1 := congrArg (fun x : E m => x (i1 m)) he
      simp only [hw1] at h1
      norm_num at h1
    refine ⟨⟨radial w, radial_mem w hw⟩, fun t he => ?_⟩
    have he0 := congrArg (fun x : E m => x (i0 m)) he
    change ‖g t‖⁻¹ * g t (i0 m) = ‖w‖⁻¹ * w (i0 m) at he0
    have ht0 : P.eval (t : ℝ) = 0 := by
      rw [hP]
      rw [hw0, mul_zero] at he0
      exact (mul_eq_zero.1 he0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hn t)))
    have heR := congrArg (fun x : E m => x (i2 m) / x (i1 m)) he
    simp only at heR
    rw [radial_ratio _ (hn t), radial_ratio w hw, hw1, hw2] at heR
    change ratio t = r / 1 at heR
    exact hr ⟨t, ht0, by simpa using heR⟩

private theorem homotopic_omitting {m : ℕ} {x : S m} (p : Path x x) :
    ∃ q : Path x x, p.Homotopic q ∧ ∃ y : S m, ∀ t : I, q t ≠ y := by
  let f : C(I, E m) := ⟨fun t => (p t : E m), continuous_subtype_val.comp p.continuous⟩
  have hnear : ∀ᶠ n in atTop, dist (bernsteinApproximation n f) f < 1 :=
    (Metric.tendsto_nhds.1 (bernsteinApproximation_uniform f)) 1 zero_lt_one
  obtain ⟨m', hm⟩ := eventually_atTop.1 hnear
  let n := m' + 1
  let g := bernsteinApproximation n f
  have hclose (t : I) : dist (g t) (f t) < 1 :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (hm n (Nat.le_succ m'))
  have g_zero : g 0 = (x : E m) := by simp [g, f, p.source]
  have g_one : g 1 = (x : E m) := by
    rw [show g 1 = f 1 from bernsteinApproximation.apply_one (by simp [n]) f]
    exact congrArg Subtype.val p.target
  let B (u : I × I) : E m := f u.2 + (u.1 : ℝ) • (g u.2 - f u.2)
  have B_cont : Continuous B := by unfold B; fun_prop
  have B_ne (u : I × I) : B u ≠ 0 := by
    intro h
    have hneg : (u.1 : ℝ) • (g u.2 - f u.2) = -(f u.2) :=
      eq_neg_of_add_eq_zero_right h
    have hnorm : ‖(u.1 : ℝ) • (g u.2 - f u.2)‖ = 1 := by
      rw [hneg, norm_neg]
      exact norm_eq_of_mem_sphere (p u.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg u.1.2.1, ← dist_eq_norm] at hnorm
    nlinarith [u.1.2.2, dist_nonneg (x := g u.2) (y := f u.2), hclose u.2]
  have g_ne (t : I) : g t ≠ 0 := by
    simpa [B] using B_ne (1, t)
  have g_radial_cont : Continuous (fun t => radial (g t)) :=
    radial_continuous.comp_continuous g.continuous (fun t => by simpa using g_ne t)
  let q : Path x x :=
    { toFun := fun t => ⟨radial (g t), radial_mem _ (g_ne t)⟩
      continuous_toFun := g_radial_cont.subtype_mk _
      source' := Subtype.ext (by simpa [g_zero] using radial_fixed x)
      target' := Subtype.ext (by simpa [g_one] using radial_fixed x) }
  have B_radial_cont : Continuous (fun u => radial (B u)) :=
    radial_continuous.comp_continuous B_cont (fun u => by simpa using B_ne u)
  refine ⟨q, ⟨{
    toFun := fun u => ⟨radial (B u), radial_mem _ (B_ne u)⟩
    continuous_toFun := B_radial_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simpa [B, f] using radial_fixed (p t))
    map_one_left := fun t => Subtype.ext (by simp [B, q])
    prop' := ?_ }⟩, ?_⟩
  · intro t u hu
    have h := (show u = 0 ∨ u = 1 by simpa using hu)
    rcases h with rfl | rfl
    · apply Subtype.ext
      simp [B, f, g_zero, p.source, radial_fixed x]
    · apply Subtype.ext
      simp [B, f, g_one, p.target, radial_fixed x]
  · obtain ⟨P, hP⟩ := bernstein_coord n f
    obtain ⟨y, hy⟩ := omits_point g g_ne P hP
    exact ⟨y, fun t he => hy t (congrArg Subtype.val he)⟩

private theorem punctured_simplyConnected {m : ℕ} (y : S m) :
    SimplyConnectedSpace ↥(({y} : Set (S m))ᶜ) := by
  let e := stereographic (norm_eq_of_mem_sphere y)
  have hs : e.source = ({y} : Set (S m))ᶜ :=
    stereographic_source (norm_eq_of_mem_sphere y)
  have ht : e.target = Set.univ := stereographic_target (norm_eq_of_mem_sphere y)
  let h := (Homeomorph.setCongr hs.symm).trans
    (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
  have : SimplyConnectedSpace ↥((ℝ ∙ (y : E m))ᗮ) :=
    SimplyConnectedSpace.ofContractible _
  exact h.toHomotopyEquiv.simplyConnectedSpace

theorem sphere_simplyConnected (m : ℕ) : SimplyConnectedSpace (S m) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_cast; omega) (0 : E m) zero_le_one), ?_⟩
  intro x p
  obtain ⟨q, hpq, y, hy⟩ := homotopic_omitting p
  have := punctured_simplyConnected y
  let x' : ↥(({y} : Set (S m))ᶜ) := ⟨x, by simpa [q.source] using hy 0⟩
  have hmem (t : I) : q t ∈ ({y} : Set (S m))ᶜ := by simpa using hy t
  let q' : Path x' x' :=
    { toFun := fun t => ⟨q t, hmem t⟩
      continuous_toFun := q.continuous.subtype_mk hmem
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q' (Path.refl x')
  let incl : C(↥(({y} : Set (S m))ᶜ), S m) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq : q'.map incl.continuous = q := by ext t; rfl
  have hr : (Path.refl x').map incl.continuous = Path.refl x := by ext t; rfl
  refine hpq.trans ⟨?_⟩
  simpa only [hq, hr] using H.map incl

end P5SphereLoops

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

def integralSupportDifference (K L : Set X) :
    integralSupportChains K ⊞ integralSupportChains L ⟶
      integralSupportChains (K ∩ L) :=
  biprod.desc (integralSupportRestriction (Set.inter_subset_left : K ∩ L ⊆ K))
    (-integralSupportRestriction (Set.inter_subset_right : K ∩ L ⊆ L))

def integralSupportComparison (K L : Set X) :
    integralSumQuotient Kᶜ Lᶜ ⟶ integralSupportChains (K ∩ L) :=
  CategoryStruct.comp (integralSumComparison Kᶜ Lᶜ) (integralRelativeSetIso (Set.compl_inter K L).symm).hom

@[simp]
theorem integralSupportComparison_left (K L : Set X) :
    CategoryStruct.comp (integralSumProjection Kᶜ Lᶜ) (integralSupportComparison K L) =
      integralSupportRestriction (Set.inter_subset_left : K ∩ L ⊆ K) := by
  apply (cancel_epi (integralRelativeProjection Kᶜ)).mp
  simp only [integralSupportComparison, ← Category.assoc,
    integralSumProjection_comparison, integralRelativeRestriction_projection,
    integralRelativeSetIso_projection, integralSupportRestriction_projection]

@[simp]
theorem integralSupportComparison_right (K L : Set X) :
    CategoryStruct.comp (integralSumRightProjection Kᶜ Lᶜ) (integralSupportComparison K L) =
      integralSupportRestriction (Set.inter_subset_right : K ∩ L ⊆ L) := by
  apply (cancel_epi (integralRelativeProjection Lᶜ)).mp
  rw [← Category.assoc, integralProjection_sumRightProjection,
    integralSumAmbientProjection, Category.assoc, integralSupportComparison_left,
    integralSupportRestriction_projection, integralSupportRestriction_projection]

@[simp]
theorem integralSupportComparison_difference (K L : Set X) :
    CategoryStruct.comp (integralSumDifference Kᶜ Lᶜ) (integralSupportComparison K L) =
      integralSupportDifference K L := by
  apply biprod.hom_ext'
  · simp [integralSumDifference, integralSupportDifference]
  · simp [integralSumDifference, integralSupportDifference, Preadditive.neg_comp]

theorem integralSupportComparison_homology_isIso
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat) :
    IsIso (homologyMap (integralSupportComparison K L) n) := by
  let : IsIso (homologyMap (integralSumComparison Kᶜ Lᶜ) n) :=
    integralSumComparison_homology_isIso Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl n
  rw [integralSupportComparison, homologyMap_comp]
  infer_instance

theorem exists_integralSupportHomology_union
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (a : integralSupportHomology K n) (b : integralSupportHomology L n)
    (hab : integralSupportHomologyRestriction (Set.inter_subset_left : K ∩ L ⊆ K) n a =
      integralSupportHomologyRestriction (Set.inter_subset_right : K ∩ L ⊆ L) n b) :
    ∃ c : integralSupportHomology (K ∪ L) n,
      integralSupportHomologyRestriction (Set.subset_union_left : K ⊆ K ∪ L) n c = a ∧
      integralSupportHomologyRestriction (Set.subset_union_right : L ⊆ K ∪ L) n c = b := by
  let C := integralSupportChains K
  let D := integralSupportChains L
  let v : (C ⊞ D).homology n :=
    homologyMap (biprod.inl : C ⟶ C ⊞ D) n a +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) n b
  have hfst : homologyMap (biprod.fst : C ⊞ D ⟶ C) n v = a := by
    simp [v, ← ConcreteCategory.comp_apply, ← homologyMap_comp]
  have hsnd : homologyMap (biprod.snd : C ⊞ D ⟶ D) n v = b := by
    simp [v, ← ConcreteCategory.comp_apply, ← homologyMap_comp]
  have hv : homologyMap (integralSumDifference Kᶜ Lᶜ) n v = 0 := by
    let := integralSupportComparison_homology_isIso K L hK hL n
    apply (ModuleCat.mono_iff_injective (homologyMap (integralSupportComparison K L) n)).mp
      inferInstance
    rw [map_zero, ← ConcreteCategory.comp_apply, ← homologyMap_comp,
      integralSupportComparison_difference]
    simp only [v, map_add, ← ConcreteCategory.comp_apply, ← homologyMap_comp,
      integralSupportDifference, biprod.inl_desc, biprod.inr_desc, homologyMap_neg]
    change (integralSupportHomologyRestriction (Set.inter_subset_left : K ∩ L ⊆ K) n).hom a +
      (-integralSupportHomologyRestriction (Set.inter_subset_right : K ∩ L ⊆ L) n).hom b = 0
    simpa only [ModuleCat.hom_neg, LinearMap.neg_apply, sub_eq_add_neg] using
      sub_eq_zero.mpr hab
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((integralSupportIntermediateSequence_shortExact K L).homology_exact₂ n) v hv
  change integralSupportHomology (K ∪ L) n at c
  change homologyMap (integralSupportUnionMap K L) n c = v at hc
  refine ⟨c, ?_, ?_⟩
  · have he := congrArg (homologyMap (biprod.fst : C ⊞ D ⟶ C) n) hc
    change homologyMap (biprod.fst : C ⊞ D ⟶ C) n
        (homologyMap (integralSupportUnionMap K L) n c) =
      homologyMap (biprod.fst : C ⊞ D ⟶ C) n v at he
    rw [← ConcreteCategory.comp_apply, integralSupportUnionMap_homology_fst, hfst] at he
    exact he
  · have he := congrArg (homologyMap (biprod.snd : C ⊞ D ⟶ D) n) hc
    change homologyMap (biprod.snd : C ⊞ D ⟶ D) n
        (homologyMap (integralSupportUnionMap K L) n c) =
      homologyMap (biprod.snd : C ⊞ D ⟶ D) n v at he
    rw [← ConcreteCategory.comp_apply, integralSupportUnionMap_homology_snd, hsnd] at he
    exact he

@[simp]
theorem integralSupportHomologyRestriction_apply_comp
    {K L D : Set X} (hKL : K ⊆ L) (hLD : L ⊆ D) (n : Nat)
    (a : integralSupportHomology D n) :
    integralSupportHomologyRestriction hKL n (integralSupportHomologyRestriction hLD n a) =
      integralSupportHomologyRestriction (hKL.trans hLD) n a :=
  congrArg (fun f => f a) (integralSupportHomologyRestriction_comp hKL hLD n)

theorem exists_integralSupportHomology_finite_gluing [T2Space X]
    (d : Nat) (hD : ∀ L : Set X, IsCompact L → IntegralSupportDetected L d)
    (omega : ∀ x : X, integralSupportHomology ({x} : Set X) d)
    {ι : Type v} (s : Finset ι) (F : ι → Set X)
    (hF : ∀ i ∈ s, IsCompact (F i))
    (hclasses : ∀ i ∈ s, ∃ a : integralSupportHomology (F i) d,
      ∀ x : X, ∀ hx : x ∈ F i,
        integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) d a = omega x) :
    ∃ a : integralSupportHomology (⋃ i ∈ s, F i) d,
      ∀ x : X, ∀ hx : x ∈ ⋃ i ∈ s, F i,
        integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) d a = omega x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      intro x hx
      simp at hx
  | @insert i s hi ih =>
      have hrest : ∀ j ∈ s, IsCompact (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
      obtain ⟨b, hb⟩ := hclasses i (Finset.mem_insert_self i s)
      obtain ⟨c, hc⟩ := ih hrest (fun j hj => hclasses j (Finset.mem_insert_of_mem hj))
      let L := ⋃ j ∈ s, F j
      have hL : IsCompact L := s.isCompact_biUnion hrest
      have hcompat : integralSupportHomologyRestriction (inter_subset_left : F i ∩ L ⊆ F i) d b =
          integralSupportHomologyRestriction (inter_subset_right : F i ∩ L ⊆ L) d c := by
        apply sub_eq_zero.mp
        apply hD (F i ∩ L) ((hF i (Finset.mem_insert_self i s)).inter_right hL.isClosed)
        intro x hx
        rw [map_sub, integralSupportHomologyRestriction_apply_comp,
          integralSupportHomologyRestriction_apply_comp, hb x hx.1, hc x hx.2, sub_self]
      obtain ⟨a, hab, hac⟩ := exists_integralSupportHomology_union (F i) L
        (hF i (Finset.mem_insert_self i s)).isClosed hL.isClosed d b c hcompat
      rw [Finset.set_biUnion_insert]
      refine ⟨a, ?_⟩
      intro x hx
      rcases hx with hx | hx
      · have he := integralSupportHomologyRestriction_apply_comp
          (singleton_subset_iff.mpr hx) (subset_union_left : F i ⊆ F i ∪ L) d a
        rw [hab] at he
        exact he.symm.trans (hb x hx)
      · have he := integralSupportHomologyRestriction_apply_comp
          (singleton_subset_iff.mpr hx) (subset_union_right : L ⊆ F i ∪ L) d a
        rw [hac] at he
        exact he.symm.trans (hc x hx)

/-- A locally represented family of point classes has a unique class on
each compact support. The local family is an explicit input here. -/
theorem exists_unique_integralSupportHomology_compact_gluing [T2Space X] [RegularSpace X]
    (d : Nat) (hD : ∀ L : Set X, IsCompact L → IntegralSupportDetected L d)
    (omega : ∀ x : X, integralSupportHomology ({x} : Set X) d)
    (K : Set X) (hK : IsCompact K)
    (hlocal : ∀ x : X, x ∈ K → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : integralSupportHomology U d,
        ∀ y : X, ∀ hy : y ∈ U,
          integralSupportHomologyRestriction (singleton_subset_iff.mpr hy) d b = omega y) :
    ∃! a : integralSupportHomology K d,
      ∀ x : X, ∀ hx : x ∈ K,
        integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) d a = omega x := by
  classical
  choose U hU hxU b hb using fun x : K => hlocal x x.property
  obtain ⟨s, F, hF, hFK⟩ := exists_finite_compact_support_refinement K hK U hU hxU
  have hclasses : ∀ x ∈ s, ∃ a : integralSupportHomology (F x) d,
      ∀ y : X, ∀ hy : y ∈ F x,
        integralSupportHomologyRestriction (singleton_subset_iff.mpr hy) d a = omega y := by
    intro x hx
    have hsub : F x ⊆ U x := fun y hy => ((hF x).2 hy).2
    refine ⟨integralSupportHomologyRestriction hsub d (b x), ?_⟩
    intro y hy
    rw [integralSupportHomologyRestriction_apply_comp]
    exact hb x y (hsub hy)
  have hex : ∃ a : integralSupportHomology K d,
      ∀ x : X, ∀ hx : x ∈ K,
        integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) d a = omega x := by
    let P (L : Set X) : Prop := ∃ a : integralSupportHomology L d,
      ∀ x : X, ∀ hx : x ∈ L,
        integralSupportHomologyRestriction (singleton_subset_iff.mpr hx) d a = omega x
    have h : P (⋃ x ∈ s, F x) := exists_integralSupportHomology_finite_gluing d hD omega s F
      (fun x _ => (hF x).1) hclasses
    exact hFK ▸ h
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply sub_eq_zero.mp
  apply hD K hK
  intro x hx
  rw [map_sub, hb x hx, ha x hx, sub_self]

end SmoothR1H1.Topology
end
noncomputable section

open CategoryTheory Limits HomologicalComplex Set Filter
open scoped Topology

universe u

namespace SmoothR1H1.Topology

variable {X : Type u} [TopologicalSpace X]

theorem exists_open_integralSupportHomology_restrictions_eq [T2Space X]
    (K L : Set X) (d : Nat) (a : integralSupportHomology K d)
    (b : integralSupportHomology L d) (x : X) (hxK : x ∈ K) (hxL : x ∈ L)
    (hab : integralSupportHomologyRestriction (singleton_subset_iff.mpr hxK) d a =
      integralSupportHomologyRestriction (singleton_subset_iff.mpr hxL) d b) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y : X, ∀ hy : y ∈ K ∩ L ∩ V,
        integralSupportHomologyRestriction (singleton_subset_iff.mpr hy.1.1) d a =
          integralSupportHomologyRestriction (singleton_subset_iff.mpr hy.1.2) d b := by
  let c : integralSupportHomology (K ∩ L) d :=
    integralSupportHomologyRestriction inter_subset_left d a -
      integralSupportHomologyRestriction inter_subset_right d b
  have hc : integralSupportHomologyRestriction
      (singleton_subset_iff.mpr (show x ∈ K ∩ L from ⟨hxK, hxL⟩)) d c = 0 := by
    dsimp only [c]
    rw [map_sub, integralSupportHomologyRestriction_apply_comp,
      integralSupportHomologyRestriction_apply_comp, hab, sub_self]
  obtain ⟨V, hV, hxV, hcV⟩ :=
    exists_open_integralRelativeHomology_restriction_eq_zero (K ∩ L) d c x ⟨hxK, hxL⟩ hc
  change integralSupportHomologyRestriction (inter_subset_left : K ∩ L ∩ V ⊆ K ∩ L) d c = 0
    at hcV
  refine ⟨V, hV, hxV, ?_⟩
  intro y hy
  have he : integralSupportHomologyRestriction (singleton_subset_iff.mpr hy) d
      (integralSupportHomologyRestriction inter_subset_left d c) = 0 := by
    rw [hcV, map_zero]
  rw [integralSupportHomologyRestriction_apply_comp] at he
  dsimp only [c] at he
  rw [map_sub, integralSupportHomologyRestriction_apply_comp,
    integralSupportHomologyRestriction_apply_comp, sub_eq_zero] at he
  exact he

/-- Coordinate neighborhoods equipped with actual bases of their support
homology and canonical point-restriction isomorphisms. -/
structure IntegralLocalHomologyAtlas (X : Type u) [TopologicalSpace X] (d : Nat) where
  support : X → Set X
  baseSet : X → Set X
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  mem_baseSet : ∀ i, i ∈ baseSet i
  baseSet_subset_support : ∀ i, baseSet i ⊆ support i
  basis : ∀ i, Int ≃ₗ[Int] integralSupportHomology (support i) d
  restriction_isIso : ∀ i x (hx : x ∈ baseSet i),
    IsIso (integralSupportHomologyRestriction
      (singleton_subset_iff.mpr (baseSet_subset_support i hx)) d)

structure IntegralOrientationFiber where
  equiv : Int ≃ₗ[Int] Int

theorem IntegralOrientationFiber.ext {a b : IntegralOrientationFiber}
    (h : a.equiv = b.equiv) : a = b := by
  cases a; cases b; exact congrArg IntegralOrientationFiber.mk h

instance : Coe IntegralOrientationFiber (Int ≃ₗ[Int] Int) := ⟨IntegralOrientationFiber.equiv⟩

instance : TopologicalSpace IntegralOrientationFiber := ⊥

instance : DiscreteTopology IntegralOrientationFiber := ⟨rfl⟩

instance : Inhabited IntegralOrientationFiber := ⟨⟨LinearEquiv.refl Int Int⟩⟩

namespace IntegralLocalHomologyAtlas

variable {d : Nat} (A : IntegralLocalHomologyAtlas X d)

def localFrame (i x : X) (hx : x ∈ A.baseSet i) :
    Int ≃ₗ[Int] integralSupportHomology ({x} : Set X) d := by
  let := A.restriction_isIso i x hx
  exact (A.basis i).trans (asIso (integralSupportHomologyRestriction
    (singleton_subset_iff.mpr (A.baseSet_subset_support i hx)) d)).toLinearEquiv

@[simp]
theorem localFrame_apply (i x : X) (hx : x ∈ A.baseSet i) (z : Int) :
    A.localFrame i x hx z = integralSupportHomologyRestriction
      (singleton_subset_iff.mpr (A.baseSet_subset_support i hx)) d (A.basis i z) := rfl

def frame (i x : X) : Int ≃ₗ[Int] integralSupportHomology ({x} : Set X) d := by
  classical
  exact if hx : x ∈ A.baseSet i then A.localFrame i x hx else A.localFrame x x (A.mem_baseSet x)

theorem frame_apply (i x : X) (hx : x ∈ A.baseSet i) (z : Int) :
    A.frame i x z = integralSupportHomologyRestriction
      (singleton_subset_iff.mpr (A.baseSet_subset_support i hx)) d (A.basis i z) := by
  simp only [frame, dif_pos hx, localFrame_apply]

def coordChange (i j x : X) (a : IntegralOrientationFiber) : IntegralOrientationFiber :=
  ⟨((a : Int ≃ₗ[Int] Int).trans (A.frame i x)).trans (A.frame j x).symm⟩

@[simp]
theorem coordChange_apply (i j x : X) (a : IntegralOrientationFiber) (z : Int) :
    (A.coordChange i j x a : Int ≃ₗ[Int] Int) z =
      (A.frame j x).symm (A.frame i x ((a : Int ≃ₗ[Int] Int) z)) := rfl

theorem coordChange_self (i x : X) (a : IntegralOrientationFiber) :
    A.coordChange i i x a = a := by
  apply IntegralOrientationFiber.ext
  apply LinearEquiv.ext
  intro z
  simp only [coordChange_apply, LinearEquiv.symm_apply_apply]

theorem coordChange_comp (i j k x : X) (a : IntegralOrientationFiber) :
    A.coordChange j k x (A.coordChange i j x a) = A.coordChange i k x a := by
  apply IntegralOrientationFiber.ext
  apply LinearEquiv.ext
  intro z
  simp only [coordChange_apply, LinearEquiv.apply_symm_apply]

private theorem orientationFiber_ext {a b : IntegralOrientationFiber}
    (h : (a : Int ≃ₗ[Int] Int) 1 = (b : Int ≃ₗ[Int] Int) 1) : a = b := by
  apply IntegralOrientationFiber.ext
  apply LinearEquiv.ext
  intro z
  have ha : (a : Int ≃ₗ[Int] Int) z = z • (a : Int ≃ₗ[Int] Int) 1 := by
    simpa only [smul_eq_mul, mul_one] using (a : Int ≃ₗ[Int] Int).map_smul z 1
  have hb : (b : Int ≃ₗ[Int] Int) z = z • (b : Int ≃ₗ[Int] Int) 1 := by
    simpa only [smul_eq_mul, mul_one] using (b : Int ≃ₗ[Int] Int).map_smul z 1
  rw [ha, hb, h]

theorem exists_open_coordChange_eq [T2Space X]
    (i j x : X) (hx : x ∈ A.baseSet i ∩ A.baseSet j) (a : IntegralOrientationFiber) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ A.baseSet i ∩ A.baseSet j ∩ V,
        A.coordChange i j y a = A.coordChange i j x a := by
  let b := A.coordChange i j x a
  have hab : A.frame i x ((a : Int ≃ₗ[Int] Int) 1) =
      A.frame j x ((b : Int ≃ₗ[Int] Int) 1) := by
    simp only [b, coordChange_apply, LinearEquiv.apply_symm_apply]
  rw [A.frame_apply i x hx.1, A.frame_apply j x hx.2] at hab
  obtain ⟨V, hV, hxV, heq⟩ := exists_open_integralSupportHomology_restrictions_eq
    (A.support i) (A.support j) d (A.basis i ((a : Int ≃ₗ[Int] Int) 1))
    (A.basis j ((b : Int ≃ₗ[Int] Int) 1)) x
    (A.baseSet_subset_support i hx.1) (A.baseSet_subset_support j hx.2) hab
  refine ⟨V, hV, hxV, ?_⟩
  intro y hy
  apply orientationFiber_ext
  apply (A.frame j y).injective
  rw [coordChange_apply, LinearEquiv.apply_symm_apply,
    A.frame_apply i y hy.1.1, A.frame_apply j y hy.1.2]
  exact heq y ⟨⟨A.baseSet_subset_support i hy.1.1,
    A.baseSet_subset_support j hy.1.2⟩, hy.2⟩

theorem continuousOn_coordChange [T2Space X] (i j : X) :
    ContinuousOn (fun p : X × IntegralOrientationFiber => A.coordChange i j p.1 p.2)
      ((A.baseSet i ∩ A.baseSet j) ×ˢ univ) := by
  rw [continuousOn_prod_of_discrete_right]
  intro a x hx
  have hx' : x ∈ A.baseSet i ∩ A.baseSet j := hx.1
  obtain ⟨V, hV, hxV, heq⟩ := A.exists_open_coordChange_eq i j x hx' a
  have hc : ContinuousWithinAt (fun _ : X => A.coordChange i j x a)
      {y : X | (y, a) ∈ (A.baseSet i ∩ A.baseSet j) ×ˢ univ} x :=
    continuousWithinAt_const
  apply hc.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), self_mem_nhdsWithin]
    with y hyV hy
  exact heq y ⟨hy.1, hyV⟩

def orientationBundleCore [T2Space X] : FiberBundleCore X X IntegralOrientationFiber where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  indexAt := id
  mem_baseSet_at := A.mem_baseSet
  coordChange := A.coordChange
  coordChange_self i x _ a := A.coordChange_self i x a
  continuousOn_coordChange := A.continuousOn_coordChange
  coordChange_comp i j k x _ a := A.coordChange_comp i j k x a

theorem orientationBundleCore_isCoveringMap [T2Space X] :
    IsCoveringMap A.orientationBundleCore.proj :=
  IsFiberBundle.isCoveringMap (fun x =>
    ⟨A.orientationBundleCore.localTriv x, A.mem_baseSet x⟩)

include A in
theorem exists_locallyRepresented_generators [T2Space X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (x0 : X) :
    ∃ omega : ∀ x : X, integralSupportHomology ({x} : Set X) d,
      (∀ x : X, ∃ e : Int ≃ₗ[Int] integralSupportHomology ({x} : Set X) d,
        e 1 = omega x) ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ b : integralSupportHomology U d,
          ∀ y : X, ∀ hy : y ∈ U,
            integralSupportHomologyRestriction (singleton_subset_iff.mpr hy) d b = omega y := by
  classical
  let Z := A.orientationBundleCore
  obtain ⟨s, hs, _⟩ := A.orientationBundleCore_isCoveringMap.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x0
    (show Z.TotalSpace from ⟨x0, (show Z.Fiber x0 from (default : IntegralOrientationFiber))⟩) rfl
  have hproj : ∀ x : X, (s x).1 = x := fun x => congrFun hs.2 x
  let a : X → IntegralOrientationFiber := fun x => (s x).2
  let omega : ∀ x : X, integralSupportHomology ({x} : Set X) d :=
    fun x => A.frame x x ((a x).equiv 1)
  refine ⟨omega, ?_, ?_⟩
  · intro x
    exact ⟨(a x).equiv.trans (A.frame x x), rfl⟩
  · intro x
    let c : X → IntegralOrientationFiber := fun y => (Z.localTriv x (s y)).2
    have hsource : s x ∈ (Z.localTriv x).source := by
      change (s x).1 ∈ A.baseSet x
      rw [hproj x]
      exact A.mem_baseSet x
    have hc : ContinuousAt c x :=
      (((Z.localTriv x).toOpenPartialHomeomorph.continuousAt hsource).comp
        s.continuous.continuousAt).snd
    have hcx : {y : X | c y = c x} ∈ nhds x :=
      hc.preimage_mem_nhds ((isOpen_discrete ({c x} : Set IntegralOrientationFiber)).mem_nhds
        (mem_singleton (c x)))
    obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp
      (inter_mem hcx ((A.isOpen_baseSet x).mem_nhds (A.mem_baseSet x)))
    have hUsupport : U ⊆ A.support x := fun y hy =>
      A.baseSet_subset_support x (hUsub hy).2
    refine ⟨U, hU, hxU,
      integralSupportHomologyRestriction hUsupport d (A.basis x ((c x).equiv 1)), ?_⟩
    intro y hy
    rw [integralSupportHomologyRestriction_apply_comp,
      ← A.frame_apply x y (hUsub hy).2]
    have hcy : c y = c x := (hUsub hy).1
    rw [← hcy]
    have hformula : c y = A.coordChange y x y (a y) := by
      dsimp only [c]
      rw [FiberBundleCore.localTriv_apply]
      change A.coordChange (s y).1 x (s y).1 (a y) = _
      rw [hproj y]
    rw [hformula]
    change A.frame x y ((A.coordChange y x y (a y) : Int ≃ₗ[Int] Int) 1) = omega y
    rw [coordChange_apply, LinearEquiv.apply_symm_apply]

end IntegralLocalHomologyAtlas

end SmoothR1H1.Topology
end
noncomputable section
open CategoryTheory Limits HomologicalComplex Set Metric
namespace SmoothR1H1.Topology

def integralChartSupportHomologyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (e : OpenPartialHomeomorph X Y) (K : Set X)
    (hK : IsCompact K) (hKs : K ⊆ e.source) (n : Nat) :=
  (integralChartSupportHomologyIso e K hK hKs n).toLinearEquiv

theorem integralChartSupportHomologyEquiv_naturality {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (e : OpenPartialHomeomorph X Y)
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) (hKs : K ⊆ e.source)
    (hLs : L ⊆ e.source) (hLK : L ⊆ K) (n : Nat) (a : integralSupportHomology K n) :
    integralChartSupportHomologyEquiv e L hL hLs n (integralSupportHomologyRestriction hLK n a) =
      integralSupportHomologyRestriction (image_mono (f := e) hLK) n
        (integralChartSupportHomologyEquiv e K hK hKs n a) := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (integralChartSupportHomologyIso_naturality e hK hL hKs hLs hLK n).symm) a

variable {k : ℕ}
def integralEuclideanCompactConvexSupportTopIso
    (K : Set (EuclideanSpace Real (Fin (k + 2)))) (hK : IsCompact K)
    (hconv : Convex Real K) (x : EuclideanSpace Real (Fin (k + 2))) (hx : x ∈ K) :
    integralSupportHomology K (k + 2) ≅ integralCoefficient :=
  integralContractibleAmbientRelativeBoundaryIso Kᶜ k ≪≫
    integralHomologyIsoOfHomotopyEquiv
      ((compactConvexComplementPunctureHomotopyEquiv K hK hconv x hx).trans
        ((punctureTranslationHomeomorph x).toHomotopyEquiv.trans
          (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (k + 2)))))) (k + 1) ≪≫
    SmoothR1H1.SphereTop.sphereIso k

theorem integralChartSupportRestriction_homology_isIso
    {X : Type} {Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (e : OpenPartialHomeomorph X Y) {K L : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (hKs : K ⊆ e.source)
    (hLs : L ⊆ e.source) (hLK : L ⊆ K) (n : Nat)
    (h : IsIso (integralSupportHomologyRestriction (image_mono (f := e) hLK) n)) :
    IsIso (integralSupportHomologyRestriction hLK n) := by
  let EK := integralChartSupportHomologyEquiv e K hK hKs n
  let EL := integralChartSupportHomologyEquiv e L hL hLs n
  have hr := (ConcreteCategory.isIso_iff_bijective
    (integralSupportHomologyRestriction (image_mono (f := e) hLK) n)).mp h
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    apply EK.injective
    apply hr.injective
    rw [← integralChartSupportHomologyEquiv_naturality e hK hL hKs hLs hLK n a,
      ← integralChartSupportHomologyEquiv_naturality e hK hL hKs hLs hLK n b, hab]
  · intro b
    obtain ⟨c, hc⟩ := hr.surjective (EL b)
    refine ⟨EK.symm c, EL.injective ?_⟩
    rw [integralChartSupportHomologyEquiv_naturality e hK hL hKs hLs hLK n,
      LinearEquiv.apply_symm_apply]
    exact hc

theorem exists_integralTopChartSupport
    {X : Type} [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X (EuclideanSpace Real (Fin (k + 2))))
    (x : X) (hx : x ∈ e.source) :
    ∃ K U : Set X, IsCompact K ∧ IsOpen U ∧ x ∈ U ∧ ∃ hUK : U ⊆ K,
      Nonempty (Int ≃ₗ[Int] integralSupportHomology K (k + 2)) ∧
      ∀ y : X, ∀ hy : y ∈ U,
        IsIso (integralSupportHomologyRestriction
          (singleton_subset_iff.mpr (hUK hy)) (k + 2)) := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let B := closedBall (e x) r
  let K := e.symm '' B
  let U := e.source ∩ e ⁻¹' ball (e x) r
  have hB : IsCompact B := isCompact_closedBall (e x) r
  have hK : IsCompact K := hB.image_of_continuousOn (e.symm.continuousOn.mono hball)
  have hKs : K ⊆ e.source := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  have heK : e '' K = B := by
    apply subset_antisymm
    · rintro z ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      simpa only [e.right_inv (hball hw)] using hw
    · intro z hz
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.right_inv (hball hz)⟩
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hxU : x ∈ U := ⟨hx, mem_ball_self hr⟩
  have hUK : U ⊆ K := by
    intro y hy
    exact ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
  have hconv : Convex Real (e '' K) := by
    rw [heK]
    exact convex_closedBall (e x) r
  have himage : IsCompact (e '' K) := by
    rw [heK]
    exact hB
  have hex : e x ∈ e '' K := mem_image_of_mem e (hUK hxU)
  let eZ : integralSupportHomology K (k + 2) ≃ₗ[Int] Int :=
    (integralChartSupportHomologyEquiv e K hK hKs (k + 2)).trans
      ((integralEuclideanCompactConvexSupportTopIso (e '' K) himage hconv (e x)
        hex).toLinearEquiv.trans
        ULift.moduleEquiv)
  refine ⟨K, U, hK, hU, hxU, hUK, ⟨eZ.symm⟩, ?_⟩
  intro y hy
  apply integralChartSupportRestriction_homology_isIso e hK isCompact_singleton hKs
    (singleton_subset_iff.mpr hy.1) (singleton_subset_iff.mpr (hUK hy)) (k + 2)
  have hi := integralCompactConvexSupportRestriction_homology_isIso (e '' K) himage hconv
    (e y) (mem_image_of_mem e (hUK hy)) (k + 2)
  have himg (S : Set (EuclideanSpace Real (Fin (k + 2)))) (hS : S ⊆ e '' K)
      (hSpoint : S = {e y}) : IsIso (integralSupportHomologyRestriction hS (k + 2)) := by
    subst S
    exact hi
  exact himg _ _ image_singleton

theorem exists_integralTopLocalHomologyAtlas
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace Real (Fin (k + 2))) X] :
    Nonempty (IntegralLocalHomologyAtlas X (k + 2)) := by
  classical
  choose K U hK hU hxU hUK hb hr using fun x : X =>
    exists_integralTopChartSupport (chartAt (EuclideanSpace Real (Fin (k + 2))) x) x
      (mem_chart_source _ x)
  exact ⟨{ support := K
           baseSet := U
           isOpen_baseSet := hU
           mem_baseSet := hxU
           baseSet_subset_support := hUK
           basis := fun x => Classical.choice (hb x)
           restriction_isIso := hr }⟩

theorem exists_integralTopLocallyRepresentedGenerators
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace Real (Fin (k + 2))) X]
    [SimplyConnectedSpace X] (x0 : X) :
    ∃ omega : ∀ x : X, integralSupportHomology ({x} : Set X) (k + 2),
      (∀ x : X, ∃ e : Int ≃ₗ[Int] integralSupportHomology ({x} : Set X) (k + 2),
        e 1 = omega x) ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ b : integralSupportHomology U (k + 2),
          ∀ y : X, ∀ hy : y ∈ U,
            integralSupportHomologyRestriction (singleton_subset_iff.mpr hy) (k + 2) b = omega y := by
  let : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace Real (Fin (k + 2))) X
  obtain ⟨A⟩ := exists_integralTopLocalHomologyAtlas (k := k) (X := X)
  exact A.exists_locallyRepresented_generators x0

end SmoothR1H1.Topology
end
end

noncomputable section
open CategoryTheory Limits HomologicalComplex Set Metric AlgebraicTopology
open scoped ContinuousMap
namespace SmoothR1H1.Topology

private theorem sphereOffTop (n j : ℕ) (hj : 0 < j) (hne : j ≠ n) :
    IsZero (integralHomology (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) j) := by
  induction n generalizing j with
  | zero => simpa only [Nat.add_zero, Nat.sub_add_cancel hj] using sphereHomologyAbove_isZero 0 (j-1)
  | succ n ih =>
    match j with
    | 0 => omega
    | 1 =>
      obtain ⟨A, B, hA, hB, hc, hAc, hBc, ⟨hAB⟩⟩ := exists_sphere_contractible_open_cover n
      let : ContractibleSpace A := hAc
      let : ContractibleSpace B := hBc
      let D := (Subtype.val : B → _) ⁻¹' A
      let e := ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
      let : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
        isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast (show 1 < n+1 by omega)) _ zero_le_one)
      let : PathConnectedSpace D := by
        obtain ⟨h⟩ := e.left_inv
        exact ⟨⟨e.invFun (Classical.choice inferInstance)⟩, fun x y =>
          ((show Joined (e.invFun (e x)) x from ⟨h.evalAt x⟩).symm.trans
            ((PathConnectedSpace.joined (e x) (e y)).map e.invFun.continuous)).trans
            (show Joined (e.invFun (e y)) y from ⟨h.evalAt y⟩)⟩
      let := integralHomologyZeroAugmentation_isIso D
      exact (isZero_kernel_of_mono (integralHomologyZeroAugmentation D)).of_iso
        (integralContractibleCoverHomologyOneIso A B hA hB hc ≪≫
          integralHomologyZeroMapKernelIso (⟨Subtype.val, continuous_subtype_val⟩ : C(D,B)))
    | j+2 => exact (ih (j+1) (by omega) (by omega)).of_iso (sphereHomologyDegreeShiftIso n j)

variable {k : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k+2))) M]

omit [CompactSpace M] in
private theorem pointOffTop (p : M) (j : ℕ) (hj : j+2 ≠ k+2) :
    IsZero (integralSupportHomology ({p} : Set M) (j+2)) := by
  let e := chartAt (EuclideanSpace ℝ (Fin (k+2))) p
  have hs : ({p} : Set M) ⊆ e.source := singleton_subset_iff.mpr (mem_chart_source _ p)
  apply IsZero.of_iso _ (integralChartSupportHomologyIso e {p} isCompact_singleton hs (j+2))
  rw [image_singleton]
  exact (sphereOffTop (k+1) (j+1) (by omega) (by omega)).of_iso
    (integralContractibleAmbientRelativeBoundaryIso {e p}ᶜ j ≪≫
      integralHomologyIsoOfHomotopyEquiv ((punctureTranslationHomeomorph (e p)).toHomotopyEquiv.trans
        (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace ℝ (Fin (k+2))))) (j+1))

private theorem topIso [SimplyConnectedSpace M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (k+3))) 1) (p : M) :
    IsIso (integralToRelativeHomology ({p} : Set M)ᶜ (k+2)) := by
  obtain ⟨ω, hw, hl⟩ := exists_integralTopLocallyRepresentedGenerators (k := k) p
  obtain ⟨a, ha, -⟩ := exists_unique_integralSupportHomology_compact_gluing (k+2)
    (fun L hL => (integralManifoldCompactSupport (k := k+1) L hL).2) ω univ isCompact_univ
    (fun x _ => hl x)
  obtain ⟨b, hb⟩ := hw p
  let t := integralToRelativeHomology (univ : Set M)ᶜ (k+2)
  have ht : IsIso t := by
    dsimp only [t]
    rw [compl_univ]
    let := integralRelativeProjection_empty_isIso (X := M)
    change IsIso ((homologyFunctor (ModuleCat ℤ) _ (k+2)).map (integralRelativeProjection (∅ : Set M)))
    infer_instance
  obtain ⟨x, hx⟩ := (ConcreteCategory.isIso_iff_bijective t).mp ht |>.surjective a
  let f := integralToRelativeHomology ({p} : Set M)ᶜ (k+2)
  have hfx : f x = b 1 := by
    rw [hb, ← ha p (mem_univ p), ← hx]
    dsimp only [integralSupportHomologyRestriction, t, integralToRelativeHomology, f]
    rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, integralSupportRestriction_projection]
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := b.surjective y
    exact ⟨z • x, by rw [map_zsmul, hfx, ← map_zsmul]; simp⟩
  let g := (integralHomologyIsoOfHomotopyEquiv e (k+2) ≪≫
    SmoothR1H1.SphereTop.sphereIso (k+1)).toLinearEquiv.trans ULift.moduleEquiv
  let u : ℤ →ₗ[ℤ] ℤ := b.symm.toLinearMap.comp (f.hom.comp g.symm.toLinearMap)
  have hi := IsNoetherian.injective_of_surjective_endomorphism u
    (b.symm.surjective.comp (hf.comp g.symm.surjective))
  refine (ConcreteCategory.isIso_iff_bijective f).mpr ⟨?_, hf⟩
  intro x y h
  apply g.injective
  apply hi
  change b.symm (f (g.symm (g x))) = b.symm (f (g.symm (g y)))
  rw [g.symm_apply_apply, g.symm_apply_apply, h]

open IntegralComparison in
private theorem changeCoeffs (X : Type) [TopologicalSpace X] (j : ℕ)
    (h : IsZero (integralHomology X j)) :
    IsZero (((singularHomologyFunctor AddCommGrpCat j).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)) := by
  apply (U.map_isZero h).of_iso
  exact ((singularHomologyFunctor AddCommGrpCat j).mapIso coeff.symm).app (TopCat.of X) ≪≫
    (homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) j).mapIso (chainIso (TopCat.of X)) ≪≫
    ((integralChains X).sc j).mapHomologyIso U

private theorem puncture (n : ℕ) (hn : 5 ≤ n) (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (e : X ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) (p : X) (j : ℕ) (hj : 1 ≤ j) :
    IsZero (((singularHomologyFunctor AddCommGrpCat j).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of ↥(({p} : Set X)ᶜ))) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  let : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d+3))) 1) :=
    P5SphereLoops.sphere_simplyConnected d
  let : SimplyConnectedSpace X := e.simplyConnectedSpace
  let A := ({p} : Set X)ᶜ
  let S := integralPairSequence_shortExact A
  have ht := topIso (k := d) e p
  have hm : Mono (integralToRelativeHomology A (i+1)) := by
    by_cases he : i+1 = d+2
    · rw [he]; exact IsIso.mono_of_iso _
    · have hz := (sphereOffTop (d+2) (i+1) (by omega) he).of_iso
        (integralHomologyIsoOfHomotopyEquiv e (i+1))
      exact ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩
  have hepi : Epi (integralToRelativeHomology A (i+2)) := by
    by_cases he : i+2 = d+2
    · rw [he]; exact IsIso.epi_of_iso _
    · have hz := pointOffTop (k := d) p i he
      exact ⟨fun _ _ _ => hz.eq_of_src _ _⟩
  have hδ : S.δ (i+2) (i+1) rfl = 0 := by
    apply (cancel_epi (integralToRelativeHomology A (i+2))).mp
    exact (S.comp_δ _ _ rfl).trans comp_zero.symm
  have hi : Mono (homologyMap (integralSubspaceChains A) (i+1)) :=
    (S.homology_exact₁ (i+2) (i+1) rfl).mono_g hδ
  have hz : homologyMap (integralSubspaceChains A) (i+1) = 0 := by
    apply (cancel_mono (integralToRelativeHomology A (i+1))).mp
    rw [zero_comp]
    change CategoryStruct.comp (homologyMap (integralPairSequence A).f (i+1)) (homologyMap (integralPairSequence A).g (i+1)) = 0
    rw [← homologyMap_comp, (integralPairSequence A).zero, homologyMap_zero]
  apply changeCoeffs
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono (homologyMap (integralSubspaceChains A) (i+1))).mp
  rw [Category.id_comp, zero_comp, hz]

end SmoothR1H1.Topology
end

-- The homology proof above is from #358243. For simple connectivity, reuse
-- @minimumnz’s #73807 as ported to dimension_ge_five.R1.H4.R1.H1.R1.H1.R1.H1.
-- Share the sphere and radial normalization lemmas between the two proofs.
/-
# A simply connected manifold of dimension at least three remains simply connected after a puncture

The proof at the end covers the manifold by the puncture complement and a
coordinate ball. Their overlap is simply connected by radial normalization.
The van Kampen inclusion of the puncture complement is then injective.

Van Kampen and radial normalization are adapted from PoincareLib at
frenzymath/PoincareConjecture commit 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Copyright (c) 2026 PoincareLib contributors. Apache-2.0. Original Mapher
attributions appear below. The sphere computation uses the accepted
dimension_four.R1.H2 proof, with its original credits.
-/
section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/PathSubdivision.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Path subdivision for open covers

The subdivision step in Hatcher's proof of van Kampen (Theorem 1.20,
pp. 43-46), used for Morgan--Tian Proposition 15.3 (pp. 357-358).
The paths have arbitrary endpoints; each small segment is subordinate to
one open set, and the segment classes compose to the original class.
-/


open Set
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The straight path between two parameters, used in the subdivision
argument of Hatcher Theorem 1.20, pp. 43-46. -/
def parameterSegment (a b : unitInterval) : Path a b where
  toFun := Icc.convexComb a b
  continuous_toFun := Icc.continuous_convexComb a b
  source' := Icc.convexComb_zero a b
  target' := Icc.convexComb_one a b

/-- Evaluation of the affinely reparametrized subpath in Hatcher
Theorem 1.20, pp. 43-46. -/
@[simp] theorem subpath_apply (p : Path x y) (a b t : unitInterval) :
    p.subpath a b t = p (Icc.convexComb a b t) := rfl

end Path

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/LocalPathTransport.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Coherent local transport on paths

Hatcher's van Kampen proof (Theorem 1.20, pp. 43-46) evaluates small path
segments in a target group. The local condition is that the two routes
around each supported square have the same value. Degenerate squares give
the subdivision identity. This is used for Morgan--Tian Proposition 15.3.
-/


open Set
open scoped unitInterval

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- Affine restriction to a parameter interval in Hatcher's van Kampen
subdivision, Theorem 1.20 (pp. 43-46). -/
def intervalSubpath (p : C(unitInterval, X)) (a b : unitInterval) : C(unitInterval, X) :=
  p.comp (Path.parameterSegment a b).toContinuousMap

/-- Evaluation of an affine parameter restriction (Hatcher
Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem intervalSubpath_apply (p : C(unitInterval, X)) (a b t : unitInterval) :
    p.intervalSubpath a b t = p (Icc.convexComb a b t) := rfl

/-- Restricting to the whole unit interval changes nothing
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem intervalSubpath_zero_one (p : C(unitInterval, X)) :
    p.intervalSubpath 0 1 = p := by
  ext t
  simp

/-- A degenerate restriction is a constant path
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem intervalSubpath_self (p : C(unitInterval, X)) (a : unitInterval) :
    p.intervalSubpath a a = .const _ (p a) := by
  ext t
  simp

/-- A horizontal edge of a parameterized square
(Hatcher Theorem 1.20, pp. 45-46). -/
def horizontalPath (H : C(unitInterval × unitInterval, X)) (t : unitInterval) :
    C(unitInterval, X) := H.comp ⟨fun s => (s, t), by fun_prop⟩

/-- A vertical edge of a parameterized square
(Hatcher Theorem 1.20, pp. 45-46). -/
def verticalPath (H : C(unitInterval × unitInterval, X)) (s : unitInterval) :
    C(unitInterval, X) := H.comp ⟨fun t => (s, t), by fun_prop⟩

/-- Evaluation of a horizontal edge (Hatcher Theorem 1.20 construction,
pp. 45-46). -/
@[simp] theorem horizontalPath_apply (H : C(unitInterval × unitInterval, X))
    (s t : unitInterval) : H.horizontalPath t s = H (s, t) := rfl

/-- Evaluation of a vertical edge (Hatcher Theorem 1.20 construction,
pp. 45-46). -/
@[simp] theorem verticalPath_apply (H : C(unitInterval × unitInterval, X))
    (s t : unitInterval) : H.verticalPath s t = H (s, t) := rfl

/-- Restrict a square to a rectangle by affine coordinates
(Hatcher Theorem 1.20, pp. 45-46). -/
def rectangleRestrict (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) : C(unitInterval × unitInterval, X) :=
  H.comp ⟨fun z => (Icc.convexComb a b z.1, Icc.convexComb c d z.2),
    ((Icc.continuous_convexComb a b).comp continuous_fst).prodMk
      ((Icc.continuous_convexComb c d).comp continuous_snd)⟩

/-- Evaluation of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] theorem rectangleRestrict_apply (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) (z : unitInterval × unitInterval) :
    H.rectangleRestrict a b c d z =
      H (Icc.convexComb a b z.1, Icc.convexComb c d z.2) := rfl

/-- The bottom edge of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] theorem rectangleRestrict_bottom (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.rectangleRestrict a b c d).horizontalPath 0 =
      (H.horizontalPath c).intervalSubpath a b := by
  ext t
  simp

/-- The top edge of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] theorem rectangleRestrict_top (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.rectangleRestrict a b c d).horizontalPath 1 =
      (H.horizontalPath d).intervalSubpath a b := by
  ext t
  simp

/-- The left edge of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] theorem rectangleRestrict_left (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.rectangleRestrict a b c d).verticalPath 0 =
      (H.verticalPath a).intervalSubpath c d := by
  ext t
  simp

/-- The right edge of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] theorem rectangleRestrict_right (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.rectangleRestrict a b c d).verticalPath 1 =
      (H.verticalPath b).intervalSubpath c d := by
  ext t
  simp

end ContinuousMap

/-- Local group-valued transport for Hatcher's rectangle proof of
van Kampen (Theorem 1.20, pp. 43-46). Values on paths not contained in any
cover member are irrelevant; global transport is constructed by subdivision. -/
structure LocalPathTransport {X ι : Type*} [TopologicalSpace X]
    (U : ι → Set X) (G : Type*) [Monoid G] where
  /-- Values of small paths, with arbitrary values allowed on other paths
  (Hatcher Theorem 1.20 construction, pp. 43-46). -/
  value : C(unitInterval, X) → G
  /-- Constant paths have trivial transport
  (Hatcher Theorem 1.20 construction, pp. 43-46). -/
  map_const : ∀ x, value (.const _ x) = 1
  /-- Transport commutes around every square supported in one cover member
  (Hatcher Theorem 1.20 construction, pp. 43-46). -/
  square : ∀ (H : C(unitInterval × unitInterval, X)) (i : ι),
    (∀ z, H z ∈ U i) →
      value (H.horizontalPath 0) * value (H.verticalPath 1) =
        value (H.verticalPath 0) * value (H.horizontalPath 1)

namespace LocalPathTransport

variable {X ι G : Type*} [TopologicalSpace X] {U : ι → Set X} [Monoid G]

private theorem convexComb_mem {a b x y : unitInterval}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (t : unitInterval) :
    Icc.convexComb x y t ∈ Icc a b := by
  rcases le_total x y with h | h
  · exact ⟨hx.1.trans (Icc.le_convexComb h t), (Icc.convexComb_le h t).trans hy.2⟩
  · rw [← Icc.convexComb_symm y x]
    exact ⟨hy.1.trans (Icc.le_convexComb h _), (Icc.convexComb_le h _).trans hx.2⟩

/-- A degenerate square proves the ordered subdivision identity for a
supported interval (Hatcher Theorem 1.20, pp. 43-46). -/
theorem interval_mul (L : LocalPathTransport U G) (p : C(unitInterval, X))
    {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) (i : ι)
    (hp : MapsTo p (Icc a c) (U i)) :
    L.value (p.intervalSubpath a b) * L.value (p.intervalSubpath b c) =
      L.value (p.intervalSubpath a c) := by
  let H : C(unitInterval × unitInterval, X) :=
    p.comp ⟨fun z => Icc.convexComb (Icc.convexComb a b z.1)
      (Icc.convexComb a c z.1) z.2,
      Icc.continuous_convexComb_prod.comp
        (((Icc.continuous_convexComb a b).comp continuous_fst).prodMk
          (((Icc.continuous_convexComb a c).comp continuous_fst).prodMk continuous_snd))⟩
  have h := L.square H i (fun z => hp (convexComb_mem
    ⟨Icc.le_convexComb hab z.1, (Icc.convexComb_le hab z.1).trans hbc⟩
    ⟨Icc.le_convexComb (hab.trans hbc) z.1, Icc.convexComb_le (hab.trans hbc) z.1⟩ z.2))
  have hbottom : H.horizontalPath 0 = p.intervalSubpath a b := by ext t; simp [H]
  have hright : H.verticalPath 1 = p.intervalSubpath b c := by ext t; simp [H]
  have hleft : H.verticalPath 0 = .const _ (p a) := by ext t; simp [H]
  have htop : H.horizontalPath 1 = p.intervalSubpath a c := by ext t; simp [H]
  simpa only [hbottom, hright, hleft, htop, L.map_const, one_mul] using h

end LocalPathTransport

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/BasedPathTransport.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Based transport of arbitrary path classes

The auxiliary basepoint paths in Hatcher's van Kampen proof (Theorem 1.20,
pp. 43-46) assign a based loop to each path. Components not containing the
chosen basepoint have trivial transport. This permits disconnected open
sets in the connected-sum argument of Morgan--Tian Proposition 15.3.
-/


open Set
open scoped unitInterval

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- An interval map viewed as a path between its endpoints, for the
construction in Hatcher Theorem 1.20, pp. 43-46. -/
def toPath (p : C(unitInterval, X)) : Path (p 0) (p 1) where
  toContinuousMap := p
  source' := rfl
  target' := rfl

end ContinuousMap

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] (b : X)
    (tails : ∀ x : X, Joined b x → Path.Homotopic.Quotient b x)

/-- Join a path to the basepoint using chosen tails. Paths in other
components receive value one (Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def basedTransport {x y : X} (p : Path.Homotopic.Quotient x y) :
    (FundamentalGroup X b)ᵐᵒᵖ := by
  classical
  exact if hx : Joined b x then
    MulOpposite.op ((tails x hx).trans (p.trans (tails y (hx.trans ⟨p.out⟩)).symm))
  else 1

/-- The formula for based transport on the basepoint component
(Hatcher Theorem 1.20, pp. 43-46). -/
theorem basedTransport_of_joined {x y : X} (p : Path.Homotopic.Quotient x y)
    (hx : Joined b x) (hy : Joined b y) :
    basedTransport b tails p =
      MulOpposite.op ((tails x hx).trans (p.trans (tails y hy).symm)) := by
  simp only [basedTransport, dif_pos hx]

/-- Transport is trivial on the other path components, in the retraction
construction of Hatcher Theorem 1.20, pp. 43-46. -/
theorem basedTransport_of_not_joined {x y : X} (p : Path.Homotopic.Quotient x y)
    (hx : ¬ Joined b x) : basedTransport b tails p = 1 := by
  simp only [basedTransport, dif_neg hx]

/-- Changing only the endpoint expressions leaves based transport unchanged
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem basedTransport_cast {x y x' y' : X}
    (p : Path.Homotopic.Quotient x y) (hx : x' = x) (hy : y' = y) :
    basedTransport b tails (p.cast hx hy) = basedTransport b tails p := by
  subst x'
  subst y'
  rw [cast_rfl_rfl]

/-- A constant path has trivial based transport
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem basedTransport_refl (x : X) :
    basedTransport b tails (refl x) = 1 := by
  classical
  by_cases hx : Joined b x
  · rw [basedTransport_of_joined b tails _ hx hx]
    simp only [refl_trans, trans_symm]
    rfl
  · exact basedTransport_of_not_joined b tails _ hx

private theorem symm_trans_cancel {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]

/-- The intermediate basepoint paths cancel in a composition, the
algebraic step of Hatcher Theorem 1.20 (pp. 43-46). -/
theorem basedTransport_trans {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    basedTransport b tails (p.trans q) = basedTransport b tails p * basedTransport b tails q := by
  classical
  by_cases hx : Joined b x
  · have hy : Joined b y := hx.trans ⟨p.out⟩
    have hz : Joined b z := hy.trans ⟨q.out⟩
    rw [basedTransport_of_joined b tails _ hx hz,
      basedTransport_of_joined b tails _ hx hy,
      basedTransport_of_joined b tails _ hy hz]
    apply MulOpposite.unop_injective
    change (tails x hx).trans ((p.trans q).trans (tails z hz).symm) =
      ((tails x hx).trans (p.trans (tails y hy).symm)).trans
        ((tails y hy).trans (q.trans (tails z hz).symm))
    simp only [trans_assoc, symm_trans_cancel]
  · have hy : ¬ Joined b y := fun hy => hx (hy.trans ⟨p.out.symm⟩)
    rw [basedTransport_of_not_joined b tails _ hx,
      basedTransport_of_not_joined b tails _ hx,
      basedTransport_of_not_joined b tails _ hy, one_mul]

end Path.Homotopic.Quotient

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The two routes around a square are homotopic with endpoints fixed,
as in Hatcher's rectangle argument (Theorem 1.20, pp. 45-46). -/
theorem square_boundary_homotopic (H : C(unitInterval × unitInterval, X)) :
    ((H.horizontalPath 0).toPath.trans (H.verticalPath 1).toPath).Homotopic
      ((H.verticalPath 0).toPath.trans (H.horizontalPath 1).toPath) := by
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let bottom : Path ((0, 0) : unitInterval × unitInterval) (1, 0) :=
    Path.id.prod (Path.refl 0)
  let right : Path ((1, 0) : unitInterval × unitInterval) (1, 1) :=
    (Path.refl 1).prod Path.id
  let left : Path ((0, 0) : unitInterval × unitInterval) (0, 1) :=
    (Path.refl 0).prod Path.id
  let top : Path ((0, 1) : unitInterval × unitInterval) (1, 1) :=
    Path.id.prod (Path.refl 1)
  have hb : bottom.map H.continuous = (H.horizontalPath 0).toPath := by ext t; rfl
  have hr : right.map H.continuous = (H.verticalPath 1).toPath := by ext t; rfl
  have hl : left.map H.continuous = (H.verticalPath 0).toPath := by ext t; rfl
  have ht : top.map H.continuous = (H.horizontalPath 1).toPath := by ext t; rfl
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic (bottom.trans right) (left.trans top)
  have h : ((bottom.trans right).map H.continuous).Homotopic
      ((left.trans top).map H.continuous) := ⟨K.map H⟩
  with_unfolding_all simpa only [Path.map_trans, hb, hr, hl, ht, horizontalPath_apply, verticalPath_apply] using h

end ContinuousMap

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] (b : X)
    (tails : ∀ x : X, Joined b x → Path.Homotopic.Quotient b x)

/-- Transport of an interval map by adjoining the chosen basepoint paths
(Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def basedContinuousTransport (p : C(unitInterval, X)) :
    (FundamentalGroup X b)ᵐᵒᵖ := basedTransport b tails (mk p.toPath)

/-- The continuous-map and path-class descriptions of based transport agree
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem basedContinuousTransport_path {x y : X} (p : Path x y) :
    basedContinuousTransport b tails p.toContinuousMap = basedTransport b tails (mk p) := by
  have hp : p.toContinuousMap.toPath = p.cast p.source p.target := by ext t; rfl
  rw [basedContinuousTransport, hp, mk_cast, basedTransport_cast]

/-- A constant interval map has trivial based transport
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem basedContinuousTransport_const (x : X) :
    basedContinuousTransport b tails (.const _ x) = 1 :=
  basedTransport_refl b tails x

/-- Based path transport commutes around all squares (Hatcher Theorem 1.20,
pp. 45-46), even when the ambient space is disconnected. -/
theorem basedContinuousTransport_square (H : C(unitInterval × unitInterval, X)) :
    basedContinuousTransport b tails (H.horizontalPath 0) *
        basedContinuousTransport b tails (H.verticalPath 1) =
      basedContinuousTransport b tails (H.verticalPath 0) *
        basedContinuousTransport b tails (H.horizontalPath 1) := by
  unfold basedContinuousTransport
  let p : Path (H (0,0)) (H (1,0)) := (H.horizontalPath 0).toPath
  let q : Path (H (1,0)) (H (1,1)) := (H.verticalPath 1).toPath
  let r : Path (H (0,0)) (H (0,1)) := (H.verticalPath 0).toPath
  let s : Path (H (0,1)) (H (1,1)) := (H.horizontalPath 1).toPath
  have mid : (mk p).trans (mk q) = (mk r).trans (mk s) := by
    rw [← mk_trans, ← mk_trans]
    exact eq.mpr H.square_boundary_homotopic
  exact (basedTransport_trans b tails (mk p) (mk q)).symm.trans
    ((congrArg (basedTransport b tails) mid).trans (basedTransport_trans b tails (mk r) (mk s)))

end Path.Homotopic.Quotient

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/DyadicSubdivision.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Nested subdivisions of paths and homotopies

The compactness subdivision in Hatcher Theorem 1.20 (pp. 43-46), used for
Morgan--Tian Proposition 15.3 (pp. 357-358). Dyadic meshes provide common
refinements while preserving the order of noncommutative path products.
-/


open Set Metric
open scoped unitInterval

namespace unitInterval

/-- The clipped dyadic mesh, for the rectangle proof of van Kampen in
Hatcher Theorem 1.20 (pp. 43-46). -/
noncomputable def dyadicPoint (n k : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one ((k : ℝ) * (1 / 2 : ℝ) ^ n)

private theorem dyadic_scale (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = 1 := by
  push_cast
  rw [← mul_pow]
  norm_num

/-- Before the last mesh point, clipping has no effect (the mesh for
Hatcher Theorem 1.20, pp. 43-46). -/
theorem dyadicPoint_coe (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (dyadicPoint n k : ℝ) = (k : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hlo : 0 ≤ (k : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
  have hhi : (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
    calc
      _ ≤ ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = 1 := dyadic_scale n
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hlo, hhi⟩)

/-- The mesh starts at zero (Hatcher Theorem 1.20 construction,
pp. 43-46). -/
@[simp] theorem dyadicPoint_zero (n : ℕ) : dyadicPoint n 0 = 0 := by
  apply Subtype.ext
  rw [dyadicPoint_coe n 0 (Nat.zero_le _)]
  simp

/-- The last point of the mesh is one (Hatcher Theorem 1.20 construction,
pp. 43-46). -/
@[simp] theorem dyadicPoint_last (n : ℕ) : dyadicPoint n (2 ^ n) = 1 := by
  apply Subtype.ext
  rw [dyadicPoint_coe n (2 ^ n) le_rfl]
  exact dyadic_scale n

/-- Mesh points are monotone, including the clipped tail
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
theorem dyadicPoint_mono (n : ℕ) : Monotone (dyadicPoint n) := by
  intro i j hij
  apply monotone_projIcc _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)

/-- Every second point of the refined mesh is an old mesh point
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem dyadicPoint_even (n k : ℕ) :
    dyadicPoint (n + 1) (2 * k) = dyadicPoint n k := by
  unfold dyadicPoint
  congr 1
  push_cast
  rw [pow_succ]
  ring

/-- Each dyadic cell has diameter at most its mesh size
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
theorem dyadicPoint_dist_le {n k : ℕ} (hk : k < 2 ^ n)
    {x : unitInterval} (hx : x ∈ Icc (dyadicPoint n k) (dyadicPoint n (k + 1))) :
    dist x (dyadicPoint n k) ≤ (1 / 2 : ℝ) ^ n := by
  have hlo : (dyadicPoint n k : ℝ) ≤ (x : ℝ) := hx.1
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  have hhi : (x : ℝ) ≤ (dyadicPoint n (k + 1) : ℝ) := hx.2
  rw [dyadicPoint_coe n k hk.le,
    dyadicPoint_coe n (k + 1) (by omega)] at *
  push_cast at hhi
  nlinarith

/-- Every open cover of the interval admits a subordinate dyadic mesh,
the compactness step in Hatcher Theorem 1.20 (pp. 43-46). -/
theorem exists_dyadic_subordinate {ι : Type*} (U : ι → Set unitInterval)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∀ k < 2 ^ n, ∃ i,
      Icc (dyadicPoint n k) (dyadicPoint n (k + 1)) ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨i, hi⟩ := hball (dyadicPoint n k) (mem_univ _)
  exact ⟨i, fun x hx => hi (mem_ball.mpr ((dyadicPoint_dist_le hk hx).trans_lt hn))⟩

/-- Every open cover of a square admits a subordinate dyadic grid,
as in Hatcher's van Kampen homotopy argument (Theorem 1.20, pp. 45-46). -/
theorem exists_dyadic_square_subordinate {ι : Type*}
    (U : ι → Set (unitInterval × unitInterval))
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      Icc (dyadicPoint n k) (dyadicPoint n (k + 1)) ×ˢ
        Icc (dyadicPoint n l) (dyadicPoint n (l + 1)) ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, fun k hk l hl => ?_⟩
  obtain ⟨i, hi⟩ := hball (dyadicPoint n k, dyadicPoint n l) (mem_univ _)
  refine ⟨i, fun x hx => hi (mem_ball.mpr ?_)⟩
  rw [Prod.dist_eq]
  exact (max_le (dyadicPoint_dist_le hk hx.1)
    (dyadicPoint_dist_le hl hx.2)).trans_lt hn

/-- A refined dyadic cell lies in the old cell with half its index
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
theorem dyadic_cell_subset (n k : ℕ) :
    Icc (dyadicPoint (n + 1) k) (dyadicPoint (n + 1) (k + 1)) ⊆
      Icc (dyadicPoint n (k / 2)) (dyadicPoint n (k / 2 + 1)) := by
  rw [← dyadicPoint_even n (k / 2), ← dyadicPoint_even n (k / 2 + 1)]
  exact Icc_subset_Icc ((dyadicPoint_mono _ ) (by omega))
    ((dyadicPoint_mono _) (by omega))

end unitInterval

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/GridProduct.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Ordered products around a rectangular grid

The algebraic rectangle argument in Hatcher Theorem 1.20 (pp. 45-46),
used for Morgan--Tian Proposition 15.3. If each cell commutes, the outer
rectangle commutes. Products retain their order; a monoid suffices.
-/


namespace List

variable {M : Type*} [Monoid M]

/-- Group adjacent pairs in an ordered finite product, as required by
dyadic refinement in the proof of Hatcher Theorem 1.20 (pp. 43-46). -/
theorem prod_range_pairs (f : ℕ → M) (n : ℕ) :
    ((range (2 * n)).map f).prod =
      ((range n).map (fun i => f (2 * i) * f (2 * i + 1))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      prod_range_succ, prod_range_succ, ih, prod_range_succ, mul_assoc]

/-- Commuting cells imply a commuting horizontal strip. This is the
one-row case of Hatcher's rectangle argument (Theorem 1.20, pp. 45-46). -/
theorem prod_range_strip (h v : ℕ → ℕ → M) (n j : ℕ)
    (hc : ∀ i < n, h i j * v (i + 1) j = v i j * h i (j + 1)) :
    ((range n).map (fun i => h i j)).prod * v n j =
      v 0 j * ((range n).map (fun i => h i (j + 1))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_assoc, hc n (by omega), ← mul_assoc,
      ih (fun i hi => hc i (by omega)), mul_assoc, ← prod_range_succ]

/-- Commuting cells imply a commuting outer rectangle, with all boundary
products in their original order (Hatcher Theorem 1.20, pp. 45-46). -/
theorem prod_range_grid (h v : ℕ → ℕ → M) (n m : ℕ)
    (hc : ∀ i < n, ∀ j < m,
      h i j * v (i + 1) j = v i j * h i (j + 1)) :
    ((range n).map (fun i => h i 0)).prod *
        ((range m).map (fun j => v n j)).prod =
      ((range m).map (fun j => v 0 j)).prod *
        ((range n).map (fun i => h i m)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc,
      ih (fun i hi j hj => hc i hi j (by omega)), mul_assoc,
      prod_range_strip h v n m (fun i hi => hc i hi m (by omega)),
      ← mul_assoc, ← prod_range_succ]

end List

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/PathTransportExtension.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Extending local path transport

Dyadic subdivision extends coherent local path values to arbitrary paths.
The value is unchanged by refinement, and the small-square identities imply
the global square identity. This is Hatcher Theorem 1.20 (pp. 43-46), in
the form used for the group retractions of Morgan--Tian Proposition 15.3.
-/


open Set unitInterval

namespace LocalPathTransport

variable {X ι G : Type*} [TopologicalSpace X] {U : ι → Set X} [Monoid G]

/-- Every cell of a dyadic path partition lies in a member of the cover,
as in Hatcher Theorem 1.20 (pp. 43-46). -/
def Subordinate (U : ι → Set X) (p : C(unitInterval, X)) (n : ℕ) : Prop :=
  ∀ k < 2 ^ n, ∃ i, MapsTo p (Icc (dyadicPoint n k) (dyadicPoint n (k + 1))) (U i)

/-- Subordination is preserved by binary refinement, as used in
Hatcher Theorem 1.20, pp. 43-46. -/
theorem Subordinate.succ {p : C(unitInterval, X)} {n : ℕ} (h : Subordinate U p n) :
    Subordinate U p (n + 1) := by
  intro k hk
  have hk' : k / 2 < 2 ^ n := by
    rw [pow_succ] at hk
    omega
  obtain ⟨i, hi⟩ := h (k / 2) hk'
  exact ⟨i, hi.mono_left (dyadic_cell_subset n k)⟩

/-- Every later dyadic refinement remains subordinate, as used in
Hatcher Theorem 1.20, pp. 43-46. -/
theorem Subordinate.mono {p : C(unitInterval, X)} {n m : ℕ}
    (h : Subordinate U p n) (hnm : n ≤ m) : Subordinate U p m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ

/-- The ordered product of local values over one dyadic partition
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
noncomputable def dyadicValue (L : LocalPathTransport U G) (p : C(unitInterval, X)) (n : ℕ) : G :=
  ((List.range (2 ^ n)).map (fun k =>
    L.value (p.intervalSubpath (dyadicPoint n k) (dyadicPoint n (k + 1))))).prod

/-- Splitting every small segment in two preserves its ordered product
(Hatcher Theorem 1.20, pp. 43-46). -/
theorem dyadicValue_succ (L : LocalPathTransport U G) (p : C(unitInterval, X))
    {n : ℕ} (h : Subordinate U p n) : L.dyadicValue p (n + 1) = L.dyadicValue p n := by
  unfold dyadicValue
  rw [show 2 ^ (n + 1) = 2 * 2 ^ n by omega, List.prod_range_pairs]
  congr 1
  apply List.map_congr_left
  intro k hk
  obtain ⟨i, hi⟩ := h k (List.mem_range.mp hk)
  have hleft : dyadicPoint n k ≤ dyadicPoint (n + 1) (2 * k + 1) := by
    rw [← dyadicPoint_even n k]
    exact dyadicPoint_mono _ (by omega)
  have hright : dyadicPoint (n + 1) (2 * k + 1) ≤ dyadicPoint n (k + 1) := by
    rw [← dyadicPoint_even n (k + 1)]
    exact dyadicPoint_mono _ (by omega)
  simpa only [dyadicPoint_even, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using
    L.interval_mul p hleft hright i hi

/-- The dyadic product stabilizes after any subordinate partition
(Hatcher Theorem 1.20, pp. 43-46). -/
theorem dyadicValue_stable (L : LocalPathTransport U G) (p : C(unitInterval, X))
    {n m : ℕ} (h : Subordinate U p n) (hnm : n ≤ m) :
    L.dyadicValue p m = L.dyadicValue p n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (L.dyadicValue_succ p (h.mono hnm)).trans ih

/-- Compactness produces a subordinate dyadic path partition
(Hatcher Theorem 1.20, pp. 43-46). -/
theorem exists_subordinate (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) : ∃ n, Subordinate U p n := by
  apply exists_dyadic_subordinate (fun i => p ⁻¹' U i)
    (fun i => (hU i).preimage p.continuous)
  intro t _
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (p t)))
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- Extend local path transport using any sufficiently fine dyadic mesh,
as in the rectangle proof of Hatcher Theorem 1.20 (pp. 43-46). -/
noncomputable def extend (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) : G :=
  L.dyadicValue p (Classical.choose (exists_subordinate hU hcover p))

/-- Every subordinate partition computes the same extended path value
(Hatcher Theorem 1.20, pp. 43-46). -/
theorem extend_eq_dyadicValue (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) {n : ℕ} (h : Subordinate U p n) :
    L.extend hU hcover p = L.dyadicValue p n := by
  let m := Classical.choose (exists_subordinate hU hcover p)
  have hm : Subordinate U p m := Classical.choose_spec (exists_subordinate hU hcover p)
  exact (L.dyadicValue_stable p hm (le_max_left m n)).symm.trans
    (L.dyadicValue_stable p h (le_max_right m n))

/-- The extension agrees with the given value on a supported path
(Hatcher Theorem 1.20, pp. 43-46). -/
theorem extend_eq_local (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) (i : ι) (hp : ∀ t, p t ∈ U i) :
    L.extend hU hcover p = L.value p := by
  have h : Subordinate U p 0 := fun _ _ => ⟨i, fun t _ => hp t⟩
  rw [L.extend_eq_dyadicValue hU hcover p h]
  have hlast : dyadicPoint 0 1 = 1 := dyadicPoint_last 0
  simp [dyadicValue, hlast]

/-- Extended transport still sends every constant path to the identity
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
theorem extend_const (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) (x : X) :
    L.extend hU hcover (.const _ x) = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
  rw [L.extend_eq_local hU hcover (.const _ x) i (fun _ => hi), L.map_const]

private theorem horizontal_subordinate
    (H : C(unitInterval × unitInterval, X)) (n : ℕ)
    (hgrid : ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      MapsTo H (Icc (dyadicPoint n k) (dyadicPoint n (k + 1)) ×ˢ
        Icc (dyadicPoint n l) (dyadicPoint n (l + 1))) (U i))
    (j : ℕ) (hj : j ≤ 2 ^ n) :
    Subordinate U (H.horizontalPath (dyadicPoint n j)) n := by
  have hpos : 0 < 2 ^ n := by positivity
  let l := min j (2 ^ n - 1)
  have hl : l < 2 ^ n := by dsimp [l]; omega
  have hlj : l ≤ j := min_le_left _ _
  have hjl : j ≤ l + 1 := by dsimp [l]; omega
  intro k hk
  obtain ⟨i, hi⟩ := hgrid k hk l hl
  exact ⟨i, fun t ht => hi ⟨ht, dyadicPoint_mono n hlj, dyadicPoint_mono n hjl⟩⟩

private theorem vertical_subordinate
    (H : C(unitInterval × unitInterval, X)) (n : ℕ)
    (hgrid : ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      MapsTo H (Icc (dyadicPoint n k) (dyadicPoint n (k + 1)) ×ˢ
        Icc (dyadicPoint n l) (dyadicPoint n (l + 1))) (U i))
    (j : ℕ) (hj : j ≤ 2 ^ n) :
    Subordinate U (H.verticalPath (dyadicPoint n j)) n := by
  have hpos : 0 < 2 ^ n := by positivity
  let k := min j (2 ^ n - 1)
  have hk : k < 2 ^ n := by dsimp [k]; omega
  have hkj : k ≤ j := min_le_left _ _
  have hjk : j ≤ k + 1 := by dsimp [k]; omega
  intro l hl
  obtain ⟨i, hi⟩ := hgrid k hk l hl
  exact ⟨i, fun t ht => hi ⟨⟨dyadicPoint_mono n hkj, dyadicPoint_mono n hjk⟩, ht⟩⟩

/-- Extended transport commutes around every square. The proof multiplies
the local cell identities, as in Hatcher Theorem 1.20 (pp. 45-46). -/
theorem extend_square (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (H : C(unitInterval × unitInterval, X)) :
    L.extend hU hcover (H.horizontalPath 0) * L.extend hU hcover (H.verticalPath 1) =
      L.extend hU hcover (H.verticalPath 0) * L.extend hU hcover (H.horizontalPath 1) := by
  obtain ⟨n, hn⟩ := exists_dyadic_square_subordinate (fun i => H ⁻¹' U i)
    (fun i => (hU i).preimage H.continuous) (by
      intro t _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (H t)))
      exact mem_iUnion.mpr ⟨i, hi⟩)
  let h := fun k l => L.value ((H.horizontalPath (dyadicPoint n l)).intervalSubpath
    (dyadicPoint n k) (dyadicPoint n (k + 1)))
  let v := fun k l => L.value ((H.verticalPath (dyadicPoint n k)).intervalSubpath
    (dyadicPoint n l) (dyadicPoint n (l + 1)))
  have hc : ∀ k < 2 ^ n, ∀ l < 2 ^ n,
      h k l * v (k + 1) l = v k l * h k (l + 1) := by
    intro k hk l hl
    obtain ⟨i, hi⟩ := hn k hk l hl
    have hs := L.square (H.rectangleRestrict (dyadicPoint n k) (dyadicPoint n (k + 1))
      (dyadicPoint n l) (dyadicPoint n (l + 1))) i (fun z => hi
        ⟨⟨Icc.le_convexComb (dyadicPoint_mono n (Nat.le_succ k)) z.1,
          Icc.convexComb_le (dyadicPoint_mono n (Nat.le_succ k)) z.1⟩,
         ⟨Icc.le_convexComb (dyadicPoint_mono n (Nat.le_succ l)) z.2,
          Icc.convexComb_le (dyadicPoint_mono n (Nat.le_succ l)) z.2⟩⟩)
    simpa [h, v] using hs
  have hb : Subordinate U (H.horizontalPath 0) n := by
    simpa using horizontal_subordinate (U := U) H n hn 0 (Nat.zero_le _)
  have ht : Subordinate U (H.horizontalPath 1) n := by
    simpa using horizontal_subordinate (U := U) H n hn (2 ^ n) le_rfl
  have hl : Subordinate U (H.verticalPath 0) n := by
    simpa using vertical_subordinate (U := U) H n hn 0 (Nat.zero_le _)
  have hr : Subordinate U (H.verticalPath 1) n := by
    simpa using vertical_subordinate (U := U) H n hn (2 ^ n) le_rfl
  rw [L.extend_eq_dyadicValue hU hcover _ hb, L.extend_eq_dyadicValue hU hcover _ hr,
    L.extend_eq_dyadicValue hU hcover _ hl, L.extend_eq_dyadicValue hU hcover _ ht]
  simpa [dyadicValue, h, v] using List.prod_range_grid h v (2 ^ n) (2 ^ n) hc

end LocalPathTransport

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/PathTransportFundamentalGroup.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Fundamental-group maps from coherent path transport

The rectangle construction of Hatcher Theorem 1.20 (pp. 43-46) descends to
endpoint-fixed homotopy classes and preserves multiplication. Mathlib's
fundamental-group multiplication reverses path concatenation; opposite
monoids record this convention explicitly. Used for MT Proposition 15.3.
-/


open Set
open scoped unitInterval

namespace LocalPathTransport

variable {X ι G : Type*} [TopologicalSpace X] {U : ι → Set X} [Monoid G]

/-- The extended path values satisfy the transport laws on the whole space
(Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def global (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    LocalPathTransport (fun _ : Unit => (univ : Set X)) G where
  value := L.extend hU hcover
  map_const := L.extend_const hU hcover
  square H _ _ := L.extend_square hU hcover H

variable (L : LocalPathTransport (fun _ : Unit => (univ : Set X)) G)

/-- Global transport is invariant under homotopies fixing both endpoints
(Hatcher Theorem 1.20, pp. 45-46). -/
theorem value_homotopic {x y : X} {p q : Path x y} (hpq : p.Homotopic q) :
    L.value p.toContinuousMap = L.value q.toContinuousMap := by
  obtain ⟨H⟩ := hpq
  let S : C(unitInterval × unitInterval, X) :=
    ⟨fun z => H (z.2, z.1), H.continuous.comp continuous_swap⟩
  have hb : S.horizontalPath 0 = p.toContinuousMap := by ext t; simp [S]
  have ht : S.horizontalPath 1 = q.toContinuousMap := by ext t; simp [S]
  have hl : S.verticalPath 0 = .const _ x := by ext t; simp [S]
  have hr : S.verticalPath 1 = .const _ y := by ext t; simp [S]
  have h := L.square S () (fun _ => mem_univ _)
  simpa only [hb, ht, hl, hr, L.map_const, mul_one, one_mul] using h

/-- Global transport takes concatenation to the ordered product of the
two path values (Hatcher Theorem 1.20, pp. 43-46). -/
theorem value_trans {x y z : X} (p : Path x y) (q : Path y z) :
    L.value (p.trans q).toContinuousMap =
      L.value p.toContinuousMap * L.value q.toContinuousMap := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hleft : (p.trans q).toContinuousMap.intervalSubpath 0 half = p.toContinuousMap := by
    ext t
    change (p.trans q) (Icc.convexComb 0 half t) = p t
    calc
      _ = (p.trans q).extend (Icc.convexComb 0 half t) :=
        ((p.trans q).extend_extends' _).symm
      _ = p.extend (2 * (Icc.convexComb 0 half t : ℝ)) :=
        p.extend_trans_of_le_half q (by
          change (1 - (t : ℝ)) * 0 + (t : ℝ) * (1 / 2) ≤ 1 / 2
          linarith [t.2.2])
      _ = p.extend t := by congr 1; simp [Icc.coe_convexComb, half]; ring
      _ = p t := p.extend_extends' t
  have hright : (p.trans q).toContinuousMap.intervalSubpath half 1 = q.toContinuousMap := by
    ext t
    change (p.trans q) (Icc.convexComb half 1 t) = q t
    calc
      _ = (p.trans q).extend (Icc.convexComb half 1 t) :=
        ((p.trans q).extend_extends' _).symm
      _ = q.extend (2 * (Icc.convexComb half 1 t : ℝ) - 1) :=
        p.extend_trans_of_half_le q (by
          change 1 / 2 ≤ (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * 1
          linarith [t.2.1])
      _ = q.extend t := by congr 1; simp [Icc.coe_convexComb, half]; ring
      _ = q t := q.extend_extends' t
  have h := L.interval_mul (p.trans q).toContinuousMap
    (a := 0) (b := half) (c := 1)
    (by change (0 : ℝ) ≤ 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) ≤ 1; norm_num) () (fun _ _ => mem_univ _)
  simpa only [hleft, hright, ContinuousMap.intervalSubpath_zero_one] using h.symm

/-- Descend globally coherent path values to a fundamental-group
homomorphism. Opposites account for Mathlib's reversed concatenation
convention (Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def toMonoidHom
    (L : LocalPathTransport (fun _ : Unit => (univ : Set X)) Gᵐᵒᵖ) (x : X) :
    FundamentalGroup X x →* G where
  toFun := Quotient.lift (fun p : Path x x => MulOpposite.unop (L.value p.toContinuousMap))
    (fun _ _ h => congrArg MulOpposite.unop (L.value_homotopic h))
  map_one' := by
    change MulOpposite.unop (L.value (.const _ x)) = 1
    rw [L.map_const]
    rfl
  map_mul' := by
    intro p q
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      induction q using Path.Homotopic.Quotient.ind with
      | mk q =>
        change MulOpposite.unop (L.value (q.trans p).toContinuousMap) =
          MulOpposite.unop (L.value p.toContinuousMap) *
            MulOpposite.unop (L.value q.toContinuousMap)
        rw [L.value_trans]
        rfl

/-- Evaluation of the descended map on a represented loop
(Hatcher Theorem 1.20, pp. 43-46). -/
@[simp] theorem toMonoidHom_mk
    (L : LocalPathTransport (fun _ : Unit => (univ : Set X)) Gᵐᵒᵖ) (x : X)
    (p : Path x x) :
    L.toMonoidHom x (Path.Homotopic.Quotient.mk p) =
      MulOpposite.unop (L.value p.toContinuousMap) := rfl

end LocalPathTransport

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/VanKampenLocal.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Local values for the van Kampen retraction

For two open sets with simply connected overlap, choose the basepoint
paths for overlap points within the overlap. Transport in the first set
then agrees with the trivial transport in the second. This is the
retraction case of Hatcher Theorem 1.20 (pp. 43-46), needed for
Morgan--Tian Proposition 15.3 (pp. 357-358).
-/


open Set
open scoped unitInterval

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restrict a continuous map to a subset containing its image, as used
in Hatcher Theorem 1.20, pp. 43-46. -/
def restrictRange (p : C(X, Y)) (U : Set Y) (hp : ∀ x, p x ∈ U) : C(X, U) :=
  ⟨fun x => ⟨p x, hp x⟩, p.continuous.subtype_mk hp⟩

/-- Evaluation of a range restriction, as used in Hatcher
Theorem 1.20, pp. 43-46. -/
@[simp] theorem restrictRange_apply (p : C(X, Y)) (U : Set Y)
    (hp : ∀ x, p x ∈ U) (x : X) : (p.restrictRange U hp x).1 = p x := rfl

end ContinuousMap

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hUV : IsSimplyConnected (U ∩ V)) (b : U) (hb : b.1 ∈ V)

/-- Include the overlap into the first open set (Hatcher Theorem 1.20,
pp. 43-46). -/
def overlapInclusion : C((U ∩ V : Set X), U) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk (fun x => x.2.1)⟩

/-- Choose the auxiliary basepoint path in the overlap whenever possible
(Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def overlapTails (x : U) (hx : Joined b x) :
    Path.Homotopic.Quotient b x := by
  classical
  let : SimplyConnectedSpace (U ∩ V : Set X) := hUV
  exact if hV : x.1 ∈ V then
    Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath (⟨b.1, b.2, hb⟩ : (U ∩ V : Set X)) ⟨x.1, x.2, hV⟩).map
        (overlapInclusion U V).continuous)
  else Path.Homotopic.Quotient.mk hx.somePath

/-- Paths wholly in the simply connected overlap have trivial based
transport (Hatcher Theorem 1.20, pp. 43-46). -/
theorem overlap_transport_eq_one (p : C(unitInterval, U))
    (hp : ∀ t, (p t).1 ∈ V) :
    Path.Homotopic.Quotient.basedContinuousTransport b (overlapTails U V hUV b hb) p = 1 := by
  classical
  let : SimplyConnectedSpace (U ∩ V : Set X) := hUV
  let bW : (U ∩ V : Set X) := ⟨b.1, b.2, hb⟩
  let pW : C(unitInterval, (U ∩ V : Set X)) :=
    ⟨fun t => ⟨(p t).1, (p t).2, hp t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
  let a := PathConnectedSpace.somePath bW (pW 0)
  let c := PathConnectedSpace.somePath bW (pW 1)
  have ha : Joined b (p 0) := ⟨a.map (overlapInclusion U V).continuous⟩
  have hc : Joined b (p 1) := ⟨c.map (overlapInclusion U V).continuous⟩
  rw [Path.Homotopic.Quotient.basedContinuousTransport,
    Path.Homotopic.Quotient.basedTransport_of_joined b _ _ ha hc]
  have htail0 : overlapTails U V hUV b hb (p 0) ha =
      Path.Homotopic.Quotient.mk (a.map (overlapInclusion U V).continuous) := by
    simp only [overlapTails, dif_pos (hp 0)]
    rfl
  have htail1 : overlapTails U V hUV b hb (p 1) hc =
      Path.Homotopic.Quotient.mk (c.map (overlapInclusion U V).continuous) := by
    simp only [overlapTails, dif_pos (hp 1)]
    rfl
  rw [htail0, htail1]
  apply MulOpposite.unop_injective
  change (Path.Homotopic.Quotient.mk (a.map (overlapInclusion U V).continuous)).trans
      ((Path.Homotopic.Quotient.mk p.toPath).trans
        (Path.Homotopic.Quotient.mk (c.map (overlapInclusion U V).continuous)).symm) =
    Path.Homotopic.Quotient.refl b
  have hpath : pW.toPath.map (overlapInclusion U V).continuous = p.toPath := by ext t; rfl
  have h := (SimplyConnectedSpace.paths_homotopic
    (a.trans (pW.toPath.trans c.symm)) (Path.refl bW)).map (overlapInclusion U V)
  have hclass := Path.Homotopic.Quotient.eq.mpr h
  have hconst : (Path.refl bW).map (overlapInclusion U V).continuous = Path.refl b := by
    ext t
    rfl
  simp only [Path.map_trans, ← Path.map_symm, hpath, hconst] at hclass
  exact hclass

/-- The two-member cover used for the retraction form of van Kampen
(Hatcher Theorem 1.20, pp. 43-46). -/
def cover : Bool → Set X
  | false => U
  | true => V

/-- A path contained in the first set is evaluated there; all other paths
receive the identity until subdivision (Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def localValue (p : C(unitInterval, X)) : (FundamentalGroup U b)ᵐᵒᵖ := by
  classical
  exact if hp : ∀ t, p t ∈ U then
    Path.Homotopic.Quotient.basedContinuousTransport b (overlapTails U V hUV b hb)
      (p.restrictRange U hp)
  else 1

/-- On the first set, the local value is its based path transport
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
theorem localValue_first (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ U) :
    localValue U V hUV b hb p =
      Path.Homotopic.Quotient.basedContinuousTransport b (overlapTails U V hUV b hb)
        (p.restrictRange U hp) := by
  simp only [localValue, dif_pos hp]

/-- On the second set, the local value is trivial, including paths in the
overlap (Hatcher Theorem 1.20, pp. 43-46). -/
theorem localValue_second (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ V) :
    localValue U V hUV b hb p = 1 := by
  classical
  by_cases hpU : ∀ t, p t ∈ U
  · rw [localValue_first U V hUV b hb p hpU]
    exact overlap_transport_eq_one U V hUV b hb _ hp
  · simp only [localValue, dif_neg hpU]

/-- The overlap-adjusted path values satisfy every local square identity
(Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def localTransport : LocalPathTransport (cover U V) (FundamentalGroup U b)ᵐᵒᵖ where
  value := localValue U V hUV b hb
  map_const x := by
    classical
    by_cases hx : x ∈ U
    · rw [localValue_first U V hUV b hb _ (fun _ => hx)]
      exact Path.Homotopic.Quotient.basedContinuousTransport_const b _ ⟨x, hx⟩
    · simp [localValue, hx]
  square H i hH := by
    cases i with
    | false =>
      have hU : ∀ z, H z ∈ U := hH
      rw [localValue_first U V hUV b hb _ (fun t => hU (t, 0)),
        localValue_first U V hUV b hb _ (fun t => hU (1, t)),
        localValue_first U V hUV b hb _ (fun t => hU (0, t)),
        localValue_first U V hUV b hb _ (fun t => hU (t, 1))]
      exact Path.Homotopic.Quotient.basedContinuousTransport_square b
        (overlapTails U V hUV b hb) (H.restrictRange U hU)
    | true =>
      have hV : ∀ z, H z ∈ V := hH
      rw [localValue_second U V hUV b hb _ (fun t => hV (t, 0)),
        localValue_second U V hUV b hb _ (fun t => hV (1, t)),
        localValue_second U V hUV b hb _ (fun t => hV (0, t)),
        localValue_second U V hUV b hb _ (fun t => hV (t, 1))]

end VanKampen

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/VanKampenRetraction.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# The retraction form of van Kampen

If two open sets cover a space and their overlap is simply connected,
the fundamental group of the first set is a retract of the ambient group,
at any basepoint in the overlap. Neither open set is assumed connected.
This is the projection case of Hatcher Theorem 1.20 (pp. 43-46), used
for Morgan--Tian Proposition 15.3 (pp. 357-358).
-/


open Set
open scoped unitInterval

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] (U V : Set X)

/-- The continuous inclusion of a subspace, used in Hatcher
Theorem 1.20, pp. 43-46. -/
def inclusion : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The Boolean two-set cover is open (Hatcher Theorem 1.20,
pp. 43-46). -/
theorem cover_open (hU : IsOpen U) (hV : IsOpen V) : ∀ i, IsOpen (cover U V i) := by
  intro i
  cases i
  · exact hU
  · exact hV

omit [TopologicalSpace X] in
/-- The Boolean two-set cover covers the ambient space
(Hatcher Theorem 1.20, pp. 43-46). -/
theorem cover_covers (hcover : U ∪ V = univ) : univ ⊆ ⋃ i, cover U V i := by
  intro x _
  have hx : x ∈ U ∪ V := hcover.symm ▸ mem_univ x
  rcases hx with hx | hx
  · exact mem_iUnion.mpr ⟨false, hx⟩
  · exact mem_iUnion.mpr ⟨true, hx⟩

variable (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hUV : IsSimplyConnected (U ∩ V)) (b : U) (hb : b.1 ∈ V)

/-- The global van Kampen homomorphism before removing the conjugation
from the auxiliary basepoint path (Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def preliminaryRetraction : FundamentalGroup X b.1 →* FundamentalGroup U b :=
  ((localTransport U V hUV b hb).global (cover_open U V hU hV)
    (cover_covers U V hcover)).toMonoidHom b.1

/-- The auxiliary loop at the chosen basepoint in Hatcher's path system
(Theorem 1.20, pp. 43-46). -/
noncomputable def basepointLoop : FundamentalGroup U b :=
  overlapTails U V hUV b hb b (Joined.refl b)

/-- The van Kampen projection, corrected to be a literal left inverse of
the first inclusion (Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def retraction : FundamentalGroup X b.1 →* FundamentalGroup U b :=
  (MulAut.conj (G := FundamentalGroup U b) (basepointLoop U V hUV b hb)⁻¹).symm.toMonoidHom.comp
      (preliminaryRetraction U V hU hV hcover hUV b hb)

end VanKampen

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/PathMaps.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Functorial path-class identities

The path-class functoriality and cancellation used in the van Kampen
argument of Hatcher Theorem 1.20 (pp. 43-46) and Morgan--Tian
Proposition 15.3 (pp. 357-358).
-/


namespace Path.Homotopic

variable {X : Type*} [TopologicalSpace X]

end Path.Homotopic

namespace Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Mapping path classes preserves composition, as used in the proof of
Hatcher Theorem 1.20, pp. 43-46. -/
@[simp] theorem map_trans {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (f : C(X, Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

/-- Mapping path classes preserves reversal, as used in the proof of
Hatcher Theorem 1.20, pp. 43-46. -/
@[simp] theorem map_symm {x y : X} (p : Path.Homotopic.Quotient x y) (f : C(X, Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl

/-- Mapping a constant path gives a constant path, as used in
Hatcher Theorem 1.20, pp. 43-46. -/
@[simp] theorem map_refl (x : X) (f : C(X, Y)) : (refl x).map f = refl (f x) := rfl

/-- The identity continuous map acts trivially on path classes, as used in
Hatcher Theorem 1.20, pp. 43-46. -/
@[simp] theorem map_id {x y : X} (p : Path.Homotopic.Quotient x y) :
    p.map (.id X) = p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl

/-- Cancel a path followed by its inverse, without changing the trailing
path (Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem trans_symm_assoc {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient x z) : p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]

/-- Cancel an inverse followed by its path, without changing the trailing
path (Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] theorem symm_trans_assoc {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]

end Path.Homotopic.Quotient

namespace FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The identity continuous map induces the identity group homomorphism,
as used in Hatcher Theorem 1.20, pp. 43-46. -/
@[simp] theorem map_id (x : X) : map (.id X) x = MonoidHom.id (FundamentalGroup X x) := by
  ext p
  exact Path.Homotopic.Quotient.map_id p

end FundamentalGroup

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/VanKampenGeneral.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`; see `references/ricci-flow/mapher/group-effects.md`. -/

/-
# Van Kampen at arbitrary basepoints

The retraction onto either member of the cover is valid at every basepoint,
including components not meeting the overlap. This is the disconnected
version of Hatcher Theorem 1.20 (pp. 43-46), needed in the reconstruction
of Morgan--Tian Proposition 15.3 (pp. 357-358).
-/


open Set
open scoped unitInterval

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] (U V : Set X)

/-- Choose overlap-compatible tails at an arbitrary basepoint (Hatcher
Theorem 1.20, pp. 43-46). -/
noncomputable def adaptedTails (hW : IsSimplyConnected (U ∩ V))
    (w b : U) (hw : w.1 ∈ V) (x : U) (hx : Joined b x) :
    Path.Homotopic.Quotient b x := by
  classical
  exact if hbw : Joined b w then
    (Path.Homotopic.Quotient.mk hbw.somePath).trans
      (overlapTails U V hW w hw x (hbw.symm.trans hx))
  else Path.Homotopic.Quotient.mk hx.somePath

/-- Adapted transport is trivial on the overlap, also when its component
does not contain the basepoint (Hatcher Theorem 1.20, pp. 43-46). -/
theorem adapted_transport_eq_one (hW : IsSimplyConnected (U ∩ V))
    (w b : U) (hw : w.1 ∈ V) (p : C(unitInterval, U))
    (hp : ∀ t, (p t).1 ∈ V) :
    Path.Homotopic.Quotient.basedContinuousTransport b
      (adaptedTails U V hW w b hw) p = 1 := by
  classical
  let : SimplyConnectedSpace (U ∩ V : Set X) := hW
  have hw0 : Joined w (p 0) :=
    ⟨(PathConnectedSpace.somePath (⟨w.1, w.2, hw⟩ : (U ∩ V : Set X))
      ⟨(p 0).1, (p 0).2, hp 0⟩).map (overlapInclusion U V).continuous⟩
  have hw1 : Joined w (p 1) := hw0.trans ⟨p.toPath⟩
  by_cases hbw : Joined b w
  · rw [Path.Homotopic.Quotient.basedContinuousTransport,
      Path.Homotopic.Quotient.basedTransport_of_joined b _ _
        (hbw.trans hw0) (hbw.trans hw1)]
    simp only [adaptedTails, dif_pos hbw]
    have h := overlap_transport_eq_one U V hW w hw p hp
    rw [Path.Homotopic.Quotient.basedContinuousTransport,
      Path.Homotopic.Quotient.basedTransport_of_joined w _ _ hw0 hw1] at h
    have h' : (overlapTails U V hW w hw (p 0) hw0).trans
        ((Path.Homotopic.Quotient.mk p.toPath).trans
          (overlapTails U V hW w hw (p 1) hw1).symm) =
        Path.Homotopic.Quotient.refl w := congrArg MulOpposite.unop h
    apply MulOpposite.unop_injective
    change ((Path.Homotopic.Quotient.mk hbw.somePath).trans _).trans
      ((Path.Homotopic.Quotient.mk p.toPath).trans
        ((Path.Homotopic.Quotient.mk hbw.somePath).trans _).symm) =
      Path.Homotopic.Quotient.refl b
    have hrev {a c d : U} (r : Path.Homotopic.Quotient a c)
        (s : Path.Homotopic.Quotient c d) : (r.trans s).symm = s.symm.trans r.symm := by
      induction r using Path.Homotopic.Quotient.ind with
      | mk r =>
        induction s using Path.Homotopic.Quotient.ind with
        | mk s => exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm r s)
    rw [hrev]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p.toPath),
      ← Path.Homotopic.Quotient.trans_assoc (overlapTails U V hW w hw (p 0) hw0), h']
    simp only [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  · apply Path.Homotopic.Quotient.basedTransport_of_not_joined
    exact fun hb0 => hbw (hb0.trans hw0.symm)

variable (b : U)
    (tails : ∀ x : U, Joined b x → Path.Homotopic.Quotient b x)
    (htails : ∀ (p : C(unitInterval, U)), (∀ t, (p t).1 ∈ V) →
      Path.Homotopic.Quotient.basedContinuousTransport b tails p = 1)

/-- Extend any overlap-compatible system of tails by trivial values on
the second set (Hatcher Theorem 1.20, pp. 43-46). -/
noncomputable def transportOfTails :
    LocalPathTransport (cover U V) (FundamentalGroup U b)ᵐᵒᵖ := by
  classical
  let val (p : C(unitInterval, X)) : (FundamentalGroup U b)ᵐᵒᵖ :=
    if hp : ∀ t, p t ∈ U then
      Path.Homotopic.Quotient.basedContinuousTransport b tails (p.restrictRange U hp)
    else 1
  have hfirst (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ U) :
      val p = Path.Homotopic.Quotient.basedContinuousTransport b tails
        (p.restrictRange U hp) := by simp only [val, dif_pos hp]
  have hsecond (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ V) : val p = 1 := by
    by_cases hpU : ∀ t, p t ∈ U
    · rw [hfirst p hpU]
      exact htails _ hp
    · simp only [val, dif_neg hpU]
  refine ⟨val, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · rw [hfirst _ (fun _ => hx)]
      exact Path.Homotopic.Quotient.basedContinuousTransport_const b tails ⟨x, hx⟩
    · exact dif_neg (fun h => hx (h 0))
  · intro H i hH
    cases i with
    | false =>
      have hU : ∀ z, H z ∈ U := hH
      rw [hfirst _ (fun t => hU (t, 0)), hfirst _ (fun t => hU (1, t)),
        hfirst _ (fun t => hU (0, t)), hfirst _ (fun t => hU (t, 1))]
      exact Path.Homotopic.Quotient.basedContinuousTransport_square b tails (H.restrictRange U hU)
    | true =>
      have hV : ∀ z, H z ∈ V := hH
      rw [hsecond _ (fun t => hV (t, 0)), hsecond _ (fun t => hV (1, t)),
        hsecond _ (fun t => hV (0, t)), hsecond _ (fun t => hV (t, 1))]

/-- The extension of compatible tails has a conjugation restriction on
the first-set loops (Hatcher Theorem 1.20, pp. 43-46). -/
theorem transportOfTails_restriction (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) :
    (((transportOfTails U V b tails htails).global (cover_open U V hU hV)
      (cover_covers U V hcover)).toMonoidHom b.1).comp
      (FundamentalGroup.map (inclusion U) b) =
      (MulAut.conj (G := FundamentalGroup U b) (tails b (Joined.refl b))⁻¹).toMonoidHom := by
  classical
  ext q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    let L := transportOfTails U V b tails htails
    change MulOpposite.unop (L.extend (cover_open U V hU hV) (cover_covers U V hcover)
      (p.map (inclusion U).continuous).toContinuousMap) = _
    rw [L.extend_eq_local (cover_open U V hU hV) (cover_covers U V hcover) _ false
      (fun t => (p t).2)]
    change MulOpposite.unop (if hp : ∀ t, (p.map (inclusion U).continuous) t ∈ U then
      Path.Homotopic.Quotient.basedContinuousTransport b tails
        ((p.map (inclusion U).continuous).toContinuousMap.restrictRange U hp) else 1) = _
    have hpU : ∀ t, (p.map (inclusion U).continuous) t ∈ U := fun t => (p t).2
    rw [dif_pos hpU]
    have hp : (p.map (inclusion U).continuous).toContinuousMap.restrictRange U
        (fun t => (p t).2) = p.toContinuousMap := by ext t; rfl
    rw [hp, Path.Homotopic.Quotient.basedContinuousTransport_path,
      Path.Homotopic.Quotient.basedTransport_of_joined b tails _ (Joined.refl b) (Joined.refl b)]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rfl

omit tails htails in
/-- A simply connected overlap makes the first inclusion split injective
at every basepoint, with no connectedness assumption on the two sets.
Source: Hatcher Theorem 1.20, pp. 43-46. -/
theorem exists_retraction (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hW : IsSimplyConnected (U ∩ V)) :
    ∃ r : FundamentalGroup X b.1 →* FundamentalGroup U b,
      r.comp (FundamentalGroup.map (inclusion U) b) = MonoidHom.id _ := by
  obtain ⟨w, hwU, hwV⟩ := hW.nonempty
  let tails := adaptedTails U V hW ⟨w, hwU⟩ b hwV
  let ht := adapted_transport_eq_one U V hW ⟨w, hwU⟩ b hwV
  let L := transportOfTails U V b tails ht
  let e := MulAut.conj (G := FundamentalGroup U b) (tails b (Joined.refl b))⁻¹
  refine ⟨e.symm.toMonoidHom.comp
    ((L.global (cover_open U V hU hV) (cover_covers U V hcover)).toMonoidHom b.1), ?_⟩
  ext q
  have hh := DFunLike.congr_fun (transportOfTails_restriction U V b tails ht hU hV hcover) q
  exact (congrArg e.symm hh).trans (e.symm_apply_apply q)

omit tails htails in
/-- The inclusion is injective at every basepoint under van Kampen's
simply connected overlap hypothesis (Hatcher Theorem 1.20, pp. 43-46). -/
theorem inclusion_injective_at (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hW : IsSimplyConnected (U ∩ V)) :
    Function.Injective (FundamentalGroup.map (inclusion U) b) := by
  obtain ⟨r, hr⟩ := exists_retraction U V b hU hV hcover hW
  exact (show Function.LeftInverse r (FundamentalGroup.map (inclusion U) b) from
    fun q => DFunLike.congr_fun hr q).injective
end VanKampen

end
open Set Topology

private theorem connected_of_open_cover_overlap {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) (hW : IsConnected (U ∩ V)) : IsConnected U := by
  classical
  obtain ⟨w, hw⟩ := hW.nonempty
  refine ⟨⟨w, hw.1⟩, isPreconnected_of_forall_constant ?_⟩
  intro f hf x hx y hy
  let F : X → Bool := fun t => if t ∈ U then f t else f w
  have eqU : EqOn F f U := fun t ht => if_pos ht
  have eqV : EqOn F (fun _ => f w) V := by
    intro t ht
    by_cases hu : t ∈ U
    · exact (eqU hu).trans (hW.isPreconnected.constant (hf.mono inter_subset_left) ⟨hu, ht⟩ hw)
    · exact if_neg hu
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.2
    intro t
    have ht : t ∈ U ∪ V := hc.symm ▸ mem_univ t
    rcases ht with ht | ht
    · exact (hf.congr eqU).continuousAt (hU.mem_nhds ht)
    · exact (continuousOn_const.congr eqV).continuousAt (hV.mem_nhds ht)
  exact (eqU hx).symm.trans ((PreconnectedSpace.constant inferInstance hF).trans (eqU hy))


private theorem chart_inside_n {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (p : M) {V : Set M} (hV : IsOpen V) (hp : p ∈ V) :
    ∃ f : (EuclideanSpace ℝ (Fin n)) → M, IsOpenEmbedding f ∧ f 0 = p ∧ range f ⊆ V := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hs : p ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) p
  have ho := e.isOpen_image_source_inter hV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho (e p) ⟨p, ⟨hs, hp⟩, rfl⟩
  let b := OpenPartialHomeomorph.univBall (e p) r
  have hb (x : (EuclideanSpace ℝ (Fin n))) : b x ∈ e '' (e.source ∩ V) := by
    apply hball
    rw [← OpenPartialHomeomorph.univBall_target (e p) hr]
    exact b.map_source (by simp [b, OpenPartialHomeomorph.univBall_source])
  let t := b.trans e.symm
  have ht : t.source = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, hy, hxy⟩ := hb x
    refine ⟨by simp [b, OpenPartialHomeomorph.univBall_source], ?_⟩
    change b x ∈ e.target
    rw [← hxy]
    exact e.map_source hy.1
  refine ⟨t, t.isOpenEmbedding ht, ?_, ?_⟩
  · change e.symm (b 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact e.left_inv hs
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hb x
    change e.symm (b x) ∈ V
    rw [← hxy, e.left_inv hy.1]
    exact hy.2

theorem puncture_simply_connected_ge_three (n : ℕ) (hn : 3 ≤ n) (M : Type)
    [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M] (p : M) :
    SimplyConnectedSpace (↥(({p} : Set M)ᶜ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  let E := EuclideanSpace ℝ (Fin (m + 3))
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let U : Set M := {p}ᶜ
  obtain ⟨f, hf, h0, _⟩ := chart_inside_n (n := m + 3) p isOpen_univ (mem_univ p)
  let V := range f
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hc : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x = p
    · exact Or.inr ⟨0, h0.trans h.symm⟩
    · exact Or.inl h
  let D : Set E := {0}ᶜ
  have hset : f '' D = U ∩ V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => hx (hf.injective (h.trans h0.symm)), ⟨x, rfl⟩⟩
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, fun hx => hy ((congrArg f hx).trans h0), rfl⟩
  let e := (hf.toIsEmbedding.homeomorphImage D).trans (Homeomorph.setCongr hset)
  let : SimplyConnectedSpace (Metric.sphere (0 : E) 1) := P5SphereLoops.sphere_simplyConnected m
  let : SimplyConnectedSpace D := (SmoothR1H1.Topology.puncturedSpaceSphereHomotopyEquiv E).simplyConnectedSpace
  have hW : IsSimplyConnected (U ∩ V) := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hconn := connected_of_open_cover_overlap hU hf.isOpen_range hc hW.isPathConnected.isConnected
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨isPathConnected_iff_pathConnectedSpace.mp
    (hU.isConnected_iff_isPathConnected.mp hconn), ?_⟩
  intro x loop
  have hinj := VanKampen.inclusion_injective_at U V x hU hf.isOpen_range hc hW
  apply Path.Homotopic.Quotient.eq.mp
  exact hinj (Subsingleton.elim _ _)

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1.H1 := by
  intro n hn M _ _ _ _ e p
  refine ⟨?_, SmoothR1H1.Topology.puncture n hn M e p⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : SimplyConnectedSpace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) :=
    P5SphereLoops.sphere_simplyConnected m
  have h2 : SimplyConnectedSpace M := e.simplyConnectedSpace
  exact puncture_simply_connected_ge_three (m + 2) (by omega) M p

/-
Applicable third-party notice from frenzymath/PoincareConjecture at
62db01af9388dc1d9b56b66d6674f4c09b2318a2:

Third-party notices
===================

The Lean sources include adaptations of code from Mathlib,
ClassificationOfSurfaces, DifferentialGeometry, PoincareLib, Archon Horizon,
AxelWorkspace, and Tau Ceti. The following existing notices apply to those
contributions:

Copyright (c) 2025 A Tucker. All rights reserved.
Copyright (c) 2026 Archon Horizon. All rights reserved.
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Copyright (c) 2026 The DifferentialGeometry contributors.
Copyright (c) 2026 The PoincareLib contributors.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright 2026 Scott Armstrong and Julia Kempe.
Copyright (c) 2025 Yizheng Zhu. All rights reserved.
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.

Additional author notices: Kim Morrison; ClassificationOfSurfaces contributors;
The Tau Ceti contributors.

DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

The Apache License, Version 2.0, applicable to the contributions that specify
that license is reproduced in LICENSES/Apache-2.0.txt. These notices do not
assign a license to other material in this repository.

Adaptations include changes to module paths, namespaces, imports, theorem
interfaces, proof organization, and comments. The delivery source tree uses
the PoincareConjecture and PoincareLib module prefixes.

DeGiorgi material was incorporated through DifferentialGeometry's adapted
version. File-level notices and MODIFICATIONS.md identify the source files,
comparison revisions, and scope of the adaptations, including partial reuse.

Apache License, Version 2.0, as distributed at that source revision:

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
