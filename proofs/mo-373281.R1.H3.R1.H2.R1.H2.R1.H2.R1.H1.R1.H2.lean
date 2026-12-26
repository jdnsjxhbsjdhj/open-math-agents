import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Universal 2-Postnikov truncation of a closed simply connected smooth 6-manifold M.

Constructs P = Postnikov2 M via countable Quillen small-object attachment of disks D^{n+1}
for all n >= 3 along all continuous maps S^n -> X_k, proves simple connectedness, vanishing
of all higher spherical maps S^n -> P (n >= 3), the universal homotopy extension property into
any topological space K with vanishing higher spherical maps, and the H_2 isomorphism via
open-cover excision and finite-support singular chains.

The singular chain subdivision and open-cover excision section is adapted from the PoincareLib
contributors (LehengChen/PoincareConjecture, frenzymath/PoincareConjecture, Apache-2.0,
Copyright (c) 2026 The PoincareLib contributors).
-/

noncomputable section FzIntegralRelativeChains

/-!
Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

abbrev integralCoefficient : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev integralChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    integralCoefficient

abbrev ic (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  integralChainsFunctor.obj (TopCat.of X)

abbrev integralHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (ic X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSubspaceChains (A : Set X) : ic A ⟶ ic X :=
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
    ic X ⟶ integralRelativeChains A :=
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

abbrev isp (n : Nat) := stdSimplex Real (Fin (n + 1))

def integralSimplexFace (n : Nat) (i : Fin (n + 2)) :
    C(isp n, isp (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def isg {n : Nat} (s : C(isp n, X)) :
    integralCoefficient.{u} ⟶ (ic X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def integralChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (ic X).X n ≃ₗ[Int]
      (C(isp n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(isp n, X)) (a : ULift.{u} Int) :
    integralChainCoordinates X n (isg s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan integralCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (isg s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (isg s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(isp (n + 1), X)) :
    (CategoryStruct.comp (isg s ) ( (ic X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        isg (s.comp (integralSimplexFace n i)) := by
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
    (s : C(isp n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (isg s ) (
      (integralChainsFunctor.map (TopCat.ofHom f)).f n)) =
        isg (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (ic X).X n) :
    c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      ∀ s ∈ (integralChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(isp n, A) → C(isp n, X) := fun s => v.comp s
  let i := (integralSubspaceChains A).f n
  let EA := integralChainCoordinates A n
  let EX := integralChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(isp n, X) => k z) h
  have hgen (s : C(isp n, A)) :
      (CategoryStruct.comp (isg s ) ( i)) = isg (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = isg s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (isg s a) = isg (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (ic A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(isp n, X)) :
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
    (c : (ic X).X n) :
    c = ∑ s ∈ (integralChainCoordinates X n c).support,
      isg s (integralChainCoordinates X n c s) := by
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralChainCoordinates

noncomputable section FzIntegralHomologyZero

/-!
The augmentation of integral homology in degree zero

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/


open CategoryTheory Limits
open scoped Simplicial

universe u

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralHomologyZeroAugmentation (X : Type u) [TopologicalSpace X] :
    integralHomology X 0 ⟶ integralCoefficient :=
  (TopCat.of X).singularHomology₀ε integralCoefficient

def integralPointClass (x : X) : integralCoefficient ⟶ integralHomology X 0 :=
  (CategoryStruct.comp ((ic X).liftCycles
    (isg (ContinuousMap.const (isp 0) x))
    0 (by simp) (by simp) ) ( (ic X).homologyπ 0))

theorem integralPointClass_augmentation (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( integralHomologyZeroAugmentation X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    integralCoefficient _

theorem integralHomologyZero_hom_ext {M : ModuleCat.{u} Int}
    (f g : integralHomology X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (integralPointClass x ) ( f)) = (CategoryStruct.comp (integralPointClass x ) ( g))) : f = g := by
  let K := ic X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (isp 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (isg s ) ( e.inv)) =
      K.liftCycles (isg s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (isg s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (isg s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (isg s), hl,
    ← Category.assoc (isg s), hl, hs]
  exact h (s default)

theorem integralPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( HomologicalComplex.homologyMap
        (integralChainsFunctor.map (TopCat.ofHom f)) 0)) = integralPointClass (f x) := by
  let F := integralChainsFunctor.map (TopCat.ofHom f)
  let sx := isg (ContinuousMap.const (isp 0) x)
  let sy := isg (ContinuousMap.const (isp 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact integralSingularGenerator_map (ContinuousMap.const (isp 0) x) f
  have hl : (ic Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (ic Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((ic Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((ic X).liftCycles sx 0 (by simp) (by simp) ) (
      (ic X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((ic Y).liftCycles sy 0 (by simp) (by simp) ) (
      (ic Y).homologyπ 0))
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralHomologyZero
noncomputable section FzIntegralSmallChains

/-!
Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IntegralSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(isp n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def integralSmallChains (U : I → Set X) (n : Nat) :
    Submodule Int ((ic X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(isp n, X) //
    IntegralSmallSimplex U s} => isg s.val (ULift.up 1)))

def integralSmallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : integralSmallChains U i) :
      (ic X).d i j c.val ∈ integralSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : integralSmallChains U (j + 1) ≤
          (integralSmallChains U j).comap ((ic X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (ic X).d (j + 1) j
          (isg s.val (ULift.up 1)) ∈ integralSmallChains U j
        let ev : (integralCoefficient.{u} ⟶ (ic X).X j) →+
            (ic X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (ic X).d (j + 1) j
          (isg s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (integralSmallChains U j).toAddSubgroup.zsmul_mem
        change isg (s.val.comp (integralSimplexFace j k))
          (ULift.up 1) ∈ integralSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (integralSimplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨integralSimplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(ic X).shape i j hij]
      exact (integralSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    ModuleCat.of Int (integralSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (integralSmallChains U i) := (integralSmallChains U i).module
    letI : Module Int (integralSmallChains U j) := (integralSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U j)
      (((ic X).d i j).hom.domRestrict (integralSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (ic X).d i j c.val = 0
    rw [(ic X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (ic X).d j k ((ic X).d i j c.val) = 0
    exact congrArg (fun f : (ic X).X i ⟶ (ic X).X k =>
      f c.val) ((ic X).d_comp_d i j k)

def integralSmallChainInclusion (U : I → Set X) :
    integralSmallChainComplex U ⟶ ic X where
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (ic X).X n) :
    integralChainCoordinates Y n ((integralChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (integralChainCoordinates X n c) := by
  let EX := integralChainCoordinates X n
  let EY := integralChainCoordinates Y n
  let q := (integralChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = isg s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (isg s a) = isg (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(isp n, X)) (hs : IntegralSmallSimplex U s)
    (a : ULift.{u} Int) : isg s a ∈ integralSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (ic X).X n)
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
    (s : C(isp n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    isg s a ∈ LinearMap.range ((integralSubspaceChains A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (ic B).X n) :
    (integralSubspaceChains B).f n c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(isp n, B) → C(isp n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(isp n, X) => q z) h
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


open scoped BigOperators

universe u v w

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

abbrev integralOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def iob (V : Type u) (k : Nat) :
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
    iob V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [iob, Finsupp.lmapDomain_apply]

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
    iob V 0 (integralOrderedCone 0 b c) = c := by
  have h : (iob V 0).comp (integralOrderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change iob V 0 (integralOrderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : integralOrderedChains V (k + 1)) :
    iob V (k + 1) (integralOrderedCone (k + 1) b c) =
      c - integralOrderedCone k b (iob V k c) := by
  have h : (iob V (k + 1)).comp (integralOrderedCone (k + 1) b) =
      LinearMap.id - (integralOrderedCone k b).comp (iob V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change iob V (k + 1)
        (integralOrderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - integralOrderedCone k b
        (iob V k (Finsupp.single v a))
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
    iob V k (iob V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (iob V 0).comp (iob V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change iob V 0
          (iob V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 1)).comp
          (iob V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change iob V (k + 1)
          (iob V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : integralOrderedChains V (k + 1)) :
    integralOrderedMap k f (iob V k c) =
      iob W k (integralOrderedMap (k + 1) f c) := by
  have h : (integralOrderedMap k f).comp (iob V k) =
      (iob W k).comp (integralOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap k f (iob V k (Finsupp.single v a)) =
      iob W k (integralOrderedMap (k + 1) f (Finsupp.single v a))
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


open scoped BigOperators

universe u v

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

def ios {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V k :=
  Nat.rec (motive := fun k => integralOrderedChains V k →ₗ[Int] integralOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone k (b k v)
          (S (iob V k (Finsupp.single v 1)))))) k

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
            ios b (k + 1) (Finsupp.single v 1) -
            T (iob V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    ios b 0 = LinearMap.id := rfl

theorem integralOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    ios b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone k (b k v)
        (ios b k
          (iob V k (Finsupp.single v 1))) := by
  simp [ios, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : integralOrderedPrism b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedPrism b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          ios b (k + 1) (Finsupp.single v 1) -
          integralOrderedPrism b k
            (iob V k (Finsupp.single v 1))) := by
  simp [integralOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    ios b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change ios b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change integralOrderedCone 0 (b 0 v)
    (iob V 0 (Finsupp.single v 1)) = Finsupp.single v 1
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
    iob V k (ios b (k + 1) c) =
      ios b k (iob V k c) := by
  induction k with
  | zero =>
      have h : (iob V 0).comp (ios b 1) =
          (ios b 0).comp (iob V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V 0
          (ios b 1 (Finsupp.single v 1)) =
            ios b 0
              (iob V 0 (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 1)).comp
          (ios b (k + 2)) =
          (ios b (k + 1)).comp
            (iob V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V (k + 1)
          (ios b (k + 2) (Finsupp.single v 1)) =
            ios b (k + 1)
              (iob V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_succ,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    iob V (k + 1) (integralOrderedPrism b (k + 1) c) +
      integralOrderedPrism b k (iob V k c) =
        c - ios b (k + 1) c := by
  induction k with
  | zero =>
      have h : (iob V 1).comp (integralOrderedPrism b 1) +
          (integralOrderedPrism b 0).comp (iob V 0) =
          LinearMap.id - ios b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V 1
            (integralOrderedPrism b 1 (Finsupp.single v 1)) +
          integralOrderedPrism b 0 (iob V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - ios b 1 (Finsupp.single v 1)
        rw [integralOrderedPrism_single_succ, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : iob V 0
            (Finsupp.single v 1 - ios b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, integralOrderedSubdivision_boundary, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [integralOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 2)).comp
          (integralOrderedPrism b (k + 2)) +
          (integralOrderedPrism b (k + 1)).comp (iob V (k + 1)) =
          LinearMap.id - ios b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V (k + 2)
            (integralOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          integralOrderedPrism b (k + 1)
            (iob V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - ios b (k + 2) (Finsupp.single v 1)
        have ht := ih (iob V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : iob V (k + 1)
            (Finsupp.single v 1 - ios b (k + 2) (Finsupp.single v 1) -
              integralOrderedPrism b (k + 1)
                (iob V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap k f (ios b k c) =
      ios bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (integralOrderedMap (k + 1) f).comp (ios b (k + 1)) =
          (ios bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 1) f
            (ios b (k + 1) (Finsupp.single v 1)) =
          ios bW (k + 1)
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
    ∀ v ∈ (ios b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (iob V k (Finsupp.single v 1)).support,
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
        (ios b k
          (iob V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (ios b k
          (iob V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


open scoped BigOperators

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

def integralSimplexVertices (n : Nat) : Fin (n + 1) → isp n :=
  fun i => stdSimplex.vertex (S := Real) i

def isb (d n : Nat)
    (v : Fin (n + 1) → isp d) : isp d := by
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
    (v : Fin (n + 1) → isp d) :
    C(isp n, isp d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem integralSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → isp d) :
    (isb d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → isp d) :
    isb d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → isp d) (x : isp n) :
    (integralSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → isp d) (i : Fin (n + 1)) :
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
    (v : Fin (n + 1) → isp d)
    (w : Fin (k + 1) → isp n) :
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
    (v : Fin (n + 1) → isp d)
    (w : Fin (k + 1) → isp n) :
    integralSimplexAffine v (isb n k w) =
      isb d k (fun i => integralSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → isp d) (i : Fin (n + 2)) :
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
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : isp d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (isb d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (isb d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (isb d n v).val (v j).val ≤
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
      Metric.closedBall (isb d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (isb d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : isp n) : dist (integralSimplexAffine v x)
      (integralSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : isp n) :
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
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → isp d)
    (hw : w ∈ (ios (isb d)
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
        (fun t : Fin (n + 1) → isp d =>
          Fin.cons (α := fun _ : Fin (n + 2) => isp d)
            (isb d (n + 1) v) t)
        (ios (isb d) (n + 1)
          (iob (isp d) (n + 1)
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
      let A : Set (isp d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → isp d)
          (hu : Set.range u ⊆ A) : isb d m u ∈ A := by
        change (isb d m u).val ∈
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
        integralOrderedSubdivision_support (isb d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (isb d (n + 1) v) (t j) ≤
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
    (r : Nat) (v : Fin (n + 1) → isp d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → isp d)
    (hw : w ∈ (((ios (isb d)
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
      let c := ((ios (isb d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • integralOrderedCone n
        (isb d n u)
        (ios (isb d) n
          (iob (isp d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (ios (isb d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def integralTupleRealization (d n : Nat) (s : C(isp d, X)) :
    integralOrderedChains (isp d) (n + 1) →ₗ[Int]
      (ic X).X n :=
  letI : MulAction Int ((ic X).X n) :=
    ((ic X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (ic X).X n) Int
    (fun v : Fin (n + 1) → isp d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (ic X).X n)
        (isg (s.comp (integralSimplexAffine v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(isp d, X))
    (v : Fin (n + 1) → isp d) (a : Int) :
    integralTupleRealization d n s (Finsupp.single v a) =
      a • isg (s.comp (integralSimplexAffine v)) (ULift.up 1) := by
  simp only [integralTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((ic X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(isp d, X))
    (c : integralOrderedChains (isp d) (n + 2)) :
    (ic X).d (n + 1) n (integralTupleRealization d (n + 1) s c) =
      integralTupleRealization d n s
        (iob (isp d) (n + 1) c) := by
  have h : ((ic X).d (n + 1) n).hom.comp
        (integralTupleRealization d (n + 1) s) =
      (integralTupleRealization d n s).comp
        (iob (isp d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (ic X).d (n + 1) n
        (integralTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      integralTupleRealization d n s
        (iob (isp d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (integralCoefficient.{u} ⟶ (ic X).X n) →+
        (ic X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (integralSimplexAffine v)))
    rw [map_sum] at hg
    change (ic X).d (n + 1) n
      (isg (s.comp (integralSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (ic X).X n => ((-1 : Int) ^ i.val) • x)
    change isg
        (s.comp ((integralSimplexAffine v).comp (integralSimplexFace n i)))
          (ULift.up 1) =
      isg (s.comp (integralSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → isp e) (s : C(isp e, X))
    (c : integralOrderedChains (isp d) (n + 1)) :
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
    apply congrArg (fun x : (ic X).X n => a • x)
    change isg
        (s.comp ((integralSimplexAffine v).comp (integralSimplexAffine w)))
          (ULift.up 1) =
      isg
        (s.comp (integralSimplexAffine ((integralSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(isp d, X)) (hs : IntegralSmallSimplex U s)
    (c : integralOrderedChains (isp d) (n + 1)) :
    integralTupleRealization d n s c ∈ integralSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → isp d) (a : Int) :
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

def integralBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    ic X ⟶ ic X := by
  classical
  let R (n : Nat) (s : C(isp n, X)) :=
    integralTupleRealization n n s
      (ios (isb n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let F (n : Nat) : (ic X).X n ⟶ (ic X).X n :=
    letI : MulAction Int ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (ic X).X n) Int
        (fun s : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (ic X).X n) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(isp n, X)) (a : ULift.{u} Int) :
      F n (isg s a) = a.down • R n s := by
    let : MulAction Int ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X n) Int
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (ic X).X n) (R n t)))
      (integralChainCoordinates X n (isg s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((ic X).X n).isModule a.down _
  have hface (n : Nat) (s : C(isp (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) n s
          (ios (isb (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → isp n) :
        integralSimplexAffine w (isb n k v) =
          isb (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (isb n)
        (isb (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(isp (n + 1), X)) :
      (ic X).d (n + 1) n
          (F (n + 1) (isg s (ULift.up 1))) =
        F n ((ic X).d (n + 1) n
          (isg s (ULift.up 1))) := by
    let ev : (integralCoefficient.{u} ⟶ (ic X).X n) →+
        (ic X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (ic X).d (n + 1) n
      (isg s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (isg (s.comp (integralSimplexFace n i)))) =
        R n (s.comp (integralSimplexFace n i)) := by
      change F n (isg (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (ic X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (isg s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (ic X).d (j + 1) j))))) =
    (CategoryStruct.comp (isg s ) ( ((CategoryStruct.comp ((ic X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (ic X).d (j + 1) j (F (j + 1) (isg s a)) =
    F j ((ic X).d (j + 1) j (isg s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (ic X).X j => a.down • c) (hunit j s)

def integralSubdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (ic X)) (integralBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(isp n, X)) :=
    integralTupleRealization n (n + 1) s
      (integralOrderedPrism (isb n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let T (n : Nat) : (ic X).X n ⟶ (ic X).X (n + 1) :=
    letI : MulAction Int ((ic X).X (n + 1)) :=
      ((ic X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (ic X).X (n + 1)) Int
        (fun s : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (ic X).X (n + 1)) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (ic X).X i ⟶ (ic X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (ic X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(isp n, X)) (a : ULift.{u} Int) :
      T n (isg s a) = a.down • R n s := by
    let : MulAction Int ((ic X).X (n + 1)) :=
      ((ic X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X (n + 1)) Int
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (ic X).X (n + 1)) (R n t)))
      (integralChainCoordinates X n (isg s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((ic X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(isp n, X)) :
      (integralBarycentricSubdivision X).f n (isg s (ULift.up 1)) =
        integralTupleRealization n n s
          (ios (isb n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1)) := by
    let Q (t : C(isp n, X)) :=
      integralTupleRealization n n t
        (ios (isb n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1))
    let : MulAction Int ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X n) Int
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (ic X).X n) (Q t)))
      (integralChainCoordinates X n (isg s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((ic X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(isp (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) (n + 1) s
          (integralOrderedPrism (isb (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → isp n) :
        integralSimplexAffine w (isb n k v) =
          isb (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (isb n)
        (isb (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(isp n, X)) :
      isg s (ULift.up 1) =
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
          (isg s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (isg s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change isg s (ULift.up 1) =
          0 + (ic X).d 1 0 (T 0 (isg s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f 0 (isg s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (integralCoefficient.{u} ⟶ (ic X).X n) →+
            (ic X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (ic X).d (n + 1) n
          (isg s (ULift.up 1)) = _ at hd
        have htd : T n ((ic X).d (n + 1) n
            (isg s (ULift.up 1))) =
          integralTupleRealization (n + 1) (n + 1) s
            (integralOrderedPrism (isb (n + 1)) (n + 1)
              (iob (isp (n + 1)) (n + 1)
                (Finsupp.single (integralSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (isg (s.comp (integralSimplexFace n i)))) =
              R n (s.comp (integralSimplexFace n i)) := by
            change T n
              (isg (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (ic X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (integralTupleRealization (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (isb (n + 1))
            (n + 1) (Finsupp.single (integralSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change isg s (ULift.up 1) =
          T n ((ic X).d (n + 1) n (isg s (ULift.up 1))) +
            (ic X).d (n + 2) (n + 1)
              (T (n + 1) (isg s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f (n + 1)
              (isg s (ULift.up 1))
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
    change (CategoryStruct.comp (isg s ) ( 𝟙 ((ic X).X n))) =
      (CategoryStruct.comp (isg s ) (
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change isg s a =
      (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
        (isg s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (ic X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    ic X ⟶ ic X :=
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (ic X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (ic X) :=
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
  have hc (r i : Nat) : 𝟙 ((ic X).X i) =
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
    (c : (ic X).X n) (hc : c ∈ integralSmallChains U n) :
    (integralBarycentricSubdivision X).f n c ∈ integralSmallChains U n := by
  have hle : integralSmallChains U n ≤
      (integralSmallChains U n).comap ((integralBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (integralBarycentricSubdivision X).f n
      (isg s.val (ULift.up 1)) ∈ integralSmallChains U n
    have hS : (integralBarycentricSubdivision X).f n
        (isg s.val (ULift.up 1)) =
      integralTupleRealization n n s.val
        (ios (isb n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1)) := by
      let Q (t : C(isp n, X)) :=
        integralTupleRealization n n t
          (ios (isb n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1))
      let : MulAction Int ((ic X).X n) :=
        ((ic X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (ic X).X n) Int
        (fun t : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (ic X).X n) (Q t)))
        (integralChainCoordinates X n (isg s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((ic X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (ic X).X i) (hc : c ∈ integralSmallChains U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ integralSmallChains U j := by
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (ic X).X n)
      (hc : c ∈ integralSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ integralSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (ic X).X a)
      (hc : c ∈ integralSmallChains U a) :
      (integralSubdivisionPrism X).hom a b c ∈ integralSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : integralSmallChains U a ≤ (integralSmallChains U (a + 1)).comap
          ((integralSubdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralSubdivisionPrism X).hom a (a + 1)
          (isg s.val (ULift.up 1)) ∈ integralSmallChains U (a + 1)
        have hgen : (integralSubdivisionPrism X).hom a (a + 1)
            (isg s.val (ULift.up 1)) =
          integralTupleRealization a (a + 1) s.val
            (integralOrderedPrism (isb a) (a + 1)
              (Finsupp.single (integralSimplexVertices a) 1)) := by
          let Q (t : C(isp a, X)) :=
            integralTupleRealization a (a + 1) t
              (integralOrderedPrism (isb a) (a + 1)
                (Finsupp.single (integralSimplexVertices a) 1))
          let : MulAction Int ((ic X).X (a + 1)) :=
            ((ic X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [integralSubdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (ic X).X (a + 1)) Int
            (fun t : C(isp a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (ic X).X (a + 1)) (Q t)))
            (integralChainCoordinates X a (isg s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((ic X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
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
    (n : Nat) (c : (ic X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ integralSmallChains U n := by
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hS (m : Nat) (s : C(isp m, X)) :
      (integralBarycentricSubdivision X).f m (isg s (ULift.up 1)) =
        integralTupleRealization m m s
          (ios (isb m) (m + 1)
            (Finsupp.single (integralSimplexVertices m) 1)) := by
    let Q (t : C(isp m, X)) :=
      integralTupleRealization m m t
        (ios (isb m) (m + 1)
          (Finsupp.single (integralSimplexVertices m) 1))
    let : MulAction Int ((ic X).X m) :=
      ((ic X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X m) Int
      (fun t : C(isp m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (ic X).X m) (Q t)))
      (integralChainCoordinates X m (isg s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((ic X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(isp d, X))
      (b : integralOrderedChains (isp d) (m + 1)) :
      (integralBarycentricSubdivision X).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          (ios (isb d) (m + 1) b) := by
    have he : ((integralBarycentricSubdivision X).f m).hom.comp
          (integralTupleRealization d m s) =
        (integralTupleRealization d m s).comp
          (ios (isb d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (integralBarycentricSubdivision X).f m
          (integralTupleRealization d m s (Finsupp.single w 1)) =
        integralTupleRealization d m s
          (ios (isb d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → isp m) :
          integralSimplexAffine w (isb m k v) =
            isb d k (integralSimplexAffine w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : integralSimplexAffine w ∘ integralSimplexVertices m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (isb m)
          (isb d) (integralSimplexAffine w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(isp d, X))
      (b : integralOrderedChains (isp d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          ((ios (isb d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (integralBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (ic X).X m)
      (hb : b ∈ integralSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ integralSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(isp n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (isg s (ULift.up 1)) ∈ integralSmallChains U n := by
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
        change isg s (ULift.up 1) ∈ integralSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (isp (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (ios (isb (m + 1))
          (m + 2) ^ r) (Finsupp.single (integralSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (integralSimplexVertices (m + 1) i)
              (integralSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (integralSimplexVertices (m + 1) i).property
            (integralSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → isp (m + 1)) (hw : w ∈ b.support) :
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
              isg s (ULift.up 1) := by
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
  change (CategoryTheory.End.asHom (S ^ k)).f n (isg s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


open CategoryTheory Limits

universe u v

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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
    (c : (ic X).X n)
    (hc : (ic X).d n (n - 1) c = 0)
    (hsmall : c ∈ integralSmallChains U n)
    (b : (ic X).X (n + 1))
    (hb : (ic X).d (n + 1) n b = c) :
    ∃ b' : (ic X).X (n + 1),
      b' ∈ integralSmallChains U (n + 1) ∧
      (ic X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := ic X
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
  let K := ic X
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


open CategoryTheory Limits

universe u v

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (ic A).X n)
    (hc : c ∈ integralSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (integralSubspaceChains A).f n c ∈ integralSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : integralSmallChains V n ≤
      (integralSmallChains U n).comap ((integralSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (integralSingularGenerator_map s.val v)
    change (integralSubspaceChains A).f n (isg s.val (ULift.up 1)) =
      isg (v.comp s.val) (ULift.up 1) at he
    change (integralSubspaceChains A).f n (isg s.val (ULift.up 1))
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


open CategoryTheory Limits

universe u

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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
  have hqval (m : Nat) (b : (ic B).X m) :
      j.f m (q.f m b) = (integralSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (integralSmallChainComplex UA).X m) :
      j.f m (g.f m a') = (integralSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (integralSmallChainComplex U).X m) :
      ∃ (b : (ic B).X m) (c : (integralSmallChainComplex UA).X m),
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
  have hinter (m : Nat) (b : (ic B).X m)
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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralExcision

noncomputable section FzIntegralCoverHomology

/-!
Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


open CategoryTheory Limits

universe u

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-!
Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


open CategoryTheory
open scoped ContinuousMap

universe u

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzIntegralHomologyEquiv

noncomputable section FzSphereOpenCover

/-!
Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end FzSphereOpenCover

noncomputable section FzIntegralSphereHomology

/-!
Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

noncomputable section

open Set Metric TopologicalSpace ContinuousMap Topology
open scoped unitInterval

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Disk (n : ℕ) := closedBall (0 : E n) 1
abbrev OpenDisk (n : ℕ) := ball (0 : E n) 1
abbrev Sphere (n : ℕ) := sphere (0 : E n) 1

abbrev Idx (X : Type) [TopologicalSpace X] :=
  Σ n : {n : ℕ // 3 ≤ n}, C(Sphere n.1, X)

abbrev Raw (X : Type) [TopologicalSpace X] :=
  X ⊕ (Σ i : Idx X, Disk i.1.1)

inductive Step (X : Type) [TopologicalSpace X] : Type
  | base (x : X)
  | cell (i : Idx X) (y : OpenDisk i.1.1)

def piStep {X : Type} [TopologicalSpace X] : Raw X → Step X
  | Sum.inl x => Step.base x
  | Sum.inr ⟨i, x⟩ =>
      if h : ‖x.1‖ < 1 then
        Step.cell i ⟨x.1, mem_ball_zero_iff.mpr h⟩
      else
        have hle : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        Step.base (i.2 ⟨x.1, mem_sphere_zero_iff_norm.mpr (le_antisymm hle (not_lt.mp h))⟩)

lemma piStep_inl {X : Type} [TopologicalSpace X] (x : X) :
    piStep (Sum.inl x) = Step.base x := rfl

lemma piStep_inr_lt {X : Type} [TopologicalSpace X] (i : Idx X) (x : Disk i.1.1) (h : ‖x.1‖ < 1) :
    piStep (Sum.inr ⟨i, x⟩) = Step.cell i ⟨x.1, mem_ball_zero_iff.mpr h⟩ :=
  dif_pos h

lemma piStep_inr_ge {X : Type} [TopologicalSpace X] (i : Idx X) (x : Disk i.1.1) (h : ¬ ‖x.1‖ < 1) :
    piStep (Sum.inr ⟨i, x⟩) = Step.base (i.2 ⟨x.1, mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp h))⟩) :=
  dif_neg h

instance instTopologicalSpaceStep (X : Type) [TopologicalSpace X] :
    TopologicalSpace (Step X) :=
  TopologicalSpace.coinduced piStep inferInstance

lemma piStep_surjective {X : Type} [TopologicalSpace X] : Function.Surjective (@piStep X _) := by
  rintro (x | ⟨i, y⟩)
  · exact ⟨Sum.inl x, rfl⟩
  · refine ⟨Sum.inr ⟨i, ⟨y.1, ball_subset_closedBall y.2⟩⟩, ?_⟩
    exact piStep_inr_lt i ⟨y.1, ball_subset_closedBall y.2⟩ (mem_ball_zero_iff.mp y.2)

lemma isQuotientMap_piStep {X : Type} [TopologicalSpace X] : IsQuotientMap (@piStep X _) :=
  ⟨⟨rfl⟩, piStep_surjective⟩

lemma continuous_piStep {X : Type} [TopologicalSpace X] : Continuous (@piStep X _) :=
  continuous_coinduced_rng

def incStep {X : Type} [TopologicalSpace X] : C(X, Step X) :=
  ⟨Step.base, continuous_piStep.comp continuous_inl⟩

def cellMap {X : Type} [TopologicalSpace X] (i : Idx X) : C(Disk i.1.1, Step X) :=
  ⟨fun x => piStep (Sum.inr ⟨i, x⟩),
    continuous_piStep.comp (continuous_inr.comp continuous_sigmaMk)⟩

def cellOpen {X : Type} [TopologicalSpace X] (i : Idx X) : C(OpenDisk i.1.1, Step X) :=
  ⟨fun y => Step.cell i y, by
    have heq : (fun y : OpenDisk i.1.1 => Step.cell i y) =
        fun y => cellMap i ⟨y.1, ball_subset_closedBall y.2⟩ := by
      funext y
      exact (piStep_inr_lt i ⟨y.1, ball_subset_closedBall y.2⟩ (mem_ball_zero_iff.mp y.2)).symm
    rw [heq]
    exact (cellMap i).continuous.comp (continuous_subtype_val.subtype_mk _)⟩

def Center {X : Type} [TopologicalSpace X] (i : Idx X) : Step X :=
  Step.cell i ⟨0, mem_ball_self zero_lt_one⟩

lemma base_ne_center {X : Type} [TopologicalSpace X] (x : X) (i : Idx X) :
    Step.base x ≠ Center i := by
  intro h; cases h

lemma cell_eq_center_iff {X : Type} [TopologicalSpace X] {i j : Idx X} {y : OpenDisk i.1.1} :
    Step.cell i y = Center j ↔ i = j ∧ y.1 = 0 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, hy⟩
    exact congrArg (Step.cell i) (Subtype.ext hy)

lemma isOpen_iff_step {X : Type} [TopologicalSpace X] (S : Set (Step X)) :
    IsOpen S ↔ IsOpen (incStep ⁻¹' S) ∧ ∀ i : Idx X, IsOpen ((cellMap i) ⁻¹' S) := by
  change IsOpen (piStep ⁻¹' S) ↔ _
  rw [isOpen_sum_iff, isOpen_sigma_iff]
  rfl

lemma isClosed_iff_step {X : Type} [TopologicalSpace X] (F : Set (Step X)) :
    IsClosed F ↔ IsClosed (incStep ⁻¹' F) ∧ ∀ i : Idx X, IsClosed ((cellMap i) ⁻¹' F) := by
  rw [← isOpen_compl_iff, isOpen_iff_step]
  simp only [preimage_compl, isOpen_compl_iff]

lemma isClosedEmbedding_incStep {X : Type} [TopologicalSpace X] :
    IsClosedEmbedding (@incStep X _) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap incStep.continuous
    (fun _ _ h => Step.base.inj h) ?_
  intro F hF
  rw [isClosed_iff_step]
  refine ⟨?_, fun i => ?_⟩
  · have hpre : incStep ⁻¹' (incStep '' F) = F := by
      ext x
      constructor
      · rintro ⟨y, hyF, hy⟩; exact (Step.base.inj hy) ▸ hyF
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [hpre]; exact hF
  · let j : Sphere i.1.1 → Disk i.1.1 := fun u => ⟨u.1, sphere_subset_closedBall u.2⟩
    have hj : IsClosedEmbedding j := by
      refine IsClosedEmbedding.of_continuous_injective_isClosedMap
        (continuous_subtype_val.subtype_mk _)
        (fun a b h => Subtype.ext (congrArg (fun z : Disk i.1.1 => z.1) h)) ?_
      intro K hK
      have hK' : IsClosed ((Subtype.val : Sphere i.1.1 → E i.1.1) '' K) :=
        isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap K hK
      have heq : j '' K = (Subtype.val : Disk i.1.1 → E i.1.1) ⁻¹'
          ((Subtype.val : Sphere i.1.1 → E i.1.1) '' K) := by
        ext x
        simp [j, Subtype.ext_iff]
      rw [heq]
      exact hK'.preimage continuous_subtype_val
    have hpre : (cellMap i) ⁻¹' (incStep '' F) = j '' (i.2 ⁻¹' F) := by
      ext x
      simp only [mem_preimage, mem_image, cellMap, ContinuousMap.coe_mk, incStep]
      constructor
      · intro hx
        by_cases hlt : ‖x.1‖ < 1
        · rw [piStep_inr_lt i x hlt] at hx
          rcases hx with ⟨y, _, h⟩; cases h
        · rw [piStep_inr_ge i x hlt] at hx
          rcases hx with ⟨y, hyF, hy⟩
          have hy' : y = i.2 ⟨x.1, _⟩ := Step.base.inj hy
          have hx1 : ‖x.1‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hlt)
          refine ⟨⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩, ?_, Subtype.ext rfl⟩
          rw [← hy']
          exact hyF
      · rintro ⟨u, huF, rfl⟩
        have h1 : ¬ ‖u.1‖ < 1 := by simp [mem_sphere_zero_iff_norm.mp u.2]
        rw [piStep_inr_ge i (j u) h1]
        exact ⟨i.2 u, huF, rfl⟩
    rw [hpre]
    exact hj.isClosedMap _ (hF.preimage i.2.continuous)

lemma isOpenEmbedding_cellOpen {X : Type} [TopologicalSpace X] (i : Idx X) :
    IsOpenEmbedding (cellOpen i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (cellOpen i).continuous ?_ ?_
  · intro a b h; cases h; rfl
  · intro U hU
    rw [isOpen_iff_step]
    refine ⟨?_, fun j => ?_⟩
    · have hempty : incStep ⁻¹' (cellOpen i '' U) = ∅ := by
        ext x; simp only [mem_preimage, mem_image, incStep, cellOpen, ContinuousMap.coe_mk,
          mem_empty_iff_false, iff_false]
        rintro ⟨y, _, h⟩; cases h
      rw [hempty]; exact isOpen_empty
    · by_cases hji : j = i
      · subst hji
        let k : OpenDisk j.1.1 → Disk j.1.1 := fun y => ⟨y.1, ball_subset_closedBall y.2⟩
        have hk : IsOpenEmbedding k := by
          refine IsOpenEmbedding.of_continuous_injective_isOpenMap
            (continuous_subtype_val.subtype_mk _)
            (fun a b h => Subtype.ext (congrArg (fun z : Disk j.1.1 => z.1) h)) ?_
          intro W hW
          obtain ⟨V, hVopen, hVW⟩ := isOpen_induced_iff.mp hW
          have heq : k '' W = (Subtype.val : Disk j.1.1 → E j.1.1) ⁻¹' (V ∩ ball 0 1) := by
            ext x
            constructor
            · rintro ⟨y, hyW, rfl⟩
              have hyV : y.1 ∈ V := by
                have : y ∈ (Subtype.val : OpenDisk j.1.1 → E j.1.1) ⁻¹' V := hVW ▸ hyW
                exact this
              exact ⟨hyV, y.2⟩
            · rintro ⟨hxV, hxB⟩
              refine ⟨⟨x.1, hxB⟩, ?_, Subtype.ext rfl⟩
              rw [← hVW]
              exact hxV
          rw [heq]
          exact (hVopen.inter isOpen_ball).preimage continuous_subtype_val
        have hpre : (cellMap j) ⁻¹' (cellOpen j '' U) = k '' U := by
          ext x
          simp only [mem_preimage, mem_image, cellMap, ContinuousMap.coe_mk, cellOpen]
          constructor
          · intro hx
            by_cases hlt : ‖x.1‖ < 1
            · rw [piStep_inr_lt j x hlt] at hx
              rcases hx with ⟨y, hyU, hy⟩
              cases hy
              exact ⟨⟨x.1, mem_ball_zero_iff.mpr hlt⟩, hyU, Subtype.ext rfl⟩
            · rw [piStep_inr_ge j x hlt] at hx
              rcases hx with ⟨y, _, h⟩; cases h
          · rintro ⟨y, hyU, rfl⟩
            have hy : ‖y.1‖ < 1 := mem_ball_zero_iff.mp y.2
            rw [piStep_inr_lt j (k y) hy]
            exact ⟨y, hyU, rfl⟩
        rw [hpre]
        exact hk.isOpenMap _ hU
      · have hempty : (cellMap j) ⁻¹' (cellOpen i '' U) = ∅ := by
          ext x
          simp only [mem_preimage, mem_image, cellMap, ContinuousMap.coe_mk, cellOpen,
            mem_empty_iff_false, iff_false]
          by_cases hlt : ‖x.1‖ < 1
          · rw [piStep_inr_lt j x hlt]
            rintro ⟨y, _, h⟩; cases h; exact hji rfl
          · rw [piStep_inr_ge j x hlt]
            rintro ⟨y, _, h⟩; cases h
        rw [hempty]; exact isOpen_empty

instance instT1SpaceStep (X : Type) [TopologicalSpace X] [T1Space X] : T1Space (Step X) := by
  refine ⟨fun p => ?_⟩
  rcases p with x | ⟨i, y⟩
  · have h : ({Step.base x} : Set (Step X)) = incStep '' {x} :=
      (Set.image_singleton (f := incStep) (a := x)).symm
    rw [h]
    exact isClosedEmbedding_incStep.isClosedMap _ isClosed_singleton
  · rw [isClosed_iff_step]
    refine ⟨?_, fun j => ?_⟩
    · have hempty : incStep ⁻¹' {Step.cell i y} = ∅ := by
        ext a; simp only [mem_preimage, mem_singleton_iff, incStep, mem_empty_iff_false, iff_false]
        intro h; cases h
      rw [hempty]; exact isClosed_empty
    · by_cases hji : j = i
      · subst hji
        have hpre : (cellMap j) ⁻¹' {Step.cell j y} =
            {⟨y.1, ball_subset_closedBall y.2⟩} := by
          ext x
          change piStep (Sum.inr ⟨j, x⟩) = Step.cell j y ↔ x = ⟨y.1, ball_subset_closedBall y.2⟩
          by_cases hlt : ‖x.1‖ < 1
          · rw [piStep_inr_lt j x hlt]
            constructor
            · intro h; cases h; exact Subtype.ext rfl
            · intro h; exact congrArg (Step.cell j) (Subtype.ext (congrArg (fun z : Disk j.1.1 => z.1) h))
          · rw [piStep_inr_ge j x hlt]
            constructor
            · intro h; cases h
            · intro h
              have hxy : x.1 = y.1 := congrArg (fun z : Disk j.1.1 => z.1) h
              exact False.elim (hlt (hxy ▸ mem_ball_zero_iff.mp y.2))
        rw [hpre]
        exact isClosed_singleton
      · have hempty : (cellMap j) ⁻¹' {Step.cell i y} = ∅ := by
          ext x
          change piStep (Sum.inr ⟨j, x⟩) = Step.cell i y ↔ False
          by_cases hlt : ‖x.1‖ < 1
          · rw [piStep_inr_lt j x hlt]
            exact ⟨fun h => by cases h; exact hji rfl, False.elim⟩
          · rw [piStep_inr_ge j x hlt]
            exact ⟨fun h => (by cases h), False.elim⟩
        rw [hempty]; exact isClosed_empty

/-! Cone quotient and universal extension property -/

def coneQuotient (n : ℕ) : C(I × Sphere n, Disk n) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2),
      mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
    linarith [p.1.2.1]⟩
  continuous_toFun :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

lemma coneQuotient_surjective (n : ℕ) : Function.Surjective (coneQuotient n) := by
  intro x
  by_cases hx : x.1 = 0
  · obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : E n)) (r := 1) |>.mpr zero_le_one
    refine ⟨(1, ⟨u, hu⟩), Subtype.ext ?_⟩
    simp [coneQuotient, hx]
  · have hpos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
    have hle : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    let t : I := ⟨1 - ‖x.1‖, by constructor <;> linarith⟩
    let u : Sphere n := ⟨‖x.1‖⁻¹ • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩
    refine ⟨(t, u), Subtype.ext ?_⟩
    simp only [coneQuotient, ContinuousMap.coe_mk, t, u]
    have hsub : 1 - (1 - ‖x.1‖) = ‖x.1‖ := by ring
    rw [hsub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

lemma isQuotientMap_coneQuotient (n : ℕ) : IsQuotientMap (coneQuotient n) := by
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact (coneQuotient n).continuous.isClosedMap.isQuotientMap (coneQuotient n).continuous
    (coneQuotient_surjective n)

lemma extend_disk_of_nullhomotopic {n : ℕ} {K : Type} [TopologicalSpace K]
    (g : C(Sphere n, K)) (k : K) (hH : g.Homotopic (.const _ k)) :
    ∃ G : C(Disk n, K), ∀ u : Sphere n, G ⟨u.1, sphere_subset_closedBall u.2⟩ = g u := by
  obtain ⟨H⟩ := hH
  have hcompat : ∀ p₁ p₂ : I × Sphere n, coneQuotient n p₁ = coneQuotient n p₂ → H p₁ = H p₂ := by
    intro p₁ p₂ heq
    have hval : (1 - (p₁.1 : ℝ)) • p₁.2.1 = (1 - (p₂.1 : ℝ)) • p₂.2.1 := congrArg Subtype.val heq
    have hnorm := congrArg norm hval
    simp only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p₁.1.2.2),
      Real.norm_of_nonneg (sub_nonneg.mpr p₂.1.2.2),
      mem_sphere_zero_iff_norm.mp p₁.2.2, mem_sphere_zero_iff_norm.mp p₂.2.2, mul_one] at hnorm
    have ht : p₁.1 = p₂.1 := Subtype.ext (by linarith)
    by_cases h1 : (p₁.1 : ℝ) = 1
    · have hp1 : p₁.1 = 1 := Subtype.ext h1
      have hp2 : p₂.1 = 1 := ht ▸ hp1
      rw [show p₁ = (1, p₁.2) from Prod.ext hp1 rfl, show p₂ = (1, p₂.2) from Prod.ext hp2 rfl]
      exact (H.map_one_left p₁.2).trans (H.map_one_left p₂.2).symm
    · have hpos : 1 - (p₁.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hu : p₁.2 = p₂.2 := by
        apply Subtype.ext
        rw [← ht] at hval
        exact smul_right_injective (E n) hpos hval
      rw [Prod.ext ht hu]
  let Gfun : Disk n → K := fun x => H (coneQuotient_surjective n x).choose
  have hGcomp : Gfun ∘ coneQuotient n = H := by
    funext p
    exact hcompat _ p (coneQuotient_surjective n (coneQuotient n p)).choose_spec
  have hGcont : Continuous Gfun :=
    (isQuotientMap_coneQuotient n).continuous_iff.mpr (hGcomp.symm ▸ H.continuous)
  refine ⟨⟨Gfun, hGcont⟩, fun u => ?_⟩
  have hq : coneQuotient n (0, u) = ⟨u.1, sphere_subset_closedBall u.2⟩ := by
    apply Subtype.ext
    simp [coneQuotient]
  rw [← hq]
  have := congrFun hGcomp (0, u)
  simpa [Function.comp] using this.trans (H.map_zero_left u)

lemma extend_step {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    (hK : ∀ n ≥ 3, ∀ g : C(Sphere n, K), ∃ k, g.Homotopic (.const _ k))
    (f : C(X, K)) :
    ∃ f' : C(Step X, K), f'.comp incStep = f := by
  have hG : ∀ i : Idx X, ∃ G : C(Disk i.1.1, K),
      ∀ u : Sphere i.1.1, G ⟨u.1, sphere_subset_closedBall u.2⟩ = f (i.2 u) := by
    intro i
    obtain ⟨k, hk⟩ := hK i.1.1 i.1.2 (f.comp i.2)
    exact extend_disk_of_nullhomotopic (f.comp i.2) k hk
  let G (i : Idx X) : C(Disk i.1.1, K) := (hG i).choose
  have hG_bd (i : Idx X) (u : Sphere i.1.1) :
      G i ⟨u.1, sphere_subset_closedBall u.2⟩ = f (i.2 u) := (hG i).choose_spec u
  let f'fun : Step X → K
    | Step.base x => f x
    | Step.cell i y => G i ⟨y.1, ball_subset_closedBall y.2⟩
  have hf'cont : Continuous f'fun := by
    rw [isQuotientMap_piStep.continuous_iff]
    refine continuous_sum_dom.mpr ⟨f.continuous, continuous_sigma fun i => ?_⟩
    have heq : (fun x : Disk i.1.1 => f'fun (piStep (Sum.inr ⟨i, x⟩))) = G i := by
      funext x
      by_cases hlt : ‖x.1‖ < 1
      · rw [piStep_inr_lt i x hlt]
      · have hx1 : ‖x.1‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hlt)
        rw [piStep_inr_ge i x hlt]
        exact (hG_bd i ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩).symm
    change Continuous (fun x : Disk i.1.1 => f'fun (piStep (Sum.inr ⟨i, x⟩)))
    rw [heq]
    exact (G i).continuous
  refine ⟨⟨f'fun, hf'cont⟩, ?_⟩
  ext x
  rfl

lemma sphere_nullhomotopic_in_step {X : Type} [TopologicalSpace X]
    {n : ℕ} (hn : 3 ≤ n) (g : C(Sphere n, X)) :
    ∃ p : Step X, (incStep.comp g).Homotopic (.const _ p) := by
  let i : Idx X := ⟨⟨n, hn⟩, g⟩
  refine ⟨Center i, ⟨{
    toFun := fun p => cellMap i (coneQuotient n p)
    continuous_toFun := (cellMap i).continuous.comp (coneQuotient n).continuous
    map_zero_left := fun u => by
      have h1 : ¬ ‖(coneQuotient n (0, u)).1‖ < 1 := by
        simp [coneQuotient, mem_sphere_zero_iff_norm.mp u.2]
      change piStep (Sum.inr ⟨i, coneQuotient n (0, u)⟩) = Step.base (g u)
      rw [piStep_inr_ge i (coneQuotient n (0, u)) h1]
      exact congrArg Step.base (congrArg g (Subtype.ext (by simp [coneQuotient])))
    map_one_left := fun u => by
      have h0 : ‖(coneQuotient n (1, u)).1‖ < 1 := by simp [coneQuotient]
      change piStep (Sum.inr ⟨i, coneQuotient n (1, u)⟩) = Center i
      rw [piStep_inr_lt i (coneQuotient n (1, u)) h0]
      exact cell_eq_center_iff.mpr ⟨rfl, by simp [coneQuotient]⟩ }⟩⟩

/-! Open cover `StepU` and `StepV`, Whitehead lemma, and deformation retraction -/

def StepU (X : Type) [TopologicalSpace X] : Set (Step X) :=
  {p | ∀ i : Idx X, p ≠ Center i}

def StepVi {X : Type} [TopologicalSpace X] (i : Idx X) : Set (Step X) :=
  cellOpen i '' {y : OpenDisk i.1.1 | ‖y.1‖ < (3 / 4 : ℝ)}

def StepV (X : Type) [TopologicalSpace X] : Set (Step X) :=
  ⋃ i : Idx X, StepVi i

lemma isOpen_StepU (X : Type) [TopologicalSpace X] : IsOpen (StepU X) := by
  rw [isOpen_iff_step]
  refine ⟨?_, fun i => ?_⟩
  · have : incStep ⁻¹' StepU X = Set.univ := by
      ext x; simp only [mem_preimage, StepU, mem_univ, iff_true]
      exact fun i => base_ne_center x i
    rw [this]; exact isOpen_univ
  · have : (cellMap i) ⁻¹' StepU X = {x : Disk i.1.1 | x.1 ≠ 0} := by
      ext x
      change (∀ j : Idx X, piStep (Sum.inr ⟨i, x⟩) ≠ Center j) ↔ x.1 ≠ 0
      by_cases hlt : ‖x.1‖ < 1
      · rw [piStep_inr_lt i x hlt]
        simp only [ne_eq, cell_eq_center_iff]
        exact ⟨fun h hx0 => h i ⟨rfl, hx0⟩, fun hx0 j hj => hx0 hj.2⟩
      · rw [piStep_inr_ge i x hlt]
        refine ⟨fun _ hx0 => hlt (by simp [hx0]), fun _ j => base_ne_center _ j⟩
    rw [this]
    exact isOpen_ne.preimage continuous_subtype_val

lemma isOpen_StepVi {X : Type} [TopologicalSpace X] (i : Idx X) : IsOpen (StepVi i) :=
  (isOpenEmbedding_cellOpen i).isOpenMap _
    (isOpen_lt continuous_subtype_val.norm continuous_const)

lemma isOpen_StepV (X : Type) [TopologicalSpace X] : IsOpen (StepV X) :=
  isOpen_iUnion isOpen_StepVi

lemma stepU_union_stepV (X : Type) [TopologicalSpace X] : StepU X ∪ StepV X = Set.univ := by
  ext p
  simp only [mem_union, mem_univ, iff_true]
  by_cases hp : p ∈ StepU X
  · exact Or.inl hp
  · right
    have hp' : ∃ i : Idx X, p = Center i := by
      by_contra h
      push Not at h
      exact hp h
    obtain ⟨i, rfl⟩ := hp'
    exact mem_iUnion.mpr ⟨i, ⟨0, mem_ball_self zero_lt_one⟩, by norm_num, rfl⟩

lemma pairwise_disjoint_StepVi (X : Type) [TopologicalSpace X] :
    Pairwise (fun i j : Idx X => Disjoint (StepVi i) (StepVi j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro p ⟨a, _, rfl⟩ ⟨b, _, hb⟩
  cases hb
  exact hij rfl

lemma isQuotientMap_id_prod_of_locallyCompact {T A B : Type*}
    [TopologicalSpace T] [LocallyCompactSpace T] [TopologicalSpace A] [TopologicalSpace B]
    {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map (id : T → T) q) := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun W => ?_⟩,
    Function.Surjective.prodMap Function.surjective_id hq.surjective⟩
  change IsOpen W ↔ IsOpen (Prod.map id q ⁻¹' W)
  constructor
  · intro hW
    exact hW.preimage (continuous_id.prodMap hq.continuous)
  · intro hW
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨t₀, b₀⟩ htb
    obtain ⟨a₀, rfl⟩ := hq.surjective b₀
    have hmem : (t₀, a₀) ∈ Prod.map id q ⁻¹' W := htb
    obtain ⟨u, v, hu, hv, ht₀u, ha₀v, huv⟩ := isOpen_prod_iff.mp hW t₀ a₀ hmem
    obtain ⟨K, hKnhds, hKu, hKcomp⟩ :=
      LocallyCompactSpace.local_compact_nhds t₀ u (hu.mem_nhds ht₀u)
    let O : Set B := {b | ∀ t ∈ K, (t, b) ∈ W}
    have hOopen : IsOpen O := by
      rw [← hq.isOpen_preimage]
      rw [isOpen_iff_forall_mem_open]
      intro a ha
      have hKa : K ×ˢ ({a} : Set A) ⊆ Prod.map id q ⁻¹' W := by
        rintro ⟨t, a'⟩ ⟨htK, rfl⟩
        exact ha t htK
      obtain ⟨U', V', _, hV'open, hKU', haV', hUV'⟩ :=
        generalized_tube_lemma hKcomp isCompact_singleton hW hKa
      refine ⟨V', fun a' ha' t htK => ?_, hV'open, haV' rfl⟩
      exact hUV' (show (t, a') ∈ U' ×ˢ V' from ⟨hKU' htK, ha'⟩)
    refine ⟨interior K ×ˢ O, ?_, isOpen_interior.prod hOopen,
      ⟨mem_interior_iff_mem_nhds.mpr hKnhds, fun t htK => ?_⟩⟩
    · rintro ⟨t, b⟩ ⟨ht, hb⟩
      exact hb t (interior_subset ht)
    · exact huv (show (t, a₀) ∈ u ×ˢ v from ⟨hKu htK, ha₀v⟩)

def incStepU (X : Type) [TopologicalSpace X] : C(X, StepU X) :=
  ⟨fun x => ⟨Step.base x, fun i => base_ne_center x i⟩,
    incStep.continuous.subtype_mk _⟩

def retStepUFun {X : Type} [TopologicalSpace X] (p : StepU X) : X :=
  match hp : p.1 with
  | Step.base x => x
  | Step.cell i y =>
      have hy0 : y.1 ≠ 0 := fun h => p.2 i (hp.trans (cell_eq_center_iff.mpr ⟨rfl, h⟩))
      i.2 ⟨‖y.1‖⁻¹ • y.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩

lemma retStepUFun_base {X : Type} [TopologicalSpace X] (x : X) (h : Step.base x ∈ StepU X) :
    retStepUFun ⟨Step.base x, h⟩ = x := rfl

lemma retStepUFun_cell {X : Type} [TopologicalSpace X] (i : Idx X) (y : OpenDisk i.1.1)
    (h : Step.cell i y ∈ StepU X) :
    retStepUFun ⟨Step.cell i y, h⟩ = i.2 ⟨‖y.1‖⁻¹ • y.1, by
      have hy0 : y.1 ≠ 0 := fun h0 => h i (cell_eq_center_iff.mpr ⟨rfl, h0⟩)
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩ := rfl

private lemma rawCellPuncturedMem {X : Type} [TopologicalSpace X] (i : Idx X)
    (y : {y : Disk i.1.1 | y.1 ≠ 0}) :
    (Sum.inr ⟨i, y.1⟩ : Raw X) ∈ piStep ⁻¹' StepU X := by
  intro j
  by_cases hlt : ‖y.1.1‖ < 1
  · rw [piStep_inr_lt i y.1 hlt, ne_eq, cell_eq_center_iff]
    exact fun h => y.2 h.2
  · rw [piStep_inr_ge i y.1 hlt]
    exact base_ne_center _ j

private lemma isOpenEmbedding_rawCellPunctured {X : Type} [TopologicalSpace X] (i : Idx X) :
    IsOpenEmbedding (fun y : {y : Disk i.1.1 | y.1 ≠ 0} =>
      (⟨Sum.inr ⟨i, y.1⟩, rawCellPuncturedMem i y⟩ : (piStep ⁻¹' StepU X : Set (Raw X)))) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · have hsig : Continuous (Sigma.mk (α := Idx X) (β := fun j => (Disk j.1.1 : Type)) i) :=
      continuous_sigmaMk
    exact (continuous_inr.comp (hsig.comp continuous_subtype_val)).subtype_mk _
  · intro a b h
    have h1 : (⟨i, a.1⟩ : Σ j : Idx X, Disk j.1.1) = ⟨i, b.1⟩ :=
      Sum.inr.inj (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
  · intro W hW
    obtain ⟨V, hVopen, hVW⟩ := isOpen_induced_iff.mp hW
    let mkI : (Disk i.1.1 : Type) → Σ j : Idx X, (Disk j.1.1 : Type) := fun x => ⟨i, x⟩
    let S : Set (Σ j : Idx X, (Disk j.1.1 : Type)) :=
      mkI '' (V ∩ {y : Disk i.1.1 | y.1 ≠ 0})
    have hSopen : IsOpen S := by
      rw [isOpen_sigma_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        have hpre : (Sigma.mk (α := Idx X) (β := fun k => (Disk k.1.1 : Type)) j) ⁻¹' S =
            V ∩ {y : Disk j.1.1 | y.1 ≠ 0} := by
          ext x
          constructor
          · rintro ⟨y, hy, heq⟩
            have hyx : y = x := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            exact hyx ▸ hy
          · intro hx; exact ⟨x, hx, rfl⟩
        rw [hpre]
        exact hVopen.inter (isOpen_ne.preimage continuous_subtype_val)
      · have hempty : (Sigma.mk (α := Idx X) (β := fun k => (Disk k.1.1 : Type)) j) ⁻¹' S = ∅ := by
          ext x
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨y, _, heq⟩
          exact hji (congrArg Sigma.fst heq).symm
        rw [hempty]; exact isOpen_empty
    have hV' : IsOpen (Sum.inr '' S : Set (Raw X)) := by
      rw [isOpen_sum_iff]
      refine ⟨?_, ?_⟩
      · have : (Sum.inl ⁻¹' (Sum.inr '' S : Set (Raw X))) = ∅ := by ext x; simp
        rw [this]; exact isOpen_empty
      · have : (Sum.inr ⁻¹' (Sum.inr '' S : Set (Raw X))) = S := by ext x; simp
        rw [this]; exact hSopen
    have heq : (fun y : {y : Disk i.1.1 | y.1 ≠ 0} =>
        (⟨Sum.inr ⟨i, y.1⟩, rawCellPuncturedMem i y⟩ : (piStep ⁻¹' StepU X : Set (Raw X)))) '' W =
        Subtype.val ⁻¹' (Sum.inr '' S) := by
      ext w
      constructor
      · rintro ⟨y, hyW, rfl⟩
        exact ⟨⟨i, y.1⟩, ⟨y.1, ⟨by rw [← hVW] at hyW; exact hyW, y.2⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨j, y⟩, ⟨y', ⟨hy'V, hy'0⟩, hjj⟩, hw⟩
        rcases Sigma.mk.inj_iff.mp hjj with ⟨rfl, hy'eq⟩
        cases eq_of_heq hy'eq
        refine ⟨⟨y', hy'0⟩, by rw [← hVW]; exact hy'V, Subtype.ext hw⟩
    rw [heq]
    exact hV'.preimage continuous_subtype_val

def retStepU (X : Type) [TopologicalSpace X] : C(StepU X, X) where
  toFun := retStepUFun
  continuous_toFun := by
    let piU : (piStep ⁻¹' StepU X : Set (Raw X)) → StepU X := fun z => ⟨piStep z.1, z.2⟩
    have hpiU_quot : IsQuotientMap piU :=
      isQuotientMap_piStep.restrictPreimage_isOpen (isOpen_StepU X)
    rw [hpiU_quot.continuous_iff]
    rw [continuous_iff_continuousAt]
    intro z
    rcases hz : z.1 with x | ⟨i, x⟩
    · have hopen : IsOpen {w : (piStep ⁻¹' StepU X : Set (Raw X)) | ∃ a, w.1 = Sum.inl a} := by
        have heq : {w : (piStep ⁻¹' StepU X : Set (Raw X)) | ∃ a, w.1 = Sum.inl a} =
            Subtype.val ⁻¹' (Set.range Sum.inl) := by
          ext w; simp [eq_comm]
        rw [heq]
        exact isOpen_range_inl.preimage continuous_subtype_val
      have hcongr : ∀ w ∈ {w : (piStep ⁻¹' StepU X : Set (Raw X)) | ∃ a, w.1 = Sum.inl a},
          retStepUFun (piU w) = Sum.elim id (fun _ => x) w.1 := by
        rintro w ⟨a, hwa⟩
        have hpw : piU w = ⟨Step.base a, (fun j => base_ne_center a j : Step.base a ∈ StepU X)⟩ :=
          Subtype.ext (by change piStep w.1 = Step.base a; rw [hwa, piStep_inl])
        rw [hpw]
        change a = Sum.elim id (fun _ => x) w.1
        rw [hwa]; rfl
      have hcont : ContinuousOn (fun w : (piStep ⁻¹' StepU X : Set (Raw X)) =>
          Sum.elim id (fun _ => x) w.1)
          {w : (piStep ⁻¹' StepU X : Set (Raw X)) | ∃ a, w.1 = Sum.inl a} :=
        ((continuous_id.sumElim continuous_const).comp continuous_subtype_val).continuousOn
      exact (hcont.congr hcongr).continuousAt (hopen.mem_nhds ⟨x, hz⟩)
    · have hx0 : x.1 ≠ 0 := by
        intro hx0
        have hmem := (hz ▸ z.2) i
        have h0 : ‖x.1‖ < 1 := by simp [hx0]
        rw [piStep_inr_lt i x h0] at hmem
        exact hmem (cell_eq_center_iff.mpr ⟨rfl, hx0⟩)
      have hφ_open := isOpenEmbedding_rawCellPunctured i
      have hcomp_eq : (fun y : {y : Disk i.1.1 | y.1 ≠ 0} =>
          retStepUFun (piU ⟨Sum.inr ⟨i, y.1⟩, rawCellPuncturedMem i y⟩)) =
          fun y => i.2 ⟨‖y.1.1‖⁻¹ • y.1.1, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]⟩ := by
        funext y
        by_cases hlt : ‖y.1.1‖ < 1
        · have hpi : piU ⟨Sum.inr ⟨i, y.1⟩, rawCellPuncturedMem i y⟩ =
              ⟨Step.cell i ⟨y.1.1, mem_ball_zero_iff.mpr hlt⟩,
                fun j => by rw [ne_eq, cell_eq_center_iff]; exact fun h => y.2 h.2⟩ :=
            Subtype.ext (piStep_inr_lt i y.1 hlt)
          rw [hpi]; rfl
        · have hy1 : ‖y.1.1‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp y.1.2) (not_lt.mp hlt)
          have hpi : piU ⟨Sum.inr ⟨i, y.1⟩, rawCellPuncturedMem i y⟩ =
              ⟨Step.base (i.2 ⟨y.1.1, mem_sphere_zero_iff_norm.mpr hy1⟩),
                fun j => base_ne_center _ j⟩ :=
            Subtype.ext (piStep_inr_ge i y.1 hlt)
          rw [hpi]
          exact congrArg i.2 (Subtype.ext (by simp [hy1]))
      have hcomp_cont : Continuous (fun y : {y : Disk i.1.1 | y.1 ≠ 0} =>
          retStepUFun (piU ⟨Sum.inr ⟨i, y.1⟩, rawCellPuncturedMem i y⟩)) := by
        rw [hcomp_eq]
        exact i.2.continuous.comp
          ((((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
            (fun y => norm_ne_zero_iff.mpr y.2)).smul
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
      have hz_eq : z = ⟨Sum.inr ⟨i, x⟩, rawCellPuncturedMem i ⟨x, hx0⟩⟩ := Subtype.ext hz
      rw [hz_eq]
      exact (hφ_open.continuousAt_iff (g := retStepUFun ∘ piU) (x := ⟨x, hx0⟩)).mp
        hcomp_cont.continuousAt

private def radialPush {n : ℕ} (t : I) (y : Disk n) (hy : y.1 ≠ 0) : Disk n :=
  ⟨(((1 - (t : ℝ)) + (t : ℝ) * ‖y.1‖⁻¹) • y.1), by
    have hcpos : 0 < (1 - (t : ℝ)) + (t : ℝ) * ‖y.1‖⁻¹ := by
      have hnorm : 0 < ‖y.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hy)
      by_cases ht : (t : ℝ) = 1
      · simp [ht, hnorm]
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne t.2.2 ht))
          (mul_nonneg t.2.1 hnorm.le)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hcpos.le]
    have hmul : ((1 - (t : ℝ)) + (t : ℝ) * ‖y.1‖⁻¹) * ‖y.1‖ =
        (1 - (t : ℝ)) * ‖y.1‖ + (t : ℝ) := by
      rw [add_mul, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), mul_one]
    rw [hmul]
    have hyl : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
    nlinarith [t.2.1, t.2.2]⟩

private lemma radialPush_ne_zero {n : ℕ} (t : I) (y : Disk n) (hy : y.1 ≠ 0) :
    (radialPush t y hy).1 ≠ 0 := by
  change (((1 - (t : ℝ)) + (t : ℝ) * ‖y.1‖⁻¹) • y.1) ≠ 0
  have hcpos : 0 < (1 - (t : ℝ)) + (t : ℝ) * ‖y.1‖⁻¹ := by
    have hnorm : 0 < ‖y.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hy)
    by_cases ht : (t : ℝ) = 1
    · simp [ht, hnorm]
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne t.2.2 ht))
        (mul_nonneg t.2.1 hnorm.le)
  exact smul_ne_zero hcpos.ne' hy

private lemma radialPush_of_norm_eq_one {n : ℕ} (t : I) (y : Disk n) (hy : y.1 ≠ 0)
    (hy1 : ‖y.1‖ = 1) : radialPush t y hy = y := by
  apply Subtype.ext
  change (((1 - (t : ℝ)) + (t : ℝ) * ‖y.1‖⁻¹) • y.1) = y.1
  have hcoef : (1 - (t : ℝ)) + (t : ℝ) * ‖y.1‖⁻¹ = 1 := by simp [hy1]
  rw [hcoef, one_smul]

private lemma radialPush_zero {n : ℕ} (y : Disk n) (hy : y.1 ≠ 0) :
    radialPush 0 y hy = y := by
  apply Subtype.ext
  change (((1 - ((0 : I) : ℝ)) + ((0 : I) : ℝ) * ‖y.1‖⁻¹) • y.1) = y.1
  simp

private lemma radialPush_one_val {n : ℕ} (y : Disk n) (hy : y.1 ≠ 0) :
    (radialPush 1 y hy).1 = ‖y.1‖⁻¹ • y.1 := by
  change (((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * ‖y.1‖⁻¹) • y.1) = ‖y.1‖⁻¹ • y.1
  simp

private lemma continuous_radialPush (n : ℕ) :
    Continuous (fun p : I × {y : Disk n | y.1 ≠ 0} => radialPush p.1 p.2.1 p.2.2) := by
  have hc : Continuous (fun p : I × {y : Disk n | y.1 ≠ 0} =>
      (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1.1‖⁻¹) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).norm.inv₀
          (fun p => norm_ne_zero_iff.mpr p.2.2)))
  exact (hc.smul (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private def stepURetractFun {X : Type} [TopologicalSpace X] (p : I × StepU X) : StepU X :=
  match hp : p.2.1 with
  | Step.base x => ⟨Step.base x, fun i => base_ne_center x i⟩
  | Step.cell i y =>
      have hy0 : y.1 ≠ 0 := fun h => p.2.2 i (hp.trans (cell_eq_center_iff.mpr ⟨rfl, h⟩))
      let z := radialPush p.1 ⟨y.1, ball_subset_closedBall y.2⟩ hy0
      ⟨cellMap i z, by
        intro j
        change piStep (Sum.inr ⟨i, z⟩) ≠ Center j
        by_cases hlt : ‖z.1‖ < 1
        · rw [piStep_inr_lt i z hlt, ne_eq, cell_eq_center_iff]
          exact fun h => radialPush_ne_zero p.1 ⟨y.1, ball_subset_closedBall y.2⟩ hy0 h.2
        · rw [piStep_inr_ge i z hlt]
          exact base_ne_center _ j⟩

private lemma stepURetractFun_base {X : Type} [TopologicalSpace X]
    (t : I) (x : X) (h : Step.base x ∈ StepU X) :
    (stepURetractFun (t, ⟨Step.base x, h⟩)).1 = Step.base x := rfl

private lemma stepURetractFun_cell {X : Type} [TopologicalSpace X]
    (t : I) (i : Idx X) (y : OpenDisk i.1.1) (h : Step.cell i y ∈ StepU X) :
    (stepURetractFun (t, ⟨Step.cell i y, h⟩)).1 =
      cellMap i (radialPush t ⟨y.1, ball_subset_closedBall y.2⟩
        (fun h0 => h i (cell_eq_center_iff.mpr ⟨rfl, h0⟩))) := rfl

private lemma stepURetractFun_inr_eq {X : Type} [TopologicalSpace X] (i : Idx X)
    (t : I) (y : {y : Disk i.1.1 | y.1 ≠ 0}) :
    (stepURetractFun (t, ⟨piStep (Sum.inr ⟨i, y.1⟩), rawCellPuncturedMem i y⟩)).1 =
      cellMap i (radialPush t y.1 y.2) := by
  by_cases hlt : ‖y.1.1‖ < 1
  · have hpi : (⟨piStep (Sum.inr ⟨i, y.1⟩), rawCellPuncturedMem i y⟩ : StepU X) =
        ⟨Step.cell i ⟨y.1.1, mem_ball_zero_iff.mpr hlt⟩,
          fun j => by rw [ne_eq, cell_eq_center_iff]; exact fun h => y.2 h.2⟩ :=
      Subtype.ext (piStep_inr_lt i y.1 hlt)
    rw [hpi]
    exact stepURetractFun_cell t i ⟨y.1.1, mem_ball_zero_iff.mpr hlt⟩ _
  · have hy1 : ‖y.1.1‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp y.1.2) (not_lt.mp hlt)
    have hpi : (⟨piStep (Sum.inr ⟨i, y.1⟩), rawCellPuncturedMem i y⟩ : StepU X) =
        ⟨Step.base (i.2 ⟨y.1.1, mem_sphere_zero_iff_norm.mpr hy1⟩),
          fun j => base_ne_center _ j⟩ :=
      Subtype.ext (piStep_inr_ge i y.1 hlt)
    rw [radialPush_of_norm_eq_one t y.1 y.2 hy1, hpi]
    exact (stepURetractFun_base t (i.2 ⟨y.1.1, mem_sphere_zero_iff_norm.mpr hy1⟩)
      (fun j => base_ne_center _ j)).trans (piStep_inr_ge i y.1 hlt).symm

private lemma continuous_stepURetractFun (X : Type) [TopologicalSpace X] :
    Continuous (@stepURetractFun X _) := by
  let piU : (piStep ⁻¹' StepU X : Set (Raw X)) → StepU X := fun z => ⟨piStep z.1, z.2⟩
  have hpiU_quot : IsQuotientMap piU :=
    isQuotientMap_piStep.restrictPreimage_isOpen (isOpen_StepU X)
  have hq : IsQuotientMap (Prod.map (id : I → I) piU) :=
    isQuotientMap_id_prod_of_locallyCompact hpiU_quot
  rw [hq.continuous_iff]
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z⟩
  rcases hz : z.1 with x | ⟨i, x⟩
  · have hopen : IsOpen {p : I × (piStep ⁻¹' StepU X : Set (Raw X)) | ∃ a, p.2.1 = Sum.inl a} := by
      have heq : {p : I × (piStep ⁻¹' StepU X : Set (Raw X)) | ∃ a, p.2.1 = Sum.inl a} =
          (Subtype.val ∘ Prod.snd) ⁻¹' (Set.range Sum.inl) := by
        ext p; simp [eq_comm]
      rw [heq]
      exact isOpen_range_inl.preimage (continuous_subtype_val.comp continuous_snd)
    have hcongr : ∀ p ∈ {p : I × (piStep ⁻¹' StepU X : Set (Raw X)) | ∃ a, p.2.1 = Sum.inl a},
        stepURetractFun (Prod.map id piU p) = ⟨piStep p.2.1, p.2.2⟩ := by
      rintro ⟨t, w⟩ ⟨a, hwa⟩
      have hwa' : w.1 = Sum.inl a := hwa
      have hpw : piU w = ⟨Step.base a, (fun j => base_ne_center a j : Step.base a ∈ StepU X)⟩ :=
        Subtype.ext (by change piStep w.1 = Step.base a; rw [hwa', piStep_inl])
      apply Subtype.ext
      change (stepURetractFun (t, piU w)).1 = piStep w.1
      rw [hpw]
      change Step.base a = piStep w.1
      rw [hwa', piStep_inl]
    have hcont : ContinuousOn (fun p : I × (piStep ⁻¹' StepU X : Set (Raw X)) =>
        (⟨piStep p.2.1, p.2.2⟩ : StepU X))
        {p : I × (piStep ⁻¹' StepU X : Set (Raw X)) | ∃ a, p.2.1 = Sum.inl a} :=
      ((continuous_piStep.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _).continuousOn
    exact (hcont.congr hcongr).continuousAt (hopen.mem_nhds ⟨x, hz⟩)
  · have hx0 : x.1 ≠ 0 := by
      intro hx0
      have hmem := (hz ▸ z.2) i
      have h0 : ‖x.1‖ < 1 := by simp [hx0]
      rw [piStep_inr_lt i x h0] at hmem
      exact hmem (cell_eq_center_iff.mpr ⟨rfl, hx0⟩)
    have hφ_open := (IsOpenEmbedding.id (X := I)).prodMap (isOpenEmbedding_rawCellPunctured i)
    have hcomp_eq : (fun p : I × {y : Disk i.1.1 | y.1 ≠ 0} =>
        (stepURetractFun (Prod.map id piU (p.1, ⟨Sum.inr ⟨i, p.2.1⟩, rawCellPuncturedMem i p.2⟩))).1) =
        fun p => cellMap i (radialPush p.1 p.2.1 p.2.2) := by
      funext ⟨t, y⟩
      exact stepURetractFun_inr_eq i t y
    have hcomp_cont : Continuous (fun p : I × {y : Disk i.1.1 | y.1 ≠ 0} =>
        stepURetractFun (Prod.map id piU (p.1, ⟨Sum.inr ⟨i, p.2.1⟩, rawCellPuncturedMem i p.2⟩))) := by
      have hval : Continuous (fun p : I × {y : Disk i.1.1 | y.1 ≠ 0} =>
          (stepURetractFun (Prod.map id piU (p.1, ⟨Sum.inr ⟨i, p.2.1⟩, rawCellPuncturedMem i p.2⟩))).1) := by
        rw [hcomp_eq]
        exact (cellMap i).continuous.comp (continuous_radialPush i.1.1)
      exact continuous_induced_rng.mpr hval
    have hp_eq : (t₀, z) = (t₀, ⟨Sum.inr ⟨i, x⟩, rawCellPuncturedMem i ⟨x, hx0⟩⟩) :=
      Prod.ext rfl (Subtype.ext hz)
    rw [hp_eq]
    exact (hφ_open.continuousAt_iff (g := stepURetractFun ∘ Prod.map id piU) (x := (t₀, ⟨x, hx0⟩))).mp
      hcomp_cont.continuousAt

def stepURetractHomotopy (X : Type) [TopologicalSpace X] :
    ContinuousMap.Homotopy (ContinuousMap.id (StepU X)) ((incStepU X).comp (retStepU X)) where
  toFun := stepURetractFun
  continuous_toFun := continuous_stepURetractFun X
  map_zero_left := fun p => by
    apply Subtype.ext
    rcases p with ⟨x | ⟨i, y⟩, hp⟩
    · exact stepURetractFun_base 0 x hp
    · change (stepURetractFun (0, ⟨Step.cell i y, hp⟩)).1 = Step.cell i y
      rw [stepURetractFun_cell, radialPush_zero]
      exact piStep_inr_lt i ⟨y.1, ball_subset_closedBall y.2⟩ (mem_ball_zero_iff.mp y.2)
  map_one_left := fun p => by
    apply Subtype.ext
    rcases p with ⟨x | ⟨i, y⟩, hp⟩
    · exact stepURetractFun_base 1 x hp
    · have hy0 : y.1 ≠ 0 := fun h => hp i (cell_eq_center_iff.mpr ⟨rfl, h⟩)
      set z1 := radialPush 1 ⟨y.1, ball_subset_closedBall y.2⟩ hy0
      have hz1 : z1.1 = ‖y.1‖⁻¹ • y.1 := radialPush_one_val ⟨y.1, ball_subset_closedBall y.2⟩ hy0
      have hnorm1 : ‖z1.1‖ = 1 := by
        rw [hz1, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
      have hnlt : ¬ ‖z1.1‖ < 1 := by linarith
      change (stepURetractFun (1, ⟨Step.cell i y, hp⟩)).1 = Step.base (retStepUFun ⟨Step.cell i y, hp⟩)
      rw [stepURetractFun_cell]
      change piStep (Sum.inr ⟨i, z1⟩) = Step.base (retStepUFun ⟨Step.cell i y, hp⟩)
      rw [piStep_inr_ge i z1 hnlt, retStepUFun_cell]
      exact congrArg Step.base (congrArg i.2 (Subtype.ext hz1))

lemma stepURetractHomotopy_base (X : Type) [TopologicalSpace X] (t : I) (x : X) :
    stepURetractHomotopy X (t, incStepU X x) = incStepU X x := by
  apply Subtype.ext
  exact stepURetractFun_base t x (fun i => base_ne_center x i)

def stepUHomotopyEquiv (X : Type) [TopologicalSpace X] : X ≃ₕ StepU X where
  toFun := incStepU X
  invFun := retStepU X
  left_inv := by
    have h : (retStepU X).comp (incStepU X) = ContinuousMap.id X := by ext x; rfl
    rw [h]
  right_inv := ⟨(stepURetractHomotopy X).symm⟩

/-! Simply connectedness of `Step X` -/

lemma pathConnectedSpace_step (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    PathConnectedSpace (Step X) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hjoin : ∀ p : Step X, Joined (Step.base x₀) p := by
    intro p
    rcases p with x | ⟨i, y⟩
    · exact (PathConnectedSpace.joined x₀ x).map incStep.continuous
    · obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : E i.1.1)) (r := 1) |>.mpr zero_le_one
      have h1 : Joined (Step.base x₀) (Step.base (i.2 ⟨u, hu⟩)) :=
        (PathConnectedSpace.joined x₀ (i.2 ⟨u, hu⟩)).map incStep.continuous
      have h2 : Joined (Step.base (i.2 ⟨u, hu⟩)) (Step.cell i y) := by
        have hmem_seg : ∀ t : I, (1 - (t : ℝ)) • u + (t : ℝ) • y.1 ∈ Disk i.1.1 := by
          intro t
          have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
          have hy1 : ‖y.1‖ ≤ 1 := (mem_ball_zero_iff.mp y.2).le
          rw [mem_closedBall_zero_iff]
          calc ‖(1 - (t : ℝ)) • u + (t : ℝ) • y.1‖
              ≤ ‖(1 - (t : ℝ)) • u‖ + ‖(t : ℝ) • y.1‖ := norm_add_le _ _
            _ = (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * ‖y.1‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
                  Real.norm_of_nonneg t.2.1]
            _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by nlinarith [t.2.1, t.2.2]
            _ = 1 := by ring
        let segD : C(I, Disk i.1.1) :=
          ⟨fun t => ⟨(1 - (t : ℝ)) • u + (t : ℝ) • y.1, hmem_seg t⟩,
            (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)).subtype_mk hmem_seg⟩
        refine ⟨{
          toFun := fun t => cellMap i (segD t)
          continuous_toFun := (cellMap i).continuous.comp segD.continuous
          source' := by
            have hu1 : ‖(segD 0).1‖ = 1 := by simp [segD, mem_sphere_zero_iff_norm.mp hu]
            have h1' : ¬ ‖(segD 0).1‖ < 1 := by linarith
            change piStep (Sum.inr ⟨i, segD 0⟩) = Step.base (i.2 ⟨u, hu⟩)
            rw [piStep_inr_ge i (segD 0) h1']
            exact congrArg Step.base (congrArg i.2 (Subtype.ext (by simp [segD])))
          target' := by
            have hlt' : ‖(segD 1).1‖ < 1 := by simpa [segD] using mem_ball_zero_iff.mp y.2
            change piStep (Sum.inr ⟨i, segD 1⟩) = Step.cell i y
            rw [piStep_inr_lt i (segD 1) hlt']
            exact congrArg (Step.cell i) (Subtype.ext (by simp [segD])) }⟩
      exact h1.trans h2
  exact ⟨⟨Step.base x₀⟩, fun p q => (hjoin p).symm.trans (hjoin q)⟩

private lemma path_map_trans {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) {a b c : A} (p : Path a b) (q : Path b c) :
    (p.trans q).map hf = (p.map hf).trans (q.map hf) := by
  ext t
  change f ((p.trans q) t) = ((p.map hf).trans (q.map hf)) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

private def linPathI (a b : I) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, t.2.1, t.2.2]⟩
  continuous_toFun :=
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private lemma linPathI_homotopic_trans (a b c : I) :
    Path.Homotopic (linPathI a c) ((linPathI a b).trans (linPathI b c)) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

private def subPath {Y : Type*} [TopologicalSpace Y] {x₀ x₁ : Y} (γ : Path x₀ x₁)
    (a b : I) : Path (γ a) (γ b) :=
  (linPathI a b).map γ.continuous

private lemma subPath_homotopic_trans {Y : Type*} [TopologicalSpace Y] {x₀ x₁ : Y} (γ : Path x₀ x₁)
    (a b c : I) :
    Path.Homotopic (subPath γ a c) ((subPath γ a b).trans (subPath γ b c)) := by
  have hmap := (linPathI_homotopic_trans a b c).map γ.toContinuousMap
  rw [path_map_trans γ.continuous] at hmap
  exact hmap

private lemma push_path_in_ball34 {n : ℕ} (hn : 3 ≤ n)
    {x y : ball (0 : E n) (3 / 4 : ℝ)} (hx : x.1 ≠ 0) (hy : y.1 ≠ 0)
    (δ : Path x y) :
    ∃ δ' : Path x y, (∀ t, (δ' t).1 ≠ 0) ∧ Path.Homotopic δ δ' := by
  have hfin : Module.finrank ℝ (E n) = n + 1 := finrank_euclideanSpace_fin
  let S : Set (E n) := {x.1, y.1}
  have hspan_lt : Module.finrank ℝ (Submodule.span ℝ S) < Module.finrank ℝ (E n) := by
    have hle : Module.finrank ℝ (Submodule.span ℝ S) ≤ S.toFinset.card :=
      finrank_span_le_card S
    have hcard : S.toFinset.card ≤ 2 := by
      have : S.toFinset ⊆ {x.1, y.1} := by intro v hv; simpa [S] using hv
      exact (Finset.card_le_card this).trans Finset.card_le_two
    omega
  have hne_top : Submodule.span ℝ S ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hspan_lt
    exact lt_irrefl _ hspan_lt
  obtain ⟨w, hw⟩ : ∃ w : E n, w ∉ Submodule.span ℝ S := by
    by_contra h
    push Not at h
    exact hne_top (eq_top_iff.mpr fun v _ => h v)
  have hw0 : w ≠ 0 := fun h => hw (h ▸ Submodule.zero_mem _)
  let w₀ : E n := ((1 / 4 : ℝ) * ‖w‖⁻¹) • w
  have hw₀_norm : ‖w₀‖ = 1 / 4 := by
    dsimp [w₀]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (norm_nonneg _))),
      mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0), mul_one]
  have hw₀_mem : w₀ ∈ ball (0 : E n) (3 / 4 : ℝ) := by
    rw [mem_ball_zero_iff, hw₀_norm]; norm_num
  have hw₀_not_span : w₀ ∉ Submodule.span ℝ S := by
    intro hmem
    have hmul := (Submodule.span ℝ S).smul_mem (4 * ‖w‖) hmem
    have heq : (4 * ‖w‖) • w₀ = w := by
      dsimp [w₀]
      rw [smul_smul]
      have h1 : (4 * ‖w‖) * ((1 / 4 : ℝ) * ‖w‖⁻¹) = 1 := by
        field_simp [norm_ne_zero_iff.mpr hw0]
      rw [h1, one_smul]
    exact hw (heq ▸ hmul)
  let seg (a b : ball (0 : E n) (3 / 4 : ℝ)) : Path a b :=
    { toFun := fun t => ⟨(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1,
        (convex_ball (0 : E n) (3 / 4 : ℝ)) a.2 b.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
      continuous_toFun :=
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let δ' : Path x y := (seg x ⟨w₀, hw₀_mem⟩).trans (seg ⟨w₀, hw₀_mem⟩ y)
  have hδ'_ne : ∀ t : I, (δ' t).1 ≠ 0 := by
    intro t h0
    rw [Path.trans_apply] at h0
    split_ifs at h0 with ht
    · change (1 - 2 * (t : ℝ)) • x.1 + (2 * (t : ℝ)) • w₀ = 0 at h0
      by_cases ht0 : (t : ℝ) = 0
      · simp [ht0] at h0; exact hx h0
      · have h2t : (2 * (t : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero ht0
        have hw0_eq : w₀ = (-(1 - 2 * (t : ℝ)) / (2 * (t : ℝ))) • x.1 := by
          have h1 : (2 * (t : ℝ)) • w₀ = (-(1 - 2 * (t : ℝ))) • x.1 := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
          calc w₀ = (2 * (t : ℝ))⁻¹ • ((2 * (t : ℝ)) • w₀) := by rw [smul_smul, inv_mul_cancel₀ h2t, one_smul]
            _ = (2 * (t : ℝ))⁻¹ • ((-(1 - 2 * (t : ℝ))) • x.1) := by rw [h1]
            _ = _ := by rw [smul_smul]; ring_nf
        exact hw₀_not_span (hw0_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    · change (1 - (2 * (t : ℝ) - 1)) • w₀ + (2 * (t : ℝ) - 1) • y.1 = 0 at h0
      by_cases ht1 : (t : ℝ) = 1
      · have : (1 - (2 * (1 : ℝ) - 1)) = 0 ∧ (2 * (1 : ℝ) - 1) = 1 := by norm_num
        rw [ht1, this.1, this.2, zero_smul, one_smul, zero_add] at h0
        exact hy h0
      · have h2t : (1 - (2 * (t : ℝ) - 1)) ≠ 0 := by intro h; apply ht1; linarith
        have hw0_eq : w₀ = (-(2 * (t : ℝ) - 1) / (1 - (2 * (t : ℝ) - 1))) • y.1 := by
          have h1 : (1 - (2 * (t : ℝ) - 1)) • w₀ = (-(2 * (t : ℝ) - 1)) • y.1 := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
          calc w₀ = (1 - (2 * (t : ℝ) - 1))⁻¹ • ((1 - (2 * (t : ℝ) - 1)) • w₀) := by
                rw [smul_smul, inv_mul_cancel₀ h2t, one_smul]
            _ = (1 - (2 * (t : ℝ) - 1))⁻¹ • ((-(2 * (t : ℝ) - 1)) • y.1) := by rw [h1]
            _ = _ := by rw [smul_smul]; ring_nf
        exact hw₀_not_span (hw0_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  refine ⟨δ', hδ'_ne, ?_⟩
  have : ContractibleSpace (ball (0 : E n) (3 / 4 : ℝ)) :=
    (convex_ball (0 : E n) (3 / 4 : ℝ)).contractibleSpace ⟨0, mem_ball_self (by norm_num)⟩
  exact SimplyConnectedSpace.paths_homotopic δ δ'

lemma simplyConnectedSpace_step (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    SimplyConnectedSpace (Step X) := by
  classical
  have : PathConnectedSpace (Step X) := pathConnectedSpace_step X
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x₀ γ => ?_⟩
  obtain ⟨m₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨α⟩ := PathConnectedSpace.joined (Step.base m₀) x₀
  let γ₀ : Path (Step.base m₀) (Step.base m₀) := (α.trans γ).trans α.symm
  suffices hγ₀ : Path.Homotopic γ₀ (Path.refl (Step.base m₀)) by
    have h1 : Path.Homotopic γ ((α.symm.trans γ₀).trans α) := by
      rw [← Path.Homotopic.Quotient.eq]
      change Path.Homotopic.Quotient.mk γ =
        ((Path.Homotopic.Quotient.mk α).symm.trans
          (((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk γ)).trans
            (Path.Homotopic.Quotient.mk α).symm)).trans (Path.Homotopic.Quotient.mk α)
      simp [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    have h2 : Path.Homotopic ((α.symm.trans γ₀).trans α) (Path.refl x₀) := by
      rw [← Path.Homotopic.Quotient.eq]
      have hq : Path.Homotopic.Quotient.mk γ₀ = Path.Homotopic.Quotient.refl (Step.base m₀) :=
        Path.Homotopic.Quotient.eq.mpr hγ₀
      change ((Path.Homotopic.Quotient.mk α).symm.trans (Path.Homotopic.Quotient.mk γ₀)).trans
        (Path.Homotopic.Quotient.mk α) = Path.Homotopic.Quotient.refl x₀
      rw [hq]; simp
    exact h1.trans h2
  let cov : Option (Idx X) → Set I
    | none => γ₀ ⁻¹' StepU X
    | some i => γ₀ ⁻¹' StepVi i
  have hcov_open : ∀ o, IsOpen (cov o) := by
    rintro (rfl | i)
    · exact (isOpen_StepU X).preimage γ₀.continuous
    · exact (isOpen_StepVi i).preimage γ₀.continuous
  have hcov_univ : (Set.univ : Set I) ⊆ ⋃ o, cov o := by
    intro t _
    have ht : γ₀ t ∈ StepU X ∪ StepV X := by rw [stepU_union_stepV]; exact mem_univ _
    rcases ht with hu | hv
    · exact mem_iUnion.mpr ⟨none, hu⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨some i, hi⟩
  obtain ⟨ts, hts0, hts_mono, ⟨M, htsM⟩, hts_cov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcov_open hcov_univ
  have hpiece : ∀ (a b : I) (hab : a ≤ b) (ha : γ₀ a ∈ StepU X) (hb : γ₀ b ∈ StepU X),
      (γ₀ '' Icc a b ⊆ StepU X ∨ ∃ i : Idx X, γ₀ '' Icc a b ⊆ StepVi i) →
      ∃ p : Path (⟨γ₀ a, ha⟩ : StepU X) ⟨γ₀ b, hb⟩,
        Path.Homotopic (subPath γ₀ a b) (p.map continuous_subtype_val) := by
    intro a b hab ha hb hcase
    rcases hcase with hU | ⟨i, hVi⟩
    · refine ⟨{
        toFun := fun t => ⟨subPath γ₀ a b t, hU ⟨linPathI a b t,
          ⟨by
            change (a : ℝ) ≤ (1 - (t : ℝ)) * a + t * b
            have : (a : ℝ) ≤ b := hab
            nlinarith [t.2.1, t.2.2],
           by
            change (1 - (t : ℝ)) * a + t * b ≤ b
            have : (a : ℝ) ≤ b := hab
            nlinarith [t.2.1, t.2.2]⟩, rfl⟩⟩
        continuous_toFun := (subPath γ₀ a b).continuous.subtype_mk _
        source' := Subtype.ext (subPath γ₀ a b).source
        target' := Subtype.ext (subPath γ₀ a b).target }, Path.Homotopic.refl _⟩
    · let emb : C(ball (0 : E i.1.1) (3 / 4 : ℝ), Step X) :=
        ⟨fun y => cellOpen i ⟨y.1, ball_subset_ball (by norm_num) y.2⟩,
          (cellOpen i).continuous.comp (continuous_subtype_val.subtype_mk _)⟩
      have hmem_ball : ∀ t : I, ∃ y : ball (0 : E i.1.1) (3 / 4 : ℝ),
          emb y = subPath γ₀ a b t := by
        intro t
        have ht : subPath γ₀ a b t ∈ StepVi i := hVi ⟨linPathI a b t,
          ⟨by change (a : ℝ) ≤ (1 - (t : ℝ)) * a + t * b; have : (a : ℝ) ≤ b := hab; nlinarith [t.2.1, t.2.2],
           by change (1 - (t : ℝ)) * a + t * b ≤ b; have : (a : ℝ) ≤ b := hab; nlinarith [t.2.1, t.2.2]⟩, rfl⟩
        rcases ht with ⟨y, hy34, hy_eq⟩
        exact ⟨⟨y.1, mem_ball_zero_iff.mpr hy34⟩, hy_eq⟩
      let δfun : I → ball (0 : E i.1.1) (3 / 4 : ℝ) := fun t => (hmem_ball t).choose
      have hδeq : ∀ t, emb (δfun t) = subPath γ₀ a b t := fun t => (hmem_ball t).choose_spec
      have hδcont : Continuous δfun := by
        have hopen : IsOpenEmbedding emb := by
          have hk : IsOpenEmbedding (fun y : ball (0 : E i.1.1) (3 / 4 : ℝ) =>
              (⟨y.1, ball_subset_ball (by norm_num) y.2⟩ : OpenDisk i.1.1)) := by
            refine IsOpenEmbedding.of_continuous_injective_isOpenMap
              (continuous_subtype_val.subtype_mk _)
              (fun u v h => Subtype.ext (congrArg (fun z : OpenDisk i.1.1 => z.1) h)) ?_
            intro W hW
            obtain ⟨V, hVopen, hVW⟩ := isOpen_induced_iff.mp hW
            have heq : (fun y : ball (0 : E i.1.1) (3 / 4 : ℝ) =>
                (⟨y.1, ball_subset_ball (by norm_num) y.2⟩ : OpenDisk i.1.1)) '' W =
                Subtype.val ⁻¹' (V ∩ ball 0 (3 / 4 : ℝ)) := by
              ext z
              constructor
              · rintro ⟨y, hyW, rfl⟩
                exact ⟨by rw [← hVW] at hyW; exact hyW, y.2⟩
              · rintro ⟨hzV, hzB⟩
                exact ⟨⟨z.1, hzB⟩, by rw [← hVW]; exact hzV, Subtype.ext rfl⟩
            rw [heq]
            exact (hVopen.inter isOpen_ball).preimage continuous_subtype_val
          exact (isOpenEmbedding_cellOpen i).comp hk
        rw [hopen.isInducing.continuous_iff]
        have heq : (emb ∘ δfun) = subPath γ₀ a b := funext hδeq
        rw [heq]
        exact (subPath γ₀ a b).continuous
      let δ : Path (δfun 0) (δfun 1) := ⟨⟨δfun, hδcont⟩, rfl, rfl⟩
      have hx0 : (δfun 0).1 ≠ 0 := by
        intro h0
        have h1 : subPath γ₀ a b 0 = Center i := by
          rw [← hδeq 0]; exact cell_eq_center_iff.mpr ⟨rfl, h0⟩
        rw [(subPath γ₀ a b).source] at h1
        exact ha i h1
      have hy0 : (δfun 1).1 ≠ 0 := by
        intro h0
        have h1 : subPath γ₀ a b 1 = Center i := by
          rw [← hδeq 1]; exact cell_eq_center_iff.mpr ⟨rfl, h0⟩
        rw [(subPath γ₀ a b).target] at h1
        exact hb i h1
      obtain ⟨δ', hδ'ne, hδhom⟩ := push_path_in_ball34 i.1.2 hx0 hy0 δ
      have hsrc : emb (δfun 0) = γ₀ a := (hδeq 0).trans (subPath γ₀ a b).source
      have htgt : emb (δfun 1) = γ₀ b := (hδeq 1).trans (subPath γ₀ a b).target
      let p : Path (⟨γ₀ a, ha⟩ : StepU X) ⟨γ₀ b, hb⟩ :=
        { toFun := fun t => ⟨emb (δ' t), fun j => by
            change Step.cell i _ ≠ Center j
            rw [ne_eq, cell_eq_center_iff]
            exact fun h => hδ'ne t h.2⟩
          continuous_toFun := (emb.continuous.comp δ'.continuous).subtype_mk _
          source' := Subtype.ext (by simp [δ'.source, hsrc])
          target' := Subtype.ext (by simp [δ'.target, htgt]) }
      refine ⟨p, ?_⟩
      have hmap := hδhom.map emb
      have heq1 : δ.map emb.continuous = (subPath γ₀ a b).cast hsrc htgt := by
        ext t; exact hδeq t
      have heq2 : δ'.map emb.continuous = (p.map continuous_subtype_val).cast hsrc htgt := by
        ext t; rfl
      rw [heq1, heq2] at hmap
      exact hmap
  have h0U : γ₀ 0 ∈ StepU X := by rw [γ₀.source]; exact fun i => base_ne_center m₀ i
  have hind : ∀ (k : ℕ) (hkU : γ₀ (ts k) ∈ StepU X),
      ∃ p : Path (⟨γ₀ 0, h0U⟩ : StepU X) ⟨γ₀ (ts k), hkU⟩,
        Path.Homotopic (subPath γ₀ 0 (ts k)) (p.map continuous_subtype_val) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkU
      by_cases hk0 : k = 0
      · subst hk0
        have heq_end : (⟨γ₀ (ts 0), hkU⟩ : StepU X) = ⟨γ₀ 0, h0U⟩ :=
          Subtype.ext (congrArg γ₀ hts0)
        refine ⟨(Path.refl (⟨γ₀ 0, h0U⟩ : StepU X)).cast rfl heq_end, ?_⟩
        have hconst : subPath γ₀ 0 (ts 0) =
            ((Path.refl (⟨γ₀ 0, h0U⟩ : StepU X)).cast rfl heq_end).map continuous_subtype_val := by
          ext t
          change γ₀ ⟨(1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * (ts 0 : ℝ), _⟩ = γ₀ 0
          rw [hts0]; congr 1; apply Subtype.ext; simp
        rw [hconst]
      · have hex : ∃ j ∈ Finset.range k, γ₀ (ts j) ∈ StepU X :=
          ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0), by rwa [hts0]⟩
        let Sgood := (Finset.range k).filter (fun j => γ₀ (ts j) ∈ StepU X)
        have hSne : Sgood.Nonempty := by
          obtain ⟨j, hj, hjU⟩ := hex
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjU⟩⟩
        let j := Sgood.max' hSne
        have hj_mem : j ∈ Sgood := Finset.max'_mem Sgood hSne
        have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
        have hjU : γ₀ (ts j) ∈ StepU X := (Finset.mem_filter.mp hj_mem).2
        have hmid_notU : ∀ r, j < r → r < k → γ₀ (ts r) ∉ StepU X := by
          intro r hjr hrk hrU
          have hr_mem : r ∈ Sgood := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, hrU⟩
          have hle := Finset.le_max' Sgood r hr_mem
          omega
        obtain ⟨p₁, hp₁⟩ := ih j hj_lt hjU
        have hseg : γ₀ '' Icc (ts j) (ts k) ⊆ StepU X ∨
            ∃ i : Idx X, γ₀ '' Icc (ts j) (ts k) ⊆ StepVi i := by
          by_cases hjk : j + 1 = k
          · rw [← hjk]
            obtain ⟨o, ho⟩ := hts_cov j
            rcases o with rfl | i
            · left; rintro _ ⟨t, ht, rfl⟩; exact ho ht
            · right; refine ⟨i, ?_⟩; rintro _ ⟨t, ht, rfl⟩; exact ho ht
          · have hj1_lt : j + 1 < k := by omega
            have hnotU1 : γ₀ (ts (j + 1)) ∉ StepU X := hmid_notU (j + 1) (by omega) hj1_lt
            have hex_c : ∃ i₀ : Idx X, γ₀ (ts (j + 1)) = Center i₀ := by
              by_contra h; push Not at h; exact hnotU1 h
            obtain ⟨i₀, hi₀⟩ := hex_c
            have hall : ∀ m : ℕ, j + m < k →
                Icc (ts (j + m)) (ts (j + m + 1)) ⊆ γ₀ ⁻¹' StepVi i₀ := by
              intro m
              induction m with
              | zero =>
                intro _
                obtain ⟨o, ho⟩ := hts_cov (j + 0)
                have hmem1 : ts (j + 1) ∈ Icc (ts (j + 0)) (ts (j + 0 + 1)) :=
                  ⟨hts_mono (by omega), le_refl _⟩
                have hho1 := ho hmem1
                rcases o with rfl | i
                · exact False.elim (hnotU1 hho1)
                · have hce : Center i₀ ∈ StepVi i := hi₀ ▸ hho1
                  have hce0 : Center i₀ ∈ StepVi i₀ := ⟨⟨0, mem_ball_self zero_lt_one⟩, by norm_num, rfl⟩
                  have heqi : i = i₀ := by
                    by_contra hne
                    exact Set.disjoint_left.mp (pairwise_disjoint_StepVi X hne) hce hce0
                  subst heqi
                  exact ho
              | succ m ihm =>
                intro hrk
                have hprev := ihm (by omega)
                have hnotUr : γ₀ (ts (j + m + 1)) ∉ StepU X := hmid_notU (j + m + 1) (by omega) (by omega)
                have hmem_prev : γ₀ (ts (j + m + 1)) ∈ StepVi i₀ :=
                  hprev ⟨hts_mono (by omega), le_refl _⟩
                have hcenter : γ₀ (ts (j + m + 1)) = Center i₀ := by
                  rcases hmem_prev with ⟨y, _, hy_eq⟩
                  by_cases hy0 : y.1 = 0
                  · rw [← hy_eq]; exact cell_eq_center_iff.mpr ⟨rfl, hy0⟩
                  · exfalso; apply hnotUr
                    intro i'; rw [← hy_eq]
                    change Step.cell i₀ y ≠ Center i'
                    rw [ne_eq, cell_eq_center_iff]; exact fun h => hy0 h.2
                obtain ⟨o, ho⟩ := hts_cov (j + m + 1)
                have hmem2 : ts (j + m + 1) ∈ Icc (ts (j + m + 1)) (ts (j + m + 1 + 1)) :=
                  ⟨le_refl _, hts_mono (by omega)⟩
                have hho2 := ho hmem2
                rcases o with rfl | i
                · exact False.elim (hnotUr hho2)
                · have hce : Center i₀ ∈ StepVi i := hcenter ▸ hho2
                  have hce0 : Center i₀ ∈ StepVi i₀ := ⟨⟨0, mem_ball_self zero_lt_one⟩, by norm_num, rfl⟩
                  have heqi : i = i₀ := by
                    by_contra hne
                    exact Set.disjoint_left.mp (pairwise_disjoint_StepVi X hne) hce hce0
                  subst heqi
                  exact ho
            right
            refine ⟨i₀, ?_⟩
            rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
            have hex_r : ∃ r, j ≤ r ∧ r < k ∧ t ∈ Icc (ts r) (ts (r + 1)) := by
              have hex_s : ∃ s ∈ Finset.Icc j k, t ≤ ts s := ⟨k, Finset.mem_Icc.mpr ⟨hj_lt.le, le_refl _⟩, ht2⟩
              let Sge := (Finset.Icc j k).filter (fun s => t ≤ ts s)
              have hSge_ne : Sge.Nonempty := by
                obtain ⟨s, hs, hts⟩ := hex_s; exact ⟨s, Finset.mem_filter.mpr ⟨hs, hts⟩⟩
              let s := Sge.min' hSge_ne
              have hs_mem := Finset.min'_mem Sge hSge_ne
              have hs_Icc := (Finset.mem_filter.mp hs_mem).1
              have hts_le : t ≤ ts s := (Finset.mem_filter.mp hs_mem).2
              by_cases hsj : s = j
              · have hteq : t = ts j := le_antisymm (hsj ▸ hts_le) ht1
                exact ⟨j, le_refl _, hj_lt, ⟨hteq.ge, hteq ▸ hts_mono (by omega)⟩⟩
              · have hs_gt : j < s := lt_of_le_of_ne (Finset.mem_Icc.mp hs_Icc).1 (Ne.symm hsj)
                have hs_le_k : s ≤ k := (Finset.mem_Icc.mp hs_Icc).2
                have hlt_prev : ts (s - 1) < t := by
                  by_contra hle
                  have hmem_prev : s - 1 ∈ Sge := Finset.mem_filter.mpr
                    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_lt.mp hle⟩
                  have := Finset.min'_le Sge (s - 1) hmem_prev
                  omega
                refine ⟨s - 1, by omega, by omega, ⟨hlt_prev.le, ?_⟩⟩
                have hs1 : s - 1 + 1 = s := by omega
                rw [hs1]; exact hts_le
            obtain ⟨r, hjr, hrk, htr⟩ := hex_r
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjr
            exact hall m hrk htr
        obtain ⟨p₂, hp₂⟩ := hpiece (ts j) (ts k) (hts_mono hj_lt.le) hjU hkU hseg
        refine ⟨p₁.trans p₂, ?_⟩
        have htr := subPath_homotopic_trans γ₀ 0 (ts j) (ts k)
        have hcomb := htr.trans (hp₁.hcomp hp₂)
        rw [← path_map_trans continuous_subtype_val] at hcomb
        exact hcomb
  have htsM1 : ts M = 1 := htsM M (le_refl M)
  have hMU : γ₀ (ts M) ∈ StepU X := by
    rw [htsM1, γ₀.target]; exact fun i => base_ne_center m₀ i
  obtain ⟨pU, hpU⟩ := hind M hMU
  have h0eq : incStepU X m₀ = ⟨γ₀ 0, h0U⟩ := Subtype.ext γ₀.source.symm
  have h1eq : incStepU X m₀ = ⟨γ₀ (ts M), hMU⟩ := Subtype.ext (by
    change Step.base m₀ = γ₀ (ts M)
    rw [htsM1, γ₀.target])
  let qU : Path (incStepU X m₀) (incStepU X m₀) := pU.cast h0eq h1eq
  have hqU_ret : Path.Homotopic qU ((qU.map (retStepU X).continuous).map (incStepU X).continuous) :=
    ⟨{
      toFun := fun x => stepURetractHomotopy X (x.1, qU x.2)
      continuous_toFun := (stepURetractHomotopy X).continuous.comp
        (continuous_fst.prodMk (qU.continuous.comp continuous_snd))
      map_zero_left := fun t => (stepURetractHomotopy X).map_zero_left (qU t)
      map_one_left := fun t => (stepURetractHomotopy X).map_one_left (qU t)
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · change stepURetractHomotopy X (s, qU 0) = qU 0
          rw [qU.source]; exact stepURetractHomotopy_base X s m₀
        · change stepURetractHomotopy X (s, qU 1) = qU 1
          rw [qU.target]; exact stepURetractHomotopy_base X s m₀ }⟩
  have hX_null : Path.Homotopic (qU.map (retStepU X).continuous) (Path.refl m₀) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hqU_null : Path.Homotopic qU (Path.refl (incStepU X m₀)) :=
    hqU_ret.trans (hX_null.map (incStepU X))
  have hfinal :=
    (hpU.pathCast (congrArg Subtype.val h0eq) (congrArg Subtype.val h1eq)).trans
      (hqU_null.map ⟨Subtype.val, continuous_subtype_val⟩)
  have hsub_cast : (subPath γ₀ 0 (ts M)).cast
      (congrArg Subtype.val h0eq) (congrArg Subtype.val h1eq) = γ₀ := by
    ext t
    change γ₀ ⟨(1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * (ts M : ℝ), _⟩ = γ₀ t
    rw [htsM1]; congr 1; apply Subtype.ext; simp
  rw [hsub_cast] at hfinal
  exact hfinal

/-! Sequential colimit `Postnikov2` -/

structure TopSpace0 where
  carrier : Type
  top : TopologicalSpace carrier

def stepSpace (S : TopSpace0) : TopSpace0 :=
  letI := S.top
  ⟨Step S.carrier, instTopologicalSpaceStep S.carrier⟩

def seqSpace (M : Type) [TopologicalSpace M] : ℕ → TopSpace0
  | 0 => ⟨M, inferInstance⟩
  | k + 1 => stepSpace (seqSpace M k)

abbrev SeqX (M : Type) [TopologicalSpace M] (k : ℕ) : Type :=
  (seqSpace M k).carrier

instance instTopSeqX (M : Type) [TopologicalSpace M] (k : ℕ) :
    TopologicalSpace (SeqX M k) :=
  (seqSpace M k).top

instance instT1SeqX (M : Type) [TopologicalSpace M] [T1Space M] :
    ∀ k, T1Space (SeqX M k)
  | 0 => show T1Space M from inferInstance
  | k + 1 =>
      letI := instT1SeqX M k
      instT1SpaceStep (SeqX M k)

instance instSCSeqX (M : Type) [TopologicalSpace M] [SimplyConnectedSpace M] :
    ∀ k, SimplyConnectedSpace (SeqX M k)
  | 0 => show SimplyConnectedSpace M from inferInstance
  | k + 1 =>
      letI := instSCSeqX M k
      simplyConnectedSpace_step (SeqX M k)

def stepInc {M : Type} [TopologicalSpace M] (k : ℕ) : C(SeqX M k, SeqX M (k + 1)) :=
  @incStep (SeqX M k) _

def seqIncl {M : Type} [TopologicalSpace M] : ∀ {k m : ℕ}, k ≤ m → C(SeqX M k, SeqX M m)
  | k, 0, h => by
      have hk : k = 0 := Nat.eq_zero_of_le_zero h
      subst hk; exact ContinuousMap.id _
  | k, m + 1, h =>
      if hkm : k = m + 1 then
        hkm ▸ ContinuousMap.id _
      else
        (stepInc m).comp (seqIncl (Nat.le_of_lt_succ (lt_of_le_of_ne h hkm)))

lemma seqIncl_refl {M : Type} [TopologicalSpace M] (k : ℕ) :
    seqIncl (M := M) (le_refl k) = ContinuousMap.id _ := by
  cases k with
  | zero => rfl
  | succ m => conv_lhs => unfold seqIncl; rw [dif_pos rfl]

lemma seqIncl_succ {M : Type} [TopologicalSpace M] {k m : ℕ} (h : k ≤ m) :
    seqIncl (M := M) (Nat.le_succ_of_le h) = (stepInc m).comp (seqIncl h) := by
  have hne : k ≠ m + 1 := by omega
  conv_lhs => unfold seqIncl
  rw [dif_neg hne]

lemma seqIncl_comp {M : Type} [TopologicalSpace M] {k m n : ℕ} (h1 : k ≤ m) (h2 : m ≤ n) :
    (seqIncl (M := M) h2).comp (seqIncl h1) = seqIncl (h1.trans h2) := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h2
      have hk : k = 0 := Nat.eq_zero_of_le_zero (h1.trans h2)
      subst hm; subst hk; rfl
  | succ n ihn =>
      by_cases hmn : m = n + 1
      · subst hmn
        rw [seqIncl_refl]
        ext x; rfl
      · have h2' : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h2 hmn)
        rw [seqIncl_succ h2', seqIncl_succ (h1.trans h2')]
        rw [ContinuousMap.comp_assoc, ihn h2']

lemma isClosedEmbedding_seqIncl {M : Type} [TopologicalSpace M] {k m : ℕ} (h : k ≤ m) :
    IsClosedEmbedding (seqIncl (M := M) h) := by
  induction m with
  | zero =>
      have hk : k = 0 := Nat.eq_zero_of_le_zero h
      subst hk; exact IsClosedEmbedding.id
  | succ m ihm =>
      by_cases hkm : k = m + 1
      · subst hkm; rw [seqIncl_refl]; exact IsClosedEmbedding.id
      · have h' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h hkm)
        rw [seqIncl_succ h']
        exact isClosedEmbedding_incStep.comp (ihm h')

def postnikovRel (M : Type) [TopologicalSpace M] (a b : Σ k : ℕ, SeqX M k) : Prop :=
  ∃ (n : ℕ) (ha : a.1 ≤ n) (hb : b.1 ≤ n), seqIncl ha a.2 = seqIncl hb b.2

lemma postnikovRel_equivalence (M : Type) [TopologicalSpace M] :
    Equivalence (postnikovRel M) where
  refl a := ⟨a.1, le_refl _, le_refl _, rfl⟩
  symm := fun ⟨n, ha, hb, heq⟩ => ⟨n, hb, ha, heq.symm⟩
  trans := by
    rintro a b c ⟨n₁, ha₁, hb₁, h1⟩ ⟨n₂, hb₂, hc₂, h2⟩
    let n := max n₁ n₂
    have hn₁ : n₁ ≤ n := le_max_left _ _
    have hn₂ : n₂ ≤ n := le_max_right _ _
    refine ⟨n, ha₁.trans hn₁, hc₂.trans hn₂, ?_⟩
    have e1 := congrArg (seqIncl hn₁) h1
    have e2 := congrArg (seqIncl hn₂) h2
    have c1 : seqIncl hn₁ (seqIncl ha₁ a.2) = seqIncl (ha₁.trans hn₁) a.2 :=
      congrFun (congrArg DFunLike.coe (seqIncl_comp ha₁ hn₁)) a.2
    have c2 : seqIncl hn₁ (seqIncl hb₁ b.2) = seqIncl (hb₁.trans hn₁) b.2 :=
      congrFun (congrArg DFunLike.coe (seqIncl_comp hb₁ hn₁)) b.2
    have c3 : seqIncl hn₂ (seqIncl hb₂ b.2) = seqIncl (hb₂.trans hn₂) b.2 :=
      congrFun (congrArg DFunLike.coe (seqIncl_comp hb₂ hn₂)) b.2
    have c4 : seqIncl hn₂ (seqIncl hc₂ c.2) = seqIncl (hc₂.trans hn₂) c.2 :=
      congrFun (congrArg DFunLike.coe (seqIncl_comp hc₂ hn₂)) c.2
    rw [c1, c2] at e1
    rw [c3, c4] at e2
    exact e1.trans e2

def postnikovSetoid (M : Type) [TopologicalSpace M] : Setoid (Σ k : ℕ, SeqX M k) :=
  ⟨postnikovRel M, postnikovRel_equivalence M⟩

def Postnikov2 (M : Type) [TopologicalSpace M] : Type :=
  Quotient (postnikovSetoid M)

instance instTopPostnikov2 (M : Type) [TopologicalSpace M] :
    TopologicalSpace (Postnikov2 M) :=
  instTopologicalSpaceQuotient

def toP {M : Type} [TopologicalSpace M] (k : ℕ) : C(SeqX M k, Postnikov2 M) :=
  ⟨fun x => Quotient.mk (postnikovSetoid M) ⟨k, x⟩,
    continuous_quotient_mk'.comp continuous_sigmaMk⟩

lemma toP_comp_seqIncl {M : Type} [TopologicalSpace M] {k m : ℕ} (h : k ≤ m) :
    (toP (M := M) m).comp (seqIncl h) = toP k := by
  ext x
  apply Quotient.sound
  exact ⟨m, le_refl m, h, by rw [seqIncl_refl]; rfl⟩

lemma toP_comp_stepInc {M : Type} [TopologicalSpace M] (k : ℕ) :
    (toP (M := M) (k + 1)).comp (stepInc k) = toP k := by
  have h := toP_comp_seqIncl (M := M) (Nat.le_succ k)
  rw [seqIncl_succ (le_refl k), seqIncl_refl] at h
  exact h

lemma toP_injective {M : Type} [TopologicalSpace M] (k : ℕ) :
    Function.Injective (toP (M := M) k) := by
  intro x y h
  obtain ⟨n, ha, hb, heq⟩ := Quotient.exact h
  exact (isClosedEmbedding_seqIncl ha).injective heq

lemma isClosed_iff_postnikov2 {M : Type} [TopologicalSpace M] (F : Set (Postnikov2 M)) :
    IsClosed F ↔ ∀ k : ℕ, IsClosed (toP k ⁻¹' F) := by
  let q : (Σ k : ℕ, SeqX M k) → Postnikov2 M := Quotient.mk (postnikovSetoid M)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  rw [← isOpen_compl_iff, ← hq.isOpen_preimage, preimage_compl, isOpen_compl_iff, isClosed_sigma_iff]
  rfl

lemma isClosedEmbedding_toP {M : Type} [TopologicalSpace M] (k : ℕ) :
    IsClosedEmbedding (toP (M := M) k) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (toP k).continuous
    (toP_injective k) ?_
  intro F hF
  rw [isClosed_iff_postnikov2]
  intro m
  by_cases hkm : k ≤ m
  · have hpre : toP m ⁻¹' (toP k '' F) = seqIncl hkm '' F := by
      ext y
      constructor
      · rintro ⟨x, hxF, hxy⟩
        have heq : toP m (seqIncl hkm x) = toP m y := by
          have := congrFun (congrArg DFunLike.coe (toP_comp_seqIncl hkm)) x
          exact this.trans hxy
        exact ⟨x, hxF, toP_injective m heq⟩
      · rintro ⟨x, hxF, rfl⟩
        exact ⟨x, hxF, (congrFun (congrArg DFunLike.coe (toP_comp_seqIncl hkm)) x).symm⟩
    rw [hpre]
    exact (isClosedEmbedding_seqIncl hkm).isClosedMap F hF
  · have hmk : m ≤ k := Nat.le_of_not_le hkm
    have hpre : toP m ⁻¹' (toP k '' F) = seqIncl hmk ⁻¹' F := by
      ext y
      constructor
      · rintro ⟨x, hxF, hxy⟩
        have heq : toP k x = toP k (seqIncl hmk y) :=
          hxy.trans (congrFun (congrArg DFunLike.coe (toP_comp_seqIncl hmk)) y).symm
        have hxy' : x = seqIncl hmk y := toP_injective k heq
        exact (hxy' ▸ hxF : seqIncl hmk y ∈ F)
      · intro hy
        exact ⟨seqIncl hmk y, hy, congrFun (congrArg DFunLike.coe (toP_comp_seqIncl hmk)) y⟩
    rw [hpre]
    exact hF.preimage (seqIncl hmk).continuous

lemma compact_subset_range_toP {M : Type} [TopologicalSpace M] [T1Space M]
    (C : Set (Postnikov2 M)) (hC : IsCompact C) :
    ∃ k : ℕ, C ⊆ Set.range (toP k) := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ k : ℕ, ∃ m > k, ∃ y ∈ C, y ∈ Set.range (toP m) ∧ y ∉ Set.range (toP k) := by
    intro k
    obtain ⟨y, hyC, hyk⟩ := Set.not_subset.mp (hnot k)
    obtain ⟨⟨m, x⟩, rfl⟩ := Quotient.exists_rep y
    have hmk : k < m := by
      by_contra hle
      have hmk' : m ≤ k := not_lt.mp hle
      exact hyk ⟨seqIncl hmk' x, congrFun (congrArg DFunLike.coe (toP_comp_seqIncl hmk')) x⟩
    exact ⟨m, hmk, Quotient.mk (postnikovSetoid M) ⟨m, x⟩, hyC, ⟨x, rfl⟩, hyk⟩
  let ks : ℕ → ℕ := Nat.rec 0 (fun _ k => (hstep k).choose)
  let ys (r : ℕ) : Postnikov2 M := (hstep (ks r)).choose_spec.2.choose
  have hks_inc : ∀ r, ks r < ks (r + 1) := fun r => (hstep (ks r)).choose_spec.1
  have hks_ge : ∀ r, r ≤ ks r := by
    intro r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih => have := hks_inc r; omega
  have hys_mem : ∀ r, ys r ∈ C := fun r => (hstep (ks r)).choose_spec.2.choose_spec.1
  have hys_not : ∀ r, ys r ∉ Set.range (toP (ks r)) :=
    fun r => (hstep (ks r)).choose_spec.2.choose_spec.2.2
  have hys_in_next : ∀ r, ys r ∈ Set.range (toP (ks (r + 1))) :=
    fun r => (hstep (ks r)).choose_spec.2.choose_spec.2.1
  have htail_closed : ∀ N : ℕ, IsClosed {p : Postnikov2 M | ∃ r ≥ N, ys r = p} := by
    intro N
    rw [isClosed_iff_postnikov2]
    intro k
    have hfin : (toP k ⁻¹' {p : Postnikov2 M | ∃ r ≥ N, ys r = p}).Finite := by
      have hsub' : toP k ⁻¹' {p : Postnikov2 M | ∃ r ≥ N, ys r = p} ⊆
          toP k ⁻¹' (ys '' (Finset.range k : Set ℕ)) := by
        rintro x ⟨r, _, hr⟩
        have hrk : r < k := by
          by_contra hge
          have hkr : k ≤ ks r := (not_lt.mp hge).trans (hks_ge r)
          exact hys_not r ⟨seqIncl hkr x,
            (congrFun (congrArg DFunLike.coe (toP_comp_seqIncl hkr)) x).trans hr.symm⟩
        exact ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr hrk), hr⟩
      exact ((Finset.finite_toSet _).image ys |>.preimage (toP_injective k).injOn).subset hsub'
    exact hfin.isClosed
  let U (N : ℕ) : Set (Postnikov2 M) := {p | ∃ r ≥ N, ys r = p}ᶜ
  have hU_open : ∀ N, IsOpen (U N) := fun N => (htail_closed N).isOpen_compl
  have hU_cov : C ⊆ ⋃ N, U N := by
    intro p _
    by_contra hnotU
    have hallN : ∀ N : ℕ, ∃ r ≥ N, ys r = p := by
      intro N
      by_contra hnone
      exact hnotU (mem_iUnion.mpr ⟨N, hnone⟩)
    obtain ⟨r₀, _, hr₀⟩ := hallN 0
    obtain ⟨r₁, hr₁ge, hr₁⟩ := hallN (r₀ + 1)
    have hks_le : ks (r₀ + 1) ≤ ks r₁ := by
      have hmono : Monotone ks := monotone_nat_of_le_succ fun r => (hks_inc r).le
      exact hmono hr₁ge
    obtain ⟨x, hx⟩ := hys_in_next r₀
    exact hys_not r₁ ⟨seqIncl hks_le x,
      (congrFun (congrArg DFunLike.coe (toP_comp_seqIncl hks_le)) x).trans (hx.trans (hr₀.trans hr₁.symm))⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU_open hU_cov
  let N := s.sup id + 1
  have hmem : ys N ∈ ⋃ n ∈ s, U n := hs (hys_mem N)
  obtain ⟨n, hns, hyn⟩ := mem_iUnion₂.mp hmem
  have hnle : n ≤ N := (Finset.le_sup (f := id) hns).trans (Nat.le_succ _)
  exact hyn ⟨N, hnle, rfl⟩

lemma factor_of_compact {M C : Type} [TopologicalSpace M] [T1Space M]
    [TopologicalSpace C] [CompactSpace C] (g : C(C, Postnikov2 M)) :
    ∃ (k : ℕ) (g' : C(C, SeqX M k)), (toP k).comp g' = g := by
  obtain ⟨k, hk⟩ := compact_subset_range_toP (Set.range g) (isCompact_range g.continuous)
  have hex : ∀ c : C, ∃ x : SeqX M k, toP k x = g c := fun c => hk ⟨c, rfl⟩
  let g'fun : C → SeqX M k := fun c => (hex c).choose
  have hg'eq : (toP k) ∘ g'fun = g := funext fun c => (hex c).choose_spec
  have hg'cont : Continuous g'fun :=
    (isClosedEmbedding_toP k).isInducing.continuous_iff.mpr (hg'eq.symm ▸ g.continuous)
  exact ⟨k, ⟨g'fun, hg'cont⟩, ContinuousMap.ext fun c => (hex c).choose_spec⟩

lemma simplyConnectedSpace_postnikov2 (M : Type) [TopologicalSpace M] [T1Space M]
    [SimplyConnectedSpace M] : SimplyConnectedSpace (Postnikov2 M) := by
  have hPC : PathConnectedSpace (Postnikov2 M) := by
    obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
    refine ⟨⟨toP 0 m₀⟩, fun p q => ?_⟩
    obtain ⟨⟨k₁, x₁⟩, rfl⟩ := Quotient.exists_rep p
    obtain ⟨⟨k₂, x₂⟩, rfl⟩ := Quotient.exists_rep q
    let k := max k₁ k₂
    have j1 : toP k₁ x₁ = toP k (seqIncl (le_max_left k₁ k₂) x₁) :=
      (congrFun (congrArg DFunLike.coe (toP_comp_seqIncl (le_max_left k₁ k₂))) x₁).symm
    have j2 : toP k₂ x₂ = toP k (seqIncl (le_max_right k₁ k₂) x₂) :=
      (congrFun (congrArg DFunLike.coe (toP_comp_seqIncl (le_max_right k₁ k₂))) x₂).symm
    change Joined (toP k₁ x₁) (toP k₂ x₂)
    rw [j1, j2]
    exact (PathConnectedSpace.joined (seqIncl (le_max_left k₁ k₂) x₁)
      (seqIncl (le_max_right k₁ k₂) x₂)).map (toP k).continuous
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hPC, fun x γ => ?_⟩
  obtain ⟨k, γ', hγ'⟩ := factor_of_compact γ.toContinuousMap
  have h0 : toP k (γ' 0) = x := (congrFun (congrArg DFunLike.coe hγ') 0).trans γ.source
  have h1 : toP k (γ' 1) = x := (congrFun (congrArg DFunLike.coe hγ') 1).trans γ.target
  have h01 : γ' 0 = γ' 1 := toP_injective k (h0.trans h1.symm)
  let loopk : Path (γ' 0) (γ' 0) := ⟨γ', rfl, h01.symm⟩
  have hnull : Path.Homotopic loopk (Path.refl (γ' 0)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hmap := hnull.map (toP k)
  have heq1 : loopk.map (toP k).continuous = γ.cast h0 h0 := by
    ext t; exact congrFun (congrArg DFunLike.coe hγ') t
  have heq2 : (Path.refl (γ' 0)).map (toP k).continuous = (Path.refl x).cast h0 h0 := by
    ext t; exact h0
  rw [heq1, heq2] at hmap
  exact hmap

lemma sphere_nullhomotopic_postnikov2 (M : Type) [TopologicalSpace M] [T1Space M]
    (n : ℕ) (hn : 3 ≤ n) (g : C(Sphere n, Postnikov2 M)) :
    ∃ p : Postnikov2 M, g.Homotopic (.const _ p) := by
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨k, g', hg'⟩ := factor_of_compact g
  obtain ⟨q, hq⟩ := sphere_nullhomotopic_in_step hn g'
  refine ⟨toP (k + 1) q, ?_⟩
  have hcomp : g = (toP (k + 1)).comp ((stepInc k).comp g') := by
    rw [← ContinuousMap.comp_assoc, toP_comp_stepInc, hg']
  rw [hcomp]
  exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (toP (k + 1))) hq

private def extSeqFun {M K : Type} [TopologicalSpace M] [TopologicalSpace K]
    (hK : ∀ n ≥ 3, ∀ g : C(Sphere n, K), ∃ k, g.Homotopic (.const _ k))
    (f : C(M, K)) : (k : ℕ) → C(SeqX M k, K)
  | 0 => f
  | k + 1 => (extend_step hK (extSeqFun hK f k)).choose

lemma extend_postnikov2 {M K : Type} [TopologicalSpace M] [TopologicalSpace K]
    (hK : ∀ n ≥ 3, ∀ g : C(Sphere n, K), ∃ k, g.Homotopic (.const _ k))
    (f : C(M, K)) :
    ∃ g : C(Postnikov2 M, K), (g.comp (toP 0)).Homotopic f := by
  have hext_step : ∀ k, (extSeqFun hK f (k + 1)).comp (stepInc k) = extSeqFun hK f k :=
    fun k => (extend_step hK (extSeqFun hK f k)).choose_spec
  have hext_incl : ∀ {k m : ℕ} (h : k ≤ m), (extSeqFun hK f m).comp (seqIncl h) = extSeqFun hK f k := by
    intro k m h
    induction m with
    | zero =>
        have hk : k = 0 := Nat.eq_zero_of_le_zero h
        subst hk; rfl
    | succ m ihm =>
        by_cases hkm : k = m + 1
        · subst hkm; rw [seqIncl_refl]; ext x; rfl
        · have h' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h hkm)
          rw [seqIncl_succ h', ← ContinuousMap.comp_assoc, hext_step m, ihm h']
  let gfun : Postnikov2 M → K :=
    Quotient.lift (fun a : Σ k : ℕ, SeqX M k => extSeqFun hK f a.1 a.2) (by
      rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ⟨n, h1, h2, heq⟩
      have e1 := congrFun (congrArg DFunLike.coe (hext_incl h1)) x₁
      have e2 := congrFun (congrArg DFunLike.coe (hext_incl h2)) x₂
      exact e1.symm.trans ((congrArg (extSeqFun hK f n) heq).trans e2))
  have hgcont : Continuous gfun :=
    Continuous.quotient_lift (continuous_sigma fun k => (extSeqFun hK f k).continuous) _
  refine ⟨⟨gfun, hgcont⟩, ?_⟩
  have hcomp : (⟨gfun, hgcont⟩ : C(Postnikov2 M, K)).comp (toP 0) = f := by
    ext x; rfl
  rw [hcomp]
  exact ContinuousMap.Homotopic.refl f

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

noncomputable section PostnikovHomology

open Set Metric TopologicalSpace ContinuousMap Topology CategoryTheory Limits AlgebraicTopology
open scoped unitInterval BigOperators Classical

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

/-! Sphere vanishing in degrees 1 and 2 for high-dimensional spheres -/

lemma sphere_pathConnected (m : ℕ) :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 2))) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2 :=
      finrank_euclideanSpace_fin
    rw [← Module.finrank_eq_rank, hfin]
    norm_cast
    omega
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)

lemma sphere_H1_isZero (m : ℕ) :
    IsZero (integralHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1) 1) := by
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (m + 1)
  letI : ContractibleSpace A := hAc
  letI : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1) ⁻¹' A
  let eCover := integralContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := integralHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) := ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := integralHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (integralHomologyZeroAugmentation AB) ≅
        kernel (integralHomologyZeroAugmentation
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) := by
    apply kernel.mapIso (integralHomologyZeroAugmentation AB)
      (integralHomologyZeroAugmentation
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) eH0 (Iso.refl _)
    change CategoryStruct.comp (integralHomologyZeroAugmentation AB) (𝟙 _) = _
    rw [Category.comp_id]
    exact (integralHomologyZeroAugmentation_natural eInter.toFun).symm
  haveI : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    sphere_pathConnected m
  haveI : IsIso (integralHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) :=
    integralHomologyZeroAugmentation_isIso _
  have hker0 : IsZero (kernel (integralHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (kernel.ι _)).mp
    rw [Category.id_comp, Limits.zero_comp]
    apply (cancel_mono (integralHomologyZeroAugmentation _)).mp
    rw [kernel.condition, Limits.zero_comp]
  exact hker0.of_iso (eCover ≪≫ eKernelB ≪≫ eKernelS)

lemma sphere_H2_isZero (m : ℕ) :
    IsZero (integralHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 4))) 1) 2) := by
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (m + 2)
  letI : ContractibleSpace A := hAc
  letI : ContractibleSpace B := hBc
  let e := integralContractibleCoverHomologyIso A B hA hB hcover 0 ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) 1
  exact (sphere_H1_isZero m).of_iso e

/-! Punctured open ball relative homology vanishing for dimension >= 4 -/

def puncturedBall34HomotopyEquiv (n : ℕ) :
    {x : ball (0 : E n) (3 / 4 : ℝ) | x.1 ≠ 0} ≃ₕ Sphere n := by
  let P := {x : ball (0 : E n) (3 / 4 : ℝ) | x.1 ≠ 0}
  have hn (x : P) : ‖x.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
  have hq_mem (x : P) : ‖x.1.1‖⁻¹ • x.1.1 ∈ Sphere n := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn x)]
  let q : C(P, Sphere n) :=
    ⟨fun x => ⟨‖x.1.1‖⁻¹ • x.1.1, hq_mem x⟩,
      (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀ hn).smul
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hq_mem⟩
  have hj_ball (u : Sphere n) : (1 / 2 : ℝ) • u.1 ∈ ball (0 : E n) (3 / 4 : ℝ) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num),
      mem_sphere_zero_iff_norm.mp u.2, mul_one]
    norm_num
  have hj_ne (u : Sphere n) : (1 / 2 : ℝ) • u.1 ≠ 0 :=
    smul_ne_zero (by norm_num) (ne_zero_of_mem_sphere one_ne_zero u)
  let j : C(Sphere n, P) :=
    ⟨fun u => ⟨⟨(1 / 2 : ℝ) • u.1, hj_ball u⟩, hj_ne u⟩,
      (((continuous_const (y := (1 / 2 : ℝ))).smul continuous_subtype_val).subtype_mk hj_ball).subtype_mk hj_ne⟩
  let c (z : I × P) : ℝ := (1 - (z.1 : ℝ)) * ((1 / 2 : ℝ) * ‖z.2.1.1‖⁻¹) + (z.1 : ℝ)
  have hcpos (z : I × P) : 0 < c z := by
    have hnorm : 0 < (1 / 2 : ℝ) * ‖z.2.1.1‖⁻¹ :=
      mul_pos (by norm_num) (inv_pos.mpr (norm_pos_iff.mpr z.2.2))
    by_cases ht : (z.1 : ℝ) = 1
    · simp [c, ht]
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne z.1.2.2 ht)) hnorm) z.1.2.1
  have hc_ball (z : I × P) : c z • z.2.1.1 ∈ ball (0 : E n) (3 / 4 : ℝ) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hcpos z).le]
    have hmul : c z * ‖z.2.1.1‖ = (1 - (z.1 : ℝ)) * (1 / 2 : ℝ) + (z.1 : ℝ) * ‖z.2.1.1‖ := by
      dsimp [c]
      rw [add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ (hn z.2), mul_one]
    rw [hmul]
    have hlt : ‖z.2.1.1‖ < 3 / 4 := mem_ball_zero_iff.mp z.2.1.2
    by_cases ht1 : (z.1 : ℝ) = 1
    · rw [ht1]; linarith
    · have ht_lt : (z.1 : ℝ) < 1 := lt_of_le_of_ne z.1.2.2 ht1
      nlinarith [z.1.2.1, ht_lt, hlt]
  have hc_ne (z : I × P) : c z • z.2.1.1 ≠ 0 := smul_ne_zero (hcpos z).ne' z.2.2
  have hc_cont : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.mul
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).norm.inv₀
          (fun z => hn z.2)))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨⟨c z • z.2.1.1, hc_ball z⟩, hc_ne z⟩
      continuous_toFun :=
        ((hc_cont.smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
            hc_ball).subtype_mk hc_ne
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext
        change c (0, x) • x.1.1 = (1 / 2 : ℝ) • (‖x.1.1‖⁻¹ • x.1.1)
        simp [c, smul_smul]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext
        change c (1, x) • x.1.1 = x.1.1
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (Sphere n) := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    change (‖(1 / 2 : ℝ) • u.1‖⁻¹ • ((1 / 2 : ℝ) • u.1)) = u.1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp u.2,
      mul_one, smul_smul]
    norm_num
  rw [hqj]

lemma ball34_rel_punctured_isZero (n : ℕ) (hn : 3 ≤ n) (q : ℕ) (hq : q = 2 ∨ q = 3) :
    IsZero (integralRelativeHomology ({x : ball (0 : E n) (3 / 4 : ℝ) | x.1 ≠ 0}) q) := by
  let B := ball (0 : E n) (3 / 4 : ℝ)
  let W : Set B := {x : B | x.1 ≠ 0}
  haveI : ContractibleSpace B :=
    (convex_ball (0 : E n) (3 / 4 : ℝ)).contractibleSpace ⟨0, mem_ball_self (by norm_num)⟩
  have hrel : (ComplexShape.down ℕ).Rel q (q - 1) := by
    change (q - 1) + 1 = q
    omega
  let e1 : integralRelativeHomology W q ≅ integralHomology W (q - 1) :=
    (integralPairSequence_shortExact W).δIso q (q - 1) hrel
      (integral_contractible_homology_isZero B q (by omega))
      (integral_contractible_homology_isZero B (q - 1) (by omega))
  let e2 : integralHomology W (q - 1) ≅ integralHomology (Sphere n) (q - 1) :=
    integralHomologyIsoOfHomotopyEquiv (puncturedBall34HomotopyEquiv n) (q - 1)
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  rcases hq with rfl | rfl
  · exact (sphere_H1_isZero (k + 1)).of_iso (e1 ≪≫ e2)
  · exact (sphere_H2_isZero k).of_iso (e1 ≪≫ e2)

/-! Pair homeomorphism invariance of relative homology -/

def integralRelativeChainsIsoOfHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (A : Set X) (B : Set Y) (hAB : ∀ x, x ∈ A ↔ φ x ∈ B) :
    integralRelativeChains A ≅ integralRelativeChains B := by
  let f : C(X, Y) := ⟨φ, φ.continuous⟩
  let g : C(Y, X) := ⟨φ.symm, φ.symm.continuous⟩
  have hf : Set.MapsTo f A B := fun x hx => (hAB x).mp hx
  have hg : Set.MapsTo g B A := fun y hy => (hAB (φ.symm y)).mpr (by simpa using hy)
  refine ⟨integralRelativeMap f hf, integralRelativeMap g hg, ?_, ?_⟩
  · apply (cancel_epi (integralRelativeProjection A)).mp
    rw [Category.comp_id, ← Category.assoc, integralRelativeMap_projection f hf,
      Category.assoc, integralRelativeMap_projection g hg, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp]
    have hcomp : CategoryStruct.comp (TopCat.ofHom f) (TopCat.ofHom g) = 𝟙 (TopCat.of X) := by
      ext x; exact φ.symm_apply_apply x
    rw [hcomp, CategoryTheory.Functor.map_id, Category.id_comp]
  · apply (cancel_epi (integralRelativeProjection B)).mp
    rw [Category.comp_id, ← Category.assoc, integralRelativeMap_projection g hg,
      Category.assoc, integralRelativeMap_projection f hf, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp]
    have hcomp : CategoryStruct.comp (TopCat.ofHom g) (TopCat.ofHom f) = 𝟙 (TopCat.of Y) := by
      ext y; exact φ.apply_symm_apply y
    rw [hcomp, CategoryTheory.Functor.map_id, Category.id_comp]

/-! Clopen chain projection and disjoint open cover relative homology vanishing -/

lemma simplex_mem_clopen {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsClopen S)
    {m : ℕ} (s : C(isp m, X)) (t₀ : isp m) (ht₀ : s t₀ ∈ S) : ∀ t, s t ∈ S := by
  have hcl : IsClopen (s ⁻¹' S) := hS.preimage s.continuous
  rcases isClopen_iff.mp hcl with hemp | huniv
  · exact False.elim ((Set.ext_iff.mp hemp t₀).mp ht₀)
  · intro t; exact (Set.ext_iff.mp huniv t).mpr (Set.mem_univ t)

def ispVertex0 (m : ℕ) : isp m :=
  ⟨fun i : Fin (m + 1) => if i = 0 then (1 : ℝ) else 0, by
    refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

def clopenProjChainF {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsClopen S) (m : ℕ) :
    (ic X).X m ⟶ (ic S).X m :=
  let fAdd : (C(isp m, X) →₀ ULift.{0} ℤ) →+ (ic S).X m :=
    Finsupp.liftAddHom fun s =>
      if h : ∀ t, s t ∈ S then
        (isg (⟨fun t => ⟨s t, h t⟩, s.continuous.subtype_mk h⟩ : C(isp m, S))).hom.toAddMonoidHom
      else 0
  let fLin : (C(isp m, X) →₀ ULift.{0} ℤ) →ₗ[ℤ] (ic S).X m :=
    { toFun := fAdd
      map_add' := fAdd.map_add
      map_smul' := fun r x => by
        simpa only [RingHom.id_apply, Int.cast_id] using map_intCast_smul fAdd ℤ ℤ r x }
  ModuleCat.ofHom (fLin.comp (integralChainCoordinates X m).toLinearMap)

lemma clopenProjChainF_isg {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsClopen S)
    {m : ℕ} (s : C(isp m, X)) (a : ULift.{0} ℤ) :
    clopenProjChainF hS m (isg s a) =
      if h : ∀ t, s t ∈ S then
        isg (⟨fun t => ⟨s t, h t⟩, s.continuous.subtype_mk h⟩ : C(isp m, S)) a
      else 0 := by
  let g : C(isp m, X) → (ULift.{0} ℤ →+ (ic S).X m) := fun s' =>
    if h : ∀ t, s' t ∈ S then
      (isg (⟨fun t => ⟨s' t, h t⟩, s'.continuous.subtype_mk h⟩ : C(isp m, S))).hom.toAddMonoidHom
    else 0
  change Finsupp.liftAddHom g (integralChainCoordinates X m (isg s a)) = _
  rw [integralChainCoordinates_generator, Finsupp.liftAddHom_apply_single]
  dsimp only [g]
  split_ifs <;> rfl

def clopenProjChain {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsClopen S) :
    ic X ⟶ ic S where
  f := clopenProjChainF hS
  comm' := by
    intro i j hij
    have hij' : j + 1 = i := hij
    subst hij'
    ext c
    rw [integral_chain_finite_representation (j + 1) c]
    simp only [ConcreteCategory.comp_apply, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    set a := integralChainCoordinates X (j + 1) c s
    have hbdX : (ic X).d (j + 1) j (isg s a) =
        ∑ k : Fin (j + 2), ((-1 : ℤ) ^ k.val) • isg (s.comp (integralSimplexFace j k)) a := by
      have h := congrArg (fun f => f a) (integralSingularGenerator_boundary s)
      simpa [ConcreteCategory.comp_apply, ModuleCat.hom_sum] using h
    rw [hbdX, map_sum, clopenProjChainF_isg]
    by_cases hs : ∀ t, s t ∈ S
    · rw [dif_pos hs]
      let sS : C(isp (j + 1), S) := ⟨fun t => ⟨s t, hs t⟩, s.continuous.subtype_mk hs⟩
      have hbdS : (ic S).d (j + 1) j (isg sS a) =
          ∑ k : Fin (j + 2), ((-1 : ℤ) ^ k.val) • isg (sS.comp (integralSimplexFace j k)) a := by
        have h := congrArg (fun f => f a) (integralSingularGenerator_boundary sS)
        simpa [ConcreteCategory.comp_apply, ModuleCat.hom_sum] using h
      rw [hbdS]
      apply Finset.sum_congr rfl
      intro k _
      have hsk : ∀ t, (s.comp (integralSimplexFace j k)) t ∈ S := fun t => hs _
      rw [map_zsmul, clopenProjChainF_isg, dif_pos hsk]
      rfl
    · rw [dif_neg hs, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hsk : ¬ ∀ t, (s.comp (integralSimplexFace j k)) t ∈ S := by
        intro hmem
        exact hs (simplex_mem_clopen hS s (integralSimplexFace j k (ispVertex0 j)) (hmem (ispVertex0 j)))
      rw [map_zsmul, clopenProjChainF_isg, dif_neg hsk]
      exact zsmul_zero ((-1 : ℤ) ^ k.val)

lemma disjoint_open_cover_relative_isZero
    {V ι : Type} [TopologicalSpace V] (Vi : ι → Set V)
    (hopen : ∀ i, IsOpen (Vi i)) (hdisj : Pairwise (fun i j => Disjoint (Vi i) (Vi j)))
    (hcov : (⋃ i, Vi i) = Set.univ) (A : Set V) (q : ℕ)
    (hzero : ∀ i, IsZero (integralRelativeHomology ((Subtype.val : Vi i → V) ⁻¹' A) q)) :
    IsZero (integralRelativeHomology A q) := by
  classical
  have hclopen : ∀ i, IsClopen (Vi i) := by
    intro i
    refine ⟨?_, hopen i⟩
    rw [← isOpen_compl_iff]
    have hcompl : (Vi i)ᶜ = ⋃ (j : ι) (_ : j ≠ i), Vi j := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      constructor
      · intro hxi
        have hx : x ∈ ⋃ j, Vi j := by rw [hcov]; exact mem_univ x
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
        exact ⟨j, fun hji => hxi (hji ▸ hxj), hxj⟩
      · rintro ⟨j, hji, hxj⟩ hxi
        exact Set.disjoint_left.mp (hdisj hji) hxj hxi
    rw [hcompl]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hopen j
  let Ai (i : ι) : Set (Vi i) := (Subtype.val : Vi i → V) ⁻¹' A
  let inclV (i : ι) : C(Vi i, V) := ⟨Subtype.val, continuous_subtype_val⟩
  have hinclV (i : ι) : Set.MapsTo (inclV i) (Ai i) A := fun _ hx => hx
  let inclRel (i : ι) : integralRelativeChains (Ai i) ⟶ integralRelativeChains A :=
    integralRelativeMap (inclV i) (hinclV i)
  let projRel (i : ι) : integralRelativeChains A ⟶ integralRelativeChains (Ai i) :=
    let hSA : IsClopen ((Subtype.val : A → V) ⁻¹' Vi i) :=
      (hclopen i).preimage continuous_subtype_val
    let eA : C(((Subtype.val : A → V) ⁻¹' Vi i : Set A), Ai i) :=
      ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩,
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
    cokernel.map (integralSubspaceChains A) (integralSubspaceChains (Ai i))
      (CategoryStruct.comp (clopenProjChain hSA) (integralChainsFunctor.map (TopCat.ofHom eA)))
      (clopenProjChain (hclopen i)) (by
        ext m c
        rw [integral_chain_finite_representation m c]
        simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, map_sum]
        apply Finset.sum_congr rfl
        intro s _
        set a := integralChainCoordinates A m c s
        let incA : C(A, V) := ⟨Subtype.val, continuous_subtype_val⟩
        have h1 : (integralSubspaceChains A).f m (isg s a) = isg (incA.comp s) a := by
          have h := congrArg (fun f => f a) (integralSingularGenerator_map s incA)
          simpa only [integralSubspaceChains, ConcreteCategory.comp_apply] using h
        rw [h1]
        change clopenProjChainF (hclopen i) m (isg (incA.comp s) a) =
          (integralSubspaceChains (Ai i)).f m ((integralChainsFunctor.map (TopCat.ofHom eA)).f m
            (clopenProjChainF hSA m (isg s a)))
        rw [clopenProjChainF_isg, clopenProjChainF_isg]
        by_cases hs : ∀ t, (incA.comp s) t ∈ Vi i
        · have hs' : ∀ t, s t ∈ (Subtype.val : A → V) ⁻¹' Vi i := hs
          rw [dif_pos hs, dif_pos hs']
          let sA : C(isp m, (Subtype.val : A → V) ⁻¹' Vi i) :=
            ⟨fun t => ⟨s t, hs' t⟩, s.continuous.subtype_mk hs'⟩
          have h2 : (integralChainsFunctor.map (TopCat.ofHom eA)).f m (isg sA a) =
              isg (eA.comp sA) a := by
            have h := congrArg (fun f => f a) (integralSingularGenerator_map sA eA)
            simpa only [ConcreteCategory.comp_apply] using h
          rw [h2]
          have h3 : (integralSubspaceChains (Ai i)).f m (isg (eA.comp sA) a) =
              isg ((⟨Subtype.val, continuous_subtype_val⟩ : C(Ai i, Vi i)).comp
                (eA.comp sA)) a := by
            have h := congrArg (fun f => f a) (integralSingularGenerator_map
              (eA.comp sA) (⟨Subtype.val, continuous_subtype_val⟩ : C(Ai i, Vi i)))
            simpa only [integralSubspaceChains, ConcreteCategory.comp_apply] using h
          rw [h3]
          rfl
        · have hs' : ¬ ∀ t, s t ∈ (Subtype.val : A → V) ⁻¹' Vi i := hs
          rw [dif_neg hs, dif_neg hs', map_zero, map_zero])
  have hproj_incl (i : ι) :
      CategoryStruct.comp (integralRelativeProjection A)
        (CategoryStruct.comp (projRel i) (inclRel i)) =
      CategoryStruct.comp
        (CategoryStruct.comp (clopenProjChain (hclopen i)) (integralSubspaceChains (Vi i)))
        (integralRelativeProjection A) := by
    rw [← Category.assoc]
    have h1 : CategoryStruct.comp (integralRelativeProjection A) (projRel i) =
        CategoryStruct.comp (clopenProjChain (hclopen i)) (integralRelativeProjection (Ai i)) :=
      cokernel.π_desc _ _ _
    rw [h1, Category.assoc]
    dsimp only [inclRel]
    rw [integralRelativeMap_projection (inclV i) (hinclV i), Category.assoc]
    rfl
  let K := integralRelativeChains A
  rw [IsZero.iff_id_eq_zero]
  ext α
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ q)).mp inferInstance α
  have hepiπ : Epi ((integralRelativeProjection A).f q) := by
    change Epi ((HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).map
      (cokernel.π (integralSubspaceChains A)))
    infer_instance
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective ((integralRelativeProjection A).f q)).mp
    hepiπ (K.iCycles q z)
  have hidx : ∀ s : C(isp q, V), ∃ i : ι, s (ispVertex0 q) ∈ Vi i := by
    intro s
    have hmem : s (ispVertex0 q) ∈ ⋃ i, Vi i := by rw [hcov]; exact mem_univ _
    exact mem_iUnion.mp hmem
  let S := (integralChainCoordinates V q c).support
  let J : Finset ι := S.image (fun s => (hidx s).choose)
  let Φ : K ⟶ K := ∑ i ∈ J, CategoryStruct.comp (projRel i) (inclRel i)
  have hc_sum : (∑ i ∈ J, CategoryStruct.comp (clopenProjChain (hclopen i))
      (integralSubspaceChains (Vi i))).f q c = c := by
    have hsum_f : (∑ i ∈ J, CategoryStruct.comp (clopenProjChain (hclopen i))
        (integralSubspaceChains (Vi i))).f q =
        ∑ i ∈ J, (CategoryStruct.comp (clopenProjChain (hclopen i))
          (integralSubspaceChains (Vi i))).f q :=
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).map_sum _ J
    have hsum_apply : ∀ (T : Finset ι) (g : ι → ((ic V).X q ⟶ (ic V).X q)),
        (∑ i ∈ T, g i) c = ∑ i ∈ T, g i c := by
      intro T g
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (g a + ∑ x ∈ s, g x).hom c = (g a).hom c + ∑ x ∈ s, (g x).hom c
          rw [ModuleCat.hom_add, LinearMap.add_apply, ih]
    rw [hsum_f, hsum_apply]
    conv_rhs => rw [integral_chain_finite_representation q c]
    have hlhs : ∀ i ∈ J,
        (CategoryStruct.comp (clopenProjChain (hclopen i)) (integralSubspaceChains (Vi i))).f q c =
          ∑ s ∈ S, (if (hidx s).choose = i then isg s (integralChainCoordinates V q c s) else 0) := by
      intro i _
      conv_lhs => rw [integral_chain_finite_representation q c]
      simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, map_sum]
      apply Finset.sum_congr rfl
      intro s _
      set a := integralChainCoordinates V q c s
      change (integralSubspaceChains (Vi i)).f q (clopenProjChainF (hclopen i) q (isg s a)) = _
      rw [clopenProjChainF_isg]
      by_cases hi : (hidx s).choose = i
      · subst hi
        have hs : ∀ t, s t ∈ Vi (hidx s).choose :=
          simplex_mem_clopen (hclopen _) s (ispVertex0 q) (hidx s).choose_spec
        rw [dif_pos hs, if_pos rfl]
        have hmap := congrArg (fun f => f a)
          (integralSingularGenerator_map (⟨fun t => ⟨s t, hs t⟩, s.continuous.subtype_mk hs⟩ : C(isp q, Vi _))
            (inclV _))
        have hcomp : (inclV (hidx s).choose).comp
            (⟨fun t => ⟨s t, hs t⟩, s.continuous.subtype_mk hs⟩ : C(isp q, Vi _)) = s := by
          ext t; rfl
        rw [hcomp] at hmap
        simpa only [integralSubspaceChains, ConcreteCategory.comp_apply] using hmap
      · have hnot : ¬ ∀ t, s t ∈ Vi i := by
          intro hmem
          exact Set.disjoint_left.mp (hdisj hi) (hidx s).choose_spec (hmem (ispVertex0 q))
        rw [dif_neg hnot, map_zero, if_neg hi]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_ite_eq J (hidx s).choose, if_pos (Finset.mem_image_of_mem _ hs)]
  have hΦz : Φ.f q (K.iCycles q z) = K.iCycles q z := by
    rw [← hc]
    have hcomp_eq : CategoryStruct.comp (integralRelativeProjection A) Φ =
        CategoryStruct.comp
          (∑ i ∈ J, CategoryStruct.comp (clopenProjChain (hclopen i)) (integralSubspaceChains (Vi i)))
          (integralRelativeProjection A) := by
      simp only [Φ, Preadditive.comp_sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun i _ => hproj_incl i
    have happ := congrArg (fun f => f.f q c) hcomp_eq
    simpa only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hc_sum] using happ
  have hcycles : HomologicalComplex.cyclesMap Φ q z = z := by
    apply (ModuleCat.mono_iff_injective (K.iCycles q)).mp inferInstance
    have hi := congrArg (fun f => f z) (HomologicalComplex.cyclesMap_i Φ q)
    simpa only [ConcreteCategory.comp_apply, hΦz] using hi
  have hhom_fix : HomologicalComplex.homologyMap Φ q (K.homologyπ q z) = K.homologyπ q z := by
    have hn := congrArg (fun f => f z) (HomologicalComplex.homologyπ_naturality (φ := Φ) (i := q))
    simpa only [ConcreteCategory.comp_apply, hcycles] using hn
  have hhom_zero : HomologicalComplex.homologyMap Φ q = 0 := by
    change ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).map
      (∑ i ∈ J, CategoryStruct.comp (projRel i) (inclRel i))) = 0
    rw [CategoryTheory.Functor.map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [CategoryTheory.Functor.map_comp]
    have hz : (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).map (projRel i) = 0 :=
      (hzero i).eq_of_tgt _ 0
    rw [hz, Limits.zero_comp]
  change K.homologyπ q z = 0
  rw [← hhom_fix, hhom_zero]
  rfl

/-! One-step H_2 isomorphism for `incStep : X -> Step X` -/

lemma step_homology2_isIso (X : Type) [TopologicalSpace X] :
    IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (@incStep X _))) 2) := by
  let U := StepU X
  let V := StepV X
  have hU : IsOpen U := isOpen_StepU X
  have hV : IsOpen V := isOpen_StepV X
  have hcov : U ∪ V = Set.univ := stepU_union_stepV X
  -- Relative homology of (V, V ∩ U) vanishes in degrees 2 and 3
  have hrelV : ∀ q, q = 2 ∨ q = 3 →
      IsZero (integralRelativeHomology ((Subtype.val : V → Step X) ⁻¹' U) q) := by
    intro q hq
    let Vi (i : Idx X) : Set V := (Subtype.val : V → Step X) ⁻¹' StepVi i
    have hVi_open : ∀ i, IsOpen (Vi i) := fun i => (isOpen_StepVi i).preimage continuous_subtype_val
    have hVi_disj : Pairwise (fun i j => Disjoint (Vi i) (Vi j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact Set.disjoint_left.mp (pairwise_disjoint_StepVi X hij) hxi hxj
    have hVi_cov : (⋃ i, Vi i) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨i, hi⟩ := mem_iUnion.mp x.2
      exact ⟨i, hi⟩
    refine disjoint_open_cover_relative_isZero Vi hVi_open hVi_disj hVi_cov
      ((Subtype.val : V → Step X) ⁻¹' U) q fun i => ?_
    -- Pair homeomorphism between ball(0, 3/4) and Vi i
    let emb : ball (0 : E i.1.1) (3 / 4 : ℝ) → Vi i := fun y =>
      ⟨⟨Step.cell i ⟨y.1, ball_subset_ball (by norm_num) y.2⟩,
        mem_iUnion.mpr ⟨i, ⟨y.1, ball_subset_ball (by norm_num) y.2⟩,
          mem_ball_zero_iff.mp y.2, rfl⟩⟩,
        ⟨⟨y.1, ball_subset_ball (by norm_num) y.2⟩, mem_ball_zero_iff.mp y.2, rfl⟩⟩
    have hemb_cont : Continuous emb :=
      (((cellOpen i).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _).subtype_mk _
    have hemb_bij : Function.Bijective emb := by
      constructor
      · intro a b h
        have h1 : Step.cell i ⟨a.1, ball_subset_ball (by norm_num) a.2⟩ =
            Step.cell i ⟨b.1, ball_subset_ball (by norm_num) b.2⟩ :=
          congrArg (fun z : Vi i => z.1.1) h
        have h2 : (⟨a.1, ball_subset_ball (by norm_num) a.2⟩ : OpenDisk i.1.1) =
            ⟨b.1, ball_subset_ball (by norm_num) b.2⟩ :=
          (isOpenEmbedding_cellOpen i).injective h1
        exact Subtype.ext (congrArg (fun z : OpenDisk i.1.1 => z.1) h2)
      · rintro ⟨⟨p, hpV⟩, ⟨y, hy34, hy_eq⟩⟩
        refine ⟨⟨y.1, mem_ball_zero_iff.mpr hy34⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact hy_eq
    have hemb_open : IsOpenMap emb := by
      intro W hW
      obtain ⟨O, hOopen, hOW⟩ := isOpen_induced_iff.mp hW
      have hopenStep : IsOpen (cellOpen i '' {y : OpenDisk i.1.1 | y.1 ∈ O ∧ ‖y.1‖ < 3 / 4}) :=
        (isOpenEmbedding_cellOpen i).isOpenMap _
          ((hOopen.preimage continuous_subtype_val).inter
            (isOpen_lt continuous_subtype_val.norm continuous_const))
      have heq : emb '' W = (Subtype.val ∘ Subtype.val : Vi i → Step X) ⁻¹'
          (cellOpen i '' {y : OpenDisk i.1.1 | y.1 ∈ O ∧ ‖y.1‖ < 3 / 4}) := by
        ext z
        constructor
        · rintro ⟨y, hyW, rfl⟩
          exact ⟨⟨y.1, ball_subset_ball (by norm_num) y.2⟩,
            ⟨by rw [← hOW] at hyW; exact hyW, mem_ball_zero_iff.mp y.2⟩, rfl⟩
        · rintro ⟨y, ⟨hyO, hy34⟩, hyz⟩
          refine ⟨⟨y.1, mem_ball_zero_iff.mpr hy34⟩, by rw [← hOW]; exact hyO, ?_⟩
          apply Subtype.ext; apply Subtype.ext; exact hyz
      rw [heq]
      exact hopenStep.preimage (continuous_subtype_val.comp continuous_subtype_val)
    let φ : ball (0 : E i.1.1) (3 / 4 : ℝ) ≃ₜ Vi i :=
      (IsOpenEmbedding.of_continuous_injective_isOpenMap hemb_cont hemb_bij.1 hemb_open).toHomeomorphOfSurjective
        hemb_bij.2
    have hAB : ∀ y : ball (0 : E i.1.1) (3 / 4 : ℝ),
        y ∈ {x : ball (0 : E i.1.1) (3 / 4 : ℝ) | x.1 ≠ 0} ↔
        φ y ∈ (Subtype.val : Vi i → V) ⁻¹' ((Subtype.val : V → Step X) ⁻¹' U) := by
      intro y
      change y.1 ≠ 0 ↔ ∀ j : Idx X, Step.cell i ⟨y.1, _⟩ ≠ Center j
      simp only [ne_eq, cell_eq_center_iff]
      exact ⟨fun hy j hj => hy hj.2, fun h hy0 => h i ⟨rfl, hy0⟩⟩
    let eIso := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapIso
      (integralRelativeChainsIsoOfHomeo φ _ _ hAB)
    exact (ball34_rel_punctured_isZero i.1.1 i.1.2 q hq).of_iso eIso.symm
  -- Excision gives H_q(Step X, U) = 0 for q = 2, 3
  have hrelStep : ∀ q, q = 2 ∨ q = 3 → IsZero (integralRelativeHomology U q) := by
    intro q hq
    let exc := integral_open_cover_excision U V hU hV hcov q
    exact (hrelV q hq).of_iso (asIso (HomologicalComplex.homologyMap
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(V, Step X))
        (A := (Subtype.val : V → Step X) ⁻¹' U) (B := U) (fun _ hb => hb)) q)).symm
  -- Pair LES for (Step X, U) gives IsIso (H_2(U) -> H_2(Step X))
  let S := integralPairSequence_shortExact U
  have hmonoU : Mono (HomologicalComplex.homologyMap (integralSubspaceChains U) 2) :=
    (S.homology_exact₁ 3 2 rfl).mono_g ((hrelStep 3 (Or.inr rfl)).eq_of_src _ _)
  have hepiU : Epi (HomologicalComplex.homologyMap (integralSubspaceChains U) 2) :=
    (S.homology_exact₂ 2).epi_f ((hrelStep 2 (Or.inl rfl)).eq_of_tgt _ _)
  have hIsoU : IsIso (HomologicalComplex.homologyMap (integralSubspaceChains U) 2) := by
    letI := hmonoU; letI := hepiU
    exact isIso_of_mono_of_epi _
  -- Homotopy equivalence X ≃ₕ U gives IsIso (H_2(X) -> H_2(U))
  let eXU := integralHomologyIsoOfHomotopyEquiv (stepUHomotopyEquiv X) 2
  have hIsoXU : IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (incStepU X))) 2) := by
    change IsIso eXU.hom
    infer_instance
  -- Compose X -> U -> Step X
  have hcomp : (@incStep X _) = (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Step X)).comp (incStepU X) := by
    ext x; rfl
  have hmap : HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom (@incStep X _))) 2 =
      CategoryStruct.comp
        (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom (incStepU X))) 2)
        (HomologicalComplex.homologyMap (integralSubspaceChains U) 2) := by
    rw [← HomologicalComplex.homologyMap_comp]
    change HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom (@incStep X _))) 2 =
      HomologicalComplex.homologyMap
        (CategoryStruct.comp (integralChainsFunctor.map (TopCat.ofHom (incStepU X)))
          (integralChainsFunctor.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Step X))))) 2
    rw [← CategoryTheory.Functor.map_comp]
    have htop : CategoryStruct.comp (TopCat.ofHom (incStepU X))
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Step X))) =
        TopCat.ofHom (@incStep X _) := by
      ext x; rfl
    rw [htop]
  rw [hmap]
  letI := hIsoXU; letI := hIsoU
  infer_instance

/-! Sequential colimit H_2 isomorphism for `toP 0 : M -> Postnikov2 M` -/

lemma postnikov2_homology2_isIso (M : Type) [TopologicalSpace M] [T1Space M] :
    IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (toP (M := M) 0))) 2) := by
  -- Every seqIncl (0 ≤ m) induces an H_2-isomorphism
  have hseqIso : ∀ m : ℕ, IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (seqIncl (M := M) (Nat.zero_le m)))) 2) := by
    intro m
    induction m with
    | zero =>
        rw [seqIncl_refl]
        have : TopCat.ofHom (ContinuousMap.id (SeqX M 0)) = 𝟙 (TopCat.of (SeqX M 0)) := rfl
        rw [this, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
        infer_instance
    | succ m ihm =>
        rw [seqIncl_succ (Nat.zero_le m)]
        have hcomp : TopCat.ofHom ((stepInc (M := M) m).comp (seqIncl (Nat.zero_le m))) =
            CategoryStruct.comp (TopCat.ofHom (seqIncl (M := M) (Nat.zero_le m)))
              (TopCat.ofHom (stepInc (M := M) m)) := rfl
        rw [hcomp, CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp]
        have hstep : IsIso (HomologicalComplex.homologyMap
            (integralChainsFunctor.map (TopCat.ofHom (stepInc (M := M) m))) 2) :=
          step_homology2_isIso (SeqX M m)
        infer_instance
  let toPChain (k : ℕ) : ic (SeqX M k) ⟶ ic (Postnikov2 M) :=
    integralChainsFunctor.map (TopCat.ofHom (toP (M := M) k))
  have hmono_toP : ∀ k : ℕ, Mono (toPChain k) := by
    intro k
    let j : TopCat.of (SeqX M k) ⟶ TopCat.of (Postnikov2 M) := TopCat.ofHom (toP (M := M) k)
    have : Mono j := (TopCat.mono_iff_injective j).mpr (toP_injective k)
    change Mono (integralChainsFunctor.map j)
    infer_instance
  -- Finite-stage factoring for any singular chain in Postnikov2 M
  have hfactor : ∀ (q : ℕ) (c : (ic (Postnikov2 M)).X q),
      ∃ (N : ℕ) (c' : (ic (SeqX M N)).X q), (toPChain N).f q c' = c := by
    intro q c
    let S := (integralChainCoordinates (Postnikov2 M) q c).support
    have hlift : ∀ s : C(isp q, Postnikov2 M),
        ∃ (k : ℕ) (s' : C(isp q, SeqX M k)), (toP k).comp s' = s :=
      fun s => factor_of_compact s
    let N : ℕ := S.sup (fun s => (hlift s).choose)
    let liftAtN (s : C(isp q, Postnikov2 M)) (hs : s ∈ S) : C(isp q, SeqX M N) :=
      (seqIncl (Finset.le_sup (f := fun s => (hlift s).choose) hs)).comp (hlift s).choose_spec.choose
    have hliftAtN : ∀ s (hs : s ∈ S), (toP N).comp (liftAtN s hs) = s := by
      intro s hs
      dsimp only [liftAtN]
      rw [← ContinuousMap.comp_assoc, toP_comp_seqIncl]
      exact (hlift s).choose_spec.choose_spec
    let c' : (ic (SeqX M N)).X q :=
      ∑ s ∈ S.attach, isg (liftAtN s.1 s.2) (integralChainCoordinates (Postnikov2 M) q c s.1)
    refine ⟨N, c', ?_⟩
    conv_rhs => rw [integral_chain_finite_representation q c]
    dsimp only [c']
    rw [map_sum, ← Finset.sum_attach S]
    apply Finset.sum_congr rfl
    intro s _
    have hmap := congrArg (fun f => f (integralChainCoordinates (Postnikov2 M) q c s.1))
      (integralSingularGenerator_map (liftAtN s.1 s.2) (toP N))
    simp only [ConcreteCategory.comp_apply] at hmap
    exact hmap.trans (by rw [hliftAtN s.1 s.2])
  have htoP_comp (N : ℕ) :
      CategoryStruct.comp (integralChainsFunctor.map (TopCat.ofHom (seqIncl (M := M) (Nat.zero_le N))))
        (toPChain N) = toPChain 0 := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    exact congrArg TopCat.ofHom (toP_comp_seqIncl (Nat.zero_le N))
  -- Prove H_2(toP 0) is injective and surjective
  let K0 := ic (SeqX M 0)
  let KP := ic (Postnikov2 M)
  have hinj : Function.Injective (HomologicalComplex.homologyMap (toPChain 0) 2) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K0.homologyπ 2)).mp inferInstance y
    have hz0 : KP.homologyπ 2 (HomologicalComplex.cyclesMap (toPChain 0) 2 z) = 0 := by
      have hn := congrArg (fun f => f z) (HomologicalComplex.homologyπ_naturality (φ := toPChain 0) (i := 2))
      simp only [ConcreteCategory.comp_apply] at hn
      exact hn.symm.trans hy
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff KP 2 _).mp hz0
    obtain ⟨N, b', hb'⟩ := hfactor 3 b
    let KN := ic (SeqX M N)
    let jN := integralChainsFunctor.map (TopCat.ofHom (seqIncl (M := M) (Nat.zero_le N)))
    have hmonoN : Mono ((toPChain N).f 2) := by
      have := hmono_toP N
      change Mono ((HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map (toPChain N))
      infer_instance
    have hbdN : KN.d 3 2 b' = KN.iCycles 2 (HomologicalComplex.cyclesMap jN 2 z) := by
      apply (ModuleCat.mono_iff_injective ((toPChain N).f 2)).mp hmonoN
      have hcomm := congrArg (fun f => f b') ((toPChain N).comm 3 2)
      simp only [ConcreteCategory.comp_apply] at hcomm
      rw [← hcomm, hb', hb]
      have hi0 := congrArg (fun f => f z) (HomologicalComplex.cyclesMap_i (toPChain 0) 2)
      have hiN := congrArg (fun f => f z) (HomologicalComplex.cyclesMap_i jN 2)
      have hcomp2 := congrArg (fun f => f.f 2 (K0.iCycles 2 z)) (htoP_comp N)
      simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at hi0 hiN hcomp2
      exact hi0.trans (hcomp2.symm.trans (congrArg ((toPChain N).f 2) hiN.symm))
    have hzeroN : HomologicalComplex.homologyMap jN 2 (K0.homologyπ 2 z) = 0 := by
      have hn := congrArg (fun f => f z) (HomologicalComplex.homologyπ_naturality (φ := jN) (i := 2))
      simp only [ConcreteCategory.comp_apply] at hn
      rw [hn]
      exact (integralHomologyπ_eq_zero_iff KN 2 _).mpr ⟨b', hbdN⟩
    have : IsIso (HomologicalComplex.homologyMap jN 2) := hseqIso N
    exact (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap jN 2)).mp inferInstance
      (hzeroN.trans (map_zero _).symm)
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap (toPChain 0) 2) := by
    intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (KP.homologyπ 2)).mp inferInstance y
    obtain ⟨N, c', hc'⟩ := hfactor 2 (KP.iCycles 2 z)
    let KN := ic (SeqX M N)
    let jN := integralChainsFunctor.map (TopCat.ofHom (seqIncl (M := M) (Nat.zero_le N)))
    let n1 := (ComplexShape.down ℕ).next 2
    have hmonoN1 : Mono ((toPChain N).f n1) := by
      have := hmono_toP N
      change Mono ((HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n1).map (toPChain N))
      infer_instance
    have hcyc : (KN.sc 2).g c' = 0 := by
      change KN.d 2 n1 c' = 0
      apply (ModuleCat.mono_iff_injective ((toPChain N).f n1)).mp hmonoN1
      rw [map_zero]
      have hcomm := congrArg (fun f => f c') ((toPChain N).comm 2 n1)
      simp only [ConcreteCategory.comp_apply] at hcomm
      have hzd : KP.d 2 n1 (KP.iCycles 2 z) = 0 := congrArg (fun f => f z) (KP.iCycles_d 2 n1)
      rw [← hcomm, hc', hzd]
    let w : KN.cycles 2 := (KN.sc 2).cyclesMk c' hcyc
    have hw_i : KN.iCycles 2 w = c' := (KN.sc 2).i_cyclesMk c' hcyc
    have hw_map : HomologicalComplex.cyclesMap (toPChain N) 2 w = z := by
      apply (ModuleCat.mono_iff_injective (KP.iCycles 2)).mp inferInstance
      have hi := congrArg (fun f => f w) (HomologicalComplex.cyclesMap_i (toPChain N) 2)
      simp only [ConcreteCategory.comp_apply] at hi
      exact hi.trans (by rw [hw_i, hc'])
    have : IsIso (HomologicalComplex.homologyMap jN 2) := hseqIso N
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap jN 2)).mp
      inferInstance (KN.homologyπ 2 w)
    refine ⟨x, ?_⟩
    have hcompH : HomologicalComplex.homologyMap (toPChain 0) 2 =
        CategoryStruct.comp (HomologicalComplex.homologyMap jN 2)
          (HomologicalComplex.homologyMap (toPChain N) 2) := by
      rw [← HomologicalComplex.homologyMap_comp, htoP_comp N]
    rw [hcompH]
    change HomologicalComplex.homologyMap (toPChain N) 2 (HomologicalComplex.homologyMap jN 2 x) = _
    rw [hx]
    have hn := congrArg (fun f => f w) (HomologicalComplex.homologyπ_naturality (φ := toPChain N) (i := 2))
    simp only [ConcreteCategory.comp_apply] at hn
    exact hn.trans (by rw [hw_map])
  haveI : Mono (HomologicalComplex.homologyMap (toPChain 0) 2) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  haveI : Epi (HomologicalComplex.homologyMap (toPChain 0) 2) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-! Coefficient transport from `ULift.{0} ℤ` to `ℤ` -/

lemma postnikov2_homology2_isIso_int (M : Type) [TopologicalSpace M] [T1Space M] :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (toP (M := M) 0))) := by
  let eLin : ULift.{0} ℤ ≃ₗ[ℤ] ℤ :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eCoeff : integralCoefficient.{0} ≅ ModuleCat.of ℤ ℤ := eLin.toModuleIso
  let eNat := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso eCoeff
  let f : TopCat.of M ⟶ TopCat.of (Postnikov2 M) := TopCat.ofHom (toP (M := M) 0)
  have hnat : CategoryStruct.comp
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj integralCoefficient.{0}).map f)
      (eNat.hom.app (TopCat.of (Postnikov2 M))) =
      CategoryStruct.comp
        (eNat.hom.app (TopCat.of M))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map f) :=
    eNat.hom.naturality f
  have hIso0 : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj integralCoefficient.{0}).map f) :=
    postnikov2_homology2_isIso M
  have hcompIso : IsIso (CategoryStruct.comp (eNat.hom.app (TopCat.of M))
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map f)) := by
    rw [← hnat]
    letI := hIso0
    infer_instance
  exact IsIso.of_isIso_comp_left (eNat.hom.app (TopCat.of M))
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map f)

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

end PostnikovHomology

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro M _ _ _ _ _ _ _
  refine ⟨OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.Postnikov2 M,
    inferInstance,
    OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.simplyConnectedSpace_postnikov2 M,
    OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.toP 0,
    fun n hn g => OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.sphere_nullhomotopic_postnikov2 M n hn g,
    OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.postnikov2_homology2_isIso_int M,
    fun K _ _ f hK => OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.extend_postnikov2 hK f⟩
