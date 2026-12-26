import OMAReductions.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R1
import Mathlib

/-!
# Brouwer Invariance of Domain for 3-Manifolds

Proves `OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R1.H2`:
every continuous injective map between topological 3-manifolds (spaces locally homeomorphic to
open subsets of `EuclideanSpace ℝ (Fin 3)`) is an open map.

## Proof Structure (Hatcher Proposition 2B.1 & Theorem 2B.3)
1. Reuses the Apache-2.0 integral singular homology and open-cover Mayer–Vietoris infrastructure
   from `PoincareConjecture.poincare_conjecture.R1.H2.R1.H1.R1.H2` (PoincareLib contributors,
   LehengChen/PoincareConjecture at 60de1a94ca7038d04ed123b490a3229f8aa5fa75, via
   frenzymath/Poincare-Conjecture at 432c38f2aa5a30efb13871292d17b4a3309a496a; Copyright (c) 2026
   The PoincareLib contributors, Apache-2.0).
2. Derives homotopy invariance, contractible vanishing, `H_0` augmentation and path-connectedness
   characterization, open-union Mayer–Vietoris injectivity and degree-shift isomorphisms, and
   `H_2(S²) ≅ ℤ`.
3. Proves Hatcher Proposition 2B.1(a): for every continuous injection `h : Cube k → S³` omitting
   a point `p₀`, `S³ \ range h` is path-connected with vanishing positive homology, by bisection
   induction on `k` using Mayer–Vietoris injectivity and compact support of singular chains.
4. Proves Hatcher Proposition 2B.1(b) for `S² ↪ S³`: via two `s = max (1/2) r` hemisphere
   homeomorphisms `Cube 2 ≃ₜ H_±` and `Cube 1 ≃ₜ A_±`, Mayer–Vietoris shifts
   `ker(aug(S³ \ h(∂Q³))) ≅ H_1(S³ \ h(∂Q²)) ≅ H_2(S³ \ {p, q}) ≅ H_2(S²) ≅ ℤ ≠ 0`, so
   `S³ \ h(∂Q³)` is not path-connected.
5. Concludes Hatcher Theorem 2B.3: for any continuous injection `g : Q³ → S³` omitting `p₀`,
   `S³ \ g(∂Q³) = g(IntQ³) ⊔ (S³ \ g(Q³))` splits into two nonempty path-connected pieces in
   the locally path-connected space `S³ \ g(∂Q³)`, forcing `g(IntQ³)` to be open in `S³`.
6. Reduces arbitrary topological 3-manifolds `X, Y` via charts and inverse stereographic
   projection `ℝ³ ≃ₜ S³ \ {p₀}`.
-/

noncomputable section FzIntegralRelativeChains

/-!
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev X28 : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev X14 :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    X28

abbrev X0 (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  X14.obj (TopCat.of X)

abbrev X23 (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (X0 X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def X9 (A : Set X) : X0 A ⟶ X0 X :=
  X14.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (X9 A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (X14.map i)
  infer_instance

def X19 (e : X ≃ₜ Y) (n : Nat) :
    X23 X n ≅ X23 Y n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
    (X14.mapIso (TopCat.isoOfHomeo e))

end Poincare.Topology
end 

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev X4 (n : Nat) := stdSimplex Real (Fin (n + 1))

def X21 (n : Nat) (i : Fin (n + 2)) :
    C(X4 n, X4 (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def X1 {n : Nat} (s : C(X4 n, X)) :
    X28.{u} ⟶ (X0 X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def X11 (X : Type u) [TopologicalSpace X] (n : Nat) :
    (X0 X).X n ≃ₗ[Int]
      (C(X4 n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan X28 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(X4 n, X)) (a : ULift.{u} Int) :
    X11 X n (X1 s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan X28 n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan X28 n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (X1 s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (X1 s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(X4 (n + 1), X)) :
    (CategoryStruct.comp (X1 s ) ( (X0 X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        X1 (s.comp (X21 n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex X28).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (X21 n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := X28) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (X21 n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(X4 n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (X1 s ) (
      (X14.map (TopCat.ofHom f)).f n)) =
        X1 (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) X28).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (X0 X).X n) :
    c ∈ LinearMap.range ((X9 A).f n).hom ↔
      ∀ s ∈ (X11 X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(X4 n, A) → C(X4 n, X) := fun s => v.comp s
  let i := (X9 A).f n
  let EA := X11 A n
  let EX := X11 X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(X4 n, X) => k z) h
  have hgen (s : C(X4 n, A)) :
      (CategoryStruct.comp (X1 s ) ( i)) = X1 (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = X1 s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (X1 s a) = X1 (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (X0 A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(X4 n, X)) :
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
    (c : (X0 X).X n) :
    c = ∑ s ∈ (X11 X n c).support,
      X1 s (X11 X n c s) := by
  apply (X11 X n).injective
  simp only [map_sum]
  calc
    X11 X n c =
        ∑ s ∈ (X11 X n c).support,
          Finsupp.single s (X11 X n c s) :=
      (Finsupp.sum_single (X11 X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (integralChainCoordinates_generator s _).symm

end Poincare.Topology
end 

end FzIntegralChainCoordinates

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def X35 (U : I → Set X) {n : Nat}
    (s : C(X4 n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def X6 (U : I → Set X) (n : Nat) :
    Submodule Int ((X0 X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(X4 n, X) //
    X35 U s} => X1 s.val (ULift.up 1)))

def X33 (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : X6 U i) :
      (X0 X).d i j c.val ∈ X6 U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : X6 U (j + 1) ≤
          (X6 U j).comap ((X0 X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (X0 X).d (j + 1) j
          (X1 s.val (ULift.up 1)) ∈ X6 U j
        let ev : (X28.{u} ⟶ (X0 X).X j) →+
            (X0 X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (X0 X).d (j + 1) j
          (X1 s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (X6 U j).toAddSubgroup.zsmul_mem
        change X1 (s.val.comp (X21 j k))
          (ULift.up 1) ∈ X6 U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (X21 j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨X21 j k z, rfl⟩
      exact hle c.property
    · rw [(X0 X).shape i j hij]
      exact (X6 U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (X6 U n) := (X6 U n).module
    ModuleCat.of Int (X6 U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (X6 U i) := (X6 U i).module
    letI : Module Int (X6 U j) := (X6 U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (X6 U j)
      (((X0 X).d i j).hom.domRestrict (X6 U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (X0 X).d i j c.val = 0
    rw [(X0 X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (X0 X).d j k ((X0 X).d i j c.val) = 0
    exact congrArg (fun f : (X0 X).X i ⟶ (X0 X).X k =>
      f c.val) ((X0 X).d_comp_d i j k)

def X20 (U : I → Set X) :
    X33 U ⟶ X0 X where
  f n := by
    letI : Module Int (X6 U n) := (X6 U n).module
    exact ModuleCat.ofHom (X6 U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (X20 U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology
end 

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (X0 X).X n) :
    X11 Y n ((X14.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (X11 X n c) := by
  let EX := X11 X n
  let EY := X11 Y n
  let q := (X14.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = X1 s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (X1 s a) = X1 (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(X4 n, X)) (hs : X35 U s)
    (a : ULift.{u} Int) : X1 s a ∈ X6 U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (X6 U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (X0 X).X n)
    (hc : ∀ s ∈ (X11 X n c).support, X35 U s) :
    c ∈ X6 U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((X9 A).f n).hom ≤ X6 U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change X11 X n ((X9 A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(X4 n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    X1 s a ∈ LinearMap.range ((X9 A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_inf (A B : Set X) (n : Nat) :
    LinearMap.range ((X9 A).f n).hom ⊓
        LinearMap.range ((X9 B).f n).hom =
      LinearMap.range ((X9 (A ∩ B)).f n).hom := by
  ext c
  simp only [Submodule.mem_inf, integral_subspace_range_iff]
  constructor
  · rintro ⟨hA, hB⟩ s hs x hx
    exact ⟨hA s hs hx, hB s hs hx⟩
  · intro h
    exact ⟨fun s hs x hx => (h s hs hx).1, fun s hs x hx => (h s hs hx).2⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    X6 (fun b : Bool => if b then A else B) n =
      LinearMap.range ((X9 A).f n).hom ⊔
        LinearMap.range ((X9 B).f n).hom := by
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

end Poincare.Topology
end 

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


section
open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev X12 (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def X2 (V : Type u) (k : Nat) :
    X12 V (k + 1) →ₗ[Int] X12 V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def X18 {V : Type u} (k : Nat) (b : V) :
    X12 V k →ₗ[Int] X12 V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def X16 {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    X12 V k →ₗ[Int] X12 W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem integralOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    X2 V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [X2, Finsupp.lmapDomain_apply]

theorem integralOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    X18 k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [X18, Finsupp.lmapDomain_apply]

theorem integralOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    X16 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [X16, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : X12 V 0) :
    X2 V 0 (X18 0 b c) = c := by
  have h : (X2 V 0).comp (X18 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change X2 V 0 (X18 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : X12 V (k + 1)) :
    X2 V (k + 1) (X18 (k + 1) b c) =
      c - X18 k b (X2 V k c) := by
  have h : (X2 V (k + 1)).comp (X18 (k + 1) b) =
      LinearMap.id - (X18 k b).comp (X2 V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change X2 V (k + 1)
        (X18 (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - X18 k b
        (X2 V k (Finsupp.single v a))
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
    (c : X12 V (k + 2)) :
    X2 V k (X2 V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (X2 V 0).comp (X2 V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change X2 V 0
          (X2 V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            X18 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (X2 V (k + 1)).comp
          (X2 V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change X2 V (k + 1)
          (X2 V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            X18 (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : X12 V (k + 1)) :
    X16 k f (X2 V k c) =
      X2 W k (X16 (k + 1) f c) := by
  have h : (X16 k f).comp (X2 V k) =
      (X2 W k).comp (X16 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change X16 k f (X2 V k (Finsupp.single v a)) =
      X2 W k (X16 (k + 1) f (Finsupp.single v a))
    rw [integralOrderedBoundary_single, map_sum, integralOrderedMap_single,
      integralOrderedBoundary_single]
    simp only [map_smul, integralOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : X12 V k) :
    X16 (k + 1) f (X18 k b c) =
      X18 k (f b) (X16 k f c) := by
  have h : (X16 (k + 1) f).comp (X18 k b) =
      (X18 k (f b)).comp (X16 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change X16 (k + 1) f (X18 k b (Finsupp.single v a)) =
      X18 k (f b) (X16 k f (Finsupp.single v a))
    rw [integralOrderedCone_single, integralOrderedMap_single,
      integralOrderedMap_single, integralOrderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology
end 

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


section
open scoped BigOperators

universe u v

namespace Poincare.Topology

def X3 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    X12 V k →ₗ[Int] X12 V k :=
  Nat.rec (motive := fun k => X12 V k →ₗ[Int] X12 V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (X18 k (b k v)
          (S (X2 V k (Finsupp.single v 1)))))) k

def X15 {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    X12 V k →ₗ[Int] X12 V (k + 1) :=
  Nat.rec (motive := fun k =>
      X12 V k →ₗ[Int] X12 V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (X18 (k + 1) (b k v)
          (Finsupp.single v 1 -
            X3 b (k + 1) (Finsupp.single v 1) -
            T (X2 V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    X3 b 0 = LinearMap.id := rfl

theorem integralOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    X3 b (k + 1) (Finsupp.single v 1) =
      X18 k (b k v)
        (X3 b k
          (X2 V k (Finsupp.single v 1))) := by
  simp [X3, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : X15 b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    X15 b (k + 1) (Finsupp.single v 1) =
      X18 (k + 1) (b k v)
        (Finsupp.single v 1 -
          X3 b (k + 1) (Finsupp.single v 1) -
          X15 b k
            (X2 V k (Finsupp.single v 1))) := by
  simp [X15, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    X3 b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change X3 b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change X18 0 (b 0 v)
    (X2 V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [integralOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, integralOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    X15 b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change X15 b 1 (Finsupp.single v 1) = 0
  rw [integralOrderedPrism_single_succ, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem integralOrderedSubdivision_boundary (k : Nat)
    (c : X12 V (k + 1)) :
    X2 V k (X3 b (k + 1) c) =
      X3 b k (X2 V k c) := by
  induction k with
  | zero =>
      have h : (X2 V 0).comp (X3 b 1) =
          (X3 b 0).comp (X2 V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V 0
          (X3 b 1 (Finsupp.single v 1)) =
            X3 b 0
              (X2 V 0 (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (X2 V (k + 1)).comp
          (X3 b (k + 2)) =
          (X3 b (k + 1)).comp
            (X2 V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V (k + 1)
          (X3 b (k + 2) (Finsupp.single v 1)) =
            X3 b (k + 1)
              (X2 V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_succ,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : X12 V (k + 1)) :
    X2 V (k + 1) (X15 b (k + 1) c) +
      X15 b k (X2 V k c) =
        c - X3 b (k + 1) c := by
  induction k with
  | zero =>
      have h : (X2 V 1).comp (X15 b 1) +
          (X15 b 0).comp (X2 V 0) =
          LinearMap.id - X3 b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V 1
            (X15 b 1 (Finsupp.single v 1)) +
          X15 b 0 (X2 V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - X3 b 1 (Finsupp.single v 1)
        rw [integralOrderedPrism_single_succ, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : X2 V 0
            (Finsupp.single v 1 - X3 b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, integralOrderedSubdivision_boundary, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [integralOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (X2 V (k + 2)).comp
          (X15 b (k + 2)) +
          (X15 b (k + 1)).comp (X2 V (k + 1)) =
          LinearMap.id - X3 b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X2 V (k + 2)
            (X15 b (k + 2) (Finsupp.single v 1)) +
          X15 b (k + 1)
            (X2 V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - X3 b (k + 2) (Finsupp.single v 1)
        have ht := ih (X2 V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : X2 V (k + 1)
            (Finsupp.single v 1 - X3 b (k + 2) (Finsupp.single v 1) -
              X15 b (k + 1)
                (X2 V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : X12 V k) :
    X16 k f (X3 b k c) =
      X3 bW k (X16 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (X16 (k + 1) f).comp (X3 b (k + 1)) =
          (X3 bW (k + 1)).comp (X16 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X16 (k + 1) f
            (X3 b (k + 1) (Finsupp.single v 1)) =
          X3 bW (k + 1)
            (X16 (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : X12 V k) :
    X16 (k + 1) f (X15 b k c) =
      X15 bW k (X16 k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (X16 (k + 2) f).comp (X15 b (k + 1)) =
          (X15 bW (k + 1)).comp (X16 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change X16 (k + 2) f
            (X15 b (k + 1) (Finsupp.single v 1)) =
          X15 bW (k + 1)
            (X16 (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedPrism_single_succ, integralOrderedMap_cone,
          (X16 (k + 1) f).map_sub,
          (X16 (k + 1) f).map_sub,
          integralOrderedMap_single, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : X12 V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (X3 b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (X2 V k (Finsupp.single v 1)).support,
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
      change w ∈ (c.sum (fun v a => a • X18 k (b k v)
        (X3 b k
          (X2 V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (X3 b k
          (X2 V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology
end 

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


section
open scoped BigOperators

namespace Poincare.Topology

def X10 (n : Nat) : Fin (n + 1) → X4 n :=
  fun i => stdSimplex.vertex (S := Real) i

def X5 (d n : Nat)
    (v : Fin (n + 1) → X4 d) : X4 d := by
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

def X7 {d n : Nat}
    (v : Fin (n + 1) → X4 d) :
    C(X4 n, X4 d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem integralSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → X4 d) :
    (X5 d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → X4 d) :
    X5 d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → X4 d) (x : X4 n) :
    (X7 v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → X4 d) (i : Fin (n + 1)) :
    X7 v (X10 n i) = v i := by
  apply Subtype.ext
  funext j
  simp [X7, X10, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_vertices (n : Nat) :
    X7 (X10 n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [X7, X10, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → X4 d)
    (w : Fin (k + 1) → X4 n) :
    (X7 v).comp (X7 w) =
      X7 (fun i => X7 v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → X4 d)
    (w : Fin (k + 1) → X4 n) :
    X7 v (X5 n k w) =
      X5 d k (fun i => X7 v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → X4 d) (i : Fin (n + 2)) :
    (X7 v).comp (X21 n i) =
      X7 (v ∘ i.succAbove) := by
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
    (v : Fin (n + 1) → X4 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : X4 d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (X5 d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (X5 d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (X5 d n v).val (v j).val ≤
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
      Metric.closedBall (X5 d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (X5 d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → X4 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : X4 n) : dist (X7 v x)
      (X7 v y) ≤ D := by
  have _ := hD
  have hmem (z : X4 n) :
      (X7 v z).val ∈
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
    (v : Fin (n + 1) → X4 d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → X4 d)
    (hw : w ∈ (X3 (X5 d)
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
        (fun t : Fin (n + 1) → X4 d =>
          Fin.cons (α := fun _ : Fin (n + 2) => X4 d)
            (X5 d (n + 1) v) t)
        (X3 (X5 d) (n + 1)
          (X2 (X4 d) (n + 1)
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
      let A : Set (X4 d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → X4 d)
          (hu : Set.range u ⊆ A) : X5 d m u ∈ A := by
        change (X5 d m u).val ∈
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
        integralOrderedSubdivision_support (X5 d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (X5 d (n + 1) v) (t j) ≤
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
    (r : Nat) (v : Fin (n + 1) → X4 d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → X4 d)
    (hw : w ∈ (((X3 (X5 d)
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
      let c := ((X3 (X5 d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • X18 n
        (X5 d n u)
        (X3 (X5 d) n
          (X2 (X4 d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (X3 (X5 d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology
end 

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def X8 (d n : Nat) (s : C(X4 d, X)) :
    X12 (X4 d) (n + 1) →ₗ[Int]
      (X0 X).X n :=
  letI : MulAction Int ((X0 X).X n) :=
    ((X0 X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (X0 X).X n) Int
    (fun v : Fin (n + 1) → X4 d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (X0 X).X n)
        (X1 (s.comp (X7 v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(X4 d, X))
    (v : Fin (n + 1) → X4 d) (a : Int) :
    X8 d n s (Finsupp.single v a) =
      a • X1 (s.comp (X7 v)) (ULift.up 1) := by
  simp only [X8, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((X0 X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(X4 d, X))
    (c : X12 (X4 d) (n + 2)) :
    (X0 X).d (n + 1) n (X8 d (n + 1) s c) =
      X8 d n s
        (X2 (X4 d) (n + 1) c) := by
  have h : ((X0 X).d (n + 1) n).hom.comp
        (X8 d (n + 1) s) =
      (X8 d n s).comp
        (X2 (X4 d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (X0 X).d (n + 1) n
        (X8 d (n + 1) s (Finsupp.single v 1)) =
      X8 d n s
        (X2 (X4 d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (X28.{u} ⟶ (X0 X).X n) →+
        (X0 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (X7 v)))
    rw [map_sum] at hg
    change (X0 X).d (n + 1) n
      (X1 (s.comp (X7 v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (X0 X).X n => ((-1 : Int) ^ i.val) • x)
    change X1
        (s.comp ((X7 v).comp (X21 n i)))
          (ULift.up 1) =
      X1 (s.comp (X7 (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → X4 e) (s : C(X4 e, X))
    (c : X12 (X4 d) (n + 1)) :
    X8 d n (s.comp (X7 v)) c =
      X8 e n s
        (X16 (n + 1) (X7 v) c) := by
  have h : X8 d n (s.comp (X7 v)) =
      (X8 e n s).comp
        (X16 (n + 1) (X7 v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change X8 d n (s.comp (X7 v))
        (Finsupp.single w a) =
      X8 e n s
        (X16 (n + 1) (X7 v) (Finsupp.single w a))
    rw [integralOrderedMap_single, integralTupleRealization_single,
      integralTupleRealization_single]
    apply congrArg (fun x : (X0 X).X n => a • x)
    change X1
        (s.comp ((X7 v).comp (X7 w)))
          (ULift.up 1) =
      X1
        (s.comp (X7 ((X7 v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(X4 d, X)) (hs : X35 U s)
    (c : X12 (X4 d) (n + 1)) :
    X8 d n s c ∈ X6 U n := by
  classical
  have hgen (v : Fin (n + 1) → X4 d) (a : Int) :
      X8 d n s (Finsupp.single v a) ∈
        X6 U n := by
    rw [integralTupleRealization_single]
    apply (X6 U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (X7 v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨X7 v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change X8 d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ X6 U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology
end 

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def X13 (X : Type u) [TopologicalSpace X] :
    X0 X ⟶ X0 X := by
  classical
  let R (n : Nat) (s : C(X4 n, X)) :=
    X8 n n s
      (X3 (X5 n) (n + 1)
        (Finsupp.single (X10 n) 1))
  let F (n : Nat) : (X0 X).X n ⟶ (X0 X).X n :=
    letI : MulAction Int ((X0 X).X n) :=
      ((X0 X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (X0 X).X n) Int
        (fun s : C(X4 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X0 X).X n) (R n s))).comp
        (X11 X n).toLinearMap)
  have hF (n : Nat) (s : C(X4 n, X)) (a : ULift.{u} Int) :
      F n (X1 s a) = a.down • R n s := by
    let : MulAction Int ((X0 X).X n) :=
      ((X0 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X0 X).X n) Int
      (fun t : C(X4 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X0 X).X n) (R n t)))
      (X11 X n (X1 s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((X0 X).X n).isModule a.down _
  have hface (n : Nat) (s : C(X4 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (X21 n i)) =
        X8 (n + 1) n s
          (X3 (X5 (n + 1)) (n + 1)
            (Finsupp.single (X10 (n + 1) ∘ i.succAbove) 1)) := by
    let w := X10 (n + 1) ∘ i.succAbove
    have hw : X7 w = X21 n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (X10 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → X4 n) :
        X7 w (X5 n k v) =
          X5 (n + 1) k (X7 w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : X7 w ∘ X10 n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (X5 n)
        (X5 (n + 1)) (X7 w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(X4 (n + 1), X)) :
      (X0 X).d (n + 1) n
          (F (n + 1) (X1 s (ULift.up 1))) =
        F n ((X0 X).d (n + 1) n
          (X1 s (ULift.up 1))) := by
    let ev : (X28.{u} ⟶ (X0 X).X n) →+
        (X0 X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (X0 X).d (n + 1) n
      (X1 s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (X1 (s.comp (X21 n i)))) =
        R n (s.comp (X21 n i)) := by
      change F n (X1 (s.comp (X21 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (X0 X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (X1 s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (X0 X).d (j + 1) j))))) =
    (CategoryStruct.comp (X1 s ) ( ((CategoryStruct.comp ((X0 X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (X0 X).d (j + 1) j (F (j + 1) (X1 s a)) =
    F j ((X0 X).d (j + 1) j (X1 s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (X0 X).X j => a.down • c) (hunit j s)

def X30 (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (X0 X)) (X13 X) := by
  classical
  let R (n : Nat) (s : C(X4 n, X)) :=
    X8 n (n + 1) s
      (X15 (X5 n) (n + 1)
        (Finsupp.single (X10 n) 1))
  let T (n : Nat) : (X0 X).X n ⟶ (X0 X).X (n + 1) :=
    letI : MulAction Int ((X0 X).X (n + 1)) :=
      ((X0 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (X0 X).X (n + 1)) Int
        (fun s : C(X4 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X0 X).X (n + 1)) (R n s))).comp
        (X11 X n).toLinearMap)
  let P (i j : Nat) : (X0 X).X i ⟶ (X0 X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (X0 X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(X4 n, X)) (a : ULift.{u} Int) :
      T n (X1 s a) = a.down • R n s := by
    let : MulAction Int ((X0 X).X (n + 1)) :=
      ((X0 X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X0 X).X (n + 1)) Int
      (fun t : C(X4 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X0 X).X (n + 1)) (R n t)))
      (X11 X n (X1 s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((X0 X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(X4 n, X)) :
      (X13 X).f n (X1 s (ULift.up 1)) =
        X8 n n s
          (X3 (X5 n) (n + 1)
            (Finsupp.single (X10 n) 1)) := by
    let Q (t : C(X4 n, X)) :=
      X8 n n t
        (X3 (X5 n) (n + 1)
          (Finsupp.single (X10 n) 1))
    let : MulAction Int ((X0 X).X n) :=
      ((X0 X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X0 X).X n) Int
      (fun t : C(X4 n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X0 X).X n) (Q t)))
      (X11 X n (X1 s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((X0 X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(X4 (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (X21 n i)) =
        X8 (n + 1) (n + 1) s
          (X15 (X5 (n + 1)) (n + 1)
            (Finsupp.single (X10 (n + 1) ∘ i.succAbove) 1)) := by
    let w := X10 (n + 1) ∘ i.succAbove
    have hw : X7 w = X21 n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (X10 (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → X4 n) :
        X7 w (X5 n k v) =
          X5 (n + 1) k (X7 w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : X7 w ∘ X10 n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (X5 n)
        (X5 (n + 1)) (X7 w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(X4 n, X)) :
      X1 s (ULift.up 1) =
        (dNext n P + prevD n P + (X13 X).f n)
          (X1 s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (X1 s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change X1 s (ULift.up 1) =
          0 + (X0 X).d 1 0 (T 0 (X1 s (ULift.up 1))) +
            (X13 X).f 0 (X1 s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (X28.{u} ⟶ (X0 X).X n) →+
            (X0 X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (X0 X).d (n + 1) n
          (X1 s (ULift.up 1)) = _ at hd
        have htd : T n ((X0 X).d (n + 1) n
            (X1 s (ULift.up 1))) =
          X8 (n + 1) (n + 1) s
            (X15 (X5 (n + 1)) (n + 1)
              (X2 (X4 (n + 1)) (n + 1)
                (Finsupp.single (X10 (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (X1 (s.comp (X21 n i)))) =
              R n (s.comp (X21 n i)) := by
            change T n
              (X1 (s.comp (X21 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (X0 X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (X8 (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (X5 (n + 1))
            (n + 1) (Finsupp.single (X10 (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change X1 s (ULift.up 1) =
          T n ((X0 X).d (n + 1) n (X1 s (ULift.up 1))) +
            (X0 X).d (n + 2) (n + 1)
              (T (n + 1) (X1 s (ULift.up 1))) +
            (X13 X).f (n + 1)
              (X1 s (ULift.up 1))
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
    change (CategoryStruct.comp (X1 s ) ( 𝟙 ((X0 X).X n))) =
      (CategoryStruct.comp (X1 s ) (
        (dNext n P + prevD n P + (X13 X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change X1 s a =
      (dNext n P + prevD n P + (X13 X).f n)
        (X1 s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (X0 X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    X0 X ⟶ X0 X :=
  let S : CategoryTheory.End (X0 X) :=
    CategoryTheory.End.of (X13 X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (X0 X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (X0 X) :=
    CategoryTheory.End.of (X13 X)
  let T := X30 X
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
  have hc (r i : Nat) : 𝟙 ((X0 X).X i) =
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
    (c : (X0 X).X n) (hc : c ∈ X6 U n) :
    (X13 X).f n c ∈ X6 U n := by
  have hle : X6 U n ≤
      (X6 U n).comap ((X13 X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (X13 X).f n
      (X1 s.val (ULift.up 1)) ∈ X6 U n
    have hS : (X13 X).f n
        (X1 s.val (ULift.up 1)) =
      X8 n n s.val
        (X3 (X5 n) (n + 1)
          (Finsupp.single (X10 n) 1)) := by
      let Q (t : C(X4 n, X)) :=
        X8 n n t
          (X3 (X5 n) (n + 1)
            (Finsupp.single (X10 n) 1))
      let : MulAction Int ((X0 X).X n) :=
        ((X0 X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (X0 X).X n) Int
        (fun t : C(X4 n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (X0 X).X n) (Q t)))
        (X11 X n (X1 s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((X0 X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (X0 X).X i) (hc : c ∈ X6 U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ X6 U j := by
  let S : CategoryTheory.End (X0 X) :=
    CategoryTheory.End.of (X13 X)
  have hpow (r n : Nat) (c : (X0 X).X n)
      (hc : c ∈ X6 U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ X6 U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (X0 X).X a)
      (hc : c ∈ X6 U a) :
      (X30 X).hom a b c ∈ X6 U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : X6 U a ≤ (X6 U (a + 1)).comap
          ((X30 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (X30 X).hom a (a + 1)
          (X1 s.val (ULift.up 1)) ∈ X6 U (a + 1)
        have hgen : (X30 X).hom a (a + 1)
            (X1 s.val (ULift.up 1)) =
          X8 a (a + 1) s.val
            (X15 (X5 a) (a + 1)
              (Finsupp.single (X10 a) 1)) := by
          let Q (t : C(X4 a, X)) :=
            X8 a (a + 1) t
              (X15 (X5 a) (a + 1)
                (Finsupp.single (X10 a) 1))
          let : MulAction Int ((X0 X).X (a + 1)) :=
            ((X0 X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [X30, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (X0 X).X (a + 1)) Int
            (fun t : C(X4 a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (X0 X).X (a + 1)) (Q t)))
            (X11 X a (X1 s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((X0 X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(X30 X).zero a b hab]
      exact (X6 U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (X30 X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (X0 X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ X6 U n := by
  let S : CategoryTheory.End (X0 X) :=
    CategoryTheory.End.of (X13 X)
  have hS (m : Nat) (s : C(X4 m, X)) :
      (X13 X).f m (X1 s (ULift.up 1)) =
        X8 m m s
          (X3 (X5 m) (m + 1)
            (Finsupp.single (X10 m) 1)) := by
    let Q (t : C(X4 m, X)) :=
      X8 m m t
        (X3 (X5 m) (m + 1)
          (Finsupp.single (X10 m) 1))
    let : MulAction Int ((X0 X).X m) :=
      ((X0 X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (X0 X).X m) Int
      (fun t : C(X4 m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (X0 X).X m) (Q t)))
      (X11 X m (X1 s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((X0 X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(X4 d, X))
      (b : X12 (X4 d) (m + 1)) :
      (X13 X).f m (X8 d m s b) =
        X8 d m s
          (X3 (X5 d) (m + 1) b) := by
    have he : ((X13 X).f m).hom.comp
          (X8 d m s) =
        (X8 d m s).comp
          (X3 (X5 d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (X13 X).f m
          (X8 d m s (Finsupp.single w 1)) =
        X8 d m s
          (X3 (X5 d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → X4 m) :
          X7 w (X5 m k v) =
            X5 d k (X7 w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : X7 w ∘ X10 m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (X5 m)
          (X5 d) (X7 w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(X4 d, X))
      (b : X12 (X4 d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (X8 d m s b) =
        X8 d m s
          ((X3 (X5 d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (X13 X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (X8 d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (X0 X).X m)
      (hb : b ∈ X6 U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ X6 U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(X4 n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (X1 s (ULift.up 1)) ∈ X6 U n := by
    cases n with
    | zero =>
        have hx : s (X10 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : X35 U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (X10 0 0)] using hi
        refine ⟨0, ?_⟩
        change X1 s (ULift.up 1) ∈ X6 U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (X4 (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (X3 (X5 (m + 1))
          (m + 2) ^ r) (Finsupp.single (X10 (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (X10 (m + 1) i)
              (X10 (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (X10 (m + 1) i).property
            (X10 (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → X4 (m + 1)) (hw : w ∈ b.support) :
            X35 U (s.comp (X7 w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (X10 (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (X7 w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (X10 (m + 1) 0)
          rw [integralSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : X8 (m + 1) (m + 1) s
            (Finsupp.single (X10 (m + 1)) 1) =
              X1 s (ULift.up 1) := by
          rw [integralTupleRealization_single, one_smul,
            integralSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change X8 (m + 1) (m + 1) s b ∈ X6 U (m + 1)
        rw [← Finsupp.sum_single b]
        change X8 (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ X6 U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [integralTupleRealization_single]
        apply (X6 U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (X11 X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ X6 U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := X11 X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (X1 s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (X6 U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology
end 

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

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
    (c : (X0 X).X n)
    (hc : (X0 X).d n (n - 1) c = 0)
    (hsmall : c ∈ X6 U n)
    (b : (X0 X).X (n + 1))
    (hb : (X0 X).d (n + 1) n b = c) :
    ∃ b' : (X0 X).X (n + 1),
      b' ∈ X6 U (n + 1) ∧
      (X0 X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := X0 X
  let S := integralSubdivisionIterate X k
  let H := integralIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (X6 U (n + 1)).add_mem hk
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
    IsIso (HomologicalComplex.homologyMap (X20 U) n) := by
  let K := X0 X
  let L := X33 U
  let f := X20 U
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
    QuasiIso (X20 U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

end Poincare.Topology
end 

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

end Poincare.Topology
end 

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


section
open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

end Poincare.Topology
end 

end FzIntegralExcision

noncomputable section FzIntegralMayerVietoris

/-!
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

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

def integralNestedInclusion {A B : Set X} (h : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a => ⟨a.val, h a.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def X17 {A B : Set X} (h : A ⊆ B) :
    X0 A ⟶ X0 B :=
  X14.map (integralNestedInclusion h)

@[simp]
theorem integralNestedChains_subspaceChains {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (X17 h ) ( X9 B)) = X9 A := by
  rw [X17, X9, ← X14.map_comp]
  rfl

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

end Poincare.Topology
end 
end FzIntegralMayerVietoris
noncomputable section FzIntegralOpenMayerVietoris
section
open CategoryTheory Limits HomologicalComplex
universe u v
namespace Poincare.Topology
variable {X : Type u} [TopologicalSpace X]
def integralCoverMemberChains {I : Type v} (U : I → Set X)
    (A : Set X) (i : I) (hi : A ⊆ U i) :
    X0 A ⟶ X33 U where
  f n := by
    letI : Module Int (X6 U n) := (X6 U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (X6 U n)
      ((X9 A).f n).hom (fun c =>
        integralSubspaceChains_range_le_small U A i hi n ⟨c, rfl⟩))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f => f c) ((X9 A).comm i j)

@[simp]
theorem integralCoverMemberChains_inclusion {I : Type v} (U : I → Set X)
    (A : Set X) (i : I) (hi : A ⊆ U i) :
    CategoryStruct.comp (integralCoverMemberChains U A i hi) (X20 U) =
      X9 A := by
  ext n c
  rfl

abbrev X24 (A B : Set X) : Bool → Set X :=
  fun b => if b then A else B

def X22 (A B : Set X) :
    X0 ↥(A ∩ B) ⟶ X0 A ⊞ X0 B :=
  biprod.lift
    (X17 (Set.inter_subset_left : A ∩ B ⊆ A))
    (-X17 (Set.inter_subset_right : A ∩ B ⊆ B))

def X32 (A B : Set X) :
    X0 A ⊞ X0 B ⟶
      X33 (X24 A B) :=
  biprod.desc
    (integralCoverMemberChains (X24 A B) A true (fun _ h => h))
    (integralCoverMemberChains (X24 A B) B false (fun _ h => h))

@[simp]
theorem integralOpenSum_inclusion (A B : Set X) :
    (CategoryStruct.comp (X32 A B ) ( X20 (X24 A B))) =
      biprod.desc (X9 A) (X9 B) := by
  apply biprod.hom_ext' <;> simp [X32] <;> exact integralCoverMemberChains_inclusion _ _ _ _

@[simp]
theorem integralOpenDifference_sum (A B : Set X) :
    (CategoryStruct.comp (X22 A B ) ( X32 A B)) = 0 := by
  let := integralSmallChainInclusion_mono (X24 A B)
  apply (cancel_mono (X20 (X24 A B))).mp
  rw [Category.assoc, integralOpenSum_inclusion, zero_comp]
  simp [X22, biprod.lift_desc, Preadditive.neg_comp]

def integralOpenChainSequence (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (X22 A B) (X32 A B)
    (integralOpenDifference_sum A B)

theorem integralNestedChains_injective {A B : Set X} (h : A ⊆ B) (n : Nat) :
    Function.Injective ((X17 h).f n) := by
  let := integralSubspaceChains_mono A
  intro a b hab
  apply (ModuleCat.mono_iff_injective ((X9 A).f n)).mp inferInstance
  have hcomp := congrArg (fun f => f.f n) (integralNestedChains_subspaceChains h)
  exact (congrArg (fun f => f a) hcomp).symm.trans
    ((congrArg ((X9 B).f n) hab).trans
      (congrArg (fun f => f b) hcomp))

theorem integralOpenDifference_injective (A B : Set X) (n : Nat) :
    Function.Injective ((X22 A B).f n) := by
  intro a b hab
  apply integralNestedChains_injective (Set.inter_subset_left : A ∩ B ⊆ A) n
  have h := congrArg ((biprod.fst : X0 A ⊞ X0 B ⟶ _).f n) hab
  have hf := congrArg (fun f => f.f n)
    (show (CategoryStruct.comp (X22 A B ) ( biprod.fst)) =
      X17 (Set.inter_subset_left : A ∩ B ⊆ A) by
      simp [X22])
  exact (congrArg (fun f => f a) hf).symm.trans
    (h.trans (congrArg (fun f => f b) hf))

theorem integralOpenSum_inclusion_apply (A B : Set X) (n : Nat)
    (y : (X0 A ⊞ X0 B).X n) :
    (X20 (X24 A B)).f n
      ((X32 A B).f n y) =
    (X9 A).f n
      ((biprod.fst : X0 A ⊞ X0 B ⟶ X0 A).f n y) +
    (X9 B).f n
      ((biprod.snd : X0 A ⊞ X0 B ⟶ X0 B).f n y) := by
  have h : (CategoryStruct.comp (X32 A B ) (
      X20 (X24 A B))) =
      (CategoryStruct.comp (biprod.fst ) ( X9 A)) + (CategoryStruct.comp (biprod.snd ) ( X9 B)) := by
    rw [integralOpenSum_inclusion]
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add]
  exact congrArg (fun f => f.f n y) h

theorem integralOpenChainSequence_shortExact (A B : Set X) :
    (integralOpenChainSequence A B).ShortExact := by
  let := integralSubspaceChains_mono A
  let := integralSubspaceChains_mono B
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    let a := (biprod.fst : X0 A ⊞ X0 B ⟶ X0 A).f n y
    let b := (biprod.snd : X0 A ⊞ X0 B ⟶ X0 B).f n y
    have hz : (X9 A).f n a + (X9 B).f n b = 0 := by
      have h := integralOpenSum_inclusion_apply A B n y
      change (X32 A B).f n y = 0 at hy
      rw [hy, map_zero] at h
      exact h.symm
    have ha : (X9 A).f n a ∈
        LinearMap.range ((X9 A).f n).hom ⊓
          LinearMap.range ((X9 B).f n).hom := by
      refine ⟨⟨a, rfl⟩, ⟨-b, ?_⟩⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    rw [integralSubspaceChains_range_inf] at ha
    obtain ⟨c, hc⟩ := ha
    refine ⟨c, ?_⟩
    apply integralBiprod_component_ext
    · have hf := congrArg (fun f => f.f n c)
        (show (CategoryStruct.comp (X22 A B ) ( biprod.fst)) =
          X17 (Set.inter_subset_left : A ∩ B ⊆ A) by
          simp [X22])
      change (biprod.fst : X0 A ⊞ X0 B ⟶ X0 A).f n
        ((X22 A B).f n c) = a
      refine hf.trans ?_
      apply (ModuleCat.mono_iff_injective ((X9 A).f n)).mp inferInstance
      exact (congrArg (fun f => f.f n c)
        (integralNestedChains_subspaceChains (Set.inter_subset_left : A ∩ B ⊆ A))).trans hc
    · have hf := congrArg (fun f => f.f n c)
        (show (CategoryStruct.comp (X22 A B ) ( biprod.snd)) =
          -X17 (Set.inter_subset_right : A ∩ B ⊆ B) by
          simp [X22])
      change (biprod.snd : X0 A ⊞ X0 B ⟶ X0 B).f n
        ((X22 A B).f n c) = b
      refine hf.trans ?_
      apply (ModuleCat.mono_iff_injective ((X9 B).f n)).mp inferInstance
      change (X9 B).f n
        (-((X17 (Set.inter_subset_right : A ∩ B ⊆ B)).f n c)) = _
      rw [map_neg]
      have hc' := congrArg (fun f => f.f n c)
        (integralNestedChains_subspaceChains (Set.inter_subset_right : A ∩ B ⊆ B))
      change (X9 B).f n
        ((X17 (Set.inter_subset_right : A ∩ B ⊆ B)).f n c) =
          (X9 (A ∩ B)).f n c at hc'
      rw [hc', hc]
      exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hz)
  · exact (ModuleCat.mono_iff_injective _).mpr (integralOpenDifference_injective A B n)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    let c : (X0 X).X n := z.val
    have hz : c ∈ X6 (X24 A B) n := z.property
    rw [integralSmallChains_two_eq_sup] at hz
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hz
    refine ⟨(biprod.inl : X0 A ⟶ X0 A ⊞ X0 B).f n a +
      (biprod.inr : X0 B ⟶ X0 A ⊞ X0 B).f n b, ?_⟩
    apply Subtype.ext
    change (X20 (X24 A B)).f n
      ((X32 A B).f n _) = z.val
    rw [map_add, map_add]
    have hA := congrArg (fun f => f.f n a)
      (show (CategoryStruct.comp (biprod.inl ) ( (CategoryStruct.comp (X32 A B ) (
        X20 (X24 A B))))) = X9 A by
        simp)
    have hB := congrArg (fun f => f.f n b)
      (show (CategoryStruct.comp (biprod.inr ) ( (CategoryStruct.comp (X32 A B ) (
        X20 (X24 A B))))) = X9 B by
        simp)
    exact (congrArg₂ (· + ·) hA hB).trans hab

theorem integralOpenComparison_quasiIso (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    QuasiIso (X20 (X24 A B)) := by
  apply integralSmallChainInclusion_quasiIso
  · intro b
    cases b <;> assumption
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ A ∪ B := hcover ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩

def integralOpenHomologyIso (A B : Set X) (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    (X33 (X24 A B)).homology n ≅
      X23 X n := by
  let := integralOpenComparison_quasiIso A B hA hB hcover
  exact asIso (homologyMap (X20 (X24 A B)) n)


end Poincare.Topology
end 

end FzIntegralOpenMayerVietoris

noncomputable section FzIntegralOpenUnionMayerVietoris

/-! # Mayer--Vietoris for an arbitrary open union

The ordinary open-cover sequence is run on the union subtype.  Its signed
difference and sum are therefore literal nested inclusion maps, while the
small-chain comparison identifies the target with ordinary homology of the
union.
-/


section
open CategoryTheory Limits HomologicalComplex Set

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

abbrev X36 (U V : Set X) := U ∪ V

abbrev X26 (U V : Set X) : Set (X36 U V) :=
  (Subtype.val : X36 U V → X) ⁻¹' U

abbrev X25 (U V : Set X) : Set (X36 U V) :=
  (Subtype.val : X36 U V → X) ⁻¹' V

theorem integralOpenUnionLeft_open (U V : Set X) (hU : IsOpen U) :
    IsOpen (X26 U V) :=
  hU.preimage continuous_subtype_val

theorem integralOpenUnionRight_open (U V : Set X) (hV : IsOpen V) :
    IsOpen (X25 U V) :=
  hV.preimage continuous_subtype_val

omit [TopologicalSpace X] in
theorem integralOpenUnion_cover (U V : Set X) :
    X26 U V ∪ X25 U V = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  rcases x.property with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx

abbrev integralOpenUnionIntersection (U V : Set X) : Set (X36 U V) :=
  X26 U V ∩ X25 U V

def integralOpenUnionChainSequence (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  integralOpenChainSequence (X26 U V) (X25 U V)

theorem integralOpenUnionChainSequence_shortExact
    (U V : Set X) :
    (integralOpenUnionChainSequence U V).ShortExact :=
  integralOpenChainSequence_shortExact
    (X26 U V) (X25 U V)

def integralOpenUnionHomologyIso
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (X33 (X24
      (X26 U V) (X25 U V))).homology n ≅
      X23 (X36 U V) n :=
  integralOpenHomologyIso (X26 U V) (X25 U V)
    (integralOpenUnionLeft_open U V hU) (integralOpenUnionRight_open U V hV)
    (integralOpenUnion_cover U V) n

def integralOpenUnionLeftHomeomorph (U V : Set X) :
    X26 U V ≃ₜ U :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def integralOpenUnionRightHomeomorph (U V : Set X) :
    X25 U V ≃ₜ V :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def X29 (U V : Set X) :
    integralOpenUnionIntersection U V ≃ₜ ↥(U ∩ V) :=
  { toEquiv :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2.1⟩, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

def X27 (U V : Set X) (n : Nat) :
    X23 ↥(U ∩ V) n ⟶ X23 U n ⊞ X23 V n :=
  biprod.lift
    (homologyMap (X17 (Set.inter_subset_left : U ∩ V ⊆ U)) n)
    (-homologyMap (X17 (Set.inter_subset_right : U ∩ V ⊆ V)) n)

def X34 (U V : Set X) (n : Nat) :
    X23 U n ⊞ X23 V n ⟶ X23 ↥(U ∪ V) n :=
  biprod.desc
    (homologyMap (X17 (Set.subset_union_left : U ⊆ U ∪ V)) n)
    (homologyMap (X17 (Set.subset_union_right : V ⊆ U ∪ V)) n)

def X31 (U V : Set X) (n : Nat) :
    (X0 (X26 U V) ⊞
      X0 (X25 U V)).homology n ≅
        X23 U n ⊞ X23 V n where
  hom := biprod.lift
    ((CategoryStruct.comp (homologyMap biprod.fst n ) (
      (X19 (integralOpenUnionLeftHomeomorph U V) n).hom)))
    ((CategoryStruct.comp (homologyMap biprod.snd n ) (
      (X19 (integralOpenUnionRightHomeomorph U V) n).hom)))
  inv := biprod.desc
    ((CategoryStruct.comp ((X19 (integralOpenUnionLeftHomeomorph U V) n).inv ) (
      homologyMap biprod.inl n)))
    ((CategoryStruct.comp ((X19 (integralOpenUnionRightHomeomorph U V) n).inv ) (
      homologyMap biprod.inr n)))
  hom_inv_id := by
    rw [biprod.lift_desc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, biprod.total,
      homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, ← homologyMap_comp_assoc]

theorem integralOpenUnionHomologyLeft_intersection (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (X17
      (Set.inter_subset_left : integralOpenUnionIntersection U V ⊆
        X26 U V)) n ) (
      (X19 (integralOpenUnionLeftHomeomorph U V) n).hom)) =
    (CategoryStruct.comp ((X19 (X29 U V) n).hom ) (
      homologyMap (X17 (Set.inter_subset_left : U ∩ V ⊆ U)) n)) := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n))
  rw [← homologyMap_comp, ← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (X14.map _ ) ( X14.map _)) =
    (CategoryStruct.comp (X14.map _ ) ( X14.map _))
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem integralOpenUnionHomologyRight_intersection (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (X17
      (Set.inter_subset_right : integralOpenUnionIntersection U V ⊆
        X25 U V)) n ) (
      (X19 (integralOpenUnionRightHomeomorph U V) n).hom)) =
    (CategoryStruct.comp ((X19 (X29 U V) n).hom ) (
      homologyMap (X17 (Set.inter_subset_right : U ∩ V ⊆ V)) n)) := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n))
  rw [← homologyMap_comp, ← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (X14.map _ ) ( X14.map _)) =
    (CategoryStruct.comp (X14.map _ ) ( X14.map _))
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem integralOpenUnionHomologyLeft_union (U V : Set X) (n : Nat) :
    (CategoryStruct.comp ((X19 (integralOpenUnionLeftHomeomorph U V) n).hom ) (
      homologyMap (X17 (Set.subset_union_left : U ⊆ U ∪ V)) n)) =
    homologyMap (X9 (X26 U V)) n := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = homologyMap _ n
  rw [← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (X14.map _ ) ( X14.map _)) =
    X14.map _
  rw [← Functor.map_comp]
  rfl

theorem integralOpenUnionHomologyRight_union (U V : Set X) (n : Nat) :
    (CategoryStruct.comp ((X19 (integralOpenUnionRightHomeomorph U V) n).hom ) (
      homologyMap (X17 (Set.subset_union_right : V ⊆ U ∪ V)) n)) =
    homologyMap (X9 (X25 U V)) n := by
  change (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n)) = homologyMap _ n
  rw [← homologyMap_comp]
  congr 1
  change (CategoryStruct.comp (X14.map _ ) ( X14.map _)) =
    X14.map _
  rw [← Functor.map_comp]
  rfl


theorem integralOpenUnionHomologyDifference_transport (U V : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (X22
      (X26 U V) (X25 U V)) n ) (
      (X31 U V n).hom)) =
    (CategoryStruct.comp ((X19 (X29 U V) n).hom ) (
      X27 U V n)) := by
  apply biprod.hom_ext
  · simpa [X31, X27,
      Category.assoc, ← homologyMap_comp_assoc, X22] using
      integralOpenUnionHomologyLeft_intersection U V n
  · simpa [X31, X27,
      Category.assoc, ← homologyMap_comp_assoc, X22,
      homologyMap_neg, Preadditive.neg_comp, Preadditive.comp_neg] using
      congrArg Neg.neg (integralOpenUnionHomologyRight_intersection U V n)


theorem integralOpenUnionHomologySum_transport
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (CategoryStruct.comp ((X31 U V n).hom ) (
      X34 U V n)) =
    (CategoryStruct.comp (homologyMap (X32
      (X26 U V) (X25 U V)) n ) (
      (integralOpenUnionHomologyIso U V hU hV n).hom)) := by
  change _ = (CategoryStruct.comp (homologyMap _ n ) ( homologyMap _ n))
  rw [← homologyMap_comp, integralOpenSum_inclusion]
  change (CategoryStruct.comp (biprod.lift _ _ ) ( biprod.desc _ _)) = _
  rw [biprod.lift_desc, Category.assoc, Category.assoc,
    integralOpenUnionHomologyLeft_union, integralOpenUnionHomologyRight_union,
    ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add]
  congr 1
  apply biprod.hom_ext' <;> simp [Preadditive.comp_add]

@[simp]
theorem integralOpenUnionHomologyDifference_sum
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (CategoryStruct.comp (X27 U V n ) (
      X34 U V n)) = 0 := by
  apply (cancel_epi
    (X19 (X29 U V) n).hom).mp
  rw [← Category.assoc, ← integralOpenUnionHomologyDifference_transport,
    Category.assoc, integralOpenUnionHomologySum_transport U V hU hV, ← Category.assoc,
    ← homologyMap_comp, integralOpenDifference_sum, homologyMap_zero, zero_comp, comp_zero]

def integralOpenUnionHomologyMayerVietoris
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    ShortComplex (ModuleCat.{u} Int) :=
  ShortComplex.mk (X27 U V n)
    (X34 U V n)
    (integralOpenUnionHomologyDifference_sum U V hU hV n)

theorem integralOpenUnionHomologyMayerVietoris_exact
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat) :
    (integralOpenUnionHomologyMayerVietoris U V hU hV n).Exact := by
  let S := integralOpenUnionChainSequence U V
  let e : (ShortComplex.mk (homologyMap S.f n) (homologyMap S.g n)
      (by rw [← homologyMap_comp, S.zero, homologyMap_zero])) ≅
      integralOpenUnionHomologyMayerVietoris U V hU hV n :=
    ShortComplex.isoMk
      (X19 (X29 U V) n)
      (X31 U V n)
      (integralOpenUnionHomologyIso U V hU hV n)
      (integralOpenUnionHomologyDifference_transport U V n).symm
      (integralOpenUnionHomologySum_transport U V hU hV n)
  exact ShortComplex.exact_of_iso e
    ((integralOpenUnionChainSequence_shortExact U V).homology_exact₂ n)


end Poincare.Topology
end 

end FzIntegralOpenUnionMayerVietoris



noncomputable section InvarianceOfDomain3

open CategoryTheory Limits HomologicalComplex Metric Set Topology
open Poincare.Topology
open scoped ContinuousMap unitInterval BigOperators

namespace InvarianceOfDomain3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : E4) 1
private abbrev S2 := sphere (0 : E3) 1
private abbrev S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
private abbrev S0 := sphere (0 : EuclideanSpace ℝ (Fin 1)) 1

/-! ### Homotopy invariance, contractible vanishing, and `H_0` augmentation -/

private theorem integral_contractible_homology_isZero
    (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (X23 X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{0} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{0} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{0} Unit) x)
  have hz : IsZero (X23 (ULift.{0} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} Int) n X28.{0} (TopCat.of (ULift.{0} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) (CategoryStruct.comp a b) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor X28.{0} n
  rw [IsZero.iff_id_eq_zero]
  have hmap : homologyMap (X14.map (CategoryStruct.comp a b)) n = 0 := by
    rw [Functor.map_comp, homologyMap_comp]
    rw [hz.eq_of_tgt (homologyMap (X14.map a) n) 0, zero_comp]
  have hid : homologyMap (X14.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, homologyMap_id] at hid
  exact hid

private def integralHomologyIsoOfHomotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : X23 X n ≅ X23 Y n where
  hom := homologyMap (X14.map (TopCat.ofHom h.toFun)) n
  inv := homologyMap (X14.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← homologyMap_comp, ← Functor.map_comp]
    let H : TopCat.Homotopy
        (CategoryStruct.comp (TopCat.ofHom h.toFun) (TopCat.ofHom h.invFun))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor X28.{0} n
  inv_hom_id := by
    rw [← homologyMap_comp, ← Functor.map_comp]
    let H : TopCat.Homotopy
        (CategoryStruct.comp (TopCat.ofHom h.invFun) (TopCat.ofHom h.toFun))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor X28.{0} n

private def aug (X : Type) [TopologicalSpace X] : X23 X 0 ⟶ X28.{0} :=
  (TopCat.of X).singularHomology₀ε X28.{0}

private def ptClass {X : Type} [TopologicalSpace X] (x : X) : X28.{0} ⟶ X23 X 0 :=
  CategoryStruct.comp
    ((X0 X).liftCycles (X1 (ContinuousMap.const (X4 0) x)) 0 (by simp) (by simp))
    ((X0 X).homologyπ 0)

private theorem ptClass_aug {X : Type} [TopologicalSpace X] (x : X) :
    CategoryStruct.comp (ptClass x) (aug X) = 𝟙 _ :=
  (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε X28.{0} _

open scoped Simplicial in
private theorem h0_hom_ext {X : Type} [TopologicalSpace X] {M : ModuleCat.{0} Int}
    (f g : X23 X 0 ⟶ M)
    (h : ∀ x : X, CategoryStruct.comp (ptClass x) f = CategoryStruct.comp (ptClass x) g) :
    f = g := by
  let K := X0 X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (X4 0) (s default) := by
    ext t; exact congrArg s (Subsingleton.elim t default)
  have hl : CategoryStruct.comp (X1 s) e.inv = K.liftCycles (X1 s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, iCyclesIso_inv_hom_id, Category.comp_id, liftCycles_i]
  change CategoryStruct.comp (X1 s) (CategoryStruct.comp e.inv
      (CategoryStruct.comp (K.homologyπ 0) f)) =
    CategoryStruct.comp (X1 s) (CategoryStruct.comp e.inv
      (CategoryStruct.comp (K.homologyπ 0) g))
  rw [← Category.assoc (X1 s), hl, ← Category.assoc (X1 s), hl, hs]
  exact h (s default)

private theorem ptClass_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    CategoryStruct.comp (ptClass x) (homologyMap (X14.map (TopCat.ofHom f)) 0) = ptClass (f x) := by
  let F := X14.map (TopCat.ofHom f)
  let sx := X1 (ContinuousMap.const (X4 0) x)
  let sy := X1 (ContinuousMap.const (X4 0) (f x))
  have hs : CategoryStruct.comp sx (F.f 0) = sy :=
    integralSingularGenerator_map (ContinuousMap.const (X4 0) x) f
  have hl : (X0 Y).liftCycles (CategoryStruct.comp sx (F.f 0)) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
      (X0 Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((X0 Y).iCycles 0)).mp
    rw [liftCycles_i, liftCycles_i, hs]
  change CategoryStruct.comp
      (CategoryStruct.comp ((X0 X).liftCycles sx 0 (by simp) (by simp)) ((X0 X).homologyπ 0))
      (homologyMap F 0) =
    CategoryStruct.comp ((X0 Y).liftCycles sy 0 (by simp) (by simp)) ((X0 Y).homologyπ 0)
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, liftCycles_comp_cyclesMap, hl]

private theorem aug_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    CategoryStruct.comp (homologyMap (X14.map (TopCat.ofHom f)) 0) (aug Y) = aug X := by
  apply h0_hom_ext
  intro x
  rw [← Category.assoc, ptClass_map, ptClass_aug, ptClass_aug]

private theorem aug_isIso (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    IsIso (aug X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε X28.{0})
  infer_instance

private theorem isZero_kernel_aug_of_pathConnected (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : IsZero (kernel (aug X)) := by
  have : IsIso (aug X) := aug_isIso X
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono (kernel.ι (aug X))).mp
  apply (cancel_mono (aug X)).mp
  simp

private def sumFinsuppHom (Q : Type) :
    ModuleCat.of Int (Q →₀ ULift.{0} Int) ⟶ X28.{0} :=
  ModuleCat.ofHom (Finsupp.lsum Int (fun _ : Q => LinearMap.id))

private def h0FinsuppIso (X : Type) [TopologicalSpace X] :
    X23 X 0 ≅ ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{0} Int) := by
  let Q : ZerothHomotopy X → ModuleCat.{0} Int := fun _ => X28.{0}
  let eS : (∐ Q) ≅ ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{0} Int) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit Int (ULift.{0} Int) (ZerothHomotopy X)⟩
  exact (TopCat.of X).singularHomology₀Iso X28.{0} ≪≫ eS

private theorem h0FinsuppIso_aug (X : Type) [TopologicalSpace X] :
    CategoryStruct.comp (h0FinsuppIso X).hom (sumFinsuppHom (ZerothHomotopy X)) = aug X := by
  let Q : ZerothHomotopy X → ModuleCat.{0} Int := fun _ => X28.{0}
  let eS : (∐ Q) ≅ ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{0} Int) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit Int (ULift.{0} Int) (ZerothHomotopy X)⟩
  have hsum : CategoryStruct.comp eS.hom (sumFinsuppHom (ZerothHomotopy X)) =
      Limits.Sigma.desc (fun _ => 𝟙 X28.{0}) := by
    apply Sigma.hom_ext
    intro i
    have hi : CategoryStruct.comp (Sigma.ι Q i) eS.hom =
        ModuleCat.ofHom (Finsupp.lsingle i (R := Int) (M := ULift.{0} Int)) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (Finsupp.lsum Int (fun _ : ZerothHomotopy X => LinearMap.id)) (Finsupp.single i a) = a
    simp
  change CategoryStruct.comp
    (CategoryStruct.comp ((TopCat.of X).singularHomology₀Iso X28.{0}).hom eS.hom)
    (sumFinsuppHom (ZerothHomotopy X)) = aug X
  rw [Category.assoc, hsum]
  exact (TopCat.of X).singularHomology₀Iso_sigma_desc_id X28.{0}

private theorem pathConnected_of_isZero_kernel_aug (X : Type) [TopologicalSpace X] [Nonempty X]
    (h : IsZero (kernel (aug X))) : PathConnectedSpace X := by
  classical
  refine ⟨inferInstance, fun x y => ?_⟩
  by_contra hnj
  have hne : ZerothHomotopy.mk x ≠ ZerothHomotopy.mk y := by
    intro heq
    exact hnj (Quotient.exact heq)
  let v : ZerothHomotopy X →₀ ULift.{0} Int :=
    Finsupp.single (ZerothHomotopy.mk x) (ULift.up 1) -
      Finsupp.single (ZerothHomotopy.mk y) (ULift.up 1)
  have hv_sum : sumFinsuppHom (ZerothHomotopy X) v = 0 := by
    change (Finsupp.lsum Int (fun _ : ZerothHomotopy X => LinearMap.id)) v = 0
    simp only [v, map_sub, Finsupp.lsum_single, LinearMap.id_apply, sub_self]
  let u : X23 X 0 := (h0FinsuppIso X).inv v
  have hu_aug : aug X u = 0 := by
    rw [← h0FinsuppIso_aug X]
    change sumFinsuppHom (ZerothHomotopy X) ((h0FinsuppIso X).hom ((h0FinsuppIso X).inv v)) = 0
    have hinv : (h0FinsuppIso X).hom ((h0FinsuppIso X).inv v) = v :=
      congrArg (fun f => f v) (h0FinsuppIso X).inv_hom_id
    rw [hinv, hv_sum]
  let eKer := ModuleCat.kernelIsoKer (aug X)
  have hker0 := h.of_iso eKer.symm
  have hu0 : (⟨u, hu_aug⟩ : LinearMap.ker (aug X).hom) = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp hker0).elim _ _
  have hu_eq : u = 0 := congrArg Subtype.val hu0
  have hv0 : v = 0 := by
    have h1 : (h0FinsuppIso X).hom u = 0 := by rw [hu_eq, map_zero]
    have h2 : (h0FinsuppIso X).hom u = v :=
      congrArg (fun f => f v) (h0FinsuppIso X).inv_hom_id
    exact h2.symm.trans h1
  have hval := congrArg (fun f : ZerothHomotopy X →₀ ULift.{0} Int => f (ZerothHomotopy.mk x)) hv0
  simp only [v, Finsupp.sub_apply, Finsupp.single_apply, if_neg hne.symm,
    sub_zero, Finsupp.zero_apply] at hval
  exact one_ne_zero (congrArg ULift.down hval)

private def pairSumHom : ModuleCat.of Int (Bool → ULift.{0} Int) ⟶ X28.{0} :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{0} Int) →ₗ[Int] ULift.{0} Int) +
      LinearMap.proj true)

private def pairSumKernelIso : kernel pairSumHom ≅ X28.{0} := by
  let e : LinearMap.ker pairSumHom.hom ≃ₗ[Int] ULift.{0} Int :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0; exact add_neg_cancel a⟩
      left_inv := fun z => by
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          exact (eq_neg_of_add_eq_zero_right hz).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer pairSumHom ≪≫ e.toModuleIso

private def twoComponentsKernelAugIso (X : Type) [TopologicalSpace X]
    (e : ZerothHomotopy X ≃ Bool) :
    kernel (aug X) ≅ X28.{0} := by
  let eF : ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{0} Int) ≅
      ModuleCat.of Int (Bool → ULift.{0} Int) :=
    ((Finsupp.domLCongr (R := Int) (M := ULift.{0} Int) e).trans
      (Finsupp.linearEquivFunOnFinite Int (ULift.{0} Int) Bool)).toModuleIso
  let E := h0FinsuppIso X ≪≫ eF
  have hE : CategoryStruct.comp (aug X) (Iso.refl X28.{0}).hom =
      CategoryStruct.comp E.hom pairSumHom := by
    rw [Iso.refl_hom, Category.comp_id, ← h0FinsuppIso_aug X]
    change CategoryStruct.comp (h0FinsuppIso X).hom (sumFinsuppHom (ZerothHomotopy X)) =
      CategoryStruct.comp (CategoryStruct.comp (h0FinsuppIso X).hom eF.hom) pairSumHom
    rw [Category.assoc]
    congr 1
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i a
    change (Finsupp.lsum Int (fun _ : ZerothHomotopy X => LinearMap.id)) (Finsupp.single i a) =
      ((Finsupp.linearEquivFunOnFinite Int (ULift.{0} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{0} Int) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite Int (ULift.{0} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{0} Int) e) (Finsupp.single i a))) true
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ pairSumKernelIso

private def kernelAugIsoOfHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) : kernel (aug X) ≅ kernel (aug Y) :=
  kernel.mapIso (aug X) (aug Y) (integralHomologyIsoOfHomotopyEquiv h 0) (Iso.refl _) (by
    rw [Iso.refl_hom, Category.comp_id]
    exact (aug_natural h.toFun).symm)

private def s0KernelAugIso : kernel (aug S0) ≅ X28.{0} := by
  let eR : Metric.sphere (0 : ℝ) 1 ≃ Bool :=
    { toFun := fun x => if x.val = 1 then true else false
      invFun := fun b => ⟨if b then 1 else -1, by cases b <;> simp⟩
      left_inv := fun x => by
        have hx : |x.val| = 1 := by
          have := x.property; rw [Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs] at this
          exact this
        apply Subtype.ext
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with h | h <;> norm_num [h]
      right_inv := fun b => by cases b <;> norm_num }
  let e0 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let eS : S0 ≃ Metric.sphere (0 : ℝ) 1 :=
    e0.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change ‖x‖ = 1 ↔ ‖e0 x‖ = 1
      rw [e0.norm_map]; exact Iff.rfl)
  let : Finite S0 := Finite.of_equiv Bool (eS.trans eR).symm
  let e1 : ZerothHomotopy S0 ≃ S0 :=
    { toFun := ZerothHomotopy.lift id (fun x y p => by
        simpa using TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1)
      invFun := ZerothHomotopy.mk
      left_inv := fun q => by obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q; rfl
      right_inv := fun _ => rfl }
  exact twoComponentsKernelAugIso S0 (e1.trans (eS.trans eR))

/-! ### Open-union Mayer–Vietoris corollaries -/

private theorem mv_mono_difference {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat)
    (hUV : IsZero (X23 ↥(U ∪ V) (n + 1))) :
    Mono (X27 U V n) := by
  let S := integralOpenUnionChainSequence U V
  let hS := integralOpenUnionChainSequence_shortExact U V
  have hQ : IsZero (S.X₃.homology (n + 1)) :=
    hUV.of_iso (integralOpenUnionHomologyIso U V hU hV (n + 1))
  have hmf : Mono (homologyMap (X22 (X26 U V) (X25 U V)) n) :=
    (hS.homology_exact₁ (n + 1) n rfl).mono_g (hQ.eq_zero_of_src _)
  have htr : CategoryStruct.comp (X19 (X29 U V) n).hom (X27 U V n) =
      CategoryStruct.comp (homologyMap (X22 (X26 U V) (X25 U V)) n) (X31 U V n).hom :=
    (integralOpenUnionHomologyDifference_transport U V n).symm
  have hcomp_mono : Mono (CategoryStruct.comp (X19 (X29 U V) n).hom (X27 U V n)) := by
    rw [htr]; infer_instance
  rw [← Category.id_comp (X27 U V n), ← Iso.inv_hom_id (X19 (X29 U V) n), Category.assoc]
  infer_instance

private theorem mv_injective_of_isZero_union {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat)
    (hUV : IsZero (X23 ↥(U ∪ V) (n + 1)))
    {z : X23 ↥(U ∩ V) n}
    (h1 : homologyMap (X17 (Set.inter_subset_left : U ∩ V ⊆ U)) n z = 0)
    (h2 : homologyMap (X17 (Set.inter_subset_right : U ∩ V ⊆ V)) n z = 0) :
    z = 0 := by
  have : Mono (X27 U V n) := mv_mono_difference U V hU hV n hUV
  apply (ModuleCat.mono_iff_injective (X27 U V n)).mp inferInstance
  rw [map_zero]
  have hf : (biprod.fst : X23 U n ⊞ X23 V n ⟶ X23 U n) (X27 U V n z) = 0 := by
    have he := congrArg (fun f => f z) (biprod.lift_fst
      (homologyMap (X17 (Set.inter_subset_left : U ∩ V ⊆ U)) n)
      (-homologyMap (X17 (Set.inter_subset_right : U ∩ V ⊆ V)) n))
    exact he.trans h1
  have hs : (biprod.snd : X23 U n ⊞ X23 V n ⟶ X23 V n) (X27 U V n z) = 0 := by
    have he := congrArg (fun f => f z) (biprod.lift_snd
      (homologyMap (X17 (Set.inter_subset_left : U ∩ V ⊆ U)) n)
      (-homologyMap (X17 (Set.inter_subset_right : U ∩ V ⊆ V)) n))
    change (biprod.snd : X23 U n ⊞ X23 V n ⟶ X23 V n) (X27 U V n z) =
      -(homologyMap (X17 (Set.inter_subset_right : U ∩ V ⊆ V)) n z) at he
    rw [he, h2, neg_zero]
  have ht := congrArg (fun f => f (X27 U V n z))
    (biprod.total (X := X23 U n) (Y := X23 V n))
  change (biprod.inl : X23 U n ⟶ X23 U n ⊞ X23 V n)
      ((biprod.fst : X23 U n ⊞ X23 V n ⟶ X23 U n) (X27 U V n z)) +
    (biprod.inr : X23 V n ⟶ X23 U n ⊞ X23 V n)
      ((biprod.snd : X23 U n ⊞ X23 V n ⟶ X23 V n) (X27 U V n z)) = X27 U V n z at ht
  rw [hf, hs, map_zero, map_zero, add_zero] at ht
  exact ht.symm

private theorem isZero_biprod {A B : ModuleCat.{0} Int} (hA : IsZero A) (hB : IsZero B) :
    IsZero (A ⊞ B) := by
  rw [IsZero.iff_id_eq_zero]
  rw [← biprod.total, hA.eq_zero_of_tgt biprod.fst, hB.eq_zero_of_tgt biprod.snd,
    zero_comp, zero_comp, add_zero]

private def mv_iso_shift {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : Nat)
    (hU1 : IsZero (X23 U (n + 1))) (hV1 : IsZero (X23 V (n + 1)))
    (hU0 : IsZero (X23 U n)) (hV0 : IsZero (X23 V n)) :
    X23 ↥(U ∪ V) (n + 1) ≅ X23 ↥(U ∩ V) n := by
  let S := integralOpenUnionChainSequence U V
  let hS := integralOpenUnionChainSequence_shortExact U V
  have h1 : IsZero (S.X₂.homology (n + 1)) :=
    (isZero_biprod hU1 hV1).of_iso (X31 U V (n + 1))
  have h0 : IsZero (S.X₂.homology n) :=
    (isZero_biprod hU0 hV0).of_iso (X31 U V n)
  exact (integralOpenUnionHomologyIso U V hU hV (n + 1)).symm ≪≫
    hS.δIso (n + 1) n rfl h1 h0 ≪≫ X19 (X29 U V) n

private def mv_one_iso_ker_aug {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hU1 : IsZero (X23 U 1)) (hV1 : IsZero (X23 V 1))
    [PathConnectedSpace U] [PathConnectedSpace V] :
    X23 ↥(U ∪ V) 1 ≅ kernel (aug ↥(U ∩ V)) := by
  let S := integralOpenUnionChainSequence U V
  let hS := integralOpenUnionChainSequence_shortExact U V
  have h1 : IsZero (S.X₂.homology 1) :=
    (isZero_biprod hU1 hV1).of_iso (X31 U V 1)
  haveI : Mono (hS.δ 1 0 rfl) := hS.mono_δ 1 0 rfl h1
  let e1 : S.X₃.homology 1 ≅ kernel (homologyMap S.f 0) :=
    (hS.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)
  let e2 : kernel (homologyMap S.f 0) ≅ kernel (X27 U V 0) :=
    kernel.mapIso (homologyMap S.f 0) (X27 U V 0) (X19 (X29 U V) 0) (X31 U V 0)
      (integralOpenUnionHomologyDifference_transport U V 0)
  haveI : IsIso (aug U) := aug_isIso U
  haveI : IsIso (aug V) := aug_isIso V
  let eUV : X23 U 0 ⊞ X23 V 0 ≅ X28.{0} ⊞ X28.{0} :=
    biprod.mapIso (asIso (aug U)) (asIso (aug V))
  let diag : X28.{0} ⟶ X28.{0} ⊞ X28.{0} := biprod.lift (𝟙 X28.{0}) (-𝟙 X28.{0})
  have hdiag_mono : Mono diag := by
    have hsec : CategoryStruct.comp diag biprod.fst = 𝟙 X28.{0} := biprod.lift_fst _ _
    exact mono_of_mono_fac hsec
  have hfac : CategoryStruct.comp (X27 U V 0) eUV.hom =
      CategoryStruct.comp (aug ↥(U ∩ V)) diag := by
    apply biprod.hom_ext
    · simp only [Category.assoc, X27, eUV, diag, biprod.mapIso_hom, biprod.map_fst,
        biprod.lift_fst_assoc, biprod.lift_fst, Category.comp_id]
      exact aug_natural ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩
    · simp only [Category.assoc, X27, eUV, diag, biprod.mapIso_hom, biprod.map_snd,
        biprod.lift_snd_assoc, biprod.lift_snd, Preadditive.neg_comp, Preadditive.comp_neg,
        Category.comp_id]
      exact congrArg Neg.neg
        (aug_natural ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion _⟩)
  let e3 : kernel (X27 U V 0) ≅ kernel (CategoryStruct.comp (X27 U V 0) eUV.hom) :=
    (kernelCompMono (X27 U V 0) eUV.hom).symm
  let e4 : kernel (CategoryStruct.comp (X27 U V 0) eUV.hom) ≅
      kernel (CategoryStruct.comp (aug ↥(U ∩ V)) diag) :=
    kernelIsoOfEq hfac
  let e5 : kernel (CategoryStruct.comp (aug ↥(U ∩ V)) diag) ≅ kernel (aug ↥(U ∩ V)) :=
    kernelCompMono (aug ↥(U ∩ V)) diag
  exact (integralOpenUnionHomologyIso U V hU hV 1).symm ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5

/-! ### Spheres, punctured charts, and `H_2(S²) ≅ ℤ` -/

private def puncturedSpaceSphereHomotopyEquiv
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩, continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : ℝ := (1 - (z.1 : ℝ)) * ‖z.2.val‖⁻¹ + (z.1 : ℝ)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : ℝ) = 1
    · simp [c, ht]
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)) hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun x => by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left := fun x => by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x; change ‖x.val‖⁻¹ • x.val = x.val; simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

private theorem exists_sphere_puncture_homeomorph
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : Nat) [Fact (Module.finrank ℝ E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace ℝ (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere ℝ v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

private theorem exists_sphere_contractible_open_cover (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let S := sphere (0 : E) 1
  have : Fact (Module.finrank ℝ E = (n + 1) + 1) := ⟨by simp [E]⟩
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1).mpr zero_le_one
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := exists_sphere_puncture_homeomorph (n + 1) p
  obtain ⟨hB, _⟩ := exists_sphere_puncture_homeomorph (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right; simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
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
    exact ⟨fun hx h => hx (congrArg Subtype.val h), fun hx h => hx (Subtype.ext h)⟩
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace ℝ (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace ℝ (Fin (n + 1))))⟩

private def s1H1Iso : X23 S1 1 ≅ X28.{0} := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcov, hAc, hBc, ⟨hAB⟩⟩ := exists_sphere_contractible_open_cover 0
  have : ContractibleSpace A := hAc
  have : ContractibleSpace B := hBc
  have eUniv : S1 ≃ₜ ↥(A ∪ B) := (Homeomorph.Set.univ S1).symm.trans (Homeomorph.setCongr hcov.symm)
  exact ⟨X19 eUniv 1 ≪≫
    mv_one_iso_ker_aug A B hA hB
      (integral_contractible_homology_isZero A 1 one_ne_zero)
      (integral_contractible_homology_isZero B 1 one_ne_zero) ≪≫
    kernelAugIsoOfHomotopyEquiv hAB ≪≫ s0KernelAugIso⟩

private def s2H2Iso : X23 S2 2 ≅ X28.{0} := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcov, hAc, hBc, ⟨hAB⟩⟩ := exists_sphere_contractible_open_cover 1
  have : ContractibleSpace A := hAc
  have : ContractibleSpace B := hBc
  have eUniv : S2 ≃ₜ ↥(A ∪ B) := (Homeomorph.Set.univ S2).symm.trans (Homeomorph.setCongr hcov.symm)
  exact ⟨X19 eUniv 2 ≪≫
    mv_iso_shift A B hA hB 1
      (integral_contractible_homology_isZero A 2 (by omega))
      (integral_contractible_homology_isZero B 2 (by omega))
      (integral_contractible_homology_isZero A 1 one_ne_zero)
      (integral_contractible_homology_isZero B 1 one_ne_zero) ≪≫
    integralHomologyIsoOfHomotopyEquiv hAB 1 ≪≫ s1H1Iso⟩

/-! ### Compact support of singular boundaries -/

private theorem homologyClass_zero_iff_boundary
    (C : ChainComplex (ModuleCat.{0} Int) Nat) (n : Nat) (z : C.cycles n) :
    C.homologyπ n z = 0 ↔ ∃ b : C.X (n + 1), C.d (n + 1) n b = C.iCycles n z := by
  let S := ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n)
    (C.toCycles_comp_homologyπ (n + 1) n)
  have hS : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel (n + 1) n (by simp))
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

private theorem exists_compact_boundary_support {X : Type} [TopologicalSpace X]
    {U₀ Uinf : Set X} (h0inf : U₀ ⊆ Uinf) (n : Nat) (z : X23 U₀ n)
    (hz : homologyMap (X17 h0inf) n z = 0) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ Uinf ∧
      ∀ (U : Set X) (h0U : U₀ ⊆ U), U ⊆ Uinf → C ⊆ U →
        homologyMap (X17 h0U) n z = 0 := by
  classical
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective ((X0 U₀).homologyπ n)).mp inferInstance z
  have hpi : (X0 Uinf).homologyπ n (cyclesMap (X17 h0inf) n c) = 0 := by
    have he := congrArg (fun g => g c) (homologyπ_naturality (φ := X17 h0inf) (i := n))
    change homologyMap (X17 h0inf) n ((X0 U₀).homologyπ n c) =
      (X0 Uinf).homologyπ n (cyclesMap (X17 h0inf) n c) at he
    rw [hc] at he
    exact he.symm.trans hz
  obtain ⟨b, hb⟩ := (homologyClass_zero_iff_boundary (X0 Uinf) n _).mp hpi
  let F := (X11 Uinf (n + 1) b).support
  let C : Set X := ⋃ s ∈ F, Set.range (Subtype.val ∘ (s : X4 (n + 1) → Uinf))
  have hC_compact : IsCompact C :=
    F.isCompact_biUnion (fun s _ => isCompact_range (continuous_subtype_val.comp s.continuous))
  have hC_sub : C ⊆ Uinf := by
    intro x hx
    obtain ⟨s, _, y, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact (s y).property
  refine ⟨C, hC_compact, hC_sub, fun U h0U hUinf hCU => ?_⟩
  let A : Set Uinf := (Subtype.val : Uinf → X) ⁻¹' U
  have hb_range : b ∈ LinearMap.range ((X9 A).f (n + 1)).hom := by
    rw [integral_subspace_range_iff]
    intro s hs y hy
    obtain ⟨t, rfl⟩ := hy
    exact hCU (Set.mem_iUnion₂.mpr ⟨s, hs, t, rfl⟩)
  obtain ⟨bA, hbA⟩ := hb_range
  let eAU : A ≃ₜ U :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hUinf x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let mAU : X0 A ⟶ X0 U := X14.map (TopCat.ofHom ⟨eAU, eAU.continuous⟩)
  have hm_comp : CategoryStruct.comp mAU (X17 hUinf) = X9 A := by
    change CategoryStruct.comp (X14.map _) (X14.map _) = X14.map _
    rw [← Functor.map_comp]
    rfl
  let bU : (X0 U).X (n + 1) := mAU.f (n + 1) bA
  have hbU : (X17 hUinf).f (n + 1) bU = b := by
    have he := congrArg (fun f : X0 A ⟶ X0 Uinf => f.f (n + 1) bA) hm_comp
    exact he.trans hbA
  have hfac_top : CategoryStruct.comp (X17 hUinf) (X9 Uinf) = X9 U := by
    change CategoryStruct.comp (X14.map _) (X14.map _) = X14.map _
    rw [← Functor.map_comp]; rfl
  have : Mono ((X17 hUinf).f n) := by
    have hfac : CategoryStruct.comp ((X17 hUinf).f n) ((X9 Uinf).f n) = (X9 U).f n :=
      congrArg (fun f : X0 U ⟶ X0 X => f.f n) hfac_top
    have : Mono (X9 U) := integralSubspaceChains_mono U
    exact mono_of_mono_fac hfac
  have hcomp0 : CategoryStruct.comp (X17 h0U) (X17 hUinf) = X17 h0inf := by
    change CategoryStruct.comp (X14.map _) (X14.map _) = X14.map _
    rw [← Functor.map_comp]; rfl
  have hd_eq : (X0 U).d (n + 1) n bU = (X0 U).iCycles n (cyclesMap (X17 h0U) n c) := by
    apply (ModuleCat.mono_iff_injective ((X17 hUinf).f n)).mp inferInstance
    have h1 := congrArg (fun g => g bU) ((X17 hUinf).comm (n + 1) n).symm
    change (X17 hUinf).f n ((X0 U).d (n + 1) n bU) =
      (X0 Uinf).d (n + 1) n ((X17 hUinf).f (n + 1) bU) at h1
    rw [h1, hbU, hb]
    have h2 := congrArg (fun g => g (cyclesMap (X17 h0U) n c)) (cyclesMap_i (X17 hUinf) n)
    change (X0 Uinf).iCycles n (cyclesMap (X17 hUinf) n (cyclesMap (X17 h0U) n c)) =
      (X17 hUinf).f n ((X0 U).iCycles n (cyclesMap (X17 h0U) n c)) at h2
    rw [← h2]
    have h3 : cyclesMap (X17 hUinf) n (cyclesMap (X17 h0U) n c) = cyclesMap (X17 h0inf) n c := by
      have hc2 := congrArg (fun g : X0 U₀ ⟶ X0 Uinf => cyclesMap g n c) hcomp0
      simpa only [cyclesMap_comp, ConcreteCategory.comp_apply] using hc2
    rw [h3]
  have hpiU : (X0 U).homologyπ n (cyclesMap (X17 h0U) n c) = 0 :=
    (homologyClass_zero_iff_boundary (X0 U) n _).mpr ⟨bU, hd_eq⟩
  have he := congrArg (fun g => g c) (homologyπ_naturality (φ := X17 h0U) (i := n))
  change homologyMap (X17 h0U) n ((X0 U₀).homologyπ n c) =
    (X0 U).homologyπ n (cyclesMap (X17 h0U) n c) at he
  rw [hc] at he
  exact he.trans hpiU

/-! ### Hatcher Proposition 2B.1(a): Cube complements in `S³` are reduced-acyclic -/

private def Cube : ℕ → Type
  | 0 => PUnit
  | k + 1 => Set.Icc (-1 : ℝ) 1 × Cube k

private instance cubeTop : ∀ k : ℕ, TopologicalSpace (Cube k)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | k + 1 => @instTopologicalSpaceProd _ _ inferInstance (cubeTop k)

private instance cubeCompact : ∀ k : ℕ, CompactSpace (Cube k)
  | 0 => inferInstanceAs (CompactSpace PUnit)
  | k + 1 => by
      let := cubeTop k
      let := cubeCompact k
      change CompactSpace (Set.Icc (-1 : ℝ) 1 × Cube k)
      infer_instance

private def ReducedAcyclic (U : Set S3) : Prop :=
  U.Nonempty ∧ PathConnectedSpace U ∧ ∀ n : Nat, IsZero (X23 U (n + 1))

private theorem cube_complement_acyclic :
    ∀ (k : ℕ) (h : Cube k → S3), Continuous h → Function.Injective h →
      ∀ (p₀ : S3), p₀ ∉ Set.range h →
      ReducedAcyclic (Set.range h)ᶜ
  | 0, h, _, _, _, _ => by
    have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
    have hrange : Set.range h = {h PUnit.unit} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ => hy.symm, fun hx => ⟨PUnit.unit, hx.symm⟩⟩
    rw [hrange]
    obtain ⟨e, _⟩ := exists_sphere_puncture_homeomorph 3 (h PUnit.unit)
    have : ContractibleSpace ↥({h PUnit.unit}ᶜ : Set S3) := e.contractibleSpace
    refine ⟨⟨-h PUnit.unit, by simpa using (ne_neg_of_mem_unit_sphere ℝ (h PUnit.unit)).symm⟩,
      inferInstance, fun n => integral_contractible_homology_isZero _ (n + 1) (Nat.succ_ne_zero n)⟩
  | k + 1, h, hc, hi, p₀, hp₀ => by
    have ih := cube_complement_acyclic k
    have hne : (Set.range h)ᶜ.Nonempty := ⟨p₀, hp₀⟩
    have : Nonempty ↥(Set.range h)ᶜ := hne.to_subtype
    -- Helper: for any closed subinterval [a, b] ⊆ [-1, 1], let K a b = h '' ([a, b] × Cube k)
    let K : ℝ → ℝ → Set S3 := fun a b =>
      h '' {p : Cube (k + 1) | a ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ b}
    have hK_closed : ∀ a b : ℝ, IsClosed (K a b) := fun a b => by
      have hS : IsClosed {p : Cube (k + 1) | a ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ b} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
          (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
      exact (hS.isCompact.image hc).isClosed
    have hK_full : K (-1) 1 = Set.range h := by
      ext x
      simp only [K, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨p, ⟨p.1.2.1, p.1.2.2⟩, rfl⟩
    have hslice_acyc : ∀ t : Set.Icc (-1 : ℝ) 1,
        ReducedAcyclic (h '' {p : Cube (k + 1) | p.1 = t})ᶜ := fun t => by
      let ht : Cube k → S3 := fun y => h (t, y)
      have htc : Continuous ht := hc.comp (continuous_const.prodMk continuous_id)
      have hti : Function.Injective ht := fun y₁ y₂ heq =>
        congrArg Prod.snd (hi heq)
      have hp₀t : p₀ ∉ Set.range ht := by
        rintro ⟨y, hy⟩; exact hp₀ ⟨(t, y), hy⟩
      have hreq : Set.range ht = h '' {p : Cube (k + 1) | p.1 = t} := by
        ext x
        simp only [ht, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, rfl⟩; exact ⟨(t, y), rfl, rfl⟩
        · rintro ⟨⟨t', y⟩, rfl, rfl⟩; exact ⟨y, rfl⟩
      rw [← hreq]
      exact ih ht htc hti p₀ hp₀t
    -- Core bisection lemma: any z in H_n(U₀) that vanishes on every slice complement is 0!
    have hbisect : ∀ (n : Nat) (z : X23 ↥(Set.range h)ᶜ n),
        (∀ t : Set.Icc (-1 : ℝ) 1,
          homologyMap (X17 (Set.compl_subset_compl.mpr
            (Set.image_subset_range h {p : Cube (k + 1) | p.1 = t}))) n z = 0) →
        z = 0 := by
      intro n z hvanish
      by_contra hzne
      -- State of bisection: (a, b) with -1 ≤ a ≤ b ≤ 1, b - a = 2 / 2^j, z nonzero on (K a b)ᶜ
      let hK_sub : ∀ a b : ℝ, (Set.range h)ᶜ ⊆ (K a b)ᶜ := fun a b =>
        Set.compl_subset_compl.mpr
          (Set.image_subset_range h {q : Cube (k + 1) | a ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ b})
      let Good (j : ℕ) (p : ℝ × ℝ) : Prop :=
        -1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.2 - p.1 = 2 / (2 : ℝ) ^ j ∧
        homologyMap (X17 (hK_sub p.1 p.2)) n z ≠ 0
      have hstep : ∀ j p, Good j p →
          ∃ p', Good (j + 1) p' ∧ p.1 ≤ p'.1 ∧ p'.2 ≤ p.2 := by
        rintro j ⟨a, b⟩ ⟨ha1, hab, hb1, hlen, hnz⟩
        dsimp only at ha1 hab hb1 hlen
        let m := (a + b) / 2
        have hm1 : a ≤ m := by dsimp only [m]; linarith
        have hm2 : m ≤ b := by dsimp only [m]; linarith
        have hm_mem : m ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
        let U := (K a m)ᶜ
        let V := (K m b)ᶜ
        have hU : IsOpen U := (hK_closed a m).isOpen_compl
        have hV : IsOpen V := (hK_closed m b).isOpen_compl
        have hinter : U ∩ V = (K a b)ᶜ := by
          rw [← Set.compl_union]
          congr 1
          ext x
          simp only [K, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨p, ⟨hp1, hp2⟩, rfl⟩ | ⟨p, ⟨hp1, hp2⟩, rfl⟩)
            · exact ⟨p, ⟨hp1, by linarith⟩, rfl⟩
            · exact ⟨p, ⟨by linarith, hp2⟩, rfl⟩
          · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
            rcases le_total (p.1 : ℝ) m with hpm | hmp
            · exact Or.inl ⟨p, ⟨hp1, hpm⟩, rfl⟩
            · exact Or.inr ⟨p, ⟨hmp, hp2⟩, rfl⟩
        have hunion : U ∪ V = (h '' {p : Cube (k + 1) | p.1 = ⟨m, hm_mem⟩})ᶜ := by
          rw [← Set.compl_inter]
          congr 1
          ext x
          simp only [K, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨p₁, ⟨h1a, h1m⟩, rfl⟩, ⟨p₂, ⟨h2m, h2b⟩, hp12⟩⟩
            have hpeq : p₂ = p₁ := hi hp12
            rw [hpeq] at h2m
            exact ⟨p₁, Subtype.ext (le_antisymm h1m h2m), rfl⟩
          · rintro ⟨p, hpm, rfl⟩
            have hpval : (p.1 : ℝ) = m := congrArg Subtype.val hpm
            exact ⟨⟨p, ⟨by linarith, by linarith⟩, rfl⟩, ⟨p, ⟨by linarith, by linarith⟩, rfl⟩⟩
        have hUV_zero : IsZero (X23 ↥(U ∪ V) (n + 1)) := by
          rw [hunion]
          exact (hslice_acyc ⟨m, hm_mem⟩).2.2 n
        let z_ab : X23 ↥(K a b)ᶜ n := homologyMap (X17 (hK_sub a b)) n z
        let z_inter : X23 ↥(U ∩ V) n :=
          (X19 (Homeomorph.setCongr hinter.symm) n).hom z_ab
        have hnz_inter : z_inter ≠ 0 := by
          intro h0
          have := congrArg (X19 (Homeomorph.setCongr hinter.symm) n).inv h0
          rw [map_zero] at this
          have hinv : (X19 (Homeomorph.setCongr hinter.symm) n).inv z_inter = z_ab :=
            congrArg (fun f => f z_ab) (X19 (Homeomorph.setCongr hinter.symm) n).hom_inv_id
          exact hnz (hinv.symm.trans this)
        have hor : homologyMap (X17 (Set.inter_subset_left : U ∩ V ⊆ U)) n z_inter ≠ 0 ∨
            homologyMap (X17 (Set.inter_subset_right : U ∩ V ⊆ V)) n z_inter ≠ 0 := by
          by_contra hboth
          push Not at hboth
          exact hnz_inter (mv_injective_of_isZero_union U V hU hV n hUV_zero hboth.1 hboth.2)
        have hlen' : m - a = 2 / (2 : ℝ) ^ (j + 1) ∧ b - m = 2 / (2 : ℝ) ^ (j + 1) := by
          constructor
          · calc m - a = (b - a) / 2 := by dsimp only [m]; ring
              _ = (2 / (2 : ℝ) ^ j) / 2 := by rw [hlen]
              _ = 2 / (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
          · calc b - m = (b - a) / 2 := by dsimp only [m]; ring
              _ = (2 / (2 : ℝ) ^ j) / 2 := by rw [hlen]
              _ = 2 / (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
        have hfacL : homologyMap (X17 (Set.inter_subset_left : U ∩ V ⊆ U)) n z_inter =
            homologyMap (X17 (hK_sub a m)) n z := by
          have hcomp : CategoryStruct.comp (X17 (hK_sub a b))
              (CategoryStruct.comp
                (X14.map (TopCat.isoOfHomeo (Homeomorph.setCongr hinter.symm)).hom)
                (X17 (Set.inter_subset_left : U ∩ V ⊆ U))) = X17 (hK_sub a m) := by
            change CategoryStruct.comp (X14.map _)
              (CategoryStruct.comp (X14.map _) (X14.map _)) = X14.map _
            rw [← Functor.map_comp, ← Functor.map_comp]; rfl
          have hmap := congrArg (fun f : X0 ↥(Set.range h)ᶜ ⟶ X0 U => homologyMap f n z) hcomp
          simp only [homologyMap_comp, ConcreteCategory.comp_apply] at hmap
          exact hmap
        have hfacR : homologyMap (X17 (Set.inter_subset_right : U ∩ V ⊆ V)) n z_inter =
            homologyMap (X17 (hK_sub m b)) n z := by
          have hcomp : CategoryStruct.comp (X17 (hK_sub a b))
              (CategoryStruct.comp
                (X14.map (TopCat.isoOfHomeo (Homeomorph.setCongr hinter.symm)).hom)
                (X17 (Set.inter_subset_right : U ∩ V ⊆ V))) = X17 (hK_sub m b) := by
            change CategoryStruct.comp (X14.map _)
              (CategoryStruct.comp (X14.map _) (X14.map _)) = X14.map _
            rw [← Functor.map_comp, ← Functor.map_comp]; rfl
          have hmap := congrArg (fun f : X0 ↥(Set.range h)ᶜ ⟶ X0 V => homologyMap f n z) hcomp
          simp only [homologyMap_comp, ConcreteCategory.comp_apply] at hmap
          exact hmap
        rcases hor with hL | hR
        · rw [hfacL] at hL
          exact ⟨(a, m), ⟨ha1, by linarith, by linarith, hlen'.1, hL⟩, le_rfl, by linarith⟩
        · rw [hfacR] at hR
          exact ⟨(m, b), ⟨by linarith, by linarith, hb1, hlen'.2, hR⟩, by linarith, le_rfl⟩
      have h0 : Good 0 (-1, 1) := by
        refine ⟨le_rfl, by norm_num, le_rfl, by norm_num, ?_⟩
        intro hz0
        have heq : X17 (hK_sub (-1) 1) =
            (X14.mapIso (TopCat.isoOfHomeo (Homeomorph.setCongr (congrArg compl hK_full.symm)))).hom := rfl
        have hiso : IsIso (homologyMap (X17 (hK_sub (-1) 1)) n) := by
          rw [heq]; infer_instance
        exact hzne ((ModuleCat.mono_iff_injective _).mp inferInstance (hz0.trans (map_zero _).symm))
      -- Build nested sequence by recursion
      let seq : ∀ j : ℕ, {p : ℝ × ℝ // Good j p} :=
        Nat.rec ⟨(-1, 1), h0⟩ (fun j s =>
          ⟨Classical.choose (hstep j s.1 s.2), (Classical.choose_spec (hstep j s.1 s.2)).1⟩)
      have hmono_a : ∀ j, (seq j).1.1 ≤ (seq (j + 1)).1.1 := fun j =>
        (Classical.choose_spec (hstep j (seq j).1 (seq j).2)).2.1
      have hanti_b : ∀ j, (seq (j + 1)).1.2 ≤ (seq j).1.2 := fun j =>
        (Classical.choose_spec (hstep j (seq j).1 (seq j).2)).2.2
      have ha_le_b : ∀ i j, (seq i).1.1 ≤ (seq j).1.2 := by
        intro i j
        have hmono : Monotone (fun m => (seq m).1.1) := monotone_nat_of_le_succ hmono_a
        have hanti : Antitone (fun m => (seq m).1.2) := antitone_nat_of_succ_le hanti_b
        exact le_trans (hmono (le_max_left i j))
          (le_trans (seq (max i j)).2.2.1 (hanti (le_max_right i j)))
      let t_inf : ℝ := ⨆ j : ℕ, (seq j).1.1
      have hbdd : BddAbove (Set.range (fun j : ℕ => (seq j).1.1)) :=
        ⟨1, by rintro _ ⟨j, rfl⟩; exact le_trans (seq j).2.2.1 (seq j).2.2.2.1⟩
      have ha_le_t : ∀ j, (seq j).1.1 ≤ t_inf := fun j => le_ciSup hbdd j
      have ht_le_b : ∀ j, t_inf ≤ (seq j).1.2 := fun j =>
        ciSup_le (fun i => ha_le_b i j)
      have ht_mem : t_inf ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨le_trans (seq 0).2.1 (ha_le_t 0), le_trans (ht_le_b 0) (seq 0).2.2.2.1⟩
      -- By compact support on the limit slice t_inf:
      let tFin : Set.Icc (-1 : ℝ) 1 := ⟨t_inf, ht_mem⟩
      obtain ⟨C, hC_comp, hC_sub, hC_kill⟩ :=
        exists_compact_boundary_support
          (Set.compl_subset_compl.mpr (Set.image_subset_range h {p : Cube (k + 1) | p.1 = tFin}))
          n z (hvanish tFin)
      -- F = {t ∈ ℝ | ∃ y : Cube k, ∃ ht : t ∈ [-1, 1], h (⟨t, ht⟩, y) ∈ C} is closed and avoids t_inf
      let preC : Set (Cube (k + 1)) := h ⁻¹' C
      have hpreC_comp : IsCompact preC := (hC_comp.isClosed.preimage hc).isCompact
      let projC : Set ℝ := (fun p : Cube (k + 1) => (p.1 : ℝ)) '' preC
      have hprojC_closed : IsClosed projC :=
        (hpreC_comp.image (continuous_subtype_val.comp continuous_fst)).isClosed
      have ht_not_projC : t_inf ∉ projC := by
        rintro ⟨⟨⟨t, ht⟩, y⟩, hmem, rfl⟩
        have h1 : h (⟨t_inf, ht_mem⟩, y) ∈ C := hmem
        have h2 : h (⟨t_inf, ht_mem⟩, y) ∉ h '' {p : Cube (k + 1) | p.1 = tFin} := hC_sub h1
        exact h2 ⟨(⟨t_inf, ht_mem⟩, y), rfl, rfl⟩
      obtain ⟨δ, hδpos, hδball⟩ :=
        Metric.isOpen_iff.mp hprojC_closed.isOpen_compl t_inf ht_not_projC
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hlen_lt : (seq j).1.2 - (seq j).1.1 < δ := by
        rw [(seq j).2.2.2.2.1]
        have hpow : (1 / 2 : ℝ) ^ j = 1 / (2 : ℝ) ^ j := by rw [one_div_pow]
        rw [hpow] at hj
        have h2 : 2 / (2 : ℝ) ^ j = 2 * (1 / (2 : ℝ) ^ j) := by ring
        linarith
      have hC_in_j : C ⊆ (K (seq j).1.1 (seq j).1.2)ᶜ := by
        intro x hxC hxK
        obtain ⟨p, ⟨hpa, hpb⟩, rfl⟩ := hxK
        have hp_proj : (p.1 : ℝ) ∈ projC := ⟨p, hxC, rfl⟩
        have hdist : dist (p.1 : ℝ) t_inf < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 := ha_le_t j
          have h2 := ht_le_b j
          constructor <;> linarith
        exact hδball hdist hp_proj
      have hkill := hC_kill (K (seq j).1.1 (seq j).1.2)ᶜ
        (Set.compl_subset_compl.mpr (Set.image_subset_range h _))
        (Set.compl_subset_compl.mpr (fun x hx => by
          obtain ⟨p, hpeq, rfl⟩ := hx
          refine ⟨p, ?_, rfl⟩
          have hpval : (p.1 : ℝ) = t_inf := congrArg Subtype.val hpeq
          exact ⟨by linarith [ha_le_t j], by linarith [ht_le_b j]⟩))
        hC_in_j
      exact (seq j).2.2.2.2.2 hkill
    -- Now conclude both PathConnectedSpace and IsZero H_{n+1} from hbisect!
    refine ⟨hne, ?_, fun n => ?_⟩
    · apply pathConnected_of_isZero_kernel_aug
      let eKer := ModuleCat.kernelIsoKer (aug ↥(Set.range h)ᶜ)
      refine (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => ?_⟩).of_iso eKer
      have hsub : a.1 - b.1 = 0 := by
        apply hbisect 0 (a.1 - b.1)
        intro t
        have haug : aug ↥(h '' {p : Cube (k + 1) | p.1 = t})ᶜ
            (homologyMap (X17 (Set.compl_subset_compl.mpr
              (Set.image_subset_range h {p : Cube (k + 1) | p.1 = t}))) 0 (a.1 - b.1)) = 0 := by
          have hnat := congrArg (fun f => f (a.1 - b.1))
            (aug_natural ⟨Set.inclusion (Set.compl_subset_compl.mpr
              (Set.image_subset_range h {p : Cube (k + 1) | p.1 = t})),
              continuous_inclusion _⟩)
          change aug _ (homologyMap (X17 (Set.compl_subset_compl.mpr
            (Set.image_subset_range h {p : Cube (k + 1) | p.1 = t}))) 0 (a.1 - b.1)) =
            aug _ (a.1 - b.1) at hnat
          rw [hnat, map_sub, a.2, b.2, sub_self]
        have : PathConnectedSpace ↥(h '' {p : Cube (k + 1) | p.1 = t})ᶜ := (hslice_acyc t).2.1
        have : IsIso (aug ↥(h '' {p : Cube (k + 1) | p.1 = t})ᶜ) := aug_isIso _
        exact (ModuleCat.mono_iff_injective (aug _)).mp inferInstance
          (haug.trans (map_zero _).symm)
      exact Subtype.ext (sub_eq_zero.mp hsub)
    · apply ModuleCat.isZero_iff_subsingleton.mpr
      refine ⟨fun a b => ?_⟩
      have hsub : a - b = 0 := by
        apply hbisect (n + 1) (a - b)
        intro t
        exact (ModuleCat.isZero_iff_subsingleton.mp ((hslice_acyc t).2.2 n)).elim _ _
      exact sub_eq_zero.mp hsub

/-! ### Cube boundary geometry and Hatcher Proposition 2B.1(b) for `S² ↪ S³` -/

private def Q3 : Set E3 := {v | ∀ i : Fin 3, |v i| ≤ 1}
private def IntQ3 : Set E3 := {v | ∀ i : Fin 3, |v i| < 1}
private def BdQ3 : Set E3 := {v ∈ Q3 | ∃ i : Fin 3, |v i| = 1}

private def Q3EquivCube3 : ↥Q3 ≃ₜ Cube 3 where
  toFun v := (⟨v.1 0, abs_le.mp (v.2 0)⟩, ⟨v.1 1, abs_le.mp (v.2 1)⟩,
    ⟨v.1 2, abs_le.mp (v.2 2)⟩, PUnit.unit)
  invFun p := ⟨WithLp.toLp 2 ![p.1.1, p.2.1.1, p.2.2.1.1], fun i => by
    fin_cases i
    · exact abs_le.mpr p.1.2
    · exact abs_le.mpr p.2.1.2
    · exact abs_le.mpr p.2.2.1.2⟩
  left_inv v := by
    apply Subtype.ext; ext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨x, y, z, ⟨⟩⟩; rfl
  continuous_toFun := by
    have h0 : Continuous (fun v : ↥Q3 => v.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val
    have h1 : Continuous (fun v : ↥Q3 => v.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val
    have h2 : Continuous (fun v : ↥Q3 => v.1 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val
    exact (h0.subtype_mk _).prodMk ((h1.subtype_mk _).prodMk
      ((h2.subtype_mk _).prodMk continuous_const))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

/-- Smooth radial-box hemisphere map `Cube 2 → ∂Q3` onto `{v ∈ ∂Q3 | 0 ≤ sgn * v 2}` (`sgn = ±1`). -/
private def toHem (sgn : ℝ) (p : Cube 2) : E3 :=
  let x : ℝ := p.1.1
  let y : ℝ := p.2.1.1
  let s : ℝ := max (1 / 2) (max |x| |y|)
  WithLp.toLp 2 ![x / s, y / s, sgn * (2 - 2 * s)]

private lemma toHem_continuous (sgn : ℝ) : Continuous (toHem sgn) := by
  have hx : Continuous (fun p : Cube 2 => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : Cube 2 => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hs : Continuous (fun p : Cube 2 => max (1 / 2 : ℝ) (max |(p.1 : ℝ)| |(p.2.1 : ℝ)|)) :=
    continuous_const.max (hx.abs.max hy.abs)
  have hs_ne : ∀ p : Cube 2, max (1 / 2 : ℝ) (max |(p.1 : ℝ)| |(p.2.1 : ℝ)|) ≠ 0 := fun p => by
    have : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) (max |(p.1 : ℝ)| |(p.2.1 : ℝ)|) := le_max_left _ _
    linarith
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact hx.div hs hs_ne
  · exact hy.div hs hs_ne
  · exact continuous_const.mul (continuous_const.sub (continuous_const.mul hs))

private lemma toHem_injective {sgn : ℝ} (hsgn : sgn * sgn = 1) :
    Function.Injective (toHem sgn) := by
  intro p₁ p₂ heq
  have h0 : toHem sgn p₁ 0 = toHem sgn p₂ 0 := congrArg (fun v : E3 => v 0) heq
  have h1 : toHem sgn p₁ 1 = toHem sgn p₂ 1 := congrArg (fun v : E3 => v 1) heq
  have h2 : toHem sgn p₁ 2 = toHem sgn p₂ 2 := congrArg (fun v : E3 => v 2) heq
  dsimp only [toHem, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h0 h1 h2
  have hs1 : (1 / 2 : ℝ) ≤ max (1 / 2) (max |(p₁.1 : ℝ)| |(p₁.2.1 : ℝ)|) := le_max_left _ _
  have hs2 : (1 / 2 : ℝ) ≤ max (1 / 2) (max |(p₂.1 : ℝ)| |(p₂.2.1 : ℝ)|) := le_max_left _ _
  have hs_eq : max (1 / 2 : ℝ) (max |(p₁.1 : ℝ)| |(p₁.2.1 : ℝ)|) =
      max (1 / 2 : ℝ) (max |(p₂.1 : ℝ)| |(p₂.2.1 : ℝ)|) := by
    have hmul := congrArg (fun t => sgn * t) h2
    have hmul' : 2 - 2 * max (1 / 2 : ℝ) (max |(p₁.1 : ℝ)| |(p₁.2.1 : ℝ)|) =
        2 - 2 * max (1 / 2 : ℝ) (max |(p₂.1 : ℝ)| |(p₂.2.1 : ℝ)|) := by
      calc _ = (sgn * sgn) * (2 - 2 * max (1 / 2 : ℝ) (max |(p₁.1 : ℝ)| |(p₁.2.1 : ℝ)|)) := by
            rw [hsgn, one_mul]
        _ = sgn * (sgn * (2 - 2 * max (1 / 2 : ℝ) (max |(p₁.1 : ℝ)| |(p₁.2.1 : ℝ)|))) := by ring
        _ = sgn * (sgn * (2 - 2 * max (1 / 2 : ℝ) (max |(p₂.1 : ℝ)| |(p₂.2.1 : ℝ)|))) := hmul
        _ = (sgn * sgn) * (2 - 2 * max (1 / 2 : ℝ) (max |(p₂.1 : ℝ)| |(p₂.2.1 : ℝ)|)) := by ring
        _ = _ := by rw [hsgn, one_mul]
    linarith
  rw [hs_eq] at h0 h1
  have hne : max (1 / 2 : ℝ) (max |(p₂.1 : ℝ)| |(p₂.2.1 : ℝ)|) ≠ 0 := by linarith
  have hx : (p₁.1 : ℝ) = (p₂.1 : ℝ) := (div_left_inj' hne).mp h0
  have hy : (p₁.2.1 : ℝ) = (p₂.2.1 : ℝ) := (div_left_inj' hne).mp h1
  rcases p₁ with ⟨x₁, y₁, ⟨⟩⟩; rcases p₂ with ⟨x₂, y₂, ⟨⟩⟩
  exact Prod.ext (Subtype.ext hx) (Prod.ext (Subtype.ext hy) rfl)

private lemma toHem_range {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    Set.range (toHem sgn) = {v ∈ BdQ3 | 0 ≤ sgn * v 2} := by
  have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    let x : ℝ := p.1.1
    let y : ℝ := p.2.1.1
    let r : ℝ := max |x| |y|
    let s : ℝ := max (1 / 2) r
    have hx1 : |x| ≤ 1 := abs_le.mpr p.1.2
    have hy1 : |y| ≤ 1 := abs_le.mpr p.2.1.2
    have hr1 : r ≤ 1 := max_le hx1 hy1
    have hs_ge : 1 / 2 ≤ s := le_max_left _ _
    have hs_le : s ≤ 1 := max_le (by norm_num) hr1
    have hs_pos : 0 < s := by linarith
    have hx_le : |x / s| ≤ 1 := by
      rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hy_le : |y / s| ≤ 1 := by
      rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hz_le : |sgn * (2 - 2 * s)| ≤ 1 := by
      rw [abs_mul, habs_sgn, one_mul, abs_of_nonneg (by linarith)]
      linarith
    refine ⟨⟨fun i => by fin_cases i <;> assumption, ?_⟩, ?_⟩
    · rcases le_total r (1 / 2) with hle | hge
      · refine ⟨2, ?_⟩
        have hs_eq : s = 1 / 2 := max_eq_left hle
        change |sgn * (2 - 2 * s)| = 1
        rw [hs_eq, abs_mul, habs_sgn]; norm_num
      · have hs_eq : s = r := max_eq_right hge
        rcases le_total |x| |y| with hxy | hyx
        · refine ⟨1, ?_⟩
          have hr_eq : r = |y| := max_eq_right hxy
          change |y / s| = 1
          rw [abs_div, abs_of_pos hs_pos, hs_eq, hr_eq, div_self (by linarith)]
        · refine ⟨0, ?_⟩
          have hr_eq : r = |x| := max_eq_left hyx
          change |x / s| = 1
          rw [abs_div, abs_of_pos hs_pos, hs_eq, hr_eq, div_self (by linarith)]
    · change 0 ≤ sgn * (sgn * (2 - 2 * s))
      have : sgn * (sgn * (2 - 2 * s)) = (sgn * sgn) * (2 - 2 * s) := by ring
      rw [this, hsq, one_mul]; linarith
  · rintro ⟨⟨hvQ, i, hvi⟩, hvsgn⟩
    let t : ℝ := 1 - sgn * v 2 / 2
    have hv2_le : sgn * v 2 ≤ 1 := by
      have h := hvQ 2
      rcases hsgn with rfl | rfl <;> linarith [abs_le.mp h]
    have ht_ge : 1 / 2 ≤ t := by dsimp only [t]; linarith
    have ht_le : t ≤ 1 := by dsimp only [t]; linarith
    have ht_pos : 0 < t := by linarith
    have hx_mem : t * v 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      rw [abs_mul, abs_of_pos ht_pos]
      nlinarith [hvQ 0, abs_nonneg (v 0)]
    have hy_mem : t * v 1 ∈ Set.Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      rw [abs_mul, abs_of_pos ht_pos]
      nlinarith [hvQ 1, abs_nonneg (v 1)]
    refine ⟨(⟨t * v 0, hx_mem⟩, ⟨t * v 1, hy_mem⟩, PUnit.unit), ?_⟩
    have hs_eq : max (1 / 2 : ℝ) (max |t * v 0| |t * v 1|) = t := by
      have hm : max |t * v 0| |t * v 1| = t * max |v 0| |v 1| := by
        rw [abs_mul, abs_mul, abs_of_pos ht_pos, ← mul_max_of_nonneg _ _ ht_pos.le]
      rw [hm]
      fin_cases i
      · have hM : max |v 0| |v 1| = 1 := le_antisymm (max_le (hvQ 0) (hvQ 1))
          (le_trans hvi.symm.le (le_max_left _ _))
        rw [hM, mul_one]; exact max_eq_right ht_ge
      · have hM : max |v 0| |v 1| = 1 := le_antisymm (max_le (hvQ 0) (hvQ 1))
          (le_trans hvi.symm.le (le_max_right _ _))
        rw [hM, mul_one]; exact max_eq_right ht_ge
      · change |v 2| = 1 at hvi
        have hv2_eq : sgn * v 2 = 1 := by
          rcases hsgn with rfl | rfl
          · linarith [abs_of_nonneg (by linarith : 0 ≤ v 2)]
          · have hle0 : v 2 ≤ 0 := by linarith
            rw [abs_of_nonpos hle0] at hvi; linarith
        have ht_half : t = 1 / 2 := by dsimp only [t]; linarith
        rw [ht_half]
        apply max_eq_left
        have hM : max |v 0| |v 1| ≤ 1 := max_le (hvQ 0) (hvQ 1)
        linarith
    ext j
    fin_cases j
    · change t * v 0 / max (1 / 2 : ℝ) (max |t * v 0| |t * v 1|) = v 0
      rw [hs_eq, mul_div_cancel_left₀ _ ht_pos.ne']
    · change t * v 1 / max (1 / 2 : ℝ) (max |t * v 0| |t * v 1|) = v 1
      rw [hs_eq, mul_div_cancel_left₀ _ ht_pos.ne']
    · change sgn * (2 - 2 * max (1 / 2 : ℝ) (max |t * v 0| |t * v 1|)) = v 2
      rw [hs_eq]
      calc sgn * (2 - 2 * (1 - sgn * v 2 / 2)) = (sgn * sgn) * v 2 := by ring
        _ = v 2 := by rw [hsq, one_mul]

/-- Smooth radial-box arc map `Cube 1 → ∂Q2 × {0}` onto `{v ∈ ∂Q3 | v 2 = 0 ∧ 0 ≤ sgn * v 1}`. -/
private def toArc (sgn : ℝ) (p : Cube 1) : E3 :=
  let x : ℝ := p.1.1
  let s : ℝ := max (1 / 2) |x|
  WithLp.toLp 2 ![x / s, sgn * (2 - 2 * s), 0]

private lemma toArc_continuous (sgn : ℝ) : Continuous (toArc sgn) := by
  have hx : Continuous (fun p : Cube 1 => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : Cube 1 => max (1 / 2 : ℝ) |(p.1 : ℝ)|) :=
    continuous_const.max hx.abs
  have hs_ne : ∀ p : Cube 1, max (1 / 2 : ℝ) |(p.1 : ℝ)| ≠ 0 := fun p => by
    have : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) |(p.1 : ℝ)| := le_max_left _ _
    linarith
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact hx.div hs hs_ne
  · exact continuous_const.mul (continuous_const.sub (continuous_const.mul hs))
  · exact continuous_const

private lemma toArc_injective {sgn : ℝ} (hsgn : sgn * sgn = 1) :
    Function.Injective (toArc sgn) := by
  intro p₁ p₂ heq
  have h0 : toArc sgn p₁ 0 = toArc sgn p₂ 0 := congrArg (fun v : E3 => v 0) heq
  have h1 : toArc sgn p₁ 1 = toArc sgn p₂ 1 := congrArg (fun v : E3 => v 1) heq
  dsimp only [toArc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hs1 : (1 / 2 : ℝ) ≤ max (1 / 2) |(p₁.1 : ℝ)| := le_max_left _ _
  have hs2 : (1 / 2 : ℝ) ≤ max (1 / 2) |(p₂.1 : ℝ)| := le_max_left _ _
  have hs_eq : max (1 / 2 : ℝ) |(p₁.1 : ℝ)| = max (1 / 2 : ℝ) |(p₂.1 : ℝ)| := by
    have hmul := congrArg (fun t => sgn * t) h1
    have hmul' : 2 - 2 * max (1 / 2 : ℝ) |(p₁.1 : ℝ)| = 2 - 2 * max (1 / 2 : ℝ) |(p₂.1 : ℝ)| := by
      calc _ = (sgn * sgn) * (2 - 2 * max (1 / 2 : ℝ) |(p₁.1 : ℝ)|) := by rw [hsgn, one_mul]
        _ = sgn * (sgn * (2 - 2 * max (1 / 2 : ℝ) |(p₁.1 : ℝ)|)) := by ring
        _ = sgn * (sgn * (2 - 2 * max (1 / 2 : ℝ) |(p₂.1 : ℝ)|)) := hmul
        _ = (sgn * sgn) * (2 - 2 * max (1 / 2 : ℝ) |(p₂.1 : ℝ)|) := by ring
        _ = _ := by rw [hsgn, one_mul]
    linarith
  rw [hs_eq] at h0
  have hne : max (1 / 2 : ℝ) |(p₂.1 : ℝ)| ≠ 0 := by linarith
  have hx : (p₁.1 : ℝ) = (p₂.1 : ℝ) := (div_left_inj' hne).mp h0
  rcases p₁ with ⟨x₁, ⟨⟩⟩; rcases p₂ with ⟨x₂, ⟨⟩⟩
  exact Prod.ext (Subtype.ext hx) rfl

private lemma toArc_range {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    Set.range (toArc sgn) = {v ∈ BdQ3 | v 2 = 0 ∧ 0 ≤ sgn * v 1} := by
  have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    let x : ℝ := p.1.1
    let s : ℝ := max (1 / 2) |x|
    have hx1 : |x| ≤ 1 := abs_le.mpr p.1.2
    have hs_ge : 1 / 2 ≤ s := le_max_left _ _
    have hs_le : s ≤ 1 := max_le (by norm_num) hx1
    have hs_pos : 0 < s := by linarith
    have hx_le : |x / s| ≤ 1 := by
      rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]; exact le_max_right _ _
    have hy_le : |sgn * (2 - 2 * s)| ≤ 1 := by
      rw [abs_mul, habs_sgn, one_mul, abs_of_nonneg (by linarith)]; linarith
    refine ⟨⟨fun i => by
        fin_cases i
        · exact hx_le
        · exact hy_le
        · change |(0 : ℝ)| ≤ 1; norm_num, ?_⟩, rfl, ?_⟩
    · rcases le_total |x| (1 / 2) with hle | hge
      · refine ⟨1, ?_⟩
        change |sgn * (2 - 2 * s)| = 1
        rw [show s = 1 / 2 from max_eq_left hle, abs_mul, habs_sgn]; norm_num
      · refine ⟨0, ?_⟩
        change |x / s| = 1
        rw [abs_div, abs_of_pos hs_pos, show s = |x| from max_eq_right hge, div_self (by linarith)]
    · change 0 ≤ sgn * (sgn * (2 - 2 * s))
      have : sgn * (sgn * (2 - 2 * s)) = (sgn * sgn) * (2 - 2 * s) := by ring
      rw [this, hsq, one_mul]; linarith
  · rintro ⟨⟨hvQ, i, hvi⟩, hv2, hvsgn⟩
    let t : ℝ := 1 - sgn * v 1 / 2
    have hv1_le : sgn * v 1 ≤ 1 := by
      have h := hvQ 1
      rcases hsgn with rfl | rfl <;> linarith [abs_le.mp h]
    have ht_ge : 1 / 2 ≤ t := by dsimp only [t]; linarith
    have ht_le : t ≤ 1 := by dsimp only [t]; linarith
    have ht_pos : 0 < t := by linarith
    have hx_mem : t * v 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      rw [abs_mul, abs_of_pos ht_pos]
      nlinarith [hvQ 0, abs_nonneg (v 0)]
    refine ⟨(⟨t * v 0, hx_mem⟩, PUnit.unit), ?_⟩
    have hs_eq : max (1 / 2 : ℝ) |t * v 0| = t := by
      rw [abs_mul, abs_of_pos ht_pos]
      fin_cases i
      · change |v 0| = 1 at hvi
        rw [hvi, mul_one]; exact max_eq_right ht_ge
      · change |v 1| = 1 at hvi
        have hv1_eq : sgn * v 1 = 1 := by
          rcases hsgn with rfl | rfl
          · linarith [abs_of_nonneg (by linarith : 0 ≤ v 1)]
          · have hle0 : v 1 ≤ 0 := by linarith
            rw [abs_of_nonpos hle0] at hvi; linarith
        have ht_half : t = 1 / 2 := by dsimp only [t]; linarith
        rw [ht_half]; apply max_eq_left; linarith [hvQ 0]
      · change |v 2| = 1 at hvi
        simp [hv2] at hvi
    ext j
    fin_cases j
    · change t * v 0 / max (1 / 2 : ℝ) |t * v 0| = v 0
      rw [hs_eq, mul_div_cancel_left₀ _ ht_pos.ne']
    · change sgn * (2 - 2 * max (1 / 2 : ℝ) |t * v 0|) = v 1
      rw [hs_eq]
      calc sgn * (2 - 2 * (1 - sgn * v 1 / 2)) = (sgn * sgn) * v 1 := by ring
        _ = v 1 := by rw [hsq, one_mul]
    · exact hv2.symm

/-- Two-point complement in `S³` has `H_2(S³ \ {p, q}) ≅ ℤ`. -/
private def s3_two_punctures_H2_iso {p q : S3} (hpq : p ≠ q) :
    X23 ↥(({p, q} : Set S3)ᶜ) 2 ≅ X28.{0} := by
  apply Classical.choice
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
  obtain ⟨e, _⟩ := exists_sphere_puncture_homeomorph 3 p
  let qA : ({p}ᶜ : Set S3) := ⟨q, fun h => hpq (Set.mem_singleton_iff.mp h).symm⟩
  let q0 : E3 := e qA
  let h1 : ↥(({p, q} : Set S3)ᶜ) ≃ₜ {x : ({p}ᶜ : Set S3) | x ≠ qA} :=
    { toFun := fun x => ⟨⟨x.1, fun h => x.2 (Or.inl h)⟩,
        fun h => x.2 (Or.inr (congrArg Subtype.val h))⟩
      invFun := fun x => ⟨x.1.1, fun h => by
        rcases h with h | h
        · exact x.1.2 h
        · exact x.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h2 := e.subtype (p := fun x : ({p}ᶜ : Set S3) => x ≠ qA)
    (q := fun y : E3 => y ≠ q0) (fun x => e.injective.ne_iff.symm)
  let h3 : {y : E3 | y ≠ q0} ≃ₜ {y : E3 | y ≠ 0} :=
    { toFun := fun y => ⟨y.1 - q0, sub_ne_zero.mpr y.2⟩
      invFun := fun y => ⟨y.1 + q0, fun h => y.2 (by have := congrArg (· - q0) h; simpa using this)⟩
      left_inv := fun y => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let heq : ↥(({p, q} : Set S3)ᶜ) ≃ₕ S2 :=
    ((h1.trans (h2.trans h3)).toHomotopyEquiv).trans (puncturedSpaceSphereHomotopyEquiv E3)
  exact ⟨integralHomologyIsoOfHomotopyEquiv heq 2 ≪≫ s2H2Iso⟩

/-- Hatcher Proposition 2B.1(b) for `∂Q³ ↪ S³`: `S³ \ g(∂Q³)` is NOT path-connected. -/
private theorem not_pathConnected_s3_compl_bdQ3
    (g : ↥Q3 → S3) (hg_cont : Continuous g) (hg_inj : Function.Injective g)
    (p₀ : S3) (hp₀ : p₀ ∉ Set.range g) :
    ¬ PathConnectedSpace ↥((g '' {v : ↥Q3 | v.1 ∈ BdQ3})ᶜ) := by
  have hg_hem : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      ∀ p : Cube 2, toHem sgn p ∈ Q3 := fun sgn hsgn p => by
    have hmem : toHem sgn p ∈ Set.range (toHem sgn) := ⟨p, rfl⟩
    rw [toHem_range hsgn] at hmem
    exact hmem.1.1
  have hg_arc : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      ∀ p : Cube 1, toArc sgn p ∈ Q3 := fun sgn hsgn p => by
    have hmem : toArc sgn p ∈ Set.range (toArc sgn) := ⟨p, rfl⟩
    rw [toArc_range hsgn] at hmem
    exact hmem.1.1
  -- Define the four cube maps into S³: H_+, H_-, A_+, A_-
  let fHp : Cube 2 → S3 := fun p => g ⟨toHem 1 p, hg_hem 1 (Or.inl rfl) p⟩
  let fHm : Cube 2 → S3 := fun p => g ⟨toHem (-1) p, hg_hem (-1) (Or.inr rfl) p⟩
  let fAp : Cube 1 → S3 := fun p => g ⟨toArc 1 p, hg_arc 1 (Or.inl rfl) p⟩
  let fAm : Cube 1 → S3 := fun p => g ⟨toArc (-1) p, hg_arc (-1) (Or.inr rfl) p⟩
  have hfHp_c : Continuous fHp :=
    hg_cont.comp ((toHem_continuous 1).subtype_mk _)
  have hfHm_c : Continuous fHm :=
    hg_cont.comp ((toHem_continuous (-1)).subtype_mk _)
  have hfAp_c : Continuous fAp :=
    hg_cont.comp ((toArc_continuous 1).subtype_mk _)
  have hfAm_c : Continuous fAm :=
    hg_cont.comp ((toArc_continuous (-1)).subtype_mk _)
  have hfHp_i : Function.Injective fHp := fun a b h =>
    toHem_injective (by norm_num) (congrArg Subtype.val (hg_inj h))
  have hfHm_i : Function.Injective fHm := fun a b h =>
    toHem_injective (by norm_num) (congrArg Subtype.val (hg_inj h))
  have hfAp_i : Function.Injective fAp := fun a b h =>
    toArc_injective (by norm_num) (congrArg Subtype.val (hg_inj h))
  have hfAm_i : Function.Injective fAm := fun a b h =>
    toArc_injective (by norm_num) (congrArg Subtype.val (hg_inj h))
  have hHp_ac := cube_complement_acyclic 2 fHp hfHp_c hfHp_i p₀ (by rintro ⟨p, hp⟩; exact hp₀ ⟨_, hp⟩)
  have hHm_ac := cube_complement_acyclic 2 fHm hfHm_c hfHm_i p₀ (by rintro ⟨p, hp⟩; exact hp₀ ⟨_, hp⟩)
  have hAp_ac := cube_complement_acyclic 1 fAp hfAp_c hfAp_i p₀ (by rintro ⟨p, hp⟩; exact hp₀ ⟨_, hp⟩)
  have hAm_ac := cube_complement_acyclic 1 fAm hfAm_c hfAm_i p₀ (by rintro ⟨p, hp⟩; exact hp₀ ⟨_, hp⟩)
  -- Identify the sets U_Hp, U_Hm, U_Ap, U_Am and their unions/intersections
  let UHp : Set S3 := (Set.range fHp)ᶜ
  let UHm : Set S3 := (Set.range fHm)ᶜ
  let UAp : Set S3 := (Set.range fAp)ᶜ
  let UAm : Set S3 := (Set.range fAm)ᶜ
  have hUHp_open : IsOpen UHp := (isCompact_range hfHp_c).isClosed.isOpen_compl
  have hUHm_open : IsOpen UHm := (isCompact_range hfHm_c).isClosed.isOpen_compl
  have hUAp_open : IsOpen UAp := (isCompact_range hfAp_c).isClosed.isOpen_compl
  have hUAm_open : IsOpen UAm := (isCompact_range hfAm_c).isClosed.isOpen_compl
  have hrange_Hp : Set.range fHp = g '' {v : ↥Q3 | v.1 ∈ BdQ3 ∧ 0 ≤ v.1 2} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hm : toHem 1 p ∈ Set.range (toHem 1) := ⟨p, rfl⟩
      rw [toHem_range (Or.inl rfl)] at hm
      exact ⟨⟨toHem 1 p, hm.1.1⟩, ⟨hm.1, by linarith [hm.2]⟩, rfl⟩
    · rintro ⟨⟨v, hvQ⟩, ⟨hvBd, hv2⟩, rfl⟩
      have hm : v ∈ Set.range (toHem 1) := by
        rw [toHem_range (Or.inl rfl)]; exact ⟨hvBd, by linarith⟩
      obtain ⟨p, hp⟩ := hm
      exact ⟨p, congrArg g (Subtype.ext hp)⟩
  have hrange_Hm : Set.range fHm = g '' {v : ↥Q3 | v.1 ∈ BdQ3 ∧ v.1 2 ≤ 0} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hm : toHem (-1) p ∈ Set.range (toHem (-1)) := ⟨p, rfl⟩
      rw [toHem_range (Or.inr rfl)] at hm
      exact ⟨⟨toHem (-1) p, hm.1.1⟩, ⟨hm.1, by linarith [hm.2]⟩, rfl⟩
    · rintro ⟨⟨v, hvQ⟩, ⟨hvBd, hv2⟩, rfl⟩
      have hm : v ∈ Set.range (toHem (-1)) := by
        rw [toHem_range (Or.inr rfl)]; exact ⟨hvBd, by linarith⟩
      obtain ⟨p, hp⟩ := hm
      exact ⟨p, congrArg g (Subtype.ext hp)⟩
  have hrange_Ap : Set.range fAp = g '' {v : ↥Q3 | v.1 ∈ BdQ3 ∧ v.1 2 = 0 ∧ 0 ≤ v.1 1} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hm : toArc 1 p ∈ Set.range (toArc 1) := ⟨p, rfl⟩
      rw [toArc_range (Or.inl rfl)] at hm
      exact ⟨⟨toArc 1 p, hm.1.1⟩, ⟨hm.1, hm.2.1, by linarith [hm.2.2]⟩, rfl⟩
    · rintro ⟨⟨v, hvQ⟩, ⟨hvBd, hv2, hv1⟩, rfl⟩
      have hm : v ∈ Set.range (toArc 1) := by
        rw [toArc_range (Or.inl rfl)]; exact ⟨hvBd, hv2, by linarith⟩
      obtain ⟨p, hp⟩ := hm
      exact ⟨p, congrArg g (Subtype.ext hp)⟩
  have hrange_Am : Set.range fAm = g '' {v : ↥Q3 | v.1 ∈ BdQ3 ∧ v.1 2 = 0 ∧ v.1 1 ≤ 0} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hm : toArc (-1) p ∈ Set.range (toArc (-1)) := ⟨p, rfl⟩
      rw [toArc_range (Or.inr rfl)] at hm
      exact ⟨⟨toArc (-1) p, hm.1.1⟩, ⟨hm.1, hm.2.1, by linarith [hm.2.2]⟩, rfl⟩
    · rintro ⟨⟨v, hvQ⟩, ⟨hvBd, hv2, hv1⟩, rfl⟩
      have hm : v ∈ Set.range (toArc (-1)) := by
        rw [toArc_range (Or.inr rfl)]; exact ⟨hvBd, hv2, by linarith⟩
      obtain ⟨p, hp⟩ := hm
      exact ⟨p, congrArg g (Subtype.ext hp)⟩
  -- Intersections and unions:
  have hH_inter : UHp ∩ UHm = (g '' {v : ↥Q3 | v.1 ∈ BdQ3})ᶜ := by
    dsimp only [UHp, UHm]; rw [← Set.compl_union, hrange_Hp, hrange_Hm, ← Set.image_union]
    congr 2; ext v; simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_total 0 (v.1 2) with h2 | h2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
  have hH_union : UHp ∪ UHm = UAp ∩ UAm := by
    dsimp only [UHp, UHm, UAp, UAm]
    rw [← Set.compl_inter, ← Set.compl_union, hrange_Hp, hrange_Hm, hrange_Ap, hrange_Am,
      ← Set.image_inter hg_inj, ← Set.image_union]
    congr 2; ext v; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h, hge⟩, ⟨_, hle⟩⟩
      have hz : v.1 2 = 0 := le_antisymm hle hge
      rcases le_total 0 (v.1 1) with h1 | h1
      · exact Or.inl ⟨h, hz, h1⟩
      · exact Or.inr ⟨h, hz, h1⟩
    · rintro (⟨h, hz, _⟩ | ⟨h, hz, _⟩) <;> exact ⟨⟨h, by linarith⟩, ⟨h, by linarith⟩⟩
  let qP : ↥Q3 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], fun i => by fin_cases i <;> norm_num⟩
  let qM : ↥Q3 := ⟨WithLp.toLp 2 ![(-1 : ℝ), 0, 0], fun i => by fin_cases i <;> norm_num⟩
  have hqP_ne_qM : g qP ≠ g qM := by
    intro h
    have h0 := congrArg (fun v : ↥Q3 => v.1 0) (hg_inj h)
    norm_num [qP, qM] at h0
  have hA_union : UAp ∪ UAm = ({g qP, g qM} : Set S3)ᶜ := by
    dsimp only [UAp, UAm]
    rw [← Set.compl_inter, hrange_Ap, hrange_Am, ← Set.image_inter hg_inj]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, ⟨⟨⟨hvQ, i, hvi⟩, hv2, hv1ge⟩, ⟨_, _, hv1le⟩⟩, rfl⟩
      have hv1 : v.1 1 = 0 := le_antisymm hv1le hv1ge
      have hv0 : |v.1 0| = 1 := by
        fin_cases i
        · exact hvi
        · simp [hv1] at hvi
        · simp [hv2] at hvi
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hv0 with h0 | h0
      · left; congr 1; apply Subtype.ext; ext j; fin_cases j <;> simp [qP, h0, hv1, hv2]
      · right; congr 1; apply Subtype.ext; ext j; fin_cases j <;> simp [qM, h0, hv1, hv2]
    · rintro (rfl | rfl)
      · exact ⟨qP, ⟨⟨⟨qP.2, 0, by simp [qP]⟩, by simp [qP], by simp [qP]⟩,
          ⟨⟨qP.2, 0, by simp [qP]⟩, by simp [qP], by simp [qP]⟩⟩, rfl⟩
      · exact ⟨qM, ⟨⟨⟨qM.2, 0, by simp [qM]⟩, by simp [qM], by simp [qM]⟩,
          ⟨⟨qM.2, 0, by simp [qM]⟩, by simp [qM], by simp [qM]⟩⟩, rfl⟩
  -- Chain the two Mayer–Vietoris isomorphisms:
  have : PathConnectedSpace UHp := hHp_ac.2.1
  have : PathConnectedSpace UHm := hHm_ac.2.1
  let e1 : kernel (aug ↥((g '' {v : ↥Q3 | v.1 ∈ BdQ3})ᶜ)) ≅ X23 ↥(UHp ∪ UHm) 1 :=
    kernelAugIsoOfHomotopyEquiv (Homeomorph.setCongr hH_inter.symm).toHomotopyEquiv ≪≫
      (mv_one_iso_ker_aug UHp UHm hUHp_open hUHm_open (hHp_ac.2.2 0) (hHm_ac.2.2 0)).symm
  let e2 : X23 ↥(UHp ∪ UHm) 1 ≅ X23 ↥(UAp ∪ UAm) 2 :=
    X19 (Homeomorph.setCongr hH_union) 1 ≪≫
      (mv_iso_shift UAp UAm hUAp_open hUAm_open 1
        (hAp_ac.2.2 1) (hAm_ac.2.2 1) (hAp_ac.2.2 0) (hAm_ac.2.2 0)).symm
  let e3 : X23 ↥(UAp ∪ UAm) 2 ≅ X28.{0} :=
    X19 (Homeomorph.setCongr hA_union) 2 ≪≫ s3_two_punctures_H2_iso hqP_ne_qM
  let eAll : kernel (aug ↥((g '' {v : ↥Q3 | v.1 ∈ BdQ3})ᶜ)) ≅ X28.{0} := e1 ≪≫ e2 ≪≫ e3
  intro hpc
  have hker0 : IsZero (kernel (aug ↥((g '' {v : ↥Q3 | v.1 ∈ BdQ3})ᶜ))) :=
    isZero_kernel_aug_of_pathConnected _
  have hzZ : IsZero X28.{0} := hker0.of_iso eAll.symm
  have h10 : (ULift.up (1 : ℤ) : ULift.{0} ℤ) = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp hzZ).elim _ _
  exact one_ne_zero (congrArg ULift.down h10)

/-! ### Hatcher Theorem 2B.3: `g(IntQ3)` is open in `S³` -/

private theorem isOpen_image_intQ3_in_s3
    (g : ↥Q3 → S3) (hg_cont : Continuous g) (hg_inj : Function.Injective g)
    (p₀ : S3) (hp₀ : p₀ ∉ Set.range g) :
    IsOpen (g '' {v : ↥Q3 | v.1 ∈ IntQ3}) := by
  let A : Set S3 := g '' {v : ↥Q3 | v.1 ∈ IntQ3}
  let B : Set S3 := (Set.range g)ᶜ
  let W : Set S3 := (g '' {v : ↥Q3 | v.1 ∈ BdQ3})ᶜ
  have hQ3_comp : IsCompact Q3 := by
    have hcomp_pi : IsCompact (Set.pi (Set.univ : Set (Fin 3)) (fun _ => Set.Icc (-1 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have himg : Q3 = WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) := by
      ext v
      simp only [Set.mem_image, Set.mem_univ_pi, Set.mem_Icc]
      constructor
      · intro hv; exact ⟨fun i => v i, fun i => abs_le.mp (hv i), rfl⟩
      · rintro ⟨w, hw, rfl⟩ i; exact abs_le.mpr (hw i)
    rw [himg]
    exact hcomp_pi.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  have : CompactSpace ↥Q3 := isCompact_iff_compactSpace.mp hQ3_comp
  have hBd_closed : IsClosed {v : ↥Q3 | v.1 ∈ BdQ3} := by
    have h1 : {v : ↥Q3 | v.1 ∈ BdQ3} = ⋃ i : Fin 3, {v : ↥Q3 | |v.1 i| = 1} := by
      ext v; simp [BdQ3]
    rw [h1]
    exact isClosed_iUnion_of_finite (fun i =>
      isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val).abs
        continuous_const)
  have hW_open : IsOpen W := (hBd_closed.isCompact.image hg_cont).isClosed.isOpen_compl
  have hAW : A ⊆ W := by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hgw⟩
    have hvw : w = v := hg_inj hgw
    subst hvw
    obtain ⟨i, hi⟩ := hw.2
    linarith [hv i]
  have hBW : B ⊆ W := Set.compl_subset_compl.mpr (Set.image_subset_range _ _)
  have hW_eq : W = A ∪ B := by
    ext x
    constructor
    · intro hxW
      by_cases hx : x ∈ Set.range g
      · obtain ⟨v, rfl⟩ := hx
        left
        refine ⟨v, fun i => ?_, rfl⟩
        exact lt_of_le_of_ne (v.2 i) (fun heq => hxW ⟨v, ⟨v.2, i, heq⟩, rfl⟩)
      · exact Or.inr hx
    · rintro (hxA | hxB)
      · exact hAW hxA
      · exact hBW hxB
  have hA_pc : IsPathConnected A := by
    have hInt_conv : Convex ℝ IntQ3 := by
      intro x hx y hy a b ha hb hab i
      have h1 : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have h2 : a * |x i| + b * |y i| < a * 1 + b * 1 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hy i]
        · nlinarith [hx i, hy i]
      change |a * x i + b * y i| < 1
      linarith
    have hInt_ne : IntQ3.Nonempty := ⟨0, fun i => by simp⟩
    have hInt_pc : IsPathConnected {v : ↥Q3 | v.1 ∈ IntQ3} := by
      refine ⟨⟨0, fun i => by simp⟩, fun i => by simp, ?_⟩
      rintro ⟨v, hvQ⟩ hvInt
      obtain ⟨γ, hγ⟩ := hInt_conv.isPathConnected hInt_ne |>.joinedIn 0 (fun i => by simp) v hvInt
      refine ⟨{ toFun := fun t => ⟨γ t, fun i => (hγ t i).le⟩
                continuous_toFun := γ.continuous.subtype_mk _
                source' := Subtype.ext γ.source
                target' := Subtype.ext γ.target }, fun t => hγ t⟩
    exact hInt_pc.image hg_cont
  have hB_pc : IsPathConnected B := by
    let h3 : Cube 3 → S3 := g ∘ Q3EquivCube3.symm
    have h3_range : Set.range h3 = Set.range g := by
      ext x; simp only [h3, Function.comp_apply, Set.mem_range]
      exact ⟨fun ⟨p, hp⟩ => ⟨_, hp⟩, fun ⟨v, hv⟩ => ⟨Q3EquivCube3 v, by simpa using hv⟩⟩
    have h3_ac := cube_complement_acyclic 3 h3 (hg_cont.comp Q3EquivCube3.symm.continuous)
      (hg_inj.comp Q3EquivCube3.symm.injective) p₀ (by rw [h3_range]; exact hp₀)
    have hpc_B : PathConnectedSpace B := by
      have heq : (Set.range h3)ᶜ = B := congrArg compl h3_range
      rw [← heq]; exact h3_ac.2.1
    rw [isPathConnected_iff_pathConnectedSpace]
    exact hpc_B
  -- Now prove A is open in S³: every a ∈ A has a path-connected open neighborhood N ⊆ W;
  -- if N met B then W = A ∪ B would be path-connected, contradicting not_pathConnected_s3_compl_bdQ3!
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have haW : a ∈ W := hAW ha
  -- Build a path-connected open neighborhood N of a inside W using stereographic chart around a
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
  obtain ⟨e, he0⟩ := exists_sphere_puncture_homeomorph 3 (-a)
  have ha_mem : a ∈ ({-a}ᶜ : Set S3) := by
    simpa using ne_neg_of_mem_unit_sphere ℝ a
  let aSub : ({-a}ᶜ : Set S3) := ⟨a, ha_mem⟩
  let Wsub : Set E3 := e '' ((Subtype.val : ({-a}ᶜ : Set S3) → S3) ⁻¹' W)
  have hWsub_open : IsOpen Wsub := by
    rw [e.isOpen_image]
    exact hW_open.preimage continuous_subtype_val
  have heaW : e aSub ∈ Wsub := ⟨aSub, haW, rfl⟩
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hWsub_open (e aSub) heaW
  let N : Set S3 := Subtype.val '' (e.symm '' ball (e aSub) r)
  have hN_open : IsOpen N := by
    have h1 : IsOpen (e.symm '' ball (e aSub) r) := (e.symm.isOpen_image).mpr isOpen_ball
    exact isOpen_compl_singleton.isOpenMap_subtype_val _ h1
  have haN : a ∈ N := ⟨aSub, ⟨e aSub, mem_ball_self hrpos, e.symm_apply_apply aSub⟩, rfl⟩
  have hNW : N ⊆ W := by
    rintro _ ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    have hyW : y ∈ Wsub := hrball hy
    obtain ⟨z, hzW, rfl⟩ := hyW
    simpa using hzW
  have hN_pc : IsPathConnected N := by
    have hNeq : N = (Subtype.val ∘ e.symm) '' ball (e aSub) r := by
      simp [N, Set.image_image]
    rw [hNeq]
    exact ((convex_ball (e aSub) r).isPathConnected (Metric.nonempty_ball.mpr hrpos)).image
      (continuous_subtype_val.comp e.symm.continuous)
  have hNA : N ⊆ A := by
    intro y hyN
    by_contra hyA
    have hyB : y ∈ B := by
      rcases hW_eq ▸ hNW hyN with h | h
      · exact absurd h hyA
      · exact h
    -- Then W = A ∪ B is path-connected, contradiction!
    have hW_pc : IsPathConnected W := by
      refine ⟨a, haW, fun z hzW => ?_⟩
      rcases hW_eq ▸ hzW with hzA | hzB
      · exact (hA_pc.joinedIn a ha z hzA).mono hAW
      · have h1 : JoinedIn W a y := (hN_pc.joinedIn a haN y hyN).mono hNW
        have h2 : JoinedIn W y z := (hB_pc.joinedIn y hyB z hzB).mono hBW
        exact h1.trans h2
    exact not_pathConnected_s3_compl_bdQ3 g hg_cont hg_inj p₀ hp₀
      ((isPathConnected_iff_pathConnectedSpace).mp hW_pc)
  exact Filter.mem_of_superset (hN_open.mem_nhds haN) hNA

/-! ### Reduction from arbitrary 3-manifolds `X, Y` to `isOpen_image_intQ3_in_s3` -/

private theorem invariance_of_domain_3
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set E3, IsOpen V ∧ Nonempty (U ≃ₜ V))
    (hY : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ V : Set E3, IsOpen V ∧ Nonempty (U ≃ₜ V))
    (f : X → Y) (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpenMap f := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxW, rfl⟩
  obtain ⟨UX, hUX_open, hxUX, VX, hVX_open, ⟨eX⟩⟩ := hX x
  obtain ⟨UY, hUY_open, hfxUY, VY, hVY_open, ⟨eY⟩⟩ := hY (f x)
  let W' : Set X := W ∩ UX ∩ f ⁻¹' UY
  have hW'_open : IsOpen W' := (hW.inter hUX_open).inter (hUY_open.preimage hf_cont)
  have hxW' : x ∈ W' := ⟨⟨hxW, hxUX⟩, hfxUY⟩
  let W'_sub : Set E3 := Subtype.val '' (eX '' ((Subtype.val : UX → X) ⁻¹' W'))
  have hW'_sub_open : IsOpen W'_sub := by
    refine hVX_open.isOpenMap_subtype_val _ ?_
    rw [eX.isOpen_image]
    exact hW'_open.preimage continuous_subtype_val
  let pX : E3 := (eX ⟨x, hxUX⟩).1
  have hpX : pX ∈ W'_sub := ⟨eX ⟨x, hxUX⟩, ⟨⟨x, hxUX⟩, hxW', rfl⟩, rfl⟩
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hW'_sub_open pX hpX
  let δ : ℝ := r / 4
  have hδpos : 0 < δ := by positivity
  -- Embed Q3 into ball pX r ⊆ W'_sub via v ↦ pX + δ • v
  have hbox_sub : ∀ v : ↥Q3, pX + δ • v.1 ∈ W'_sub := fun v => by
    apply hrball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδpos.le]
    have hnorm : ‖v.1‖ ≤ 2 := by
      have hsq : ‖v.1‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : v.1 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (v.2 0)]
        have h1 : v.1 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (v.2 1)]
        have h2 : v.1 2 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (v.2 2)]
        linarith
      nlinarith [norm_nonneg v.1]
    dsimp only [δ]; nlinarith
  -- Map Q3 → UY via chart eX.symm and f, then into VY ⊆ E3, then into S³ \ {p₀} via stereographic'
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
  obtain ⟨v₀, hv₀⟩ := NormedSpace.sphere_nonempty (E := E4) (x := 0) (r := 1).mpr zero_le_one
  let p₀ : S3 := ⟨v₀, hv₀⟩
  obtain ⟨eS, _⟩ := exists_sphere_puncture_homeomorph 3 p₀
  have hmemVX : ∀ v : ↥Q3, pX + δ • v.1 ∈ VX := fun v => by
    obtain ⟨w, _, hw⟩ := hbox_sub v; exact hw ▸ w.2
  have hmemW' : ∀ v : ↥Q3, (eX.symm ⟨pX + δ • v.1, hmemVX v⟩).1 ∈ W' := fun v => by
    obtain ⟨w, ⟨u, huW', hu⟩, hw⟩ := hbox_sub v
    have hweq : w = ⟨pX + δ • v.1, hmemVX v⟩ := Subtype.ext hw
    subst hweq
    have hueq : eX.symm (eX u) = u := eX.symm_apply_apply u
    rw [← hu, hueq]
    exact huW'
  let gY : ↥Q3 → ↥UY := fun v =>
    ⟨f (eX.symm ⟨pX + δ • v.1, hmemVX v⟩).1, (hmemW' v).2⟩
  let g : ↥Q3 → S3 := fun v => (eS.symm (eY (gY v)).1).1
  have hg_cont : Continuous g := by
    have h0 : Continuous (fun v : ↥Q3 => pX + δ • v.1) :=
      continuous_const.add (continuous_subtype_val.const_smul δ)
    have h1 : Continuous (fun v : ↥Q3 => (⟨pX + δ • v.1, hmemVX v⟩ : ↥VX)) :=
      h0.subtype_mk hmemVX
    have h2 : Continuous gY :=
      (hf_cont.comp (continuous_subtype_val.comp (eX.symm.continuous.comp h1))).subtype_mk _
    exact continuous_subtype_val.comp
      (eS.symm.continuous.comp (continuous_subtype_val.comp (eY.continuous.comp h2)))
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ h
    have h1 : eY (gY v₁) = eY (gY v₂) :=
      Subtype.ext (eS.symm.injective (Subtype.ext h))
    have h2 : gY v₁ = gY v₂ := eY.injective h1
    have h3 : (eX.symm ⟨pX + δ • v₁.1, hmemVX v₁⟩).1 = (eX.symm ⟨pX + δ • v₂.1, hmemVX v₂⟩).1 :=
      hf_inj (congrArg Subtype.val h2)
    have h4 : (⟨pX + δ • v₁.1, hmemVX v₁⟩ : ↥VX) = ⟨pX + δ • v₂.1, hmemVX v₂⟩ :=
      eX.symm.injective (Subtype.ext h3)
    have h5 : δ • v₁.1 = δ • v₂.1 := add_left_cancel (congrArg Subtype.val h4)
    exact Subtype.ext (smul_right_injective E3 hδpos.ne' h5)
  have hp₀ : p₀ ∉ Set.range g := by
    rintro ⟨v, hv⟩
    exact (eS.symm (eY (gY v)).1).2 (Set.mem_singleton_iff.mpr hv)
  -- By Hatcher Thm 2B.3, O := g '' IntQ3 is OPEN in S³!
  let O : Set S3 := g '' {v : ↥Q3 | v.1 ∈ IntQ3}
  have hO_open : IsOpen O := isOpen_image_intQ3_in_s3 g hg_cont hg_inj p₀ hp₀
  -- Pull O back along eS.symm ∘ Subtype.val ∘ eY to an open subset of UY ⊆ Y inside f '' W
  let O_UY : Set ↥UY := (fun y : ↥UY => (eS.symm (eY y).1).1) ⁻¹' O
  have hO_UY_open : IsOpen O_UY :=
    hO_open.preimage (continuous_subtype_val.comp
      (eS.symm.continuous.comp (continuous_subtype_val.comp eY.continuous)))
  let O_Y : Set Y := Subtype.val '' O_UY
  have hO_Y_open : IsOpen O_Y := hUY_open.isOpenMap_subtype_val _ hO_UY_open
  have hfx_mem : f x ∈ O_Y := by
    refine ⟨⟨f x, hfxUY⟩, ?_, rfl⟩
    let z0 : ↥Q3 := ⟨0, fun i => by simp⟩
    refine ⟨z0, fun i => by simp [z0], ?_⟩
    change (eS.symm (eY (gY z0)).1).1 = (eS.symm (eY ⟨f x, hfxUY⟩).1).1
    have hgY0 : gY z0 = ⟨f x, hfxUY⟩ := by
      apply Subtype.ext
      change f (eX.symm ⟨pX + δ • (0 : E3), hmemVX z0⟩).1 = f x
      have harg : (⟨pX + δ • (0 : E3), hmemVX z0⟩ : ↥VX) = eX ⟨x, hxUX⟩ := by
        apply Subtype.ext; simp [pX]
      rw [harg, eX.symm_apply_apply]
    rw [hgY0]
  have hO_Y_sub : O_Y ⊆ f '' W := by
    rintro _ ⟨y, ⟨v, _, hv⟩, rfl⟩
    have hy_eq : gY v = y :=
      eY.injective (Subtype.ext (eS.symm.injective (Subtype.ext hv)))
    rw [← hy_eq]
    exact ⟨(eX.symm ⟨pX + δ • v.1, hmemVX v⟩).1, (hmemW' v).1.1, rfl⟩
  exact Filter.mem_of_superset (hO_Y_open.mem_nhds hfx_mem) hO_Y_sub

end InvarianceOfDomain3

end InvarianceOfDomain3

theorem OMA.solution :
    OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R1.H2 :=
  InvarianceOfDomain3.invariance_of_domain_3
