import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

section StdSimplexHelpers

open scoped BigOperators

namespace stdSimplex

@[simp] private theorem weights_nonneg {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) (i : ι) :
    0 ≤ x.val i := x.2.1 i

@[simp] private theorem total_of_fintype {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) :
    ∑ i, x.val i = 1 := x.2.2

private noncomputable abbrev single {R X : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype X] [DecidableEq X] (x : X) : stdSimplex R X := vertex (S := R) x

@[simp] private theorem weights_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (single (R := ℝ) x).val = Pi.single x 1 := rfl

private theorem map_single {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : X) (f : X → Y) : map f (single (R := ℝ) x) = single (R := ℝ) (f x) := map_vertex f x

@[simp] private theorem weights_barycenter_apply {M : Type*} [Fintype M] [Nonempty M] (i : M) :
    (barycenter : stdSimplex ℝ M).val i = (Fintype.card M : ℝ)⁻¹ := rfl

end stdSimplex

end StdSimplexHelpers

namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H3

noncomputable section

section
open Topology CategoryTheory AlgebraicTopology

/-- Ordinary singular homology with integer coefficients. -/
def integralSingularHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)

theorem integralSingularHomology_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    (integralSingularHomology n).map f = (integralSingularHomology n).map g :=
  H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n

/-- A constant map induces zero in every positive homological degree. -/
theorem integralSingularHomology_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) {n : ℕ} (hn : n ≠ 0) :
    (integralSingularHomology n).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let f : TopCat.of X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : TopCat.of PUnit ⟶ TopCat.of Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  have he : TopCat.ofHom (ContinuousMap.const X y) = f ≫ g := rfl
  rw [he, Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) hn
  have hf : (integralSingularHomology n).map f = 0 := hz.eq_of_tgt _ _
  rw [hf, Limits.zero_comp]


end

section
open CategoryTheory Limits AlgebraicTopology

/-- The same integral singular chains underlying `integralSingularHomology`. -/
def integralSingularChains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)


/-- Inclusion of an arbitrary subspace with its inherited topology. -/
def subspaceInclusion {X : Type} [TopologicalSpace X] (U : Set X) :
    TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance {X : Type} [TopologicalSpace X] (U : Set X) : Mono (subspaceInclusion U) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

end


section
open CategoryTheory Limits ContinuousMap

/-- An actual homotopy equivalence induces an integral homology isomorphism. -/
def integralHomologyHomotopyIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (integralSingularHomology n).obj (TopCat.of X) ≅
      (integralSingularHomology n).obj (TopCat.of Y) where
  hom := (integralSingularHomology n).map (TopCat.ofHom e.toFun)
  inv := (integralSingularHomology n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.left_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)
  inv_hom_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.right_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)

theorem integralSingularHomology_isZero_contractible (X : Type)
    [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralSingularHomology n).obj (TopCat.of X)) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  rw [IsZero.iff_id_eq_zero]
  have h := integralSingularHomology_homotopy
    (f := TopCat.ofHom (ContinuousMap.id X))
    (g := TopCat.ofHom (ContinuousMap.const X x)) H n
  change (integralSingularHomology n).map (𝟙 (TopCat.of X)) = _ at h
  rw [CategoryTheory.Functor.map_id, integralSingularHomology_const x hn] at h
  exact h


end

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

/-- Integral simplicial chains, using the same free-chain construction as
the preserved integral singular chain complex. -/
def integralSimplicialChains : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)

instance integralSimplicialChains_preservesColimitsOfShape
    (J : Type) [SmallCategory J] : PreservesColimitsOfShape J integralSimplicialChains := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape J
    ((evaluation _ (Type 0)).obj (Opposite.op ⦋n⦌) ⋙
      sigmaConst.obj (ModuleCat.of ℤ ℤ))
  infer_instance

instance integralSimplicialChains_preservesMonomorphisms :
    integralSimplicialChains.PreservesMonomorphisms where
  preserves f _ := by
    unfold integralSimplicialChains
    dsimp [SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono
    apply +allowSynthFailures Functor.map_mono
    change ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type 0) (ModuleCat ℤ)).obj
      (sigmaConst.obj (ModuleCat.of ℤ ℤ))).PreservesMonomorphisms
    infer_instance

variable {X : SSet.{0}} (U V : X.Subcomplex)

/-- Chains in a union of subcomplexes form the actual pushout over their
intersection. No topological excision assertion is used. -/
theorem subcomplexChains_isPushout :
    IsPushout
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_right : U ⊓ V ≤ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  apply integralSimplicialChains.map_isPushout
  exact SSet.Subcomplex.BicartSq.isPushout { sup_eq := rfl, inf_eq := rfl }

def subcomplexChainSequence : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  (subcomplexChains_isPushout U V).shortComplex

theorem subcomplexChainSequence_shortExact : (subcomplexChainSequence U V).ShortExact := by
  have hm : Mono (subcomplexChainSequence U V).f := by
    have hm₁ : Mono (integralSimplicialChains.map
        (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) :=
      integralSimplicialChains.map_mono _
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (subcomplexChainSequence U V).g :=
    (subcomplexChains_isPushout U V).epi_shortComplex_g
  exact { exact := (subcomplexChains_isPushout U V).exact_shortComplex }

/-- The chain-level relative excision map for a union of simplicial
subcomplexes. The map is an isomorphism before taking homology. -/
def subcomplexRelativeChainIso :
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) ≅
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  let sq := subcomplexChains_isPushout U V
  haveI := isIso_cokernel_map_of_isPushout sq
  exact asIso (cokernel.map _ _ _ _ sq.w)

end

variable {X : Type} [TopologicalSpace X]

def singularSimplexMap (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    C(SimplexCategory.toTop.obj n.unop, X) :=
  (show SimplexCategory.toTop.obj n.unop ⟶ TopCat.of X from σ.down).hom

/-- Singular simplices whose entire image lies in the specified subspace. -/
def singularSubset (U : Set X) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (subspaceInclusion U))

theorem mem_singularSubset_iff (U : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U).obj n ↔ ∀ p, singularSimplexMap n σ p ∈ U := by
  constructor
  · rintro ⟨τ, rfl⟩ p
    exact (singularSimplexMap n τ p).property
  · intro h
    refine ⟨ULift.up (TopCat.ofHom ⟨fun p => ⟨singularSimplexMap n σ p, h p⟩,
      (singularSimplexMap n σ).continuous.subtype_mk _⟩), ?_⟩
    rfl

theorem singularSubset_mono {U V : Set X} (h : U ⊆ V) :
    singularSubset U ≤ singularSubset V := by
  intro n σ hσ
  rw [mem_singularSubset_iff] at hσ ⊢
  exact fun p => h (hσ p)

theorem singularSubset_inter (U V : Set X) :
    singularSubset (U ∩ V) = singularSubset U ⊓ singularSubset V := by
  ext n σ
  rw [mem_singularSubset_iff]
  change (∀ p, singularSimplexMap n σ p ∈ U ∩ V) ↔
    σ ∈ (singularSubset U).obj n ∧ σ ∈ (singularSubset V).obj n
  simp only [Set.mem_inter_iff, mem_singularSubset_iff]
  exact forall_and

theorem singularSubset_univ : singularSubset (Set.univ : Set X) = ⊤ := by
  ext n σ
  simp [mem_singularSubset_iff]

/-- Identification with singular simplices of the actual subspace,
including its inherited topology, rather than a replacement chain theory. -/
def singularSubsetIso (U : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (singularSubset U).toSSet := by
  have : Mono (TopCat.toSSet.map (subspaceInclusion U)) :=
    TopCat.toSSet.map_mono _
  let e := asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (subspaceInclusion U)))
  exact e

@[simp] theorem singularSubsetIso_hom_ι (U : Set X) :
    (singularSubsetIso U).hom ≫ (singularSubset U).ι =
      TopCat.toSSet.map (subspaceInclusion U) := rfl

@[simp] theorem singularSubsetIso_hom_ι_assoc : type_of% (reassoc_of% @singularSubsetIso_hom_ι) :=
  @(reassoc_of% @singularSubsetIso_hom_ι)

def singularSubsetChainsIso (U : Set X) :
    integralSingularChains.obj (TopCat.of U) ≅
      integralSimplicialChains.obj (singularSubset U).toSSet :=
  integralSimplicialChains.mapIso (singularSubsetIso U)

/-- The complex of simplices small for the two-set family. Its simplices
lie wholly in one member, which need not hold for an arbitrary singular simplex. -/
def smallSingularSet (U V : Set X) : SSet.{0} :=
  (singularSubset U ⊔ singularSubset V).toSSet

def smallSingularChains (U V : Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  integralSimplicialChains.obj (smallSingularSet U V)

def smallSingularChainInclusion (U V : Set X) :
    smallSingularChains U V ⟶ integralSingularChains.obj (TopCat.of X) :=
  integralSimplicialChains.map (singularSubset U ⊔ singularSubset V).ι

instance (U V : Set X) : Mono (smallSingularChainInclusion U V) := by
  exact integralSimplicialChains.map_mono (singularSubset U ⊔ singularSubset V).ι

theorem mem_smallSingularSet_iff (U V : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U ⊔ singularSubset V).obj n ↔
      (∀ p, singularSimplexMap n σ p ∈ U) ∨
      (∀ p, singularSimplexMap n σ p ∈ V) := by
  change (σ ∈ (singularSubset U).obj n ∨ σ ∈ (singularSubset V).obj n) ↔ _
  simp only [mem_singularSubset_iff]

/-- Proven gluing sequence for actual small singular chains. A quasi-isomorphism
from small to full chains is a separate subdivision theorem. -/
def smallSingularChainSequence (U V : Set X) :=
  subcomplexChainSequence (singularSubset U) (singularSubset V)

theorem smallSingularChainSequence_shortExact (U V : Set X) :
    (smallSingularChainSequence U V).ShortExact :=
  subcomplexChainSequence_shortExact _ _

end

open CategoryTheory Topology Filter
section
variable {P X : Type} [PseudoMetricSpace P] [CompactSpace P] [TopologicalSpace X]

/-- A sufficiently small subset of the domain of one singular simplex is
carried into one member of a two-set open cover. -/
theorem continuousMap_cover_mesh (σ : C(P, X)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ a ∈ U) ∨ (∀ a ∈ s, σ a ∈ V) := by
  let c : Bool → Set P := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
  have hc : ∀ b, IsOpen (c b) := by
    intro b
    cases b
    · exact hV.preimage σ.continuous
    · exact hU.preimage σ.continuous
  have hcover : (Set.univ : Set P) ⊆ ⋃ b, c b := by
    intro p _
    have hp : σ p ∈ U ∪ V := by rw [hUV]; trivial
    rcases hp with hp | hp
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
    · exact Set.mem_iUnion.mpr ⟨false, hp⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcover
  refine ⟨δ, hδ, fun s hs => ?_⟩
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := hball a (Set.mem_univ _)
    have hin : ∀ p ∈ s, p ∈ c b := fun p hp => hb (hs p hp a ha)
    cases b
    · exact Or.inr hin
    · exact Or.inl hin
  · exact Or.inl (fun a ha => (he ⟨a, ha⟩).elim)

/-- A single positive mesh works simultaneously for a finite collection
of continuous simplices, as required for a finite singular chain. -/
theorem finite_continuousMaps_cover_mesh {ι : Type} (F : Finset ι) (σ : ι → C(P, X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ i ∈ F, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨δ, hδ, hsmall⟩ := continuousMap_cover_mesh (σ i) U V hU hV hUV
    obtain ⟨ε, hε, hF⟩ := ih
    refine ⟨min δ ε, lt_min hδ hε, fun j hj s hs => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hsmall s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_left _ _))
    · exact hF j hj s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_right _ _))

/-- Geometric decay of mesh supplies one subdivision depth for an entire
finite chain. This proves the compactness/limit step; construction of a
subdivision chain operator with this bound remains separate. -/
theorem finite_continuousMaps_eventually_small {ι : Type} (F : Finset ι)
    (σ : ι → C(P, X)) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (L c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ i ∈ F, ∀ s : Set P,
      (∀ a ∈ s, ∀ b ∈ s, dist a b ≤ L * c ^ k) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  obtain ⟨δ, hδ, hmesh⟩ := finite_continuousMaps_cover_mesh F σ U V hU hV hUV
  have hlim : Tendsto (fun k : ℕ => L * c ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).const_mul L
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun k hk i hi s hs => hmesh i hi s
    (fun a ha b hb => (hs a ha b hb).trans_lt (hN k hk))⟩

open Simplicial
variable {X : Type} [TopologicalSpace X]

/-- The finite mesh estimate applies to the actual standard-simplex
coordinates of the library's singular simplices. -/
theorem singularSimplices_cover_mesh (n : ℕ)
    (F : Finset ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ σ ∈ F, ∀ s : Set (stdSimplex ℝ (Fin (n+1))),
      (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ U) ∨
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ V) :=
  finite_continuousMaps_cover_mesh F (TopCat.toSSetObjEquiv _ _) U V hU hV hUV

end




section
open CategoryTheory Limits AlgebraicTopology

section
variable {X : Type} [TopologicalSpace X]

/-- Inclusion between subspaces of the same ambient space. -/
def subspaceInclusionOfLE {U V : Set X} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

instance {U V : Set X} (h : U ⊆ V) : Mono (subspaceInclusionOfLE h) := by
  apply (TopCat.mono_iff_injective _).mpr
  intro a b he
  exact Subtype.ext (congrArg (fun z : V => z.val) he)

@[simp] theorem subspaceInclusionOfLE_comp {U V : Set X} (h : U ⊆ V) :
    subspaceInclusionOfLE h ≫ subspaceInclusion V = subspaceInclusion U := rfl

@[simp] theorem subspaceInclusionOfLE_comp_assoc : type_of% (reassoc_of% @subspaceInclusionOfLE_comp) :=
  @(reassoc_of% @subspaceInclusionOfLE_comp)

theorem singularSubsetIso_naturality {U V : Set X} (h : U ⊆ V) :
    (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE (singularSubset_mono h) =
      TopCat.toSSet.map (subspaceInclusionOfLE h) ≫ (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [← Functor.map_comp, Category.assoc]

def singularIntersectionIso (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)) ≅ (singularSubset U ⊓ singularSubset V).toSSet :=
  singularSubsetIso (U ∩ V) ≪≫ SSet.Subcomplex.eqToIso (singularSubset_inter U V)

theorem singularIntersectionIso_left (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_left =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) ≫
        (singularSubsetIso U).hom := by
  apply (cancel_mono (singularSubset U).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

theorem singularIntersectionIso_right (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_right =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)) ≫
        (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

def singularIntoSmallLeft (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ⟶ smallSingularSet U V :=
  (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE le_sup_left

def singularIntoSmallRight (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ⟶ smallSingularSet U V :=
  (singularSubsetIso V).hom ≫ SSet.Subcomplex.homOfLE le_sup_right

theorem smallSingularSet_isPushout (U V : Set X) :
    IsPushout
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularIntoSmallLeft U V) (singularIntoSmallRight U V) := by
  have h := SSet.Subcomplex.BicartSq.isPushout
    (X := TopCat.toSSet.obj (TopCat.of X))
    (A₁ := singularSubset U ⊓ singularSubset V)
    (A₂ := singularSubset U) (A₃ := singularSubset V)
    (A₄ := singularSubset U ⊔ singularSubset V) { sup_eq := rfl, inf_eq := rfl }
  exact h.of_iso' (singularIntersectionIso U V) (singularSubsetIso U)
    (singularSubsetIso V) (Iso.refl _) (singularIntersectionIso_left U V)
    (singularIntersectionIso_right U V) (Category.comp_id (singularIntoSmallLeft U V)).symm
    (Category.comp_id (singularIntoSmallRight U V)).symm

def singularChainsIntoSmallLeft (U V : Set X) :
    integralSingularChains.obj (TopCat.of U) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallLeft U V)

def singularChainsIntoSmallRight (U V : Set X) :
    integralSingularChains.obj (TopCat.of V) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallRight U V)

@[simp] theorem singularChainsIntoSmallLeft_inclusion (U V : Set X) :
    singularChainsIntoSmallLeft U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion U) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallLeft]
  rfl

@[simp] theorem singularChainsIntoSmallLeft_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallLeft_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallLeft_inclusion)

@[simp] theorem singularChainsIntoSmallRight_inclusion (U V : Set X) :
    singularChainsIntoSmallRight U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion V) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallRight]
  rfl

@[simp] theorem singularChainsIntoSmallRight_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallRight_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallRight_inclusion)

theorem smallSingularChains_isPushout (U V : Set X) :
    IsPushout
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V) :=
  integralSimplicialChains.map_isPushout (smallSingularSet_isPushout U V)

/-- Mayer–Vietoris chain sequence for genuine subspaces, with the complex
of small chains at the right. No open-cover comparison is assumed. -/
def smallMayerVietorisSequence (U V : Set X) :=
  (smallSingularChains_isPushout U V).shortComplex

theorem smallMayerVietorisSequence_shortExact (U V : Set X) :
    (smallMayerVietorisSequence U V).ShortExact := by
  have hm₁ : Mono (integralSingularChains.map
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) := by
    unfold integralSingularChains
    infer_instance
  have hm : Mono (smallMayerVietorisSequence U V).f := by
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (smallMayerVietorisSequence U V).g :=
    (smallSingularChains_isPushout U V).epi_shortComplex_g
  exact { exact := (smallSingularChains_isPushout U V).exact_shortComplex }

def smallMayerVietorisBoundary (U V : Set X) (n : ℕ) :
    (smallSingularChains U V).homology (n+1) ⟶
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δ (n+1) n rfl

theorem smallMayerVietoris_exact (U V : Set X) (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).comp_δ (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₃ (n+1) n rfl

end


end

section
open CategoryTheory Limits HomologicalComplex
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Exactness at the intersection term of the actual small-chain sequence. -/
theorem smallMayerVietoris_exact_at_intersection (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).δ_comp (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₁ (n+1) n rfl

/-- Exactness at the homology of the sum of the two subspace complexes. -/
theorem smallMayerVietoris_exact_at_sum (n : ℕ) :
    ((smallMayerVietorisSequence U V).map
      (homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₂ n

theorem homology_biprod_isZero (C D : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (hC : IsZero (C.homology n)) (hD : IsZero (D.homology n)) :
    IsZero ((C ⊞ D).homology n) := by
  let F := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have hfst : F.map (biprod.fst : C ⊞ D ⟶ C) = 0 := hC.eq_of_tgt _ _
  have hsnd : F.map (biprod.snd : C ⊞ D ⟶ D) = 0 := hD.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (F.obj (C ⊞ D)) = 0
  rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hfst, hsnd, zero_comp, zero_comp, add_zero]

theorem smallMayerVietoris_sum_isZero [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((smallMayerVietorisSequence U V).X₂.homology n) :=
  homology_biprod_isZero _ _ n
    (integralSingularHomology_isZero_contractible U n hn)
    (integralSingularHomology_isZero_contractible V n hn)

/-- For two contractible subspaces, the actual small-chain connecting map
is an isomorphism in degrees at least two. Full singular homology still
requires the small-to-full comparison theorem. -/
def smallMayerVietorisBoundaryIso [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallSingularChains U V).homology (n+1) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δIso (n+1) n rfl
    (smallMayerVietoris_sum_isZero U V (n+1) (Nat.succ_ne_zero n))
    (smallMayerVietoris_sum_isZero U V n hn)

theorem smallMayerVietorisBoundaryIso_hom [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallMayerVietorisBoundaryIso U V n hn).hom = smallMayerVietorisBoundary U V n := rfl

end


section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

/-- Ordered tuples, with deletion and repetition of vertices. -/
def tupleSSet (E : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → E
  map f := ↾fun v => v ∘ f.unop.toOrderHom

abbrev tupleChains (E : Type) := (tupleSSet E).chainComplex (ModuleCat.of ℤ ℤ)
abbrev tupleGen {E : Type} {n : ℕ} (v : Fin (n+1) → E) :
    ModuleCat.of ℤ ℤ ⟶ (tupleChains E).X n := (tupleSSet E).ιChainComplex v

/-- Maps from tuple chains are determined by their values on tuple generators. -/
theorem tupleChains_hom_ext {E : Type} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (tupleChains E).X n ⟶ T}
    (h : ∀ v : Fin (n+1) → E, tupleGen v ≫ f = tupleGen v ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

theorem tupleGen_d {E : Type} {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ (tupleChains E).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • tupleGen (v ∘ i.succAbove) := by
  exact SSet.ιChainComplex_d (tupleSSet E) (ModuleCat.of ℤ ℤ) v

theorem tupleGen_d_assoc : type_of% (reassoc_of% @tupleGen_d) :=
  @(reassoc_of% @tupleGen_d)

/-- Prepending a fixed vertex, extended linearly on actual free chains. -/
def tupleCone {E : Type} (p : E) (n : ℕ) :
    (tupleChains E).X n ⟶ (tupleChains E).X (n+1) :=
  Sigma.desc (fun v => tupleGen (Fin.cons p v))

@[simp] theorem tupleGen_cone {E : Type} (p : E) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ tupleCone p n = tupleGen (Fin.cons p v) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_cone_assoc : type_of% (reassoc_of% @tupleGen_cone) :=
  @(reassoc_of% @tupleGen_cone)

/-- Augmentation of zero-chains. -/
def tupleAugmentation (E : Type) : (tupleChains E).X 0 ⟶ ModuleCat.of ℤ ℤ :=
  Sigma.desc (fun _ => 𝟙 _)

@[simp] theorem tupleGen_augmentation {E : Type} (v : Fin 1 → E) :
    tupleGen v ≫ tupleAugmentation E = 𝟙 _ := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_augmentation_assoc : type_of% (reassoc_of% @tupleGen_augmentation) :=
  @(reassoc_of% @tupleGen_augmentation)

@[simp] theorem tuple_d_augmentation (E : Type) :
    (tupleChains E).d 1 0 ≫ tupleAugmentation E = 0 := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_d]
  simp [Fin.sum_univ_two]

@[simp] theorem tuple_d_augmentation_assoc : type_of% (reassoc_of% @tuple_d_augmentation) :=
  @(reassoc_of% @tuple_d_augmentation)

theorem tupleCone_d_zero {E : Type} (p : E) :
    tupleCone p 0 ≫ (tupleChains E).d 1 0 =
      𝟙 _ - tupleAugmentation E ≫ tupleGen (fun _ : Fin 1 => p) := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  have hzero : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by ext i; simp
  have hone : Fin.cons p v ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => p) := by
    ext i
    fin_cases i
    rfl
  change (∑ i : Fin 2, (-1 : ℤ)^i.val • tupleGen (Fin.cons p v ∘ i.succAbove)) = tupleGen v ≫ _
  simp only [Fin.sum_univ_two, hzero, hone, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_smul, Category.comp_id,
    tupleGen_augmentation_assoc, sub_eq_add_neg, Preadditive.comp_add, Preadditive.comp_neg]

theorem tupleCone_d_zero_assoc : type_of% (reassoc_of% @tupleCone_d_zero) :=
  @(reassoc_of% @tupleCone_d_zero)

/-- The cone boundary identity in positive degree. -/
theorem tupleCone_d {E : Type} (p : E) (n : ℕ) :
    tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - (tupleChains E).d (n+1) n ≫ tupleCone p n := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, tupleGen_d]
  rw [Fin.sum_univ_succ]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, tupleGen_cone,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ]
  have hzero : Fin.cons p v ∘ (0 : Fin (n+3)).succAbove = v := by
    ext i
    simp
  have hsucc (i : Fin (n+2)) :
      Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
    ext j
    cases j using Fin.cases <;> simp [Function.comp_def]
  simp only [hzero, hsucc, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem tupleCone_d_assoc : type_of% (reassoc_of% @tupleCone_d) :=
  @(reassoc_of% @tupleCone_d)

variable {E : Type}

/-- A center is chosen for each positive-dimensional tuple. The chain
identity does not require a metric; barycenters will supply mesh control. -/
def tupleSubdivisionMap (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X n := fun n => match n with
  | 0 => 𝟙 _
  | n+1 => Sigma.desc (fun v => tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n)

@[simp]
theorem tupleSubdivisionMap_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionMap b 0 = 𝟙 _ := rfl

@[simp] theorem tupleGen_subdivision_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionMap b (n+1) =
      tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_subdivision_succ_assoc : type_of% (reassoc_of% @tupleGen_subdivision_succ) :=
  @(reassoc_of% @tupleGen_subdivision_succ)

/-- Subdivision commutes with the actual alternating boundary. -/
theorem tupleSubdivisionMap_d (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionMap b (n+1) ≫ (tupleChains E).d (n+1) n =
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionMap b n := by
  induction n with
  | zero =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [tupleSubdivisionMap_zero, Category.id_comp, Category.comp_id, Category.assoc]
    rw [tupleCone_d_zero]
    simp [Preadditive.comp_sub, ← Category.assoc]
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_d, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (tupleSubdivisionMap b (n+1)), ih]
    simp [← Category.assoc]

theorem tupleSubdivisionMap_d_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_d) :=
  @(reassoc_of% @tupleSubdivisionMap_d)

/-- A constructed chain endomorphism, for any supplied centers. -/
def tupleSubdivision (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleChains E ⟶ tupleChains E :=
  ChainComplex.ofHom (tupleSubdivisionMap b) (tupleSubdivisionMap_d b)

/-- The prism is filled by a cone after subtracting its prescribed boundary.
This recursion constructs the homotopy; it is not a homotopy premise. -/
def tupleSubdivisionPrism (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X (n+1) := fun n => match n with
  | 0 => 0
  | n+1 => Sigma.desc (fun v =>
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1))

@[simp]
theorem tupleSubdivisionPrism_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionPrism b 0 = 0 := rfl

@[simp] theorem tupleGen_prism_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionPrism b (n+1) =
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_prism_succ_assoc : type_of% (reassoc_of% @tupleGen_prism_succ) :=
  @(reassoc_of% @tupleGen_prism_succ)

/-- A cone fills every positive-dimensional cycle in tuple chains. -/
theorem tupleCone_cycle (p : E) (n : ℕ) {A : ModuleCat.{0} ℤ}
    (z : A ⟶ (tupleChains E).X (n+1))
    (hz : z ≫ (tupleChains E).d (n+1) n = 0) :
    z ≫ tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) = z := by
  rw [tupleCone_d, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hz]
  simp only [zero_comp, sub_zero]

/-- The full positive-degree chain-homotopy equation. -/
theorem tupleSubdivisionPrism_equation (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionPrism b (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - tupleSubdivisionMap b (n+1) -
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n := by
  induction n with
  | zero =>
    have hcycle : (𝟙 _ - tupleSubdivisionMap b 1 -
        (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫
        (tupleChains E).d 1 0 = 0 := by
      rw [tupleSubdivisionPrism_zero, comp_zero, sub_zero, Preadditive.sub_comp,
        Category.id_comp, tupleSubdivisionMap_d, tupleSubdivisionMap_zero, Category.comp_id]
      exact sub_self _
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    change (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
      tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫ _ = _
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
        tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0 =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b 1 -
          (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ 0 _ (by rw [Category.assoc, hcycle, comp_zero])
  | succ n ih =>
    have hcycle :
        (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) ≫
          (tupleChains E).d (n+2) (n+1) = 0 := by
      simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        tupleSubdivisionMap_d, ih, Preadditive.comp_sub, Category.comp_id,
        HomologicalComplex.d_comp_d_assoc, zero_comp]
      abel
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+2) -
        tupleGen v ≫ (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1) =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ (n+1) _ (by rw [Category.assoc, hcycle, comp_zero])

def chainHomotopyOfComponents {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f g : P ⟶ Q) (h : ∀ n, P.X n ⟶ Q.X (n+1))
    (hzero : f.f 0 = h 0 ≫ Q.d 1 0 + g.f 0)
    (hsucc : ∀ n, f.f (n+1) = P.d (n+1) n ≫ h n +
      h (n+1) ≫ Q.d (n+2) (n+1) + g.f (n+1)) : Homotopy f g where
  hom i j := if e : i+1 = j then h i ≫ eqToHom (congrArg Q.X e) else 0
  zero i j h' := by simp_all [ComplexShape.down_Rel]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id, zero_add] using hzero
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id] using hsucc n

/-- Subdivision is chain homotopic to the identity. -/
def tupleSubdivisionHomotopy (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    Homotopy (𝟙 (tupleChains E)) (tupleSubdivision b) :=
  chainHomotopyOfComponents _ _ (tupleSubdivisionPrism b)
    (by simp [tupleSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + tupleSubdivisionMap b (n+1)
      rw [tupleSubdivisionPrism_equation]
      abel)

end

variable {E F : Type}

/-- Applying a function to each vertex defines a simplicial map. -/
def tupleSSetMap (f : E → F) : tupleSSet E ⟶ tupleSSet F where
  app _ := ↾fun v => f ∘ v

abbrev tupleChainMap (f : E → F) : tupleChains E ⟶ tupleChains F :=
  SSet.chainComplexMap (tupleSSetMap f) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_map (f : E → F) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ (tupleChainMap f).f n = tupleGen (f ∘ v) := by
  exact SSet.ι_chainComplexMap_f (X := tupleSSet E) (Y := tupleSSet F)
    (f := tupleSSetMap f) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_map_assoc : type_of% (reassoc_of% @tupleGen_map) :=
  @(reassoc_of% @tupleGen_map)

theorem tupleCone_map (f : E → F) (p : E) (n : ℕ) :
    tupleCone p n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleCone (f p) n := by
  apply tupleChains_hom_ext
  intro v
  simp only [← Category.assoc, tupleGen_cone, tupleGen_map, Fin.comp_cons]

theorem tupleCone_map_assoc : type_of% (reassoc_of% @tupleCone_map) :=
  @(reassoc_of% @tupleCone_map)

/-- Naturality of subdivision for center-preserving vertex maps. -/
theorem tupleSubdivisionMap_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionMap b n ≫ (tupleChainMap f).f n =
      (tupleChainMap f).f n ≫ tupleSubdivisionMap c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc (tupleSubdivisionMap b n), ih]
    simp only [Category.assoc, ← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ]

theorem tupleSubdivisionMap_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_naturality) :=
  @(reassoc_of% @tupleSubdivisionMap_naturality)

/-- The explicit subdivision homotopy has the same naturality. -/
theorem tupleSubdivisionPrism_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionPrism b n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleSubdivisionPrism c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc]
    simp only [Preadditive.sub_comp, Category.assoc,
      tupleSubdivisionMap_naturality b c f hb, ih]
    simp only [← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ, tupleGen_subdivision_succ_assoc, Category.assoc, tupleGen_prism_succ,
      Preadditive.sub_comp, Category.assoc]

theorem tupleSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionPrism_naturality) :=
  @(reassoc_of% @tupleSubdivisionPrism_naturality)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section
variable {E F : Type}

/-- Integral chains spanned by tuples satisfying a specified support condition. -/
def tupleChainSpan {n : ℕ} (P : (Fin (n+1) → E) → Prop) :
    Submodule ℤ ((tupleChains E).X n) :=
  Submodule.span ℤ {c | ∃ v, P v ∧ c = tupleGen v (1 : ℤ)}

theorem tupleGen_mem_span {n : ℕ} {P : (Fin (n+1) → E) → Prop}
    (v : Fin (n+1) → E) (hv : P v) : tupleGen v (1 : ℤ) ∈ tupleChainSpan P :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- To control a linear operator on supported chains, it suffices to control
each supported generator. -/
theorem tupleChainSpan_map {n m : ℕ} {P : (Fin (n+1) → E) → Prop}
    {Q : (Fin (m+1) → F) → Prop}
    (L : (tupleChains E).X n ⟶ (tupleChains F).X m)
    (hL : ∀ v, P v → L (tupleGen v (1 : ℤ)) ∈ tupleChainSpan Q)
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) : L c ∈ tupleChainSpan Q := by
  have h : tupleChainSpan P ≤ (tupleChainSpan Q).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro c ⟨v, hv, rfl⟩
    exact hL v hv
  exact h hc

theorem tupleChainSpan_mono {n : ℕ} {P Q : (Fin (n+1) → E) → Prop}
    (h : ∀ v, P v → Q v) : tupleChainSpan P ≤ tupleChainSpan Q := by
  apply Submodule.span_le.mpr
  rintro c ⟨v, hv, rfl⟩
  exact tupleGen_mem_span v (h v hv)

/-- Coning preserves the support condition exactly when prepending its
vertex preserves the generator condition. -/
theorem tupleCone_mem_span {n : ℕ} (p : E)
    {P : (Fin (n+1) → E) → Prop} {Q : (Fin (n+2) → E) → Prop}
    (h : ∀ v, P v → Q (Fin.cons p v))
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) :
    tupleCone p n c ∈ tupleChainSpan Q := by
  apply tupleChainSpan_map (tupleCone p n) (fun v hv => ?_) hc
  change (tupleGen v ≫ tupleCone p n) (1 : ℤ) ∈ _
  rw [tupleGen_cone]
  exact tupleGen_mem_span _ (h v hv)

/-- The recursive subdivision formula evaluated as an actual chain. -/
theorem tupleSubdivision_gen_value (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleSubdivisionMap b (n+1) (tupleGen v (1 : ℤ)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        tupleCone (b n v) n (tupleSubdivisionMap b n (tupleGen (v ∘ i.succAbove) (1 : ℤ))) := by
  change (tupleGen v ≫ tupleSubdivisionMap b (n+1)) (1 : ℤ) = _
  rw [tupleGen_subdivision_succ, ← Category.assoc, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  change ((∑ i : Fin (n+2), (-1 : ℤ)^i.val •
    (tupleGen (v ∘ i.succAbove) ≫ tupleSubdivisionMap b n ≫ tupleCone (b n v) n)).hom) (1 : ℤ) = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    ModuleCat.hom_comp]

  apply Finset.sum_congr rfl
  intro i hi
  rfl

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

/-- Affine interpolation of vertices in an actual standard simplex. -/
def simplexCombination {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) : stdSimplex ℝ κ :=
  ⟨∑ i, t.val i • (v i).val,
    (convex_stdSimplex ℝ κ).sum_mem (fun i _ => t.2.1 i)
      t.2.2 (fun i _ => (v i).property)⟩

@[simp]
theorem simplexCombination_coe {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    (simplexCombination v t).val = ∑ index, t.val index • (v index).val := rfl

/-- Interpolation is continuous in the barycentric coordinates. -/
def simplexCombinationMap {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) : C(stdSimplex ℝ ι, stdSimplex ℝ κ) :=
  ⟨simplexCombination v, by
    apply (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff).mpr
    change Continuous (fun point => (simplexCombination v point).val)
    simp only [simplexCombination_coe]
    apply continuous_finsetSum
    intro index _
    exact ((continuous_apply index).comp continuous_subtype_val).smul continuous_const⟩

@[simp]
theorem simplexCombination_vertex {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (v : ι → stdSimplex ℝ κ) (i : ι) :
    simplexCombination v (stdSimplex.single i) = v i := by
  apply Subtype.ext
  simp only [simplexCombination_coe, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

@[simp]
theorem simplexCombination_vertices {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : stdSimplex ℝ ι) : simplexCombination stdSimplex.single t = t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

/-- Interpolation intertwines vertex reindexing with the genuine
standard-simplex map, including all cofaces. -/
theorem simplexCombination_reindex {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : κ → stdSimplex ℝ μ) (f : ι → κ) (t : stdSimplex ℝ ι) :
    simplexCombination (v ∘ f) t = simplexCombination v (stdSimplex.map f t) := by
  classical
  apply Subtype.ext
  rw [simplexCombination_coe, simplexCombination_coe]
  change (∑ i, t.val i • (v (f i)).val) =
    ∑ j, (FunOnFinite.linearMap ℝ ℝ f t.val) j • (v j).val
  simp only [FunOnFinite.linearMap_apply_apply]
  simp_rw [Finset.sum_smul]
  trans ∑ j, ∑ i ∈ Finset.univ.filter (fun i' => f i' = j), t.val i • (v (f i)).val
  · exact (Finset.sum_fiberwise Finset.univ f _).symm
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

/-- Affine maps of the target simplex commute with interpolation. -/
theorem simplexCombination_map {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : ι → stdSimplex ℝ κ) (f : κ → μ) (t : stdSimplex ℝ ι) :
    stdSimplex.map f (simplexCombination v t) =
      simplexCombination (stdSimplex.map f ∘ v) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (simplexCombination v t).val =
    (simplexCombination (stdSimplex.map f ∘ v) t).val
  rw [simplexCombination_coe, simplexCombination_coe, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul (FunOnFinite.linearMap ℝ ℝ f) _ _

/-- Barycenter of a tuple in the ambient standard simplex. -/
def simplexTupleCenter {κ : Type} [Fintype κ] (n : ℕ)
    (v : Fin (n+2) → stdSimplex ℝ κ) : stdSimplex ℝ κ :=
  simplexCombination v stdSimplex.barycenter

@[simp]
theorem simplexTupleCenter_map {κ μ : Type} [Fintype κ] [Fintype μ]
    (f : κ → μ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) :
    stdSimplex.map f (simplexTupleCenter n v) =
      simplexTupleCenter n (stdSimplex.map f ∘ v) :=
  simplexCombination_map v f _

/-- A convex combination stays within any common distance bound from a point. -/
theorem simplexCombination_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) (p : stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i, dist (v i) p ≤ D) :
    dist (simplexCombination v t) p ≤ D := by
  have he : (simplexCombination v t).val - p.val =
      ∑ i, t.val i • ((v i).val - p.val) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul,
      simplexCombination_coe]
  change ‖(simplexCombination v t).val - p.val‖ ≤ D
  rw [he]
  calc
    ‖∑ i, t.val i • ((v i).val - p.val)‖ ≤
      ∑ i, ‖t.val i • ((v i).val - p.val)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (v i) p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.2.1 i)]
      rfl
    _ ≤ ∑ i, t.val i * D :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (t.2.1 i))
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

/-- Affine interpolation cannot increase a bound on pairwise vertex distances. -/
theorem simplexCombination_pair_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (s t : stdSimplex ℝ ι)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexCombination v s) (simplexCombination v t) ≤ D := by
  apply simplexCombination_dist_le
  intro i
  rw [dist_comm]
  exact simplexCombination_dist_le v t (v i) D (fun j => hv j i)

/-- Averaging N vertices has distance at most (N-1)/N times the original
mesh from every vertex. This includes repeated vertices. -/
theorem simplexTupleCenter_vertex_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (D : ℝ)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (j : Fin (n+2)) :
    dist (simplexTupleCenter n v) (v j) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  have hn : (0 : ℝ) < n+2 := by positivity
  have he : (simplexTupleCenter n v).val - (v j).val =
      (n+2 : ℝ)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    simp only [simplexTupleCenter, simplexCombination_coe, stdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub,
      Finset.sum_const, Finset.card_univ]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [ne_of_gt hn]
  change ‖(simplexTupleCenter n v).val - (v j).val‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  have hsum : ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+1 : ℝ) * D := by
    calc
      ‖∑ i, ((v i).val - (v j).val)‖ ≤
        ∑ i, ‖(v i).val - (v j).val‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (n+2), if i = j then 0 else D := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : i = j
        · subst i; simp
        · have distance_bound : ‖(v i).val - (v j).val‖ ≤ D := hv i j
          simpa [h] using distance_bound
      _ = (n+1 : ℝ) * D := by
        have hh (i : Fin (n+2)) : (if i = j then 0 else D) = D - (if i = j then D else 0) := by
          split_ifs <;> simp
        simp_rw [hh]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        ring
  calc
    (n+2 : ℝ)⁻¹ * ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+2 : ℝ)⁻¹ * ((n+1) * D) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ = _ := by ring

/-- Every point of the old affine simplex is close to its barycenter with
the strict dimension-dependent contraction factor. -/
theorem simplexTupleCenter_combination_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (t : stdSimplex ℝ (Fin (n+2)))
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexTupleCenter n v) (simplexCombination v t) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  rw [dist_comm]
  exact simplexCombination_dist_le v t _ _ (fun i => by
    rw [dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i)

abbrev standardSimplexSpace (k : ℕ) : TopCat.{0} :=
  TopCat.of (stdSimplex ℝ (Fin (k+1)))

/-- A continuous simplex as an element of the library singular set. -/
def singularSimplexOfMap {X : TopCat.{0}} {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n+1)), X)) : (TopCat.toSSet.obj X) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv X _).symm f

abbrev singularGen {X : TopCat.{0}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (integralSingularChains.obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex σ

/-- Maps from singular chains are determined by their values on singular simplices. -/
theorem singularChains_hom_ext {X : TopCat.{0}} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (integralSingularChains.obj X).X n ⟶ T}
    (h : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ ≫ f = singularGen σ ≫ g) :
    f = g := SSet.chainComplex_hom_ext h

/-- Interpolation into actual singular simplices, in every degree. -/
def simplexAffineSSet (k : ℕ) :
    tupleSSet (stdSimplex ℝ (Fin (k+1))) ⟶ TopCat.toSSet.obj (standardSimplexSpace k) where
  app n := ↾fun v => singularSimplexOfMap (simplexCombinationMap v)
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply (TopCat.toSSetObjEquiv _ b).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (v ∘ f.unop.toOrderHom) t =
      simplexCombination v (stdSimplex.map f.unop.toOrderHom t)
    exact simplexCombination_reindex v f.unop.toOrderHom t

abbrev simplexAffineChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  SSet.chainComplexMap (simplexAffineSSet k) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_affine {k n : ℕ} (v : Fin (n+1) → stdSimplex ℝ (Fin (k+1))) :
    tupleGen v ≫ (simplexAffineChains k).f n =
      singularGen (singularSimplexOfMap (simplexCombinationMap v)) :=
  SSet.ι_chainComplexMap_f (X := tupleSSet _) (Y := TopCat.toSSet.obj _)
    (f := simplexAffineSSet k) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_affine_assoc : type_of% (reassoc_of% @tupleGen_affine) :=
  @(reassoc_of% @tupleGen_affine)

def standardSimplexMap {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    standardSimplexSpace k ⟶ standardSimplexSpace l :=
  TopCat.ofHom ⟨stdSimplex.map f, stdSimplex.continuous_map (S := ℝ) f⟩

/-- Interpolation is natural in affine maps of ambient simplex coordinates. -/
theorem simplexAffineSSet_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleSSetMap (stdSimplex.map f) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (standardSimplexMap f) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  apply (TopCat.toSSetObjEquiv _ n).injective
  apply ContinuousMap.ext
  intro t
  change simplexCombination (stdSimplex.map f ∘ v) t =
    stdSimplex.map f (simplexCombination v t)
  exact (simplexCombination_map v f t).symm

theorem simplexAffineChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, simplexAffineSSet_naturality]

theorem simplexAffineChains_naturality_assoc : type_of% (reassoc_of% @simplexAffineChains_naturality) :=
  @(reassoc_of% @simplexAffineChains_naturality)

/-- The identity simplex is the interpolation of its actual vertices. -/
@[simp] theorem tupleGen_vertices_affine (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) ≫ (simplexAffineChains n).f n =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  rw [tupleGen_affine]
  congr 2
  apply ContinuousMap.ext
  intro t
  exact simplexCombination_vertices t

@[simp] theorem tupleGen_vertices_affine_assoc : type_of% (reassoc_of% @tupleGen_vertices_affine) :=
  @(reassoc_of% @tupleGen_vertices_affine)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

/-- Barycentric subdivision followed by actual affine singular interpolation. -/
def simplexSubdivisionChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k

/-- The corresponding interpolated chain homotopy components. -/
def simplexSubdivisionPrism (k n : ℕ) :
    (tupleChains (stdSimplex ℝ (Fin (k+1)))).X n ⟶
      (integralSingularChains.obj (standardSimplexSpace k)).X (n+1) :=
  tupleSubdivisionPrism simplexTupleCenter n ≫ (simplexAffineChains k).f (n+1)

theorem simplexSubdivisionChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexSubdivisionChains l =
      simplexSubdivisionChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (tupleChainMap (stdSimplex.map f)).f n ≫
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains l).f n =
    (tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n) ≫ _
  rw [← Category.assoc, ← tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f n) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionChains_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionChains_naturality) :=
  @(reassoc_of% @simplexSubdivisionChains_naturality)

theorem simplexSubdivisionPrism_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) (n : ℕ) :
    (tupleChainMap (stdSimplex.map f)).f n ≫ simplexSubdivisionPrism l n =
      simplexSubdivisionPrism k n ≫ (integralSingularChains.map (standardSimplexMap f)).f (n+1) := by
  unfold simplexSubdivisionPrism
  rw [← Category.assoc, ← tupleSubdivisionPrism_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f (n+1)) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionPrism_naturality) :=
  @(reassoc_of% @simplexSubdivisionPrism_naturality)

/-- The subdivided universal identity simplex, as a chain in that same simplex. -/
def universalSubdivision (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X n :=
  tupleGen stdSimplex.single ≫ (simplexSubdivisionChains n).f n

def universalSubdivisionPrism (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X (n+1) :=
  tupleGen stdSimplex.single ≫ simplexSubdivisionPrism n n

theorem universalSubdivision_boundary (n : ℕ) :
    universalSubdivision (n+1) ≫ (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivision n ≫ (integralSingularChains.map (standardSimplexMap i.succAbove)).f n) := by
  unfold universalSubdivision
  rw [Category.assoc, (simplexSubdivisionChains (n+1)).comm, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrArg (fun g => g.f n) (simplexSubdivisionChains_naturality i.succAbove)
  change _ ≫ _ = _ ≫ _ at h
  rw [← h, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

theorem universalSubdivision_boundary_assoc : type_of% (reassoc_of% @universalSubdivision_boundary) :=
  @(reassoc_of% @universalSubdivision_boundary)

@[simp]
theorem universalSubdivision_zero :
    universalSubdivision 0 = singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  change tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter 0 ≫ _ = _
  rw [tupleSubdivisionMap_zero, Category.id_comp, tupleGen_vertices_affine]

@[simp]
theorem universalSubdivisionPrism_zero : universalSubdivisionPrism 0 = 0 := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  rw [tupleSubdivisionPrism_zero, zero_comp, comp_zero]

/-- The boundary of the universal prism includes the lower-dimensional prisms
on every oriented face. -/
theorem universalSubdivisionPrism_boundary (n : ℕ) :
    universalSubdivisionPrism (n+1) ≫
      (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+2) (n+1) =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) - universalSubdivision (n+1) -
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivisionPrism n ≫
          (integralSingularChains.map (standardSimplexMap i.succAbove)).f (n+1)) := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  simp only [Category.assoc]
  rw [(simplexAffineChains (n+1)).comm, ← Category.assoc (tupleSubdivisionPrism _ _),
    tupleSubdivisionPrism_equation]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    tupleGen_vertices_affine]
  change _ - universalSubdivision (n+1) - _ = _
  congr 1
  rw [← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change tupleGen _ ≫ simplexSubdivisionPrism (n+1) n =
    tupleGen _ ≫ simplexSubdivisionPrism n n ≫ _
  rw [← simplexSubdivisionPrism_naturality, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {κ : Type} [Fintype κ]

/-- The ambient convex hull of a tuple's vertices. -/
def simplexTupleHull {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) : Set (κ → ℝ) :=
  convexHull ℝ (Set.range (fun index => (v index).val))

theorem simplexTupleHull_vertex {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (i : Fin (n+1)) :
    (v i).val ∈ simplexTupleHull v := subset_convexHull ℝ _ (Set.mem_range_self i)

theorem simplexTupleHull_face {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) (i : Fin (n+2)) :
    simplexTupleHull (v ∘ i.succAbove) ⊆ simplexTupleHull v := by
  apply convexHull_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨i.succAbove j, rfl⟩

theorem simplexTupleCenter_mem_hull {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) :
    (simplexTupleCenter n v).val ∈ simplexTupleHull v := by
  simp only [simplexTupleCenter, simplexCombination_coe]
  apply (convex_convexHull ℝ _).sum_mem
  · intro index _
    exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.1 index)
  · exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.2)
  · intro index _
    exact simplexTupleHull_vertex v index

/-- The barycenter contraction estimate holds on the entire old convex hull. -/
theorem simplexTupleCenter_hull_dist_le {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x : stdSimplex ℝ κ) (hx : x.val ∈ simplexTupleHull v) :
    dist (simplexTupleCenter n v) x ≤ ((n+1 : ℝ)/(n+2))*D := by
  have hs : simplexTupleHull v ⊆
      Metric.closedBall (simplexTupleCenter n v).val (((n+1 : ℝ)/(n+2))*D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i
  exact (dist_comm _ _).le.trans (hs hx)

/-- Support condition recording both the original hull and the new mesh. -/
def tupleHullMesh {n m : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (D : ℝ)
    (w : Fin (m+1) → stdSimplex ℝ κ) : Prop :=
  (∀ i, (w i).val ∈ simplexTupleHull v) ∧ ∀ i j, dist (w i) (w j) ≤ D

/-- Every simplex in one barycentric subdivision has mesh at most n/(n+1)
times the old vertex mesh. Support is expressed in the actual free chain group. -/
theorem tupleSubdivision_mesh (n : ℕ) (v : Fin (n+1) → stdSimplex ℝ κ)
    (D : ℝ) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    tupleSubdivisionMap simplexTupleCenter n (tupleGen v (1 : ℤ)) ∈
      tupleChainSpan (tupleHullMesh v (((n : ℝ)/(n+1))*D)) := by
  induction n with
  | zero =>
    rw [tupleSubdivisionMap_zero]
    apply tupleGen_mem_span
    constructor
    · exact simplexTupleHull_vertex v
    · intro i j
      have he : i = j := Fin.ext (by omega)
      simp [he]
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    rw [tupleSubdivision_gen_value]
    apply Submodule.sum_mem
    intro i hi
    refine (tupleChainSpan (tupleHullMesh v (((n+1 : ℝ)/(n+2))*D))).toAddSubgroup.zsmul_mem ?_ ((-1 : ℤ)^i.val)
    apply tupleCone_mem_span (simplexTupleCenter n v) (P := tupleHullMesh (v ∘ i.succAbove) (((n : ℝ)/(n+1))*D))
      (fun w hw => ?_) (ih (v ∘ i.succAbove) (fun a b => hv _ _))
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact simplexTupleCenter_mem_hull v
      | succ j => exact simplexTupleHull_face v i (hw.1 j)
    · have hfactor : ((n : ℝ)/(n+1))*D ≤ ((n+1 : ℝ)/(n+2))*D := by
        apply mul_le_mul_of_nonneg_right _ hD
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
      intro a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp only [dist_self]; positivity
        | succ b =>
          exact simplexTupleCenter_hull_dist_le v D hv (w b) (simplexTupleHull_face v i (hw.1 b))
      | succ a =>
        cases b using Fin.cases with
        | zero =>
          rw [dist_comm]
          exact simplexTupleCenter_hull_dist_le v D hv (w a) (simplexTupleHull_face v i (hw.1 a))
        | succ b => exact (hw.2 a b).trans hfactor

end

section

/-- The actual map represented by a singular simplex, with unlifted domain. -/
def singularSimplexTopMap {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : standardSimplexSpace n ⟶ X :=
  TopCat.ofHom (TopCat.toSSetObjEquiv X _ σ)

@[simp] theorem singularGen_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ (integralSingularChains.map f).f n =
      singularGen ((TopCat.toSSet.map f).app _ σ) :=
  SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj X) (Y := TopCat.toSSet.obj Y)
    (f := TopCat.toSSet.map f) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem singularGen_map_assoc : type_of% (reassoc_of% @singularGen_map) :=
  @(reassoc_of% @singularGen_map)

theorem singularGen_boundary {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) :
    singularGen σ ≫ (integralSingularChains.obj X).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • singularGen ((TopCat.toSSet.obj X).δ i σ) :=
  SSet.ιChainComplex_d (X := TopCat.toSSet.obj X) (R := ModuleCat.of ℤ ℤ) (x := σ)

theorem singularGen_boundary_assoc : type_of% (reassoc_of% @singularGen_boundary) :=
  @(reassoc_of% @singularGen_boundary)

@[simp]
theorem singularSimplexTopMap_face {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) (i : Fin (n+2)) :
    singularSimplexTopMap ((TopCat.toSSet.obj X).δ i σ) =
      standardSimplexMap i.succAbove ≫ singularSimplexTopMap σ := rfl

@[simp]
theorem singularSimplexTopMap_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularSimplexTopMap ((TopCat.toSSet.map f).app _ σ) = singularSimplexTopMap σ ≫ f := rfl

@[simp] theorem singularGen_identity_map {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen (singularSimplexOfMap (ContinuousMap.id _)) ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ := by
  rw [singularGen_map]
  congr 1

@[simp] theorem singularGen_identity_map_assoc : type_of% (reassoc_of% @singularGen_identity_map) :=
  @(reassoc_of% @singularGen_identity_map)

/-- Barycentric subdivision on the existing integral singular chains. -/
def singularSubdivisionMap (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f n)

@[simp] theorem singularGen_subdivision {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionMap X n = universalSubdivision n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_subdivision_assoc : type_of% (reassoc_of% @singularGen_subdivision) :=
  @(reassoc_of% @singularGen_subdivision)

theorem singularSubdivisionMap_d (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionMap X (n+1) ≫ (integralSingularChains.obj X).d (n+1) n =
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionMap X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_subdivision, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivision_boundary]
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_subdivision,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

theorem singularSubdivisionMap_d_assoc : type_of% (reassoc_of% @singularSubdivisionMap_d) :=
  @(reassoc_of% @singularSubdivisionMap_d)

/-- Constructed chain endomorphism, with no subdivision or excision hypothesis. -/
def singularSubdivision (X : TopCat.{0}) :
    integralSingularChains.obj X ⟶ integralSingularChains.obj X :=
  ChainComplex.ofHom (singularSubdivisionMap X) (singularSubdivisionMap_d X)

theorem singularSubdivision_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    integralSingularChains.map f ≫ singularSubdivision Y =
      singularSubdivision X ≫ integralSingularChains.map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply singularChains_hom_ext
  intro σ
  change singularGen σ ≫ (integralSingularChains.map f).f n ≫ singularSubdivisionMap Y n =
    singularGen σ ≫ singularSubdivisionMap X n ≫ (integralSingularChains.map f).f n
  simp only [singularGen_map_assoc, singularGen_subdivision, singularGen_subdivision_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivision_naturality_assoc : type_of% (reassoc_of% @singularSubdivision_naturality) :=
  @(reassoc_of% @singularSubdivision_naturality)

/-- The universal prism transported along each actual singular simplex. -/
def singularSubdivisionPrism (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1))

@[simp] theorem singularGen_prism {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionPrism X n = universalSubdivisionPrism n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_prism_assoc : type_of% (reassoc_of% @singularGen_prism) :=
  @(reassoc_of% @singularGen_prism)

@[simp]
theorem singularSubdivisionPrism_zero (X : TopCat.{0}) : singularSubdivisionPrism X 0 = 0 := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_prism, universalSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

@[simp]
theorem singularSubdivisionMap_zero (X : TopCat.{0}) : singularSubdivisionMap X 0 = 𝟙 _ := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_subdivision, universalSubdivision_zero, singularGen_identity_map]
  exact (Category.comp_id _).symm

/-- The chain homotopy equation on actual singular chains in all positive degrees. -/
theorem singularSubdivisionPrism_equation (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionPrism X (n+1) ≫ (integralSingularChains.obj X).d (n+2) (n+1) =
      𝟙 _ - singularSubdivisionMap X (n+1) -
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionPrism X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_prism, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivisionPrism_boundary]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub,
    singularGen_identity_map, singularGen_subdivision]
  congr 1
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_prism,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

/-- An explicit homotopy between the identity and barycentric subdivision. -/
def singularSubdivisionHomotopy (X : TopCat.{0}) :
    Homotopy (𝟙 (integralSingularChains.obj X)) (singularSubdivision X) :=
  chainHomotopyOfComponents _ _ (singularSubdivisionPrism X)
    (by simp [singularSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + singularSubdivisionMap X (n+1)
      rw [singularSubdivisionPrism_equation]
      abel)

theorem singularSubdivisionPrism_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (integralSingularChains.map f).f n ≫ singularSubdivisionPrism Y n =
      singularSubdivisionPrism X n ≫ (integralSingularChains.map f).f (n+1) := by
  apply singularChains_hom_ext
  intro σ
  simp only [singularGen_map_assoc, singularGen_prism, singularGen_prism_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @singularSubdivisionPrism_naturality) :=
  @(reassoc_of% @singularSubdivisionPrism_naturality)

/-- Subdivision acts as the identity on actual integral singular homology. -/
theorem singularSubdivision_homologyMap (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (singularSubdivision X) n = 𝟙 _ := by
  rw [← (singularSubdivisionHomotopy X).homologyMap_eq, HomologicalComplex.homologyMap_id]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Every singular simplex inside the image of a small simplex remains small.
The statement uses the entire simplex image, so it also controls the prism. -/
theorem smallSimplex_carrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    SSet.Subcomplex.range (TopCat.toSSet.map (singularSimplexTopMap σ.val)) ≤
      singularSubset U ⊔ singularSubset V := by
  intro m τ hτ
  obtain ⟨η, rfl⟩ := hτ
  have hσ := (mem_smallSingularSet_iff U V _ σ.val).mp σ.property
  rw [mem_smallSingularSet_iff]
  rcases hσ with hσ | hσ
  · left
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))
  · right
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))

def smallSimplexCarrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    TopCat.toSSet.obj (standardSimplexSpace n) ⟶ smallSingularSet U V :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (singularSimplexTopMap σ.val))
    (smallSimplex_carrier U V σ)

def smallSimplexChains {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    integralSingularChains.obj (standardSimplexSpace n) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (smallSimplexCarrier U V σ)

@[simp] theorem smallSimplexChains_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSimplexChains U V σ ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (singularSimplexTopMap σ.val) := by
  erw [smallSimplexChains, smallSingularChainInclusion, ← Functor.map_comp]
  rfl

@[simp] theorem smallSimplexChains_inclusion_assoc : type_of% (reassoc_of% @smallSimplexChains_inclusion) :=
  @(reassoc_of% @smallSimplexChains_inclusion)

abbrev smallSingularGen {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (smallSingularChains U V).X n :=
  (smallSingularSet U V).ιChainComplex σ

/-- Maps from small chains are determined by their values on small singular simplices. -/
theorem smallSingularChains_hom_ext {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (smallSingularChains U V).X n ⟶ T}
    (h : ∀ σ : (smallSingularSet U V) _⦋n⦌,
      smallSingularGen U V σ ≫ f = smallSingularGen U V σ ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

@[simp] theorem smallSingularGen_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ (smallSingularChainInclusion U V).f n = singularGen σ.val :=
  SSet.ι_chainComplexMap_f (X := smallSingularSet U V) (Y := TopCat.toSSet.obj _)
    (f := (singularSubset U ⊔ singularSubset V).ι) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem smallSingularGen_inclusion_assoc : type_of% (reassoc_of% @smallSingularGen_inclusion) :=
  @(reassoc_of% @smallSingularGen_inclusion)

/-- Subdivision restricted to the actual small chain groups. -/
def smallSubdivisionMap (n : ℕ) : (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫ (smallSimplexChains U V σ).f n)

/-- The prism restricted to the same small chain groups. -/
def smallSubdivisionPrism (n : ℕ) :
    (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1))

@[simp] theorem smallGen_subdivision {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionMap U V n =
      universalSubdivision n ≫ (smallSimplexChains U V σ).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_subdivision_assoc : type_of% (reassoc_of% @smallGen_subdivision) :=
  @(reassoc_of% @smallGen_subdivision)

@[simp] theorem smallGen_prism {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionPrism U V n =
      universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_prism_assoc : type_of% (reassoc_of% @smallGen_prism) :=
  @(reassoc_of% @smallGen_prism)

theorem smallSubdivisionMap_inclusion (n : ℕ) :
    smallSubdivisionMap U V n ≫ (smallSingularChainInclusion U V).f n =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionMap (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_subdivision, Category.assoc]
  have h := congrArg (fun f => f.f n) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_subdivision]

theorem smallSubdivisionMap_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionMap_inclusion) :=
  @(reassoc_of% @smallSubdivisionMap_inclusion)

theorem smallSubdivisionPrism_inclusion (n : ℕ) :
    smallSubdivisionPrism U V n ≫ (smallSingularChainInclusion U V).f (n+1) =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionPrism (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_prism, Category.assoc]
  have h := congrArg (fun f => f.f (n+1)) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_prism]

theorem smallSubdivisionPrism_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionPrism_inclusion) :=
  @(reassoc_of% @smallSubdivisionPrism_inclusion)

/-- The restriction remains a chain map, proved by injectivity of inclusion. -/
theorem smallSubdivisionMap_d (n : ℕ) :
    smallSubdivisionMap U V (n+1) ≫ (smallSingularChains U V).d (n+1) n =
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionMap U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f n)).mp
  simp only [Category.assoc, ← (smallSingularChainInclusion U V).comm_assoc,
    ← (smallSingularChainInclusion U V).comm, smallSubdivisionMap_inclusion,
    smallSubdivisionMap_inclusion_assoc, singularSubdivisionMap_d]

def smallSubdivision : smallSingularChains U V ⟶ smallSingularChains U V :=
  ChainComplex.ofHom (smallSubdivisionMap U V) (smallSubdivisionMap_d U V)

end

section

/-- Composition of affine interpolations is affine interpolation of the images. -/
theorem simplexCombination_assoc {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : κ → stdSimplex ℝ μ) (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    simplexCombination w (simplexCombination v t) =
      simplexCombination (simplexCombination w ∘ v) t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

@[simp]
theorem simplexTupleCenter_combination {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → stdSimplex ℝ κ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ ι) :
    simplexCombination w (simplexTupleCenter n v) =
      simplexTupleCenter n (simplexCombination w ∘ v) :=
  simplexCombination_assoc w v _

/-- Naturality of interpolation for all affine simplex maps, not only cofaces. -/
theorem simplexAffineChains_combination {k l : ℕ}
    (v : Fin (k+1) → stdSimplex ℝ (Fin (l+1))) :
    tupleChainMap (simplexCombination v) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v)) := by
  have hs : tupleSSetMap (simplexCombination v) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (TopCat.ofHom (simplexCombinationMap v)) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro w
    apply (TopCat.toSSetObjEquiv _ n).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (simplexCombination v ∘ w) t = simplexCombination v (simplexCombination w t)
    exact (simplexCombination_assoc v w t).symm
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, hs]

/-- Interpolation intertwines tuple subdivision with singular subdivision.
This is needed for iterating the geometric mesh estimate. -/
theorem simplexAffineChains_subdivision (k : ℕ) :
    simplexAffineChains k ≫ singularSubdivision (standardSimplexSpace k) =
      tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply tupleChains_hom_ext
  intro v
  change tupleGen v ≫ (simplexAffineChains k).f n ≫ singularSubdivisionMap _ n =
    tupleGen v ≫ tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n
  rw [tupleGen_affine_assoc, singularGen_subdivision]
  change universalSubdivision n ≫
    (integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v))).f n = _
  unfold universalSubdivision simplexSubdivisionChains
  change (tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter n ≫
    (simplexAffineChains n).f n) ≫ _ = _
  have ha := congrArg (fun f => f.f n) (simplexAffineChains_combination v)
  change _ ≫ _ = _ ≫ _ at ha
  simp only [Category.assoc]
  rw [← ha, ← Category.assoc (tupleSubdivisionMap simplexTupleCenter n),
    tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_combination v)]
  simp only [Category.assoc, tupleGen_map_assoc]
  have hv : simplexCombination v ∘ stdSimplex.single = v := by
    funext i
    exact simplexCombination_vertex v i
  rw [hv]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

@[simp]
theorem smallSubdivisionMap_zero : smallSubdivisionMap U V 0 = 𝟙 _ := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 0)).mp
  rw [smallSubdivisionMap_inclusion, singularSubdivisionMap_zero]
  simp only [Category.comp_id, Category.id_comp]

@[simp]
theorem smallSubdivisionPrism_zero : smallSubdivisionPrism U V 0 = 0 := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 1)).mp
  rw [smallSubdivisionPrism_inclusion, singularSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

/-- The homotopy equation also holds before inclusion into full chains. -/
theorem smallSubdivisionPrism_equation (n : ℕ) :
    smallSubdivisionPrism U V (n+1) ≫ (smallSingularChains U V).d (n+2) (n+1) =
      𝟙 _ - smallSubdivisionMap U V (n+1) -
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionPrism U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f (n+1))).mp
  simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
    ← (smallSingularChainInclusion U V).comm,
    smallSubdivisionPrism_inclusion_assoc, smallSubdivisionMap_inclusion,
    smallSubdivisionPrism_inclusion, singularSubdivisionPrism_equation,
    Preadditive.comp_sub, Category.comp_id]
  rw [(smallSingularChainInclusion U V).comm_assoc]

def smallSubdivisionHomotopy : Homotopy (𝟙 (smallSingularChains U V)) (smallSubdivision U V) :=
  chainHomotopyOfComponents _ _ (smallSubdivisionPrism U V)
    (by simp [smallSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + smallSubdivisionMap U V (n+1)
      rw [smallSubdivisionPrism_equation]
      abel)

/-- Small-chain subdivision induces the identity on homology, without any
cover hypothesis. Comparison to full homology still needs eventual smallness. -/
theorem smallSubdivision_homologyMap (n : ℕ) :
    HomologicalComplex.homologyMap (smallSubdivision U V) n = 𝟙 _ := by
  rw [← (smallSubdivisionHomotopy U V).homologyMap_eq, HomologicalComplex.homologyMap_id]

theorem smallSubdivision_inclusion :
    smallSubdivision U V ≫ smallSingularChainInclusion U V =
      smallSingularChainInclusion U V ≫ singularSubdivision (TopCat.of X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact smallSubdivisionMap_inclusion U V n

theorem smallSubdivision_inclusion_assoc : type_of% (reassoc_of% @smallSubdivision_inclusion) :=
  @(reassoc_of% @smallSubdivision_inclusion)

end

variable {κ : Type} [Fintype κ]

def tupleMeshSpan (n : ℕ) (D : ℝ) :
    Submodule ℤ ((tupleChains (stdSimplex ℝ κ)).X n) :=
  tupleChainSpan (fun v => ∀ i j, dist (v i) (v j) ≤ D)

/-- Subdivision contracts the mesh of an arbitrary supported affine chain. -/
theorem tupleSubdivision_mem_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) :
    tupleSubdivisionMap simplexTupleCenter n c ∈ tupleMeshSpan n (((n : ℝ)/(n+1))*D) := by
  refine tupleChainSpan_map (tupleSubdivisionMap simplexTupleCenter n) (fun v hv => ?_) hc
  exact tupleChainSpan_mono (fun w hw => hw.2) (tupleSubdivision_mesh n v D hD hv)

/-- Actual geometric decay for every iterated barycentric subdivision,
including repeated or degenerate vertices and the degree-zero case. -/
theorem tupleSubdivision_iterate_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) (k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k] c ∈
      tupleMeshSpan n (D * ((n : ℝ)/(n+1))^k) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := tupleSubdivision_mem_mesh (D * ((n : ℝ)/(n+1))^k) (by positivity) ih
    convert h using 1
    ring_nf

/-- The universal vertex tuple starts with mesh at most one in the actual
sup metric of the library's standard simplex. -/
theorem simplexVertices_mem_mesh (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ) ∈
      tupleMeshSpan n 1 := by
  apply tupleGen_mem_span
  intro i j
  change dist ((stdSimplex.single (R := ℝ) i).val)
    ((stdSimplex.single (R := ℝ) j).val) ≤ 1
  apply (dist_pi_le_iff (by norm_num)).mpr
  intro index
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

/-- Geometric mesh estimate for the universal subdivided simplex. -/
theorem universalTupleSubdivision_mesh (n k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k]
      (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)) ∈
      tupleMeshSpan n (((n : ℝ)/(n+1))^k) := by
  simpa only [one_mul] using tupleSubdivision_iterate_mesh 1 (by norm_num) (simplexVertices_mem_mesh n) k

/-- The mesh factor is strictly less than one in every fixed degree. -/
theorem simplexMeshFactor_lt_one (n : ℕ) : (n : ℝ)/(n+1) < 1 := by
  apply (div_lt_one (by positivity)).mpr
  linarith

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

/-- Iteration on an actual singular simplex agrees with the constructed
iterated affine subdivision inside its domain. -/
theorem singularSubdivision_iterate_gen {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (k : ℕ) :
    (singularSubdivisionMap X n)^[k] (singularGen σ (1 : ℤ)) =
      (integralSingularChains.map (singularSimplexTopMap σ)).f n
        ((simplexAffineChains n).f n
          ((tupleSubdivisionMap simplexTupleCenter n)^[k]
            (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)))) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have h := tupleGen_vertices_affine n
    have h' := singularGen_identity_map σ
    exact (ConcreteCategory.congr_hom (by
      rw [← Category.assoc, h]
      exact h' : tupleGen stdSimplex.single ≫ (simplexAffineChains n).f n ≫
        (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ) (1 : ℤ)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h := congrArg (fun f => f.f n) (simplexAffineChains_subdivision n)
    have h' := congrArg (fun f => f.f n) (singularSubdivision_naturality (singularSimplexTopMap σ))
    change (simplexAffineChains n).f n ≫ singularSubdivisionMap _ n =
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains n).f n at h
    change (integralSingularChains.map (singularSimplexTopMap σ)).f n ≫ singularSubdivisionMap X n =
      singularSubdivisionMap _ n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n at h'
    rw [← ModuleCat.comp_apply, h', ModuleCat.comp_apply,
      ← ModuleCat.comp_apply ((simplexAffineChains n).f n), h, ModuleCat.comp_apply]

/-- A singular generator that is small belongs to the actual image of the
small-chain inclusion. -/
theorem small_singularGen_mem_range {X : Type} [TopologicalSpace X] (U V : Set X)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : σ ∈ (singularSubset U ⊔ singularSubset V).obj (Opposite.op ⦋n⦌)) :
    singularGen σ (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  refine ⟨smallSingularGen U V ⟨σ, hσ⟩ (1 : ℤ), ?_⟩
  exact ConcreteCategory.congr_hom (smallSingularGen_inclusion U V ⟨σ, hσ⟩) (1 : ℤ)

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Every actual singular simplex becomes a chain of small simplices after
sufficiently many applications of the constructed subdivision operator. -/
theorem singularGen_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k]
      (singularGen σ (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  let c : ℝ := (n : ℝ)/(n+1)
  obtain ⟨N, hN⟩ := finite_continuousMaps_eventually_small ({()} : Finset Unit)
    (fun _ : Unit => TopCat.toSSetObjEquiv (TopCat.of X) _ σ)
    U V hU hV hUV 1 c (by positivity) (simplexMeshFactor_lt_one n)
  refine ⟨N, fun k hk => ?_⟩
  rw [singularSubdivision_iterate_gen]
  let L := (simplexAffineChains n).f n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n
  have hspan : tupleMeshSpan n (c^k) ≤
      (LinearMap.range ((smallSingularChainInclusion U V).f n).hom).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro a ⟨v, hv, rfl⟩
    change L.hom (tupleGen v (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    dsimp only [L]
    change (tupleGen v ≫ (simplexAffineChains n).f n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n) (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    rw [tupleGen_affine_assoc, singularGen_map]
    apply small_singularGen_mem_range
    rw [mem_smallSingularSet_iff]
    have hmesh : ∀ a ∈ Set.range (simplexCombination v), ∀ b ∈ Set.range (simplexCombination v),
        dist a b ≤ 1 * c^k := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      simpa only [one_mul] using simplexCombination_pair_dist_le v s t (c^k) hv
    have h := hN k hk () (Finset.mem_singleton_self ()) _ hmesh
    rcases h with h | h
    · left
      intro p
      exact h _ ⟨p.down, rfl⟩
    · right
      intro p
      exact h _ ⟨p.down, rfl⟩
  exact hspan (universalTupleSubdivision_mesh n k)

end

/-- Every singular chain is generated by finitely many integral simplex generators.
This uses the actual coproduct universal property, with no support premise. -/
theorem singularChain_submodule_eq_top {X : TopCat.{0}} (n : ℕ)
    (S : Submodule ℤ ((integralSingularChains.obj X).X n))
    (hS : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ (1 : ℤ) ∈ S) : S = ⊤ := by
  let : Module ℤ (((integralSingularChains.obj X).X n) ⧸ S) := Submodule.Quotient.module S
  let q : (integralSingularChains.obj X).X n ⟶ ModuleCat.of ℤ (((integralSingularChains.obj X).X n) ⧸ S) := ModuleCat.ofHom S.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change S.mkQ (singularGen σ (1 : ℤ)) = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hS σ)
  apply top_unique
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact ConcreteCategory.congr_hom hq a

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Chains whose iterated subdivisions eventually lie in the actual image
of the small-chain inclusion. -/
def eventuallySmallChains (n : ℕ) : Submodule ℤ ((integralSingularChains.obj (TopCat.of X)).X n) where
  carrier := {a | ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
    LinearMap.range ((smallSingularChainInclusion U V).f n).hom}
  zero_mem' := by
    refine ⟨0, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_add]
    simp only [Module.End.pow_apply]
    exact Submodule.add_mem _ (hN k ((le_max_left N M).trans hk)) (hM k ((le_max_right N M).trans hk))
  smul_mem' := by
    rintro r a ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [((singularSubdivisionMap (TopCat.of X) n).hom ^ k).map_smul]
    simp only [Module.End.pow_apply]
    exact Submodule.smul_mem _ r (hN k hk)

/-- The actual open-cover smallness theorem for every finite singular chain. -/
theorem singularChain_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (n : ℕ)
    (a : (integralSingularChains.obj (TopCat.of X)).X n) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
      LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  have h : eventuallySmallChains U V n = ⊤ :=
    singularChain_submodule_eq_top n _ (fun σ => singularGen_eventually_small U V hU hV hUV σ)
  change a ∈ eventuallySmallChains U V n
  rw [h]
  trivial

end

section
open CategoryTheory Limits HomologicalComplex

theorem chainNext_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n-1 := by
  cases n <;> simp only [ChainComplex.next_nat_zero, ChainComplex.next_nat_succ, Nat.zero_sub, Nat.add_sub_cancel]

/-- An actual cycle represented by its underlying chain. -/
def chainCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

@[simp]
theorem chainCycle_i (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) :
    K.iCycles n (chainCycle K n a ha) = a := by
  exact (K.sc n).moduleCatCyclesIso_inv_iCycles_apply ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

theorem chain_cycle_boundary_zero (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.d n (n-1) (K.iCycles n z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d n (n-1)) z

/-- A homology class is zero exactly when its representative cycle is a boundary. -/
theorem chain_homologyπ_eq_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.homologyπ n z = 0 ↔
      ∃ b : K.X (n+1), K.d (n+1) n b = K.iCycles n z := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← hi.eq_iff, map_zero]
  change ((K.homologyπ n ≫ K.homologyι n) z = 0) ↔ _
  rw [K.homology_π_ι]
  have h := (K.sc n).moduleCat_pOpcycles_eq_zero_iff (K.iCycles n z)
  change (K.pOpcycles n (K.iCycles n z) = 0) ↔
    ∃ b : K.X ((ComplexShape.down ℕ).prev n), K.d _ n b = K.iCycles n z at h
  rw [ChainComplex.prev ℕ n] at h
  exact h

@[simp]
theorem chain_cyclesMap_i {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    Q.iCycles n (cyclesMap f n z) = f.f n (P.iCycles n z) :=
  ConcreteCategory.congr_hom (cyclesMap_i f n) z

@[simp]
theorem chain_homologyMap_π {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    homologyMap f n (P.homologyπ n z) = Q.homologyπ n (cyclesMap f n z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) z

/-- Iterates of an actual chain endomorphism. -/
def chainIterate {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K) (k : ℕ) : K ⟶ K :=
  match k with
  | 0 => 𝟙 _
  | k + 1 => chainIterate s k ≫ s

@[simp]
theorem chainIterate_f_apply {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (k n : ℕ) (a : K.X n) : (chainIterate s k).f n a = (s.f n)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s.f n ((chainIterate s k).f n a) = _
    rw [ih, Function.iterate_succ_apply']

theorem chainIterate_homologyMap {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (k n : ℕ) :
    homologyMap (chainIterate s k) n = 𝟙 _ := by
  induction k with
  | zero => exact homologyMap_id K n
  | succ k ih => rw [chainIterate, homologyMap_comp, ih, hs, Category.id_comp]

theorem chainIterate_commute {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : P ⟶ Q) (s : P ⟶ P) (t : Q ⟶ Q) (h : s ≫ f = f ≫ t) (k : ℕ) :
    chainIterate s k ≫ f = f ≫ chainIterate t k := by
  induction k with
  | zero => simp only [chainIterate, Category.id_comp, Category.comp_id]
  | succ k ih => rw [chainIterate, chainIterate, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

end

open CategoryTheory Limits HomologicalComplex
section

/-- A monomorphic chain comparison is a quasi-isomorphism if compatible
endomorphisms induce the identity on homology and eventually carry every
chain into its image. All premises are discharged by subdivision below. -/
theorem quasiIso_of_eventual_image
    {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q) [Mono f]
    (s : P ⟶ P) (t : Q ⟶ Q) (hcomm : s ≫ f = f ≫ t)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (ht : ∀ n, homologyMap t n = 𝟙 _)
    (hevent : ∀ n (a : Q.X n), ∃ k, (chainIterate t k).f n a ∈ LinearMap.range (f.f n).hom) :
    QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ n)).mp inferInstance y
    rw [chain_homologyMap_π] at hy
    obtain ⟨b, hb⟩ := (chain_homologyπ_eq_zero_iff Q n (cyclesMap f n z)).mp hy
    rw [chain_cyclesMap_i] at hb
    obtain ⟨k, w, hw⟩ := hevent (n+1) b
    have ha : P.d (n+1) n w = (chainIterate s k).f n (P.iCycles n z) := by
      apply (ModuleCat.mono_iff_injective (f.f n)).mp inferInstance
      have hc := ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
        (chainIterate_commute f s t hcomm k)) (P.iCycles n z)
      change f.f n ((chainIterate s k).f n (P.iCycles n z)) =
        (chainIterate t k).f n (f.f n (P.iCycles n z)) at hc
      rw [hc, ← hb]
      rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hw,
        ← ModuleCat.comp_apply, (chainIterate t k).comm, ModuleCat.comp_apply]
    have hz : P.homologyπ n (cyclesMap (chainIterate s k) n z) = 0 :=
      (chain_homologyπ_eq_zero_iff P n _).mpr ⟨w, by simpa using ha⟩
    rw [← chain_homologyMap_π, chainIterate_homologyMap s hs] at hz
    exact hz
  · intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ n)).mp inferInstance y
    obtain ⟨k, a, ha⟩ := hevent n (Q.iCycles n z)
    have hda : P.d n (n-1) a = 0 := by
      apply (ModuleCat.mono_iff_injective (f.f (n-1))).mp inferInstance
      rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, ha]
      rw [← chain_cyclesMap_i]
      exact chain_cycle_boundary_zero Q n _
    let w := chainCycle P n a hda
    have hw : cyclesMap f n w = cyclesMap (chainIterate t k) n z := by
      apply (ModuleCat.mono_iff_injective (Q.iCycles n)).mp inferInstance
      rw [chain_cyclesMap_i, chain_cyclesMap_i, chainCycle_i, ha]
    refine ⟨P.homologyπ n w, ?_⟩
    rw [chain_homologyMap_π, hw, ← chain_homologyMap_π, chainIterate_homologyMap t ht]
    rfl

/-- The two-set open-cover theorem for the actual integral singular chain
complex: the inclusion of small chains is a quasi-isomorphism. -/
theorem smallSingularChainInclusion_quasiIso {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    QuasiIso (smallSingularChainInclusion U V) := by
  apply quasiIso_of_eventual_image (smallSingularChainInclusion U V)
    (smallSubdivision U V) (singularSubdivision (TopCat.of X))
    (smallSubdivision_inclusion U V) (smallSubdivision_homologyMap U V)
    (singularSubdivision_homologyMap (TopCat.of X))
  intro n a
  obtain ⟨N, hN⟩ := singularChain_eventually_small U V hU hV hUV n a
  refine ⟨N, ?_⟩
  rw [chainIterate_f_apply]
  exact hN N le_rfl

end



open CategoryTheory Set in
private def openCoverSmallHomologyIso {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    (smallSingularChains U V).homology n ≅ (integralSingularHomology n).obj (TopCat.of X) := by
  letI : IsIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((smallSingularChainInclusion_quasiIso U V hU hV hUV).quasiIsoAt n)
  let e := asIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) n)
  exact e

open CategoryTheory Limits Set in
private def openCoverMayerVietorisBoundaryIso {X : Type} [TopologicalSpace X] (U V : Set X)
    [ContractibleSpace U] [ContractibleSpace V]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) (hn : n ≠ 0) :
    (integralSingularHomology (n + 1)).obj (TopCat.of X) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) := by
  have : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  exact (asIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) (n + 1))).symm ≪≫
    smallMayerVietorisBoundaryIso U V n hn





section SphereBoundaryHomology

open CategoryTheory Limits HomologicalComplex AlgebraicTopology ContinuousMap

private def bdSimplex (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ a, x a = 0}

private lemma bdSimplex0_dichotomy (x : ↥(bdSimplex 0)) :
    (x.1 0 = 0 ∧ x.1 1 = 1) ∨ (x.1 0 = 1 ∧ x.1 1 = 0) := by
  have hsum : x.1 0 + x.1 1 = 1 := by
    have h := x.2.1.2
    rw [Fin.sum_univ_two] at h
    exact h
  obtain ⟨a, ha⟩ := x.2.2
  fin_cases a
  · dsimp at ha; left; exact ⟨ha, by linarith⟩
  · dsimp at ha; right; exact ⟨by linarith, ha⟩

private noncomputable def bdSimplex0_homeo_bool : ↥(bdSimplex 0) ≃ₜ Bool := by
  let toF : ↥(bdSimplex 0) → Bool := fun x => decide (x.1 0 = 0)
  let invF : Bool → ↥(bdSimplex 0) := fun b =>
    if b then
      ⟨![0, 1], ⟨⟨fun i => by fin_cases i <;> simp, by rw [Fin.sum_univ_two]; simp⟩, ⟨0, by simp⟩⟩⟩
    else
      ⟨![1, 0], ⟨⟨fun i => by fin_cases i <;> simp, by rw [Fin.sum_univ_two]; simp⟩, ⟨1, by simp⟩⟩⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        rcases bdSimplex0_dichotomy x with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have ht : toF x = true := by simp [toF, h0]
          rw [ht]
          fin_cases i <;> simp [invF, h0, h1]
        · have hf : toF x = false := by simp [toF, h0]
          rw [hf]
          fin_cases i <;> simp [invF, h0, h1]
      right_inv := fun b => by
        cases b <;> simp [toF, invF]
      continuous_toFun := by
        rw [continuous_discrete_rng]
        intro b
        cases b
        · have heq : toF ⁻¹' {false} = Set.ofPred (fun x : ↥(bdSimplex 0) => (1 / 2 : ℝ) < x.1 0) := by
            ext x
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, toF,
              decide_eq_false_iff_not]
            rcases bdSimplex0_dichotomy x with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [h0] <;> norm_num
          rw [heq]
          exact isOpen_lt continuous_const ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
        · have heq : toF ⁻¹' {true} = Set.ofPred (fun x : ↥(bdSimplex 0) => x.1 0 < (1 / 2 : ℝ)) := by
            ext x
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, toF,
              decide_eq_true_eq]
            rcases bdSimplex0_dichotomy x with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [h0] <;> norm_num
          rw [heq]
          exact isOpen_lt ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val) continuous_const
      continuous_invFun := continuous_of_discreteTopology }

private def bdU (n : ℕ) : Set ↥(bdSimplex (n + 1)) :=
  {x | 0 < x.1 0}

private def bdV (n : ℕ) : Set ↥(bdSimplex (n + 1)) :=
  {x | x.1 0 < 1}

private lemma isOpen_bdU (n : ℕ) : IsOpen (bdU n) :=
  isOpen_lt continuous_const ((continuous_apply (0 : Fin (n + 3))).comp continuous_subtype_val)

private lemma isOpen_bdV (n : ℕ) : IsOpen (bdV n) :=
  isOpen_lt ((continuous_apply (0 : Fin (n + 3))).comp continuous_subtype_val) continuous_const

private lemma bdU_union_bdV (n : ℕ) : bdU n ∪ bdV n = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, bdU, bdV, Set.mem_ofPred_eq]
  by_cases h : 0 < x.1 0
  · exact Or.inl h
  · right
    linarith [x.2.1.1 0]

private lemma contractible_bdU (n : ℕ) : ContractibleSpace ↥(bdU n) := by
  let e0_raw : Fin (n + 3) → ℝ := Pi.single (0 : Fin (n + 3)) (1 : ℝ)
  have he0_mem : e0_raw ∈ bdSimplex (n + 1) := by
    refine ⟨⟨fun i => ?_, ?_⟩, ⟨Fin.succ 0, ?_⟩⟩
    · by_cases hi : i = 0
      · subst hi; simp [e0_raw]
      · simp [e0_raw, Pi.single_eq_of_ne hi]
    · simp [e0_raw]
    · simp [e0_raw, Pi.single_eq_of_ne (Fin.succ_ne_zero 0)]
  let e0 : ↥(bdU n) := ⟨⟨e0_raw, he0_mem⟩, by simp [bdU, e0_raw]⟩
  let h_raw : unitInterval × ↥(bdU n) → Fin (n + 3) → ℝ := fun p i =>
    (1 - (p.1 : ℝ)) * p.2.1.1 i + (p.1 : ℝ) * e0_raw i
  have h_mem : ∀ p : unitInterval × ↥(bdU n), h_raw p ∈ bdSimplex (n + 1) ∧ 0 < h_raw p 0 := by
    intro ⟨t, x⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hx0 : 0 < x.1.1 0 := x.2
    refine ⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) (x.1.2.1.1 i)) (mul_nonneg ht0 (he0_mem.1.1 i))
    · simp only [h_raw, Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2.1.2, he0_mem.1.2]
      ring
    · obtain ⟨a, ha⟩ := x.1.2.2
      have ha0 : a ≠ 0 := fun h => by subst h; linarith
      refine ⟨a, ?_⟩
      simp [h_raw, ha, e0_raw, Pi.single_eq_of_ne ha0]
    · dsimp only [h_raw]
      have he00 : e0_raw 0 = 1 := by simp [e0_raw]
      rw [he00, mul_one]
      by_cases htpos : 0 < (t : ℝ)
      · have hnn : 0 ≤ (1 - (t : ℝ)) * x.1.1 0 := mul_nonneg (by linarith) (le_of_lt hx0)
        linarith
      · have htzero : (t : ℝ) = 0 := le_antisymm (le_of_not_gt htpos) ht0
        rw [htzero]
        linarith
  have h_cont : Continuous h_raw := by
    refine continuous_pi fun i => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥(bdU n) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_x : Continuous (fun p : unitInterval × ↥(bdU n) => p.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub hc_t).mul hc_x).add (hc_t.mul continuous_const)
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥(bdU n)) (ContinuousMap.const ↥(bdU n) e0) :=
    { toFun := fun p => ⟨⟨h_raw p, (h_mem p).1⟩, (h_mem p).2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk h_cont _) _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        dsimp only [h_raw]; simp
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        dsimp only [h_raw, ContinuousMap.const_apply, e0]; simp }
  exact (contractible_iff_id_nullhomotopic ↥(bdU n)).mpr ⟨e0, ⟨H⟩⟩

private lemma contractible_bdV (n : ℕ) : ContractibleSpace ↥(bdV n) := by
  let e1_raw : Fin (n + 3) → ℝ := Pi.single (Fin.succ (0 : Fin (n + 2))) (1 : ℝ)
  have he1_mem : e1_raw ∈ bdSimplex (n + 1) := by
    refine ⟨⟨fun i => ?_, ?_⟩, ⟨0, ?_⟩⟩
    · dsimp only [e1_raw]; rw [Pi.single_apply]; split_ifs <;> norm_num
    · simp [e1_raw]
    · simp [e1_raw]
  let e1 : ↥(bdV n) := ⟨⟨e1_raw, he1_mem⟩, by
    change e1_raw 0 < 1
    simp [e1_raw]⟩
  let r_raw : ↥(bdV n) → Fin (n + 3) → ℝ := fun x i =>
    if i = 0 then 0 else x.1.1 i / (1 - x.1.1 0)
  have hr_mem : ∀ x : ↥(bdV n), r_raw x ∈ bdSimplex (n + 1) ∧ r_raw x 0 = 0 := by
    intro x
    have hden : 0 < 1 - x.1.1 0 := sub_pos.mpr x.2
    have hr0 : r_raw x 0 = 0 := by simp [r_raw]
    refine ⟨⟨⟨fun i => ?_, ?_⟩, ⟨0, hr0⟩⟩, hr0⟩
    · dsimp only [r_raw]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (x.1.2.1.1 i) (le_of_lt hden)
    · rw [Fin.sum_univ_succ]
      simp only [r_raw, ↓reduceIte, Fin.succ_ne_zero, zero_add]
      rw [← Finset.sum_div]
      have hrest : ∑ k : Fin (n + 2), x.1.1 k.succ = 1 - x.1.1 0 := by
        have h := x.1.2.1.2
        rw [Fin.sum_univ_succ] at h
        linarith
      rw [hrest, div_self (ne_of_gt hden)]
  have hr_cont : Continuous r_raw := by
    refine continuous_pi fun i => ?_
    dsimp only [r_raw]
    split_ifs
    · exact continuous_const
    · have hc_i : Continuous (fun x : ↥(bdV n) => x.1.1 i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
      have hc_0 : Continuous (fun x : ↥(bdV n) => x.1.1 0) :=
        (continuous_apply (0 : Fin (n + 3))).comp (continuous_subtype_val.comp continuous_subtype_val)
      exact hc_i.div (continuous_const.sub hc_0) (fun x => sub_ne_zero.mpr (ne_of_gt x.2))
  let rMap : C(↥(bdV n), ↥(bdV n)) :=
    ⟨fun x => ⟨⟨r_raw x, (hr_mem x).1⟩, by change r_raw x 0 < 1; rw [(hr_mem x).2]; norm_num⟩,
      Continuous.subtype_mk (Continuous.subtype_mk hr_cont fun x => (hr_mem x).1)
        (fun x => by change r_raw x 0 < 1; rw [(hr_mem x).2]; norm_num)⟩
  let h1_raw : unitInterval × ↥(bdV n) → Fin (n + 3) → ℝ := fun p i =>
    (1 - (p.1 : ℝ)) * p.2.1.1 i + (p.1 : ℝ) * r_raw p.2 i
  have h1_mem : ∀ p : unitInterval × ↥(bdV n), h1_raw p ∈ bdSimplex (n + 1) ∧ h1_raw p 0 < 1 := by
    intro ⟨t, x⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) (x.1.2.1.1 i)) (mul_nonneg ht0 ((hr_mem x).1.1.1 i))
    · simp only [h1_raw, Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2.1.2, (hr_mem x).1.1.2]
      ring
    · obtain ⟨a, ha⟩ := x.1.2.2
      refine ⟨a, ?_⟩
      have hra : r_raw x a = 0 := by
        dsimp only [r_raw]
        split_ifs
        · rfl
        · simp [ha]
      simp [h1_raw, ha, hra]
    · dsimp only [h1_raw]
      rw [(hr_mem x).2, mul_zero, add_zero]
      have hle : (1 - (t : ℝ)) * x.1.1 0 ≤ x.1.1 0 :=
        mul_le_of_le_one_left (x.1.2.1.1 0) (by linarith)
      have hxlt : x.1.1 0 < 1 := x.2
      linarith
  have h1_cont : Continuous h1_raw := by
    refine continuous_pi fun i => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥(bdV n) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_x : Continuous (fun p : unitInterval × ↥(bdV n) => p.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hc_r : Continuous (fun p : unitInterval × ↥(bdV n) => r_raw p.2 i) :=
      (continuous_apply i).comp (hr_cont.comp continuous_snd)
    exact ((continuous_const.sub hc_t).mul hc_x).add (hc_t.mul hc_r)
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥(bdV n)) rMap :=
    { toFun := fun p => ⟨⟨h1_raw p, (h1_mem p).1⟩, (h1_mem p).2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk h1_cont _) _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        dsimp only [h1_raw]; simp
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        dsimp only [h1_raw, rMap]; simp }
  let h2_raw : unitInterval × ↥(bdV n) → Fin (n + 3) → ℝ := fun p i =>
    (1 - (p.1 : ℝ)) * r_raw p.2 i + (p.1 : ℝ) * e1_raw i
  have h2_mem : ∀ p : unitInterval × ↥(bdV n), h2_raw p ∈ bdSimplex (n + 1) ∧ h2_raw p 0 < 1 := by
    intro ⟨t, x⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h0 : h2_raw (t, x) 0 = 0 := by
      dsimp only [h2_raw]
      rw [(hr_mem x).2]
      simp [e1_raw, Pi.single_eq_of_ne (Fin.succ_ne_zero 0).symm]
    refine ⟨⟨⟨fun i => ?_, ?_⟩, ⟨0, h0⟩⟩, by rw [h0]; norm_num⟩
    · exact add_nonneg (mul_nonneg (by linarith) ((hr_mem x).1.1.1 i)) (mul_nonneg ht0 (he1_mem.1.1 i))
    · simp only [h2_raw, Finset.sum_add_distrib, ← Finset.mul_sum, (hr_mem x).1.1.2, he1_mem.1.2]
      ring
  have h2_cont : Continuous h2_raw := by
    refine continuous_pi fun i => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥(bdV n) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_r : Continuous (fun p : unitInterval × ↥(bdV n) => r_raw p.2 i) :=
      (continuous_apply i).comp (hr_cont.comp continuous_snd)
    exact ((continuous_const.sub hc_t).mul hc_r).add (hc_t.mul continuous_const)
  let H₂ : ContinuousMap.Homotopy rMap (ContinuousMap.const ↥(bdV n) e1) :=
    { toFun := fun p => ⟨⟨h2_raw p, (h2_mem p).1⟩, (h2_mem p).2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk h2_cont _) _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        dsimp only [h2_raw, rMap]; simp
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        dsimp only [h2_raw, ContinuousMap.const_apply, e1]; simp }
  exact (contractible_iff_id_nullhomotopic ↥(bdV n)).mpr ⟨e1, ⟨H₁.trans H₂⟩⟩

private noncomputable def bdInterHomotopyEquiv (n : ℕ) :
    ↥(bdU n ∩ bdV n) ≃ₕ ↥(bdSimplex n) := by
  let toF_raw : ↥(bdU n ∩ bdV n) → Fin (n + 2) → ℝ := fun x k =>
    x.1.1 k.succ / (1 - x.1.1 0)
  have htoF_mem : ∀ x : ↥(bdU n ∩ bdV n), toF_raw x ∈ bdSimplex n := by
    intro x
    have hden : 0 < 1 - x.1.1 0 := sub_pos.mpr x.2.2
    refine ⟨⟨fun k => div_nonneg (x.1.2.1.1 k.succ) (le_of_lt hden), ?_⟩, ?_⟩
    · simp only [toF_raw, ← Finset.sum_div]
      have hrest : ∑ k : Fin (n + 2), x.1.1 k.succ = 1 - x.1.1 0 := by
        have h := x.1.2.1.2
        rw [Fin.sum_univ_succ] at h
        linarith
      rw [hrest, div_self (ne_of_gt hden)]
    · obtain ⟨a, ha⟩ := x.1.2.2
      cases a using Fin.cases with
      | zero => exact absurd ha (ne_of_gt x.2.1)
      | succ k => exact ⟨k, by simp [toF_raw, ha]⟩
  have htoF_cont : Continuous toF_raw := by
    refine continuous_pi fun k => ?_
    have hc_k : Continuous (fun x : ↥(bdU n ∩ bdV n) => x.1.1 k.succ) :=
      (continuous_apply k.succ).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hc_0 : Continuous (fun x : ↥(bdU n ∩ bdV n) => x.1.1 0) :=
      (continuous_apply (0 : Fin (n + 3))).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hc_k.div (continuous_const.sub hc_0) (fun x => sub_ne_zero.mpr (ne_of_gt x.2.2))
  let toF : C(↥(bdU n ∩ bdV n), ↥(bdSimplex n)) :=
    ⟨fun x => ⟨toF_raw x, htoF_mem x⟩, Continuous.subtype_mk htoF_cont _⟩
  let invF_raw : ↥(bdSimplex n) → Fin (n + 3) → ℝ := fun y =>
    Fin.cases (motive := fun _ => ℝ) (1 / 2 : ℝ) (fun k => y.1 k / 2)
  have hinvF_mem : ∀ y : ↥(bdSimplex n),
      invF_raw y ∈ bdSimplex (n + 1) ∧ (0 < invF_raw y 0 ∧ invF_raw y 0 < 1) := by
    intro y
    refine ⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
    · cases i using Fin.cases with
      | zero => dsimp only [invF_raw]; norm_num
      | succ k => dsimp only [invF_raw]; exact div_nonneg (y.2.1.1 k) (by norm_num)
    · rw [Fin.sum_univ_succ]
      simp only [invF_raw, Fin.cases_zero, Fin.cases_succ, ← Finset.sum_div, y.2.1.2]
      norm_num
    · obtain ⟨k, hk⟩ := y.2.2
      exact ⟨k.succ, by simp [invF_raw, hk]⟩
    · simp only [invF_raw, Fin.cases_zero]
      constructor <;> norm_num
  have hinvF_cont : Continuous invF_raw := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => simpa [invF_raw] using (continuous_const : Continuous fun _ : ↥(bdSimplex n) => (1 / 2 : ℝ))
    | succ k =>
      simpa [invF_raw] using
        (((continuous_apply k).comp (continuous_subtype_val : Continuous fun y : ↥(bdSimplex n) => y.1)).div_const (2 : ℝ))
  let invF : C(↥(bdSimplex n), ↥(bdU n ∩ bdV n)) :=
    ⟨fun y => ⟨⟨invF_raw y, (hinvF_mem y).1⟩, (hinvF_mem y).2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk hinvF_cont _) _⟩
  have hright_eq : toF.comp invF = ContinuousMap.id ↥(bdSimplex n) := by
    ext y k
    change (y.1 k / 2) / (1 - 1 / 2) = y.1 k
    ring
  let hL_raw : unitInterval × ↥(bdU n ∩ bdV n) → Fin (n + 3) → ℝ := fun p i =>
    (1 - (p.1 : ℝ)) * invF_raw (toF p.2) i + (p.1 : ℝ) * p.2.1.1 i
  have hL_mem : ∀ p : unitInterval × ↥(bdU n ∩ bdV n),
      hL_raw p ∈ bdSimplex (n + 1) ∧ (0 < hL_raw p 0 ∧ hL_raw p 0 < 1) := by
    intro ⟨t, x⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h0_eq : hL_raw (t, x) 0 = (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * x.1.1 0 := by
      simp [hL_raw, invF_raw]
    refine ⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) ((hinvF_mem (toF x)).1.1.1 i))
        (mul_nonneg ht0 (x.1.2.1.1 i))
    · simp only [hL_raw, Finset.sum_add_distrib, ← Finset.mul_sum, (hinvF_mem (toF x)).1.1.2, x.1.2.1.2]
      ring
    · obtain ⟨a, ha⟩ := x.1.2.2
      cases a using Fin.cases with
      | zero => exact absurd ha (ne_of_gt x.2.1)
      | succ k =>
        refine ⟨k.succ, ?_⟩
        simp [hL_raw, invF_raw, toF, toF_raw, ha]
    · rw [h0_eq]
      by_cases htpos : 0 < (t : ℝ)
      · have h1 : 0 ≤ (1 - (t : ℝ)) * (1 / 2 : ℝ) := mul_nonneg (by linarith) (by norm_num)
        have h2 : 0 < (t : ℝ) * x.1.1 0 := mul_pos htpos x.2.1
        linarith
      · have htzero : (t : ℝ) = 0 := le_antisymm (le_of_not_gt htpos) ht0
        rw [htzero]; norm_num
    · rw [h0_eq]
      by_cases ht1' : (t : ℝ) < 1
      · have h1 : (1 - (t : ℝ)) * (1 / 2 : ℝ) < (1 - (t : ℝ)) * 1 :=
          mul_lt_mul_of_pos_left (by norm_num) (by linarith)
        have h2 : (t : ℝ) * x.1.1 0 ≤ (t : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt x.2.2) ht0
        linarith
      · have htone : (t : ℝ) = 1 := le_antisymm ht1 (le_of_not_gt ht1')
        have hxlt : x.1.1 0 < 1 := x.2.2
        rw [htone]; linarith
  have hL_cont : Continuous hL_raw := by
    refine continuous_pi fun i => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥(bdU n ∩ bdV n) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_inv : Continuous (fun p : unitInterval × ↥(bdU n ∩ bdV n) => invF_raw (toF p.2) i) :=
      (continuous_apply i).comp (hinvF_cont.comp (toF.continuous.comp continuous_snd))
    have hc_x : Continuous (fun p : unitInterval × ↥(bdU n ∩ bdV n) => p.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub hc_t).mul hc_inv).add (hc_t.mul hc_x)
  let HL : ContinuousMap.Homotopy (invF.comp toF) (ContinuousMap.id ↥(bdU n ∩ bdV n)) :=
    { toFun := fun p => ⟨⟨hL_raw p, (hL_mem p).1⟩, (hL_mem p).2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hL_cont _) _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        dsimp only [hL_raw, ContinuousMap.comp_apply, invF]; simp
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext i
        dsimp only [hL_raw]; simp }
  exact
    { toFun := toF
      invFun := invF
      left_inv := ⟨HL⟩
      right_inv := ⟨hright_eq ▸ ContinuousMap.Homotopy.refl (toF.comp invF)⟩ }

private def ker_split_surj_int2 (f : (ℤ × ℤ) →ₗ[ℤ] ℤ) (g : ℤ →ₗ[ℤ] (ℤ × ℤ))
    (hfg : f (g 1) = 1) : ↥(LinearMap.ker f) ≃ₗ[ℤ] ℤ := by
  let a : ℤ := f (1, 0)
  let b : ℤ := f (0, 1)
  let u : ℤ := (g 1).1
  let v : ℤ := (g 1).2
  have hf_eq : ∀ p : ℤ × ℤ, f p = a * p.1 + b * p.2 := by
    intro ⟨x, y⟩
    have hsplit : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id, a, b]
    ring
  have hbez : a * u + b * v = 1 := by
    have := hf_eq (g 1)
    rw [hfg] at this
    exact this.symm
  refine
    { toFun := fun p => u * p.1.2 - v * p.1.1
      map_add' := fun p q => by simp; ring
      map_smul' := fun r p => by simp; ring
      invFun := fun t => ⟨(t * (-b), t * a), by
        rw [LinearMap.mem_ker, hf_eq]
        ring⟩
      left_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
        rw [LinearMap.mem_ker, hf_eq] at hxy
        dsimp only at hxy
        apply Subtype.ext
        ext
        · change (u * y - v * x) * -b = x
          linear_combination x * hbez - u * hxy
        · change (u * y - v * x) * a = y
          linear_combination y * hbez - v * hxy
      right_inv := fun t => by
        change u * (t * a) - v * (t * -b) = t
        linear_combination t * hbez }

private noncomputable def coprod_bool_iso_int2 :
    (∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℤ (ℤ × ℤ) where
  hom := Sigma.desc fun b =>
    ModuleCat.ofHom (if b then LinearMap.inl ℤ ℤ ℤ else LinearMap.inr ℤ ℤ ℤ)
  inv :=
    ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) ≫ Sigma.ι (fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) true +
    ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ) ≫ Sigma.ι (fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) false
  hom_inv_id := by
    apply Sigma.hom_ext
    intro b
    cases b
    · simp only [Preadditive.comp_add, ← Category.assoc, Sigma.ι_desc,
        Bool.false_eq_true, ↓reduceIte]
      have h1 : ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ) ≫ ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) = 0 := by
        apply ModuleCat.hom_ext; ext; simp
      have h2 : ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ) ≫ ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ) = 𝟙 _ := by
        apply ModuleCat.hom_ext; ext; simp
      rw [h1, h2, Limits.zero_comp, zero_add, Category.id_comp, Category.comp_id]
    · simp only [Preadditive.comp_add, ← Category.assoc, Sigma.ι_desc, ↓reduceIte]
      have h1 : ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ) ≫ ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) = 𝟙 _ := by
        apply ModuleCat.hom_ext; ext; simp
      have h2 : ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ) ≫ ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ) = 0 := by
        apply ModuleCat.hom_ext; ext; simp
      rw [h1, h2, Limits.zero_comp, add_zero, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    ext <;> simp

private noncomputable def coprod_punit_iso_int :
    (∐ fun _ : TopCat.of PUnit => ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℤ ℤ where
  hom := Sigma.desc fun _ => 𝟙 (ModuleCat.of ℤ ℤ)
  inv := Sigma.ι (fun _ : TopCat.of PUnit => ModuleCat.of ℤ ℤ) PUnit.unit
  hom_inv_id := Sigma.hom_ext _ _ fun x => by cases x; simp
  inv_hom_id := by simp

private lemma bdSimplex_homology_one :
    Nonempty ((integralSingularHomology 1).obj (TopCat.of ↥(bdSimplex 1)) ≅ ModuleCat.of ℤ ℤ) := by
  let U := bdU 0
  let V := bdV 0
  haveI : ContractibleSpace ↥U := contractible_bdU 0
  haveI : ContractibleSpace ↥V := contractible_bdV 0
  let eSmall : (integralSingularHomology 1).obj (TopCat.of ↥(bdSimplex 1)) ≅
      (smallSingularChains U V).homology 1 :=
    (openCoverSmallHomologyIso U V (isOpen_bdU 0) (isOpen_bdV 0) (bdU_union_bdV 0) 1).symm
  let δ := smallMayerVietorisBoundary U V 0
  let f0 := HomologicalComplex.homologyMap (smallMayerVietorisSequence U V).f 0
  have hmono : Mono δ :=
    (smallMayerVietorisSequence_shortExact U V).mono_δ 1 0 rfl
      (smallMayerVietoris_sum_isZero U V 1 (by decide))
  have hinjδ : Function.Injective δ.hom := (ModuleCat.mono_iff_injective δ).mp hmono
  have hexact : (ShortComplex.mk δ f0
      ((smallMayerVietorisSequence_shortExact U V).δ_comp 1 0 rfl)).Exact :=
    smallMayerVietoris_exact_at_intersection U V 0
  have hrange_eq_ker : LinearMap.range δ.hom = LinearMap.ker f0.hom :=
    hexact.moduleCat_range_eq_ker
  let iU : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U := subspaceInclusionOfLE Set.inter_subset_left
  let iV : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V := subspaceInclusionOfLE Set.inter_subset_right
  let qU : TopCat.of ↥U ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const ↥U PUnit.unit)
  let qV : TopCat.of ↥V ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const ↥V PUnit.unit)
  let qUV : TopCat.of ↥(U ∩ V) ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const ↥(U ∩ V) PUnit.unit)
  have hfst : f0 ≫ HomologicalComplex.homologyMap biprod.fst 0 =
      (integralSingularHomology 0).map iU := by
    erw [← HomologicalComplex.homologyMap_comp]
    congr 1
    exact biprod.lift_fst _ _
  have hsnd : f0 ≫ HomologicalComplex.homologyMap biprod.snd 0 =
      -((integralSingularHomology 0).map iV) := by
    have hcomp : (smallMayerVietorisSequence U V).f ≫ biprod.snd =
        -(integralSingularChains.map iV) := biprod.lift_snd _ _
    erw [← HomologicalComplex.homologyMap_comp, hcomp]
    exact (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 0).map_neg
  have hqU_iso : IsIso ((integralSingularHomology 0).map qU) := by
    obtain ⟨eU⟩ := ContractibleSpace.hequiv_unit ↥U
    let fUP : C(Unit, PUnit) := ⟨fun _ => PUnit.unit, continuous_const⟩
    let gPU : C(PUnit, Unit) := ⟨fun _ => (), continuous_const⟩
    have hfg : gPU.comp fUP = ContinuousMap.id Unit := by ext x
    have hgf : fUP.comp gPU = ContinuousMap.id PUnit := by ext x
    let eP : ↥U ≃ₕ PUnit := eU.trans
      { toFun := fUP
        invFun := gPU
        left_inv := ⟨hfg ▸ ContinuousMap.Homotopy.refl _⟩
        right_inv := ⟨hgf ▸ ContinuousMap.Homotopy.refl _⟩ }
    have hq_eq : qU = TopCat.ofHom eP.toFun := by ext x
    rw [hq_eq]
    exact inferInstanceAs (IsIso (integralHomologyHomotopyIso eP 0).hom)
  have hqV_iso : IsIso ((integralSingularHomology 0).map qV) := by
    obtain ⟨eV⟩ := ContractibleSpace.hequiv_unit ↥V
    let fUP : C(Unit, PUnit) := ⟨fun _ => PUnit.unit, continuous_const⟩
    let gPU : C(PUnit, Unit) := ⟨fun _ => (), continuous_const⟩
    have hfg : gPU.comp fUP = ContinuousMap.id Unit := by ext x
    have hgf : fUP.comp gPU = ContinuousMap.id PUnit := by ext x
    let eP : ↥V ≃ₕ PUnit := eV.trans
      { toFun := fUP
        invFun := gPU
        left_inv := ⟨hfg ▸ ContinuousMap.Homotopy.refl _⟩
        right_inv := ⟨hgf ▸ ContinuousMap.Homotopy.refl _⟩ }
    have hq_eq : qV = TopCat.ofHom eP.toFun := by ext x
    rw [hq_eq]
    exact inferInstanceAs (IsIso (integralHomologyHomotopyIso eP 0).hom)
  have hqU_inj : Function.Injective ((integralSingularHomology 0).map qU).hom :=
    (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((integralSingularHomology 0).map qU))
  have hqV_inj : Function.Injective ((integralSingularHomology 0).map qV).hom :=
    (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((integralSingularHomology 0).map qV))
  let X2 := integralSingularChains.obj (TopCat.of ↥U) ⊞ integralSingularChains.obj (TopCat.of ↥V)
  have hker_eq : LinearMap.ker f0.hom = LinearMap.ker ((integralSingularHomology 0).map qUV).hom := by
    ext z
    simp only [LinearMap.mem_ker]
    constructor
    · intro hz
      have hiUz : ((integralSingularHomology 0).map iU).hom z = 0 := by
        have h1 := ConcreteCategory.congr_hom hfst z
        change ModuleCat.Hom.hom (HomologicalComplex.homologyMap (biprod.fst : X2 ⟶ _) 0) (f0.hom z) =
          ((integralSingularHomology 0).map iU).hom z at h1
        rw [hz] at h1
        erw [map_zero] at h1
        exact h1.symm
      have hcomp : (integralSingularHomology 0).map iU ≫ (integralSingularHomology 0).map qU =
          (integralSingularHomology 0).map qUV := by
        rw [← Functor.map_comp]; rfl
      have h2 := ConcreteCategory.congr_hom hcomp z
      change ((integralSingularHomology 0).map qU).hom (((integralSingularHomology 0).map iU).hom z) =
        ((integralSingularHomology 0).map qUV).hom z at h2
      exact h2.symm.trans (by rw [hiUz, map_zero])
    · intro hz
      have hiUz : ((integralSingularHomology 0).map iU).hom z = 0 := by
        apply hqU_inj
        rw [map_zero]
        have hcomp : (integralSingularHomology 0).map iU ≫ (integralSingularHomology 0).map qU =
            (integralSingularHomology 0).map qUV := by
          rw [← Functor.map_comp]; rfl
        have h2 := ConcreteCategory.congr_hom hcomp z
        change ((integralSingularHomology 0).map qU).hom (((integralSingularHomology 0).map iU).hom z) =
          ((integralSingularHomology 0).map qUV).hom z at h2
        exact h2.trans hz
      have hiVz : ((integralSingularHomology 0).map iV).hom z = 0 := by
        apply hqV_inj
        rw [map_zero]
        have hcomp : (integralSingularHomology 0).map iV ≫ (integralSingularHomology 0).map qV =
            (integralSingularHomology 0).map qUV := by
          rw [← Functor.map_comp]; rfl
        have h2 := ConcreteCategory.congr_hom hcomp z
        change ((integralSingularHomology 0).map qV).hom (((integralSingularHomology 0).map iV).hom z) =
          ((integralSingularHomology 0).map qUV).hom z at h2
        exact h2.trans hz
      let F := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 0
      have htot : F.map (biprod.fst : X2 ⟶ _) ≫ F.map biprod.inl +
          F.map (biprod.snd : X2 ⟶ _) ≫ F.map biprod.inr = 𝟙 (F.obj X2) := by
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      have hdecomp := ConcreteCategory.congr_hom htot (f0.hom z)
      have hf1 : (F.map (biprod.fst : X2 ⟶ _)).hom (f0.hom z) = 0 := by
        have h1 := ConcreteCategory.congr_hom hfst z
        exact h1.trans hiUz
      have hf2 : (F.map (biprod.snd : X2 ⟶ _)).hom (f0.hom z) = 0 := by
        have h1 := ConcreteCategory.congr_hom hsnd z
        change (F.map (biprod.snd : X2 ⟶ _)).hom (f0.hom z) = -(((integralSingularHomology 0).map iV).hom z) at h1
        rw [h1, hiVz, neg_zero]
        rfl
      change (F.map biprod.inl).hom ((F.map (biprod.fst : X2 ⟶ _)).hom (f0.hom z)) +
          (F.map biprod.inr).hom ((F.map (biprod.snd : X2 ⟶ _)).hom (f0.hom z)) = f0.hom z at hdecomp
      rw [hf1, hf2, map_zero, map_zero] at hdecomp
      exact hdecomp.symm.trans (zero_add (0 : F.obj X2))
  -- Identify H0(U ∩ V) ≅ ℤ × ℤ and H0(PUnit) ≅ ℤ
  let eUV_bool : ↥(U ∩ V) ≃ₕ Bool :=
    (bdInterHomotopyEquiv 0).trans bdSimplex0_homeo_bool.toHomotopyEquiv
  let eUV_int2 : (integralSingularHomology 0).obj (TopCat.of ↥(U ∩ V)) ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
    integralHomologyHomotopyIso eUV_bool 0 ≪≫
      singularHomologyFunctorZeroOfTotallyDisconnectedSpace
        (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Bool) ≪≫
      coprod_bool_iso_int2
  let ePUnit : (integralSingularHomology 0).obj (TopCat.of PUnit) ≅ ModuleCat.of ℤ ℤ :=
    singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) ≪≫
    coprod_punit_iso_int
  let φ : ModuleCat.of ℤ (ℤ × ℤ) ⟶ ModuleCat.of ℤ ℤ :=
    eUV_int2.inv ≫ (integralSingularHomology 0).map qUV ≫ ePUnit.hom
  let pt : ↥(U ∩ V) := eUV_bool.invFun true
  let sUV : TopCat.of PUnit ⟶ TopCat.of ↥(U ∩ V) := TopCat.ofHom (ContinuousMap.const PUnit pt)
  let ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
    ePUnit.inv ≫ (integralSingularHomology 0).map sUV ≫ eUV_int2.hom
  have hψφ : ψ ≫ φ = 𝟙 (ModuleCat.of ℤ ℤ) := by
    have hsq : sUV ≫ qUV = 𝟙 (TopCat.of PUnit) := rfl
    calc ψ ≫ φ
        = ePUnit.inv ≫ ((integralSingularHomology 0).map sUV ≫ (eUV_int2.hom ≫ eUV_int2.inv) ≫
            (integralSingularHomology 0).map qUV) ≫ ePUnit.hom := by
            simp only [ψ, φ, Category.assoc]
      _ = ePUnit.inv ≫ ((integralSingularHomology 0).map sUV ≫
            (integralSingularHomology 0).map qUV) ≫ ePUnit.hom := by
            rw [Iso.hom_inv_id, Category.id_comp]
      _ = ePUnit.inv ≫ (integralSingularHomology 0).map (sUV ≫ qUV) ≫ ePUnit.hom := by
            rw [← Functor.map_comp]
      _ = ePUnit.inv ≫ 𝟙 _ ≫ ePUnit.hom := by rw [hsq, (integralSingularHomology 0).map_id]
      _ = 𝟙 (ModuleCat.of ℤ ℤ) := by simp
  have hfg1 : φ.hom (ψ.hom (1 : ℤ)) = 1 := by
    have hc := ConcreteCategory.congr_hom hψφ (1 : ℤ)
    simpa [ModuleCat.comp_apply, ModuleCat.id_apply] using hc
  let eKerPhi : ↥(LinearMap.ker φ.hom) ≃ₗ[ℤ] ℤ := ker_split_surj_int2 φ.hom ψ.hom hfg1
  have hδ_mem_phi : ∀ x : (smallSingularChains U V).homology 1,
      eUV_int2.hom.hom (δ.hom x) ∈ LinearMap.ker φ.hom := by
    intro x
    have hmem_q : δ.hom x ∈ LinearMap.ker ((integralSingularHomology 0).map qUV).hom := by
      rw [← hker_eq, ← hrange_eq_ker]
      exact ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    have hcomp : eUV_int2.hom ≫ φ = (integralSingularHomology 0).map qUV ≫ ePUnit.hom := by
      simp [φ]
    have hc := ConcreteCategory.congr_hom hcomp (δ.hom x)
    change φ.hom (eUV_int2.hom.hom (δ.hom x)) =
      ePUnit.hom.hom (((integralSingularHomology 0).map qUV).hom (δ.hom x)) at hc
    rw [hc, LinearMap.mem_ker.mp hmem_q, map_zero]
  let w0 := eUV_int2.inv.hom (eKerPhi.symm (1 : ℤ)).1
  have hw0_mem : w0 ∈ LinearMap.range δ.hom := by
    rw [hrange_eq_ker, hker_eq, LinearMap.mem_ker]
    have hcomp : φ ≫ ePUnit.inv = eUV_int2.inv ≫ (integralSingularHomology 0).map qUV := by
      simp [φ, Category.assoc]
    have hc := ConcreteCategory.congr_hom hcomp (eKerPhi.symm (1 : ℤ)).1
    change ePUnit.inv.hom (φ.hom (eKerPhi.symm (1 : ℤ)).1) =
      ((integralSingularHomology 0).map qUV).hom w0 at hc
    rw [← hc, LinearMap.mem_ker.mp (eKerPhi.symm (1 : ℤ)).2, map_zero]
  obtain ⟨x0, hx0⟩ := hw0_mem
  let toF : (smallSingularChains U V).homology 1 →+ ℤ :=
    { toFun := fun x => eKerPhi ⟨eUV_int2.hom.hom (δ.hom x), hδ_mem_phi x⟩
      map_zero' := by
        have h0 : (⟨eUV_int2.hom.hom (δ.hom 0), hδ_mem_phi 0⟩ : ↥(LinearMap.ker φ.hom)) = 0 := by
          apply Subtype.ext; simp
        rw [h0, map_zero]
      map_add' := fun x y => by
        have ha : (⟨eUV_int2.hom.hom (δ.hom (x + y)), hδ_mem_phi (x + y)⟩ : ↥(LinearMap.ker φ.hom)) =
            ⟨eUV_int2.hom.hom (δ.hom x), hδ_mem_phi x⟩ +
            ⟨eUV_int2.hom.hom (δ.hom y), hδ_mem_phi y⟩ := by
          apply Subtype.ext; simp
        rw [ha, map_add] }
  have htoF_x0 : toF x0 = 1 := by
    dsimp only [toF, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have heq : (⟨eUV_int2.hom.hom (δ.hom x0), hδ_mem_phi x0⟩ : ↥(LinearMap.ker φ.hom)) =
        eKerPhi.symm (1 : ℤ) := by
      apply Subtype.ext
      change eUV_int2.hom.hom (δ.hom x0) = (eKerPhi.symm (1 : ℤ)).1
      rw [hx0]
      exact ConcreteCategory.congr_hom eUV_int2.inv_hom_id (eKerPhi.symm (1 : ℤ)).1
    rw [heq, eKerPhi.apply_symm_apply]
  let invF : ℤ →+ (smallSingularChains U V).homology 1 :=
    { toFun := fun t => t • x0
      map_zero' := zero_zsmul x0
      map_add' := fun a b => add_zsmul x0 a b }
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    have h1 : (⟨eUV_int2.hom.hom (δ.hom a), hδ_mem_phi a⟩ : ↥(LinearMap.ker φ.hom)) =
        ⟨eUV_int2.hom.hom (δ.hom b), hδ_mem_phi b⟩ := eKerPhi.injective hab
    have h2 : eUV_int2.hom.hom (δ.hom a) = eUV_int2.hom.hom (δ.hom b) := congrArg Subtype.val h1
    have h3 : δ.hom a = δ.hom b := by
      have ha := ConcreteCategory.congr_hom eUV_int2.hom_inv_id (δ.hom a)
      have hb := ConcreteCategory.congr_hom eUV_int2.hom_inv_id (δ.hom b)
      change eUV_int2.inv.hom (eUV_int2.hom.hom (δ.hom a)) = δ.hom a at ha
      change eUV_int2.inv.hom (eUV_int2.hom.hom (δ.hom b)) = δ.hom b at hb
      rw [← ha, ← hb, h2]
    exact hinjδ h3
  have hright : ∀ t : ℤ, toF (invF t) = t := fun t => by
    change toF (t • x0) = t
    rw [map_zsmul, htoF_x0, zsmul_eq_mul, mul_one, Int.cast_id]
  have hleft : ∀ x : (smallSingularChains U V).homology 1, invF (toF x) = x := fun x => by
    apply htoF_inj
    exact hright (toF x)
  let eAdd : (smallSingularChains U V).homology 1 ≃+ ℤ :=
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_add' := toF.map_add }
  exact ⟨eSmall ≪≫ eAdd.toIntLinearEquiv.toModuleIso⟩

private lemma bdSimplex_homology_diag :
    ∀ n : ℕ, 1 ≤ n →
      Nonempty ((integralSingularHomology n).obj (TopCat.of ↥(bdSimplex n)) ≅ ModuleCat.of ℤ ℤ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => exact bdSimplex_homology_one
    | succ m =>
      obtain ⟨eIH⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      have : ContractibleSpace ↥(bdU (m + 1)) := contractible_bdU (m + 1)
      have : ContractibleSpace ↥(bdV (m + 1)) := contractible_bdV (m + 1)
      let eMV := openCoverMayerVietorisBoundaryIso (bdU (m + 1)) (bdV (m + 1))
        (isOpen_bdU (m + 1)) (isOpen_bdV (m + 1)) (bdU_union_bdV (m + 1))
        (m + 1) (Nat.succ_ne_zero m)
      let eInter := integralHomologyHomotopyIso (bdInterHomotopyEquiv (m + 1)) (m + 1)
      exact ⟨eMV ≪≫ eInter ≪≫ eIH⟩

private def optionBdSimplex (n : ℕ) : Set (Option (Fin (n + 1)) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Option (Fin (n + 1))) ∧ ∃ a, x a = 0}

private noncomputable def optionBdSimplex_homeo (n : ℕ) :
    ↥(optionBdSimplex n) ≃ₜ ↥(bdSimplex n) := by
  let e : Option (Fin (n + 1)) ≃ Fin (n + 2) :=
    { toFun := Option.elim' 0 Fin.succ
      invFun := Fin.cases none some
      left_inv := fun a => by cases a <;> rfl
      right_inv := fun i => by cases i using Fin.cases <;> rfl }
  refine
    { toFun := fun x => ⟨fun i => x.1 (e.symm i), ⟨⟨fun i => x.2.1.1 (e.symm i), ?_⟩, ?_⟩⟩
      invFun := fun y => ⟨fun a => y.1 (e a), ⟨⟨fun a => y.2.1.1 (e a), ?_⟩, ?_⟩⟩
      left_inv := fun x => by apply Subtype.ext; funext a; simp
      right_inv := fun y => by apply Subtype.ext; funext i; simp
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun i => (continuous_apply (e.symm i)).comp
          (continuous_subtype_val : Continuous fun x : ↥(optionBdSimplex n) => x.1)) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun a => (continuous_apply (e a)).comp
          (continuous_subtype_val : Continuous fun y : ↥(bdSimplex n) => y.1)) _ }
  · rw [Equiv.sum_comp e.symm x.1]; exact x.2.1.2
  · obtain ⟨a, ha⟩ := x.2.2
    exact ⟨e a, by simpa using ha⟩
  · rw [Equiv.sum_comp e y.1]; exact y.2.1.2
  · obtain ⟨i, hi⟩ := y.2.2
    exact ⟨e.symm i, by simpa using hi⟩

end SphereBoundaryHomology


section CellularBoundaryBijectivity

open CategoryTheory Limits HomologicalComplex AlgebraicTopology ContinuousMap Finset Sum Function

private lemma openCover_homology_add_bijective {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) (hn : 1 ≤ n)
    (h0 : IsZero ((integralSingularHomology n).obj (TopCat.of ↥(U ∩ V))))
    (h1 : IsZero ((integralSingularHomology (n - 1)).obj (TopCat.of ↥(U ∩ V)))) :
    Function.Bijective (fun p : ((integralSingularHomology n).obj (TopCat.of ↥U)) ×
        ((integralSingularHomology n).obj (TopCat.of ↥V)) =>
      (integralSingularHomology n).map (subspaceInclusion U) p.1 +
      (integralSingularHomology n).map (subspaceInclusion V) p.2) := by
  let S := smallMayerVietorisSequence U V
  have hSE : S.ShortExact := smallMayerVietorisSequence_shortExact U V
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  let g_n := HomologicalComplex.homologyMap S.g n
  let f_n := HomologicalComplex.homologyMap S.f n
  have hfn_zero : f_n = 0 := h0.eq_of_src _ _
  have hgn_inj : Function.Injective g_n.hom := by
    have hex2 : (S.map F).Exact := hSE.homology_exact₂ n
    have hker : LinearMap.ker g_n.hom = LinearMap.range f_n.hom :=
      hex2.moduleCat_range_eq_ker.symm
    intro a b hab
    have hsub : g_n.hom (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hmem : a - b ∈ LinearMap.ker g_n.hom := hsub
    rw [hker, hfn_zero] at hmem
    obtain ⟨x, hx⟩ := hmem
    have h0x : a - b = 0 := by
      have : (0 : (S.X₁.homology n ⟶ S.X₂.homology n)).hom x = a - b := hx
      simpa using this.symm
    exact sub_eq_zero.mp h0x
  have hgn_surj : Function.Surjective g_n.hom := by
    have hnm : n - 1 + 1 = n := Nat.sub_add_cancel hn
    let δ := hSE.δ n (n - 1) hnm
    have hδ_zero : δ = 0 := h1.eq_of_tgt _ _
    have hex3 : (ShortComplex.mk g_n δ (hSE.comp_δ n (n - 1) hnm)).Exact :=
      hSE.homology_exact₃ n (n - 1) hnm
    intro y
    have hy : δ y = 0 := by rw [hδ_zero]; rfl
    exact (ShortComplex.moduleCat_exact_iff _).mp hex3 y hy
  have hgn_bij : Function.Bijective g_n.hom := ⟨hgn_inj, hgn_surj⟩
  let eSmall : (smallSingularChains U V).homology n ≅ (integralSingularHomology n).obj (TopCat.of X) :=
    openCoverSmallHomologyIso U V hU hV hUV n
  have heSmall_bij : Function.Bijective eSmall.hom.hom := by
    refine ⟨fun a b hab => ?_, fun y => ⟨eSmall.inv.hom y, ConcreteCategory.congr_hom eSmall.inv_hom_id y⟩⟩
    have ha := ConcreteCategory.congr_hom eSmall.hom_inv_id a
    have hb := ConcreteCategory.congr_hom eSmall.hom_inv_id b
    change eSmall.inv.hom (eSmall.hom.hom a) = a at ha
    change eSmall.inv.hom (eSmall.hom.hom b) = b at hb
    rw [← ha, ← hb, hab]
  let X2 := integralSingularChains.obj (TopCat.of ↥U) ⊞ integralSingularChains.obj (TopCat.of ↥V)
  let bMap : ((integralSingularHomology n).obj (TopCat.of ↥U)) ×
      ((integralSingularHomology n).obj (TopCat.of ↥V)) → F.obj X2 :=
    fun p => (F.map (biprod.inl : _ ⟶ X2)).hom p.1 + (F.map (biprod.inr : _ ⟶ X2)).hom p.2
  have hbMap_bij : Function.Bijective bMap := by
    let bInv : F.obj X2 → ((integralSingularHomology n).obj (TopCat.of ↥U)) ×
        ((integralSingularHomology n).obj (TopCat.of ↥V)) :=
      fun z => ((F.map (biprod.fst : X2 ⟶ _)).hom z, (F.map (biprod.snd : X2 ⟶ _)).hom z)
    refine Function.bijective_iff_has_inverse.mpr ⟨bInv, fun p => ?_, fun z => ?_⟩
    · ext
      · dsimp only [bInv, bMap]
        rw [map_add]
        have h1' : F.map (biprod.inl : _ ⟶ X2) ≫ F.map (biprod.fst : X2 ⟶ _) = 𝟙 _ := by
          rw [← F.map_comp, biprod.inl_fst, F.map_id]
        have h2' : F.map (biprod.inr : _ ⟶ X2) ≫ F.map (biprod.fst : X2 ⟶ _) = 0 := by
          rw [← F.map_comp, biprod.inr_fst, F.map_zero]
        have c1 := ConcreteCategory.congr_hom h1' p.1
        have c2 := ConcreteCategory.congr_hom h2' p.2
        change (F.map (biprod.fst : X2 ⟶ _)).hom ((F.map (biprod.inl : _ ⟶ X2)).hom p.1) = p.1 at c1
        change (F.map (biprod.fst : X2 ⟶ _)).hom ((F.map (biprod.inr : _ ⟶ X2)).hom p.2) = 0 at c2
        rw [c1, c2]
        exact add_zero p.1
      · dsimp only [bInv, bMap]
        rw [map_add]
        have h1' : F.map (biprod.inl : _ ⟶ X2) ≫ F.map (biprod.snd : X2 ⟶ _) = 0 := by
          rw [← F.map_comp, biprod.inl_snd, F.map_zero]
        have h2' : F.map (biprod.inr : _ ⟶ X2) ≫ F.map (biprod.snd : X2 ⟶ _) = 𝟙 _ := by
          rw [← F.map_comp, biprod.inr_snd, F.map_id]
        have c1 := ConcreteCategory.congr_hom h1' p.1
        have c2 := ConcreteCategory.congr_hom h2' p.2
        change (F.map (biprod.snd : X2 ⟶ _)).hom ((F.map (biprod.inl : _ ⟶ X2)).hom p.1) = 0 at c1
        change (F.map (biprod.snd : X2 ⟶ _)).hom ((F.map (biprod.inr : _ ⟶ X2)).hom p.2) = p.2 at c2
        rw [c1, c2]
        exact zero_add p.2
    · dsimp only [bInv, bMap]
      have htot : F.map (biprod.fst : X2 ⟶ _) ≫ F.map (biprod.inl : _ ⟶ X2) +
          F.map (biprod.snd : X2 ⟶ _) ≫ F.map (biprod.inr : _ ⟶ X2) = 𝟙 (F.obj X2) := by
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      exact ConcreteCategory.congr_hom htot z
  have hcomp_eq : (fun p : ((integralSingularHomology n).obj (TopCat.of ↥U)) ×
        ((integralSingularHomology n).obj (TopCat.of ↥V)) =>
      (integralSingularHomology n).map (subspaceInclusion U) p.1 +
      (integralSingularHomology n).map (subspaceInclusion V) p.2) =
      eSmall.hom.hom ∘ g_n.hom ∘ bMap := by
    funext p
    have hL : F.map (biprod.inl : _ ⟶ X2) ≫ g_n ≫ eSmall.hom =
        (integralSingularHomology n).map (subspaceInclusion U) := by
      have h2' : ((biprod.inl : _ ⟶ X2) ≫ S.g) ≫ (smallSingularChainInclusion U V : S.X₃ ⟶ _) =
          integralSingularChains.map (subspaceInclusion U) := by
        erw [biprod.inl_desc]
        exact singularChainsIntoSmallLeft_inclusion U V
      change HomologicalComplex.homologyMap (biprod.inl : _ ⟶ X2) n ≫
          HomologicalComplex.homologyMap S.g n ≫
          HomologicalComplex.homologyMap (smallSingularChainInclusion U V : S.X₃ ⟶ _) n =
        HomologicalComplex.homologyMap (integralSingularChains.map (subspaceInclusion U)) n
      erw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      exact congrArg (fun φ => HomologicalComplex.homologyMap φ n) (by erw [← Category.assoc]; exact h2')
    have hR : F.map (biprod.inr : _ ⟶ X2) ≫ g_n ≫ eSmall.hom =
        (integralSingularHomology n).map (subspaceInclusion V) := by
      have h2' : ((biprod.inr : _ ⟶ X2) ≫ S.g) ≫ (smallSingularChainInclusion U V : S.X₃ ⟶ _) =
          integralSingularChains.map (subspaceInclusion V) := by
        erw [biprod.inr_desc]
        exact singularChainsIntoSmallRight_inclusion U V
      change HomologicalComplex.homologyMap (biprod.inr : _ ⟶ X2) n ≫
          HomologicalComplex.homologyMap S.g n ≫
          HomologicalComplex.homologyMap (smallSingularChainInclusion U V : S.X₃ ⟶ _) n =
        HomologicalComplex.homologyMap (integralSingularChains.map (subspaceInclusion V)) n
      erw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      exact congrArg (fun φ => HomologicalComplex.homologyMap φ n) (by erw [← Category.assoc]; exact h2')
    have cL : eSmall.hom.hom (g_n.hom ((F.map (biprod.inl : _ ⟶ X2)).hom p.1)) =
        ((integralSingularHomology n).map (subspaceInclusion U)).hom p.1 :=
      ConcreteCategory.congr_hom hL p.1
    have cR : eSmall.hom.hom (g_n.hom ((F.map (biprod.inr : _ ⟶ X2)).hom p.2)) =
        ((integralSingularHomology n).map (subspaceInclusion V)).hom p.2 :=
      ConcreteCategory.congr_hom hR p.2
    let a1 : F.obj X2 := (F.map (biprod.inl : _ ⟶ X2)).hom p.1
    let a2 : F.obj X2 := (F.map (biprod.inr : _ ⟶ X2)).hom p.2
    have hadd1 : g_n.hom (a1 + a2) = g_n.hom a1 + g_n.hom a2 := map_add g_n.hom a1 a2
    have hadd2 : eSmall.hom.hom (g_n.hom a1 + g_n.hom a2) =
        eSmall.hom.hom (g_n.hom a1) + eSmall.hom.hom (g_n.hom a2) :=
      map_add eSmall.hom.hom (g_n.hom a1) (g_n.hom a2)
    change ((integralSingularHomology n).map (subspaceInclusion U)).hom p.1 +
        ((integralSingularHomology n).map (subspaceInclusion V)).hom p.2 =
      eSmall.hom.hom (g_n.hom (a1 + a2))
    rw [hadd1, hadd2, cL, cR]
  rw [hcomp_eq]
  exact heSmall_bij.comp (hgn_bij.comp hbMap_bij)

private lemma openCover_homology_inclLeft_bijective {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hX_succ : IsZero ((integralSingularHomology (n + 1)).obj (TopCat.of X)))
    (hX_n : IsZero ((integralSingularHomology n).obj (TopCat.of X)))
    (hV_n : IsZero ((integralSingularHomology n).obj (TopCat.of ↥V))) :
    Function.Bijective ((integralSingularHomology n).map
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) := by
  let S := smallMayerVietorisSequence U V
  have hSE : S.ShortExact := smallMayerVietorisSequence_shortExact U V
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  let f_n := HomologicalComplex.homologyMap S.f n
  let g_n := HomologicalComplex.homologyMap S.g n
  have hSmall_succ : IsZero ((smallSingularChains U V).homology (n + 1)) :=
    hX_succ.of_iso (openCoverSmallHomologyIso U V hU hV hUV (n + 1))
  have hSmall_n : IsZero ((smallSingularChains U V).homology n) :=
    hX_n.of_iso (openCoverSmallHomologyIso U V hU hV hUV n)
  have hfn_inj : Function.Injective f_n.hom := by
    let δ := hSE.δ (n + 1) n rfl
    have hδ_zero : δ = 0 := hSmall_succ.eq_of_src _ _
    have hex1 : (ShortComplex.mk δ f_n (hSE.δ_comp (n + 1) n rfl)).Exact :=
      hSE.homology_exact₁ (n + 1) n rfl
    have hker : LinearMap.ker f_n.hom = LinearMap.range δ.hom := hex1.moduleCat_range_eq_ker.symm
    intro a b hab
    have hmem : a - b ∈ LinearMap.ker f_n.hom := by rw [LinearMap.mem_ker, map_sub, hab, sub_self]
    rw [hker, hδ_zero] at hmem
    obtain ⟨x, hx⟩ := hmem
    have h0x : a - b = 0 := by
      have : (0 : (S.X₃.homology (n + 1) ⟶ S.X₁.homology n)).hom x = a - b := hx
      simpa using this.symm
    exact sub_eq_zero.mp h0x
  have hfn_surj : Function.Surjective f_n.hom := by
    have hgn_zero : g_n = 0 := hSmall_n.eq_of_tgt _ _
    have hex2 : (S.map F).Exact := hSE.homology_exact₂ n
    intro y
    have hy : g_n y = 0 := by rw [hgn_zero]; rfl
    exact (ShortComplex.moduleCat_exact_iff _).mp hex2 y hy
  have hfn_bij : Function.Bijective f_n.hom := ⟨hfn_inj, hfn_surj⟩
  let X2 := integralSingularChains.obj (TopCat.of ↥U) ⊞ integralSingularChains.obj (TopCat.of ↥V)
  have hfst_bij : Function.Bijective (F.map (biprod.fst : X2 ⟶ _)).hom := by
    have hsnd_zero : F.map (biprod.snd : X2 ⟶ _) = 0 := hV_n.eq_of_tgt _ _
    have h1 : F.map (biprod.fst : X2 ⟶ _) ≫ F.map (biprod.inl : _ ⟶ X2) = 𝟙 (F.obj X2) := by
      have htot : F.map (biprod.fst : X2 ⟶ _) ≫ F.map (biprod.inl : _ ⟶ X2) +
          F.map (biprod.snd : X2 ⟶ _) ≫ F.map (biprod.inr : _ ⟶ X2) = 𝟙 (F.obj X2) := by
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      rw [hsnd_zero, Limits.zero_comp, add_zero] at htot
      exact htot
    have h2 : F.map (biprod.inl : _ ⟶ X2) ≫ F.map (biprod.fst : X2 ⟶ _) = 𝟙 _ := by
      rw [← F.map_comp, biprod.inl_fst, F.map_id]
    refine Function.bijective_iff_has_inverse.mpr ⟨(F.map (biprod.inl : _ ⟶ X2)).hom, fun z => ?_, fun y => ?_⟩
    · exact ConcreteCategory.congr_hom h1 z
    · exact ConcreteCategory.congr_hom h2 y
  have hcomp : f_n ≫ F.map (biprod.fst : X2 ⟶ _) =
      (integralSingularHomology n).map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) := by
    erw [← HomologicalComplex.homologyMap_comp]
    congr 1
    exact biprod.lift_fst _ _
  have hfun : ⇑((integralSingularHomology n).map
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) =
      ⇑(F.map (biprod.fst : X2 ⟶ _)).hom ∘ ⇑f_n.hom := by
    funext z
    exact (ConcreteCategory.congr_hom hcomp z).symm
  rw [hfun]
  exact hfst_bij.comp hfn_bij

private lemma integralSingularHomology_isZero_of_isEmpty {Y : Type} [TopologicalSpace Y] [IsEmpty Y]
    (k : ℕ) : IsZero ((integralSingularHomology k).obj (TopCat.of Y)) := by
  cases k with
  | zero =>
    haveI : TotallyDisconnectedSpace (TopCat.of Y) := inferInstance
    let e0 := singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Y)
    have hz0 : IsZero (∐ fun _ : TopCat.of Y => ModuleCat.of ℤ ℤ) := by
      rw [IsZero.iff_id_eq_zero]
      exact Sigma.hom_ext _ _ (fun a => isEmptyElim a)
    exact hz0.of_iso e0
  | succ m =>
    haveI : TotallyDisconnectedSpace (TopCat.of Y) := inferInstance
    exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat ℤ) (m + 1) (ModuleCat.of ℤ ℤ) (TopCat.of Y) (Nat.succ_ne_zero m)

private lemma isOpen_eqRec_preimage {α : Type} {P : α → Type} [∀ a, TopologicalSpace (P a)]
    {a b : α} (h : a = b) (s : Set (P a)) (hs : IsOpen s) :
    IsOpen ((fun y : P b => (h.symm ▸ y : P a)) ⁻¹' s) := by
  subst h
  simpa using hs

private def sigmaMkMap {ι : Type} (Y : ι → Type) [∀ j, TopologicalSpace (Y j)] (j : ι) :
    C(Y j, Σ j', Y j') :=
  ⟨Sigma.mk j, continuous_sigmaMk⟩

private lemma sigma_homology_bijective :
    ∀ (r : ℕ) (Y : Fin r → Type) [∀ j, TopologicalSpace (Y j)] (n : ℕ), 1 ≤ n →
      Function.Bijective (fun v : (∀ j : Fin r, (integralSingularHomology n).obj (TopCat.of (Y j))) =>
        ∑ j : Fin r, (integralSingularHomology n).map
          (TopCat.ofHom (⟨Sigma.mk j, continuous_sigmaMk⟩ : C(Y j, Σ j, Y j))) (v j)) := by
  intro r
  induction r with
  | zero =>
    intro Y _ n _
    haveI : IsEmpty (Σ j : Fin 0, Y j) := ⟨fun p => Fin.elim0 p.1⟩
    have hz := integralSingularHomology_isZero_of_isEmpty (Y := Σ j : Fin 0, Y j) n
    haveI : Subsingleton ((integralSingularHomology n).obj (TopCat.of (Σ j : Fin 0, Y j))) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    haveI : Subsingleton (∀ j : Fin 0, (integralSingularHomology n).obj (TopCat.of (Y j))) :=
      ⟨fun _ _ => funext fun j => Fin.elim0 j⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨fun j => Fin.elim0 j, Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    intro Y _ n hn
    let X := Σ j : Fin (k + 1), Y j
    let U : Set X := {p | p.1 ≠ Fin.last k}
    let V : Set X := {p | p.1 = Fin.last k}
    have hU : IsOpen U := by
      rw [isOpen_sigma_iff]
      intro j
      by_cases hj : j = Fin.last k
      · have : (Sigma.mk j) ⁻¹' U = ∅ := by ext y; change (j ≠ Fin.last k) ↔ False; simp [hj]
        rw [this]; exact isOpen_empty
      · have : (Sigma.mk j) ⁻¹' U = Set.univ := by ext y; change (j ≠ Fin.last k) ↔ True; simp [hj]
        rw [this]; exact isOpen_univ
    have hV : IsOpen V := by
      rw [isOpen_sigma_iff]
      intro j
      by_cases hj : j = Fin.last k
      · have : (Sigma.mk j) ⁻¹' V = Set.univ := by ext y; change (j = Fin.last k) ↔ True; simp [hj]
        rw [this]; exact isOpen_univ
      · have : (Sigma.mk j) ⁻¹' V = ∅ := by ext y; change (j = Fin.last k) ↔ False; simp [hj]
        rw [this]; exact isOpen_empty
    have hUV : U ∪ V = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_ofPred_eq]; tauto
    have : IsEmpty ↥(U ∩ V) := ⟨fun ⟨p, hne, heq⟩ => hne heq⟩
    have hAdd := openCover_homology_add_bijective U V hU hV hUV n hn
      (integralSingularHomology_isZero_of_isEmpty n)
      (integralSingularHomology_isZero_of_isEmpty (n - 1))
    let eU : (Σ j : Fin k, Y j.castSucc) ≃ₜ ↥U :=
      { toFun := fun p => ⟨⟨p.1.castSucc, p.2⟩, Fin.castSucc_ne_last p.1⟩
        invFun := fun p => ⟨p.1.1.castPred p.2, by
          have heq : (p.1.1.castPred p.2).castSucc = p.1.1 := Fin.castSucc_castPred p.1.1 p.2
          exact heq.symm ▸ p.1.2⟩
        left_inv := fun ⟨j, y⟩ => by
          have hj : j.castSucc.castPred (Fin.castSucc_ne_last j) = j := Fin.castPred_castSucc
          refine Sigma.ext hj ?_
          dsimp only
          have h1 : (j.castSucc.castPred (Fin.castSucc_ne_last j)).castSucc = j.castSucc :=
            Fin.castSucc_castPred _ _
          cases h1
          rfl
        right_inv := fun ⟨⟨j, y⟩, hj⟩ => by
          apply Subtype.ext
          have h1 : (j.castPred hj).castSucc = j := Fin.castSucc_castPred j hj
          refine Sigma.ext h1 ?_
          dsimp only
          cases h1
          rfl
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          rw [continuous_sigma_iff]
          intro j
          exact continuous_sigmaMk
        continuous_invFun := by
          rw [continuous_iff_continuousAt]
          intro ⟨⟨j, y⟩, hj⟩
          let j0 : Fin k := j.castPred hj
          have hj_eq : j0.castSucc = j := Fin.castSucc_castPred j hj
          have hopen_X : IsOpen (Set.ofPred fun p : X => p.1 = j) := by
            rw [isOpen_sigma_iff]
            intro j'
            by_cases hjj' : j' = j
            · have : (Sigma.mk j') ⁻¹' Set.ofPred (fun p : X => p.1 = j) = Set.univ := by
                ext y; change j' = j ↔ True; simp [hjj']
              rw [this]; exact isOpen_univ
            · have : (Sigma.mk j') ⁻¹' Set.ofPred (fun p : X => p.1 = j) = ∅ := by
                ext y; change j' = j ↔ False; simp [hjj']
              rw [this]; exact isOpen_empty
          have hopen : IsOpen (Set.ofPred fun p : ↥U => p.1.1 = j) :=
            hopen_X.preimage continuous_subtype_val
          have hmem : (⟨⟨j, y⟩, hj⟩ : ↥U) ∈ Set.ofPred (fun p : ↥U => p.1.1 = j) := rfl
          refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hmem)
          have hfiber : Continuous fun z : ↥(Set.ofPred fun p : ↥U => p.1.1 = j) =>
              (⟨z.1.1.1.castPred z.1.2, (Fin.castSucc_castPred z.1.1.1 z.1.2).symm ▸ z.1.1.2⟩ :
                Σ j : Fin k, Y j.castSucc) := by
            have heq_fun : (fun z : ↥(Set.ofPred fun p : ↥U => p.1.1 = j) =>
                (⟨z.1.1.1.castPred z.1.2, (Fin.castSucc_castPred z.1.1.1 z.1.2).symm ▸ z.1.1.2⟩ :
                  Σ j : Fin k, Y j.castSucc)) =
                (Sigma.mk j0) ∘ (fun z : ↥(Set.ofPred fun p : ↥U => p.1.1 = j) =>
                  (hj_eq.symm ▸ (z.2 ▸ z.1.1.2 : Y j) : Y j0.castSucc)) := by
              funext ⟨⟨⟨j', y'⟩, hj'⟩, hjj'⟩
              dsimp only [Set.mem_ofPred_eq] at hjj'
              subst hjj'
              rfl
            rw [heq_fun]
            refine continuous_sigmaMk.comp ?_
            rw [continuous_def]
            intro s hs
            have hpre : (fun z : ↥(Set.ofPred fun p : ↥U => p.1.1 = j) =>
                (hj_eq.symm ▸ (z.2 ▸ z.1.1.2 : Y j) : Y j0.castSucc)) ⁻¹' s =
                (fun z : ↥(Set.ofPred fun p : ↥U => p.1.1 = j) => z.1.1) ⁻¹'
                  Set.ofPred (fun p : X => ∃ h : p.1 = j, (hj_eq.symm ▸ (h ▸ p.2 : Y j) : Y j0.castSucc) ∈ s) := by
              ext ⟨⟨⟨j', y'⟩, hj'⟩, hjj'⟩
              dsimp only [Set.mem_ofPred_eq] at hjj'
              subst hjj'
              change (hj_eq.symm ▸ y' : Y j0.castSucc) ∈ s ↔
                ∃ h : j' = j', (hj_eq.symm ▸ (h ▸ y' : Y j') : Y j0.castSucc) ∈ s
              simp
            rw [hpre]
            refine IsOpen.preimage (continuous_subtype_val.comp continuous_subtype_val) ?_
            rw [isOpen_sigma_iff]
            intro j'
            by_cases hjj' : j' = j
            · subst hjj'
              have : (Sigma.mk j') ⁻¹' Set.ofPred (fun p : X => ∃ h : p.1 = j',
                  (hj_eq.symm ▸ (h ▸ p.2 : Y j') : Y j0.castSucc) ∈ s) =
                  (fun y : Y j' => (hj_eq.symm ▸ y : Y j0.castSucc)) ⁻¹' s := by
                ext y
                change (∃ h : j' = j', (hj_eq.symm ▸ (h ▸ y : Y j') : Y j0.castSucc) ∈ s) ↔
                  (hj_eq.symm ▸ y : Y j0.castSucc) ∈ s
                simp
              rw [this]
              exact isOpen_eqRec_preimage hj_eq s hs
            · have : (Sigma.mk j') ⁻¹' Set.ofPred (fun p : X => ∃ h : p.1 = j,
                  (hj_eq.symm ▸ (h ▸ p.2 : Y j) : Y j0.castSucc) ∈ s) = ∅ := by
                ext y
                change (∃ h : j' = j, (hj_eq.symm ▸ (h ▸ y : Y j) : Y j0.castSucc) ∈ s) ↔ False
                simp [hjj']
              rw [this]
              exact isOpen_empty
          exact continuousOn_iff_continuous_domRestrict.mpr hfiber }
    let eV : Y (Fin.last k) ≃ₜ ↥V :=
      { toFun := fun y => ⟨⟨Fin.last k, y⟩, rfl⟩
        invFun := fun p => p.2 ▸ p.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨j, y⟩, hj⟩ => by
          dsimp only [V, Set.mem_ofPred_eq] at hj
          subst hj; rfl
        continuous_toFun := Continuous.subtype_mk continuous_sigmaMk _
        continuous_invFun := by
          rw [continuous_def]
          intro s hs
          have hpre : (fun p : ↥V => (p.2 ▸ p.1.2 : Y (Fin.last k))) ⁻¹' s =
              Subtype.val ⁻¹' Set.ofPred (fun p : X => ∃ h : p.1 = Fin.last k, (h ▸ p.2 : Y (Fin.last k)) ∈ s) := by
            ext ⟨⟨j, y⟩, hj⟩
            dsimp only [V, Set.mem_ofPred_eq] at hj
            subst hj
            change y ∈ s ↔ ∃ h : Fin.last k = Fin.last k, (h ▸ y : Y (Fin.last k)) ∈ s
            simp
          rw [hpre]
          refine IsOpen.preimage continuous_subtype_val ?_
          rw [isOpen_sigma_iff]
          intro j'
          by_cases hjj' : j' = Fin.last k
          · subst hjj'
            have : (Sigma.mk (Fin.last k)) ⁻¹' Set.ofPred
                (fun p : X => ∃ h : p.1 = Fin.last k, (h ▸ p.2 : Y (Fin.last k)) ∈ s) = s := by
              ext y
              change (∃ h : Fin.last k = Fin.last k, (h ▸ y : Y (Fin.last k)) ∈ s) ↔ y ∈ s
              simp
            rw [this]; exact hs
          · have : (Sigma.mk j') ⁻¹' Set.ofPred (fun p : X => ∃ h : p.1 = Fin.last k, (h ▸ p.2 : Y (Fin.last k)) ∈ s) = ∅ := by
              ext y
              change (∃ h : j' = Fin.last k, (h ▸ y : Y (Fin.last k)) ∈ s) ↔ False
              simp [hjj']
            rw [this]; exact isOpen_empty }
    let eHU := integralHomologyHomotopyIso eU.toHomotopyEquiv n
    let eHV := integralHomologyHomotopyIso eV.toHomotopyEquiv n
    have hIH := ih (fun j : Fin k => Y j.castSucc) n hn
    let splitEquiv : (∀ j : Fin (k + 1), (integralSingularHomology n).obj (TopCat.of (Y j))) ≃
        (∀ j : Fin k, (integralSingularHomology n).obj (TopCat.of (Y j.castSucc))) ×
        ((integralSingularHomology n).obj (TopCat.of (Y (Fin.last k)))) :=
      { toFun := fun v => (fun j => v j.castSucc, v (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => by
          funext j
          cases j using Fin.lastCases with
          | last => simp
          | cast i => simp
        right_inv := fun ⟨a, b⟩ => by
          ext j
          · simp
          · simp }
    have hpair_bij : Function.Bijective (fun p :
        (∀ j : Fin k, (integralSingularHomology n).obj (TopCat.of (Y j.castSucc))) ×
        ((integralSingularHomology n).obj (TopCat.of (Y (Fin.last k)))) =>
        (eHU.hom (∑ j : Fin k, (integralSingularHomology n).map
          (TopCat.ofHom (sigmaMkMap (fun j' : Fin k => Y j'.castSucc) j)) (p.1 j)),
         eHV.hom p.2)) := by
      have heHU_bij : Function.Bijective eHU.hom.hom :=
        Function.bijective_iff_has_inverse.mpr ⟨eHU.inv.hom,
          fun x => ConcreteCategory.congr_hom eHU.hom_inv_id x,
          fun y => ConcreteCategory.congr_hom eHU.inv_hom_id y⟩
      have heHV_bij : Function.Bijective eHV.hom.hom :=
        Function.bijective_iff_has_inverse.mpr ⟨eHV.inv.hom,
          fun x => ConcreteCategory.congr_hom eHV.hom_inv_id x,
          fun y => ConcreteCategory.congr_hom eHV.inv_hom_id y⟩
      exact (heHU_bij.comp hIH).prodMap heHV_bij
    have hcomp_eq : (fun v : (∀ j : Fin (k + 1), (integralSingularHomology n).obj (TopCat.of (Y j))) =>
        ∑ j : Fin (k + 1), (integralSingularHomology n).map
          (TopCat.ofHom (⟨Sigma.mk j, continuous_sigmaMk⟩ : C(Y j, X))) (v j)) =
        (fun p : ((integralSingularHomology n).obj (TopCat.of ↥U)) ×
            ((integralSingularHomology n).obj (TopCat.of ↥V)) =>
          (integralSingularHomology n).map (subspaceInclusion U) p.1 +
          (integralSingularHomology n).map (subspaceInclusion V) p.2) ∘
        (fun p : (∀ j : Fin k, (integralSingularHomology n).obj (TopCat.of (Y j.castSucc))) ×
            ((integralSingularHomology n).obj (TopCat.of (Y (Fin.last k)))) =>
          (eHU.hom (∑ j : Fin k, (integralSingularHomology n).map
            (TopCat.ofHom (sigmaMkMap (fun j' : Fin k => Y j'.castSucc) j)) (p.1 j)),
           eHV.hom p.2)) ∘ splitEquiv := by
      funext v
      simp only [Function.comp_apply, splitEquiv, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hmap : TopCat.ofHom (sigmaMkMap (fun j' : Fin k => Y j'.castSucc) j) ≫
            TopCat.ofHom eU.toHomotopyEquiv.toFun ≫ subspaceInclusion U =
            TopCat.ofHom (sigmaMkMap Y j.castSucc) := rfl
        have hhom := congrArg (fun f => ((integralSingularHomology n).map f).hom (v j.castSucc)) hmap
        simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hhom
        exact hhom.symm
      · have hmap : TopCat.ofHom eV.toHomotopyEquiv.toFun ≫ subspaceInclusion V =
            TopCat.ofHom (sigmaMkMap Y (Fin.last k)) := rfl
        have hhom := congrArg (fun f => ((integralSingularHomology n).map f).hom (v (Fin.last k))) hmap
        simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hhom
        exact hhom.symm
    rw [hcomp_eq]
    exact hAdd.comp (hpair_bij.comp splitEquiv.bijective)

/-! ### Wedge of n-spheres homology via Mayer-Vietoris -/

private def bdO (n : ℕ) : Set (Option (Fin (n + 1)) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Option (Fin (n + 1))) ∧ ∃ a, x a = 0}

open Classical in
private noncomputable def finW (n r1 : ℕ) : Finset (Finset (Option (Fin r1 × Fin (n + 1)))) :=
  univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

private def bdW (n r1 : ℕ) : Set (Option (Fin r1 × Fin (n + 1)) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Option (Fin r1 × Fin (n + 1))) ∧
    ∃ σ ∈ finW n r1, ∀ u, 0 < x u → u ∈ σ}

private noncomputable def inclW (n r1 : ℕ) (i : Fin r1) : C(↥(bdO n), ↥(bdW n r1)) :=
  ⟨fun x => ⟨fun v => match v with
      | none => x.1 none
      | some (i', k) => if i' = i then x.1 (some k) else 0, by
    refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
    · cases v with
      | none => exact x.2.1.1 none
      | some p =>
        dsimp only
        split_ifs
        · exact x.2.1.1 (some p.2)
        · exact le_rfl
    · rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hsum_i : ∑ i' : Fin r1, ∑ k : Fin (n + 1), (if i' = i then x.1 (some k) else 0) =
          ∑ k : Fin (n + 1), x.1 (some k) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [hi']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum_i, ← Fintype.sum_option]
      exact x.2.1.2
    · let g : Option (Fin (n + 1)) → Option (Fin r1 × Fin (n + 1)) :=
        Option.elim' none (fun k => some (i, k))
      have hg_inj : Function.Injective g := by
        intro a b hab
        cases a <;> cases b <;> simp [g] at hab ⊢
        exact hab
      obtain ⟨a0, ha0⟩ := x.2.2
      let σ : Finset (Option (Fin r1 × Fin (n + 1))) := (Finset.univ.erase a0).image g
      have hσ_mem : σ ∈ finW n r1 := by
        rw [finW, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · have hne : (Finset.univ.erase a0 : Finset (Option (Fin (n + 1)))).Nonempty := by
            have hcard : (Finset.univ.erase a0 : Finset (Option (Fin (n + 1)))).card = n + 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_option,
                Fintype.card_fin]
              omega
            exact Finset.card_pos.mp (by omega)
          exact hne.image g
        · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_erase_of_mem (Finset.mem_univ a0),
            Finset.card_univ, Fintype.card_option, Fintype.card_fin]
          omega
        · intro a b ha hb
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp ha
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hb
          cases u <;> cases v <;> simp [g] at hu hv
          rw [← hu, ← hv]
      refine ⟨σ, hσ_mem, fun v hv => ?_⟩
      cases v with
      | none =>
        have hne : (none : Option (Fin (n + 1))) ≠ a0 := fun h => by subst h; linarith
        exact Finset.mem_image.mpr ⟨none, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
      | some p =>
        dsimp only at hv
        split_ifs at hv with hp
        · subst hp
          have hne : (some p.2 : Option (Fin (n + 1))) ≠ a0 := fun h => by subst h; linarith
          exact Finset.mem_image.mpr ⟨some p.2, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
        · exact absurd hv (lt_irrefl 0)⟩, by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    cases v with
    | none => exact (continuous_apply none).comp continuous_subtype_val
    | some p =>
      dsimp only
      split_ifs
      · exact (continuous_apply (some p.2)).comp continuous_subtype_val
      · exact continuous_const⟩

private noncomputable def pinchW (n r1 : ℕ) (i : Fin r1) : C(↥(bdW n r1), ↥(bdO n)) :=
  ⟨fun y =>
    let q : Fin (n + 1) → ℝ := fun k => y.1 (some (i, k))
    ⟨Option.elim' (1 - ∑ k : Fin (n + 1), q k) q, by
      have hq_nn : ∀ k, 0 ≤ q k := fun k => y.2.1.1 (some (i, k))
      have hq_le : ∑ k : Fin (n + 1), q k ≤ 1 := by
        have h1 : ∑ k : Fin (n + 1), q k ≤ ∑ i' : Fin r1, ∑ k : Fin (n + 1), y.1 (some (i', k)) :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun k _ => y.2.1.1 (some (i', k)))
            (Finset.mem_univ i)
        have h2 : y.1 none + ∑ i' : Fin r1, ∑ k : Fin (n + 1), y.1 (some (i', k)) = 1 := by
          have hy := y.2.1.2
          rw [Fintype.sum_option, Fintype.sum_prod_type] at hy
          exact hy
        linarith [y.2.1.1 none]
      refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
      · cases a with
        | none => dsimp only [Option.elim']; linarith
        | some k => exact hq_nn k
      · rw [Fintype.sum_option]; dsimp only [Option.elim']; ring
      · obtain ⟨σ, hσW, hsupp⟩ := y.2.2
        have hW := (Finset.mem_filter.mp hσW).2
        by_cases hall : ∀ k : Fin (n + 1), some (i, k) ∈ σ
        · refine ⟨none, ?_⟩
          have hsub : (Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1)))) ⊆ σ := by
            intro v hv
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
            exact hall k
          have hcard : (Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1)))).card =
              n + 1 := by
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
            simp
          have heq : σ = Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1))) :=
            (Finset.eq_of_subset_of_card_le hsub (hcard.symm ▸ hW.2.1)).symm
          have hnone0 : y.1 none = 0 := by
            by_contra hne
            have hmem := hsupp none (lt_of_le_of_ne (y.2.1.1 none) (Ne.symm hne))
            rw [heq] at hmem
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
            cases hk
          have hother0 : ∀ i' : Fin r1, i' ≠ i → ∀ k : Fin (n + 1), y.1 (some (i', k)) = 0 := by
            intro i' hi' k
            by_contra hne
            have hmem := hsupp (some (i', k)) (lt_of_le_of_ne (y.2.1.1 _) (Ne.symm hne))
            rw [heq] at hmem
            obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hmem
            exact hi' (Prod.mk.inj (Option.some.inj hk')).1.symm
          have hsum1 : ∑ k : Fin (n + 1), q k = 1 := by
            have htot := y.2.1.2
            rw [Fintype.sum_option, Fintype.sum_prod_type, hnone0, zero_add] at htot
            rw [Finset.sum_eq_single i] at htot
            · exact htot
            · intro i' _ hi'
              exact Finset.sum_eq_zero fun k _ => hother0 i' hi' k
            · intro hi; exact absurd (Finset.mem_univ i) hi
          dsimp only [Option.elim']
          linarith
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          refine ⟨some k, ?_⟩
          by_contra hne
          exact hk (hsupp (some (i, k)) (lt_of_le_of_ne (y.2.1.1 _) (Ne.symm hne)))⟩, by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    cases a with
    | none =>
      exact continuous_const.sub (continuous_finsetSum Finset.univ fun k _ =>
        (continuous_apply (some (i, k))).comp continuous_subtype_val)
    | some k =>
      exact (continuous_apply (some (i, k))).comp continuous_subtype_val⟩

private lemma pinchW_comp_inclW_self (n r1 : ℕ) (i : Fin r1) :
    (pinchW n r1 i).comp (inclW n r1 i) = ContinuousMap.id ↥(bdO n) := by
  ext x a
  cases a with
  | none =>
    change 1 - ∑ k : Fin (n + 1), (if i = i then x.1 (some k) else 0) = x.1 none
    simp only [↓reduceIte]
    have h := x.2.1.2
    rw [Fintype.sum_option] at h
    linarith
  | some k =>
    change (if i = i then x.1 (some k) else 0) = x.1 (some k)
    simp

private lemma pinchW_comp_inclW_ne (n r1 : ℕ) {i i' : Fin r1} (hne : i ≠ i') :
    (pinchW n r1 i).comp (inclW n r1 i') =
      ContinuousMap.const ↥(bdO n)
        ⟨Pi.single (M := fun _ => ℝ) (none : Option (Fin (n + 1))) (1 : ℝ),
          ⟨⟨fun a => by cases a <;> simp, by simp⟩,
            ⟨some 0, by simp [Pi.single_eq_of_ne]⟩⟩⟩ := by
  ext x a
  cases a with
  | none =>
    change 1 - ∑ k : Fin (n + 1), (if i = i' then x.1 (some k) else 0) =
      Pi.single (M := fun _ => ℝ) (none : Option (Fin (n + 1))) (1 : ℝ) none
    simp [hne]
  | some k =>
    change (if i = i' then x.1 (some k) else 0) =
      Pi.single (M := fun _ => ℝ) (none : Option (Fin (n + 1))) (1 : ℝ) (some k)
    simp [hne, Pi.single_eq_of_ne]

private lemma wedge_incl_bijective :
    ∀ (n r1 : ℕ), 2 ≤ n →
      Function.Bijective (fun v : (Fin r1 → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) =>
        ∑ i : Fin r1, (integralSingularHomology n).map (TopCat.ofHom (inclW n r1 i)) (v i)) := by
  intro n r1 hn
  induction r1 with
  | zero =>
    have : Unique ↥(bdW n 0) :=
      { default := ⟨Option.elim' (1 : ℝ) (fun p => Fin.elim0 p.1), by
          refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
          · cases v with
            | none => exact zero_le_one
            | some p => exact Fin.elim0 p.1
          · rw [Fintype.sum_option, Fintype.sum_prod_type]; simp
          · refine ⟨{none}, ?_, fun v hv => ?_⟩
            · rw [finW, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp, fun a _ ha => by simp at ha⟩
            · cases v with
              | none => exact Finset.mem_singleton_self none
              | some p => exact Fin.elim0 p.1⟩
        uniq := fun x => by
          apply Subtype.ext
          funext v
          cases v with
          | none =>
            have h := x.2.1.2
            rw [Fintype.sum_option, Fintype.sum_prod_type] at h
            simpa using h
          | some p => exact Fin.elim0 p.1 }
    haveI : ContractibleSpace ↥(bdW n 0) := inferInstance
    have hz := integralSingularHomology_isZero_contractible ↥(bdW n 0) n (by omega)
    haveI : Subsingleton ((integralSingularHomology n).obj (TopCat.of ↥(bdW n 0))) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    haveI : Subsingleton (Fin 0 → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) :=
      ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨fun i => Fin.elim0 i, Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    let X := ↥(bdW n (k + 1))
    let U : Set X := {x | ∑ a : Fin (n + 1), x.1 (some (Fin.last k, a)) < 1}
    let V : Set X := {x | ∑ i : Fin k, ∑ a : Fin (n + 1), x.1 (some (i.castSucc, a)) < 1}
    have hU : IsOpen U :=
      isOpen_lt (continuous_finsetSum Finset.univ fun a _ =>
        (continuous_apply (some (Fin.last k, a))).comp continuous_subtype_val) continuous_const
    have hV : IsOpen V :=
      isOpen_lt (continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun a _ =>
          (continuous_apply (some (i.castSucc, a))).comp continuous_subtype_val) continuous_const
    have hdich : ∀ x : X,
        (∀ a : Fin (n + 1), x.1 (some (Fin.last k, a)) = 0) ∨
        (∀ (i : Fin k) (a : Fin (n + 1)), x.1 (some (i.castSucc, a)) = 0) := by
      intro x
      obtain ⟨σ, hσW, hsupp⟩ := x.2.2
      have hW := (Finset.mem_filter.mp hσW).2
      by_cases hex : ∃ a : Fin (n + 1), 0 < x.1 (some (Fin.last k, a))
      · right
        obtain ⟨a0, ha0⟩ := hex
        have hmem0 := hsupp _ ha0
        intro i a
        by_contra hne
        have hmem1 := hsupp _ (lt_of_le_of_ne (x.2.1.1 _) (Ne.symm hne))
        exact Fin.castSucc_ne_last i (hW.2.2 _ _ hmem1 hmem0)
      · left
        push Not at hex
        intro a
        exact le_antisymm (hex a) (x.2.1.1 _)
    have hsum_split : ∀ x : X,
        x.1 none + (∑ i : Fin k, ∑ a : Fin (n + 1), x.1 (some (i.castSucc, a))) +
          (∑ a : Fin (n + 1), x.1 (some (Fin.last k, a))) = 1 := by
      intro x
      have h := x.2.1.2
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_castSucc] at h
      linarith
    have hUV : U ∪ V = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_ofPred_eq]
      rcases hdich x with h1 | h2
      · left; rw [Finset.sum_eq_zero fun a _ => h1 a]; norm_num
      · right; rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => h2 i a]; norm_num
    have hInter_pos : ∀ x : ↥(U ∩ V), 0 < x.1.1 none := by
      intro x
      have hsp := hsum_split x.1
      rcases hdich x.1 with h1 | h2
      · have hs : ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) = 0 :=
          Finset.sum_eq_zero fun a _ => h1 a
        have hV' : ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) < 1 := x.2.2
        linarith
      · have hs : ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => h2 i a
        have hU' : ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) < 1 := x.2.1
        linarith
    -- U ∩ V is contractible via straight-line contraction to e_none
    haveI hContrUV : ContractibleSpace ↥(U ∩ V) := by
      let eNone_raw : Option (Fin (k + 1) × Fin (n + 1)) → ℝ := Pi.single none 1
      have heNone_mem : eNone_raw ∈ bdW n (k + 1) := by
        refine ⟨⟨fun v => by cases v <;> simp [eNone_raw, Pi.single_eq_of_ne], by simp [eNone_raw]⟩,
          ⟨{none}, ?_, fun v hv => ?_⟩⟩
        · rw [finW, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp, fun a _ ha => by simp at ha⟩
        · cases v with
          | none => exact Finset.mem_singleton_self none
          | some p => simp [eNone_raw, Pi.single_eq_of_ne] at hv
      let eNone : ↥(U ∩ V) := ⟨⟨eNone_raw, heNone_mem⟩, by
        constructor
        · change ∑ a : Fin (n + 1), eNone_raw (some (Fin.last k, a)) < 1
          simp [eNone_raw, Pi.single_eq_of_ne]
        · change ∑ i : Fin k, ∑ a : Fin (n + 1), eNone_raw (some (i.castSucc, a)) < 1
          simp [eNone_raw, Pi.single_eq_of_ne]⟩
      let h_raw : unitInterval × ↥(U ∩ V) → Option (Fin (k + 1) × Fin (n + 1)) → ℝ := fun p v =>
        (1 - (p.1 : ℝ)) * p.2.1.1 v + (p.1 : ℝ) * eNone_raw v
      have h_mem : ∀ p : unitInterval × ↥(U ∩ V), h_raw p ∈ bdW n (k + 1) ∧
          (⟨h_raw p, by
            refine ⟨⟨fun v => add_nonneg (mul_nonneg (by linarith [p.1.2.2]) (p.2.1.2.1.1 v))
              (mul_nonneg p.1.2.1 (heNone_mem.1.1 v)), ?_⟩, ?_⟩
            · simp only [h_raw, Finset.sum_add_distrib, ← Finset.mul_sum, p.2.1.2.1.2, heNone_mem.1.2]
              ring
            · obtain ⟨σ, hσW, hsupp⟩ := p.2.1.2.2
              have hnone_mem : none ∈ σ := hsupp none (hInter_pos p.2)
              refine ⟨σ, hσW, fun v hv => ?_⟩
              cases v with
              | none => exact hnone_mem
              | some q =>
                dsimp only [h_raw] at hv
                simp only [eNone_raw, Pi.single_eq_of_ne (Option.some_ne_none q), mul_zero, add_zero] at hv
                exact hsupp _ (pos_of_mul_pos_right hv (by linarith [p.1.2.2]))⟩ : X) ∈ U ∩ V := by
        intro ⟨t, x⟩
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hbd : h_raw (t, x) ∈ bdW n (k + 1) := by
          refine ⟨⟨fun v => add_nonneg (mul_nonneg (by linarith) (x.1.2.1.1 v))
            (mul_nonneg ht0 (heNone_mem.1.1 v)), ?_⟩, ?_⟩
          · simp only [h_raw, Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2.1.2, heNone_mem.1.2]
            ring
          · obtain ⟨σ, hσW, hsupp⟩ := x.1.2.2
            have hnone_mem : none ∈ σ := hsupp none (hInter_pos x)
            refine ⟨σ, hσW, fun v hv => ?_⟩
            cases v with
            | none => exact hnone_mem
            | some q =>
              dsimp only [h_raw] at hv
              simp only [eNone_raw, Pi.single_eq_of_ne (Option.some_ne_none q), mul_zero, add_zero] at hv
              exact hsupp _ (pos_of_mul_pos_right hv (by linarith))
        refine ⟨hbd, ?_, ?_⟩
        · change ∑ a : Fin (n + 1), h_raw (t, x) (some (Fin.last k, a)) < 1
          have heq : ∑ a : Fin (n + 1), h_raw (t, x) (some (Fin.last k, a)) =
              (1 - (t : ℝ)) * ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) := by
            simp only [h_raw, eNone_raw, Pi.single_eq_of_ne (Option.some_ne_none _), mul_zero, add_zero,
              ← Finset.mul_sum]
          rw [heq]
          have hnn : 0 ≤ ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) :=
            Finset.sum_nonneg fun a _ => x.1.2.1.1 _
          have hle := mul_le_of_le_one_left hnn (by linarith : 1 - (t : ℝ) ≤ 1)
          have hxU : ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) < 1 := x.2.1
          linarith
        · change ∑ i : Fin k, ∑ a : Fin (n + 1), h_raw (t, x) (some (i.castSucc, a)) < 1
          have heq : ∑ i : Fin k, ∑ a : Fin (n + 1), h_raw (t, x) (some (i.castSucc, a)) =
              (1 - (t : ℝ)) * ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) := by
            simp only [h_raw, eNone_raw, Pi.single_eq_of_ne (Option.some_ne_none _), mul_zero, add_zero,
              ← Finset.mul_sum]
          rw [heq]
          have hnn : 0 ≤ ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) :=
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => x.1.2.1.1 _
          have hle := mul_le_of_le_one_left hnn (by linarith : 1 - (t : ℝ) ≤ 1)
          have hxV : ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) < 1 := x.2.2
          linarith
      have h_cont : Continuous h_raw := by
        refine continuous_pi fun v => ?_
        have hc_t : Continuous (fun p : unitInterval × ↥(U ∩ V) => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hc_x : Continuous (fun p : unitInterval × ↥(U ∩ V) => p.2.1.1 v) :=
          (continuous_apply v).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
        exact ((continuous_const.sub hc_t).mul hc_x).add (hc_t.mul continuous_const)
      let H : ContinuousMap.Homotopy (ContinuousMap.id ↥(U ∩ V)) (ContinuousMap.const ↥(U ∩ V) eNone) :=
        { toFun := fun p => ⟨⟨h_raw p, (h_mem p).1⟩, (h_mem p).2⟩
          continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk h_cont _) _
          map_zero_left := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext v; dsimp only [h_raw]; simp
          map_one_left := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext v
            dsimp only [h_raw, ContinuousMap.const_apply, eNone]; simp }
      exact (contractible_iff_id_nullhomotopic ↥(U ∩ V)).mpr ⟨eNone, ⟨H⟩⟩
    have hAdd := openCover_homology_add_bijective U V hU hV hUV n (by omega)
      (integralSingularHomology_isZero_contractible ↥(U ∩ V) n (by omega))
      (integralSingularHomology_isZero_contractible ↥(U ∩ V) (n - 1) (by omega))
    -- Homotopy equivalence eU : bdW n k ≃ₕ U
    let lift_raw : ↥(bdW n k) → Option (Fin (k + 1) × Fin (n + 1)) → ℝ := fun y v =>
      match v with
      | none => y.1 none
      | some (j, a) => if h : j = Fin.last k then 0 else y.1 (some (j.castPred h, a))
    have hlift_mem : ∀ y : ↥(bdW n k), lift_raw y ∈ bdW n (k + 1) ∧
        ∑ a : Fin (n + 1), lift_raw y (some (Fin.last k, a)) < 1 := by
      intro y
      have hlast0 : ∀ a : Fin (n + 1), lift_raw y (some (Fin.last k, a)) = 0 := fun a => by
        simp [lift_raw]
      refine ⟨⟨⟨fun v => ?_, ?_⟩, ?_⟩, by rw [Finset.sum_eq_zero fun a _ => hlast0 a]; norm_num⟩
      · cases v with
        | none => exact y.2.1.1 none
        | some p =>
          dsimp only [lift_raw]
          split_ifs
          · exact le_rfl
          · exact y.2.1.1 _
      · rw [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        have h0 : ∑ a : Fin (n + 1), lift_raw y (some (Fin.last k, a)) = 0 :=
          Finset.sum_eq_zero fun a _ => hlast0 a
        rw [h0, add_zero]
        have hcast : ∀ i : Fin k, ∑ a : Fin (n + 1), lift_raw y (some (i.castSucc, a)) =
            ∑ a : Fin (n + 1), y.1 (some (i, a)) := fun i =>
          Finset.sum_congr rfl fun a _ => by
            simp only [lift_raw, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]
        simp_rw [hcast]
        have hy := y.2.1.2
        rw [Fintype.sum_option, Fintype.sum_prod_type] at hy
        exact hy
      · obtain ⟨σ, hσW, hsupp⟩ := y.2.2
        have hW := (Finset.mem_filter.mp hσW).2
        let g : Option (Fin k × Fin (n + 1)) → Option (Fin (k + 1) × Fin (n + 1)) :=
          Option.elim' none (fun p => some (p.1.castSucc, p.2))
        have hg_inj : Function.Injective g := by
          intro a b hab
          cases a <;> cases b <;> simp [g] at hab ⊢
          exact Prod.ext hab.1 hab.2
        refine ⟨σ.image g, ?_, fun v hv => ?_⟩
        · rw [finW, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hW.1.image g, by rw [Finset.card_image_of_injective _ hg_inj]; exact hW.2.1, ?_⟩
          intro a b ha hb
          obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp ha
          obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp hb
          cases u <;> cases w <;> simp [g] at hu' hw'
          rw [← hu', ← hw']
          exact congrArg Fin.castSucc (hW.2.2 _ _ hu hw)
        · cases v with
          | none => exact Finset.mem_image.mpr ⟨none, hsupp none hv, rfl⟩
          | some p =>
            dsimp only [lift_raw] at hv
            split_ifs at hv with hp
            · exact absurd hv (lt_irrefl 0)
            · refine Finset.mem_image.mpr ⟨some (p.1.castPred hp, p.2), hsupp _ hv, ?_⟩
              simp [g, Fin.castSucc_castPred]
    have hlift_cont : Continuous lift_raw := by
      refine continuous_pi fun v => ?_
      cases v with
      | none => exact (continuous_apply none).comp continuous_subtype_val
      | some p =>
        dsimp only [lift_raw]
        split_ifs
        · exact continuous_const
        · exact (continuous_apply _).comp continuous_subtype_val
    let liftU : C(↥(bdW n k), ↥U) :=
      ⟨fun y => ⟨⟨lift_raw y, (hlift_mem y).1⟩, (hlift_mem y).2⟩,
        Continuous.subtype_mk (Continuous.subtype_mk hlift_cont _) _⟩
    let retrU_raw : ↥U → Option (Fin k × Fin (n + 1)) → ℝ := fun x v =>
      match v with
      | none => x.1.1 none + ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a))
      | some (i, a) => x.1.1 (some (i.castSucc, a))
    have hretrU_mem : ∀ x : ↥U, retrU_raw x ∈ bdW n k := by
      intro x
      refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
      · cases v with
        | none => exact add_nonneg (x.1.2.1.1 none) (Finset.sum_nonneg fun a _ => x.1.2.1.1 _)
        | some p => exact x.1.2.1.1 _
      · rw [Fintype.sum_option, Fintype.sum_prod_type]
        have hsp := hsum_split x.1
        dsimp only [retrU_raw]
        linarith
      · rcases hdich x.1 with hlast0 | hcast0
        · obtain ⟨σ, hσW, hsupp⟩ := x.1.2.2
          have hW := (Finset.mem_filter.mp hσW).2
          let σ0 : Finset (Option (Fin k × Fin (n + 1))) :=
            Finset.univ.filter fun v => 0 < retrU_raw x v
          have hσ0_ne : σ0.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            have hz : ∀ v, retrU_raw x v = 0 := fun v => by
              by_contra hne
              have hp : 0 < retrU_raw x v := lt_of_le_of_ne (by
                cases v with
                | none => exact add_nonneg (x.1.2.1.1 none) (Finset.sum_nonneg fun a _ => x.1.2.1.1 _)
                | some p => exact x.1.2.1.1 _) (Ne.symm hne)
              have hm : v ∈ σ0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩
              rw [h] at hm; simp at hm
            have htot : ∑ v, retrU_raw x v = 0 := Finset.sum_eq_zero fun v _ => hz v
            have h1 : ∑ v, retrU_raw x v = 1 := by
              rw [Fintype.sum_option, Fintype.sum_prod_type]
              dsimp only [retrU_raw]; linarith [hsum_split x.1]
            linarith
          let gCast : Option (Fin k × Fin (n + 1)) → Option (Fin (k + 1) × Fin (n + 1)) :=
            Option.elim' none (fun p => some (p.1.castSucc, p.2))
          have hσ0_img : σ0.image gCast ⊆ σ := by
            intro v hv
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            have hu' := (Finset.mem_filter.mp hu).2
            cases u with
            | none =>
              dsimp only [retrU_raw] at hu'
              rw [Finset.sum_eq_zero fun a _ => hlast0 a, add_zero] at hu'
              exact hsupp none hu'
            | some p => exact hsupp _ hu'
          have hinj : Function.Injective gCast := by
            intro a b hab
            cases a <;> cases b <;> simp [gCast] at hab ⊢
            exact Prod.ext hab.1 hab.2
          refine ⟨σ0, ?_, fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
          rw [finW, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hσ0_ne, ?_, ?_⟩
          · rw [← Finset.card_image_of_injective σ0 hinj]
            exact (Finset.card_le_card hσ0_img).trans hW.2.1
          · intro a b ha hb
            have ha' := hσ0_img (Finset.mem_image_of_mem _ ha)
            have hb' := hσ0_img (Finset.mem_image_of_mem _ hb)
            exact Fin.castSucc_injective k (hW.2.2 _ _ ha' hb')
        · refine ⟨{none}, ?_, fun u hu => ?_⟩
          · rw [finW, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp, fun a _ ha => by simp at ha⟩
          · cases u with
            | none => exact Finset.mem_singleton_self none
            | some p =>
              dsimp only [retrU_raw] at hu
              rw [hcast0 p.1 p.2] at hu
              exact absurd hu (lt_irrefl 0)
    have hretrU_cont : Continuous retrU_raw := by
      refine continuous_pi fun v => ?_
      cases v with
      | none =>
        exact ((continuous_apply none).comp (continuous_subtype_val.comp continuous_subtype_val)).add
          (continuous_finsetSum Finset.univ fun a _ =>
            (continuous_apply (some (Fin.last k, a))).comp (continuous_subtype_val.comp continuous_subtype_val))
      | some p =>
        exact (continuous_apply (some (p.1.castSucc, p.2))).comp
          (continuous_subtype_val.comp continuous_subtype_val)
    let retrU : C(↥U, ↥(bdW n k)) :=
      ⟨fun x => ⟨retrU_raw x, hretrU_mem x⟩, Continuous.subtype_mk hretrU_cont _⟩
    have hretr_liftU : retrU.comp liftU = ContinuousMap.id ↥(bdW n k) := by
      ext y v
      cases v with
      | none =>
        change y.1 none + ∑ a : Fin (n + 1), (if h : Fin.last k = Fin.last k then 0 else _) = y.1 none
        simp
      | some p =>
        change (if h : p.1.castSucc = Fin.last k then 0 else y.1 (some (p.1.castSucc.castPred h, p.2))) = y.1 (some p)
        simp [Fin.castSucc_ne_last]
    let hU_raw : unitInterval × ↥U → Option (Fin (k + 1) × Fin (n + 1)) → ℝ := fun p v =>
      (1 - (p.1 : ℝ)) * (liftU (retrU p.2)).1.1 v + (p.1 : ℝ) * p.2.1.1 v
    have hU_mem : ∀ p : unitInterval × ↥U, hU_raw p ∈ bdW n (k + 1) ∧
        ∑ a : Fin (n + 1), hU_raw p (some (Fin.last k, a)) < 1 := by
      intro ⟨t, x⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hlast_eq : ∑ a : Fin (n + 1), hU_raw (t, x) (some (Fin.last k, a)) =
          (t : ℝ) * ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) := by
        have h0 : ∀ a : Fin (n + 1), (liftU (retrU x)).1.1 (some (Fin.last k, a)) = 0 := fun a => by
          simp [liftU, lift_raw]
        simp only [hU_raw, h0, mul_zero, zero_add, ← Finset.mul_sum]
      refine ⟨⟨⟨fun v => add_nonneg (mul_nonneg (by linarith) ((liftU (retrU x)).1.2.1.1 v))
          (mul_nonneg ht0 (x.1.2.1.1 v)), ?_⟩, ?_⟩, ?_⟩
      · simp only [hU_raw, Finset.sum_add_distrib, ← Finset.mul_sum, (liftU (retrU x)).1.2.1.2, x.1.2.1.2]
        ring
      · rcases hdich x.1 with hlast0 | hcast0
        · have heq : (liftU (retrU x)).1.1 = x.1.1 := by
            funext v
            cases v with
            | none =>
              change x.1.1 none + ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) = x.1.1 none
              rw [Finset.sum_eq_zero fun a _ => hlast0 a, add_zero]
            | some p =>
              rcases p with ⟨p1, p2⟩
              by_cases hp : p1 = Fin.last k
              · subst hp; simp [liftU, lift_raw, hlast0]
              · simp [liftU, lift_raw, retrU, retrU_raw, hp, Fin.castSucc_castPred]
          have hraw_eq : hU_raw (t, x) = x.1.1 := by funext v; dsimp only [hU_raw]; rw [heq]; ring
          rw [hraw_eq]; exact x.1.2.2
        · obtain ⟨σ, hσW, hsupp⟩ := x.1.2.2
          have hnone_pos : 0 < x.1.1 none := by
            have hsp := hsum_split x.1
            have hs : ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) = 0 :=
              Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => hcast0 i a
            have hxU : ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) < 1 := x.2
            linarith
          have hnone_mem : none ∈ σ := hsupp none hnone_pos
          refine ⟨σ, hσW, fun v hv => ?_⟩
          cases v with
          | none => exact hnone_mem
          | some p =>
            have hlr0 : (liftU (retrU x)).1.1 (some p) = 0 := by
              change (if h : p.1 = Fin.last k then 0 else x.1.1 (some ((p.1.castPred h).castSucc, p.2))) = 0
              split_ifs with hp
              · rfl
              · exact hcast0 (p.1.castPred hp) p.2
            dsimp only [hU_raw] at hv
            rw [hlr0, mul_zero, zero_add] at hv
            exact hsupp _ (pos_of_mul_pos_right hv ht0)
      · rw [hlast_eq]
        have hnn : 0 ≤ ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) :=
          Finset.sum_nonneg fun a _ => x.1.2.1.1 _
        have hle := mul_le_of_le_one_left hnn ht1
        have hxU : ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) < 1 := x.2
        linarith
    have hU_cont : Continuous hU_raw := by
      refine continuous_pi fun v => ?_
      have hc_t : Continuous (fun p : unitInterval × ↥U => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hc_l : Continuous (fun p : unitInterval × ↥U => (liftU (retrU p.2)).1.1 v) :=
        (continuous_apply v).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          ((liftU.continuous.comp retrU.continuous).comp continuous_snd)))
      have hc_x : Continuous (fun p : unitInterval × ↥U => p.2.1.1 v) :=
        (continuous_apply v).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub hc_t).mul hc_l).add (hc_t.mul hc_x)
    let eU : ↥(bdW n k) ≃ₕ ↥U :=
      { toFun := liftU
        invFun := retrU
        left_inv := ⟨hretr_liftU ▸ ContinuousMap.Homotopy.refl _⟩
        right_inv := ⟨{
          toFun := fun p => ⟨⟨hU_raw p, (hU_mem p).1⟩, (hU_mem p).2⟩
          continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hU_cont _) _
          map_zero_left := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext v; dsimp only [hU_raw]; simp
          map_one_left := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext v; dsimp only [hU_raw]; simp }⟩ }
    -- Homotopy equivalence eV : bdO n ≃ₕ V
    have hliftV_mem : ∀ y : ↥(bdO n), inclW n (k + 1) (Fin.last k) y ∈ V := fun y => by
      change ∑ i : Fin k, ∑ a : Fin (n + 1),
        (if i.castSucc = Fin.last k then y.1 (some a) else 0) < 1
      simp [Fin.castSucc_ne_last]
    let liftV : C(↥(bdO n), ↥V) :=
      ⟨fun y => ⟨inclW n (k + 1) (Fin.last k) y, hliftV_mem y⟩,
        Continuous.subtype_mk (inclW n (k + 1) (Fin.last k)).continuous hliftV_mem⟩
    let retrV : C(↥V, ↥(bdO n)) :=
      (pinchW n (k + 1) (Fin.last k)).comp ⟨Subtype.val, continuous_subtype_val⟩
    have hretr_liftV : retrV.comp liftV = ContinuousMap.id ↥(bdO n) := by
      ext y a
      exact congrArg (fun f : C(↥(bdO n), ↥(bdO n)) => (f y).1 a) (pinchW_comp_inclW_self n (k + 1) (Fin.last k))
    let hV_raw : unitInterval × ↥V → Option (Fin (k + 1) × Fin (n + 1)) → ℝ := fun p v =>
      (1 - (p.1 : ℝ)) * (liftV (retrV p.2)).1.1 v + (p.1 : ℝ) * p.2.1.1 v
    have hV_mem : ∀ p : unitInterval × ↥V, hV_raw p ∈ bdW n (k + 1) ∧
        ∑ i : Fin k, ∑ a : Fin (n + 1), hV_raw p (some (i.castSucc, a)) < 1 := by
      intro ⟨t, x⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hcast_eq : ∑ i : Fin k, ∑ a : Fin (n + 1), hV_raw (t, x) (some (i.castSucc, a)) =
          (t : ℝ) * ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) := by
        have h0 : ∀ (i : Fin k) (a : Fin (n + 1)), (liftV (retrV x)).1.1 (some (i.castSucc, a)) = 0 :=
          fun i a => by simp [liftV, inclW, Fin.castSucc_ne_last]
        simp only [hV_raw, h0, mul_zero, zero_add, ← Finset.mul_sum]
      refine ⟨⟨⟨fun v => add_nonneg (mul_nonneg (by linarith) ((liftV (retrV x)).1.2.1.1 v))
          (mul_nonneg ht0 (x.1.2.1.1 v)), ?_⟩, ?_⟩, ?_⟩
      · simp only [hV_raw, Finset.sum_add_distrib, ← Finset.mul_sum, (liftV (retrV x)).1.2.1.2, x.1.2.1.2]
        ring
      · rcases hdich x.1 with hlast0 | hcast0
        · obtain ⟨σ, hσW, hsupp⟩ := x.1.2.2
          have hnone_pos : 0 < x.1.1 none := by
            have hsp := hsum_split x.1
            have hs : ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) = 0 :=
              Finset.sum_eq_zero fun a _ => hlast0 a
            have hxV : ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) < 1 := x.2
            linarith
          have hnone_mem : none ∈ σ := hsupp none hnone_pos
          refine ⟨σ, hσW, fun v hv => ?_⟩
          cases v with
          | none => exact hnone_mem
          | some p =>
            have hlr0 : (liftV (retrV x)).1.1 (some p) = 0 := by
              change (if p.1 = Fin.last k then x.1.1 (some (Fin.last k, p.2)) else 0) = 0
              split_ifs
              · exact hlast0 p.2
              · rfl
            dsimp only [hV_raw] at hv
            rw [hlr0, mul_zero, zero_add] at hv
            exact hsupp _ (pos_of_mul_pos_right hv ht0)
        · have heq : (liftV (retrV x)).1.1 = x.1.1 := by
            funext v
            cases v with
            | none =>
              change 1 - ∑ a : Fin (n + 1), x.1.1 (some (Fin.last k, a)) = x.1.1 none
              have hsp := hsum_split x.1
              have hs : ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) = 0 :=
                Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => hcast0 i a
              linarith
            | some p =>
              rcases p with ⟨p1, p2⟩
              by_cases hp : p1 = Fin.last k
              · subst hp
                change (if Fin.last k = Fin.last k then x.1.1 (some (Fin.last k, p2)) else 0) =
                  x.1.1 (some (Fin.last k, p2))
                simp
              · have hp' : p1 = (p1.castPred hp).castSucc := (Fin.castSucc_castPred p1 hp).symm
                have h0 : x.1.1 (some (p1, p2)) = 0 := by rw [hp']; exact hcast0 _ _
                change (if p1 = Fin.last k then x.1.1 (some (Fin.last k, p2)) else 0) = x.1.1 (some (p1, p2))
                rw [if_neg hp, h0]
          have hraw_eq : hV_raw (t, x) = x.1.1 := by funext v; dsimp only [hV_raw]; rw [heq]; ring
          rw [hraw_eq]; exact x.1.2.2
      · rw [hcast_eq]
        have hnn : 0 ≤ ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => x.1.2.1.1 _
        have hle := mul_le_of_le_one_left hnn ht1
        have hxV : ∑ i : Fin k, ∑ a : Fin (n + 1), x.1.1 (some (i.castSucc, a)) < 1 := x.2
        linarith
    have hV_cont : Continuous hV_raw := by
      refine continuous_pi fun v => ?_
      have hc_t : Continuous (fun p : unitInterval × ↥V => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hc_l : Continuous (fun p : unitInterval × ↥V => (liftV (retrV p.2)).1.1 v) :=
        (continuous_apply v).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          ((liftV.continuous.comp retrV.continuous).comp continuous_snd)))
      have hc_x : Continuous (fun p : unitInterval × ↥V => p.2.1.1 v) :=
        (continuous_apply v).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub hc_t).mul hc_l).add (hc_t.mul hc_x)
    let eV : ↥(bdO n) ≃ₕ ↥V :=
      { toFun := liftV
        invFun := retrV
        left_inv := ⟨hretr_liftV ▸ ContinuousMap.Homotopy.refl _⟩
        right_inv := ⟨{
          toFun := fun p => ⟨⟨hV_raw p, (hV_mem p).1⟩, (hV_mem p).2⟩
          continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hV_cont _) _
          map_zero_left := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext v; dsimp only [hV_raw]; simp
          map_one_left := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext v; dsimp only [hV_raw]; simp }⟩ }
    let eHU := integralHomologyHomotopyIso eU n
    let eHV := integralHomologyHomotopyIso eV n
    let splitEquiv : (Fin (k + 1) → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) ≃
        (Fin k → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) ×
        ((integralSingularHomology n).obj (TopCat.of ↥(bdO n))) :=
      { toFun := fun v => (fun i => v i.castSucc, v (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => by
          funext i
          cases i using Fin.lastCases with
          | last => simp
          | cast j => simp
        right_inv := fun ⟨a, b⟩ => by
          ext j
          · simp
          · simp }
    have hpair_bij : Function.Bijective (fun p :
        (Fin k → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) ×
        ((integralSingularHomology n).obj (TopCat.of ↥(bdO n))) =>
        (eHU.hom (∑ i : Fin k, (integralSingularHomology n).map (TopCat.ofHom (inclW n k i)) (p.1 i)),
         eHV.hom p.2)) := by
      have heHU_bij : Function.Bijective eHU.hom.hom :=
        Function.bijective_iff_has_inverse.mpr ⟨eHU.inv.hom,
          fun x => ConcreteCategory.congr_hom eHU.hom_inv_id x,
          fun y => ConcreteCategory.congr_hom eHU.inv_hom_id y⟩
      have heHV_bij : Function.Bijective eHV.hom.hom :=
        Function.bijective_iff_has_inverse.mpr ⟨eHV.inv.hom,
          fun x => ConcreteCategory.congr_hom eHV.hom_inv_id x,
          fun y => ConcreteCategory.congr_hom eHV.inv_hom_id y⟩
      exact (heHU_bij.comp ih).prodMap heHV_bij
    have hcomp_eq : (fun v : (Fin (k + 1) → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) =>
        ∑ i : Fin (k + 1), (integralSingularHomology n).map (TopCat.ofHom (inclW n (k + 1) i)) (v i)) =
        (fun p : ((integralSingularHomology n).obj (TopCat.of ↥U)) ×
            ((integralSingularHomology n).obj (TopCat.of ↥V)) =>
          (integralSingularHomology n).map (subspaceInclusion U) p.1 +
          (integralSingularHomology n).map (subspaceInclusion V) p.2) ∘
        (fun p : (Fin k → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) ×
            ((integralSingularHomology n).obj (TopCat.of ↥(bdO n))) =>
          (eHU.hom (∑ i : Fin k, (integralSingularHomology n).map (TopCat.ofHom (inclW n k i)) (p.1 i)),
           eHV.hom p.2)) ∘ splitEquiv := by
      funext v
      simp only [Function.comp_apply, splitEquiv, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hmap : TopCat.ofHom (inclW n k i) ≫ TopCat.ofHom liftU ≫ subspaceInclusion U =
            TopCat.ofHom (inclW n (k + 1) i.castSucc) := by
          ext y v'
          cases v' with
          | none => rfl
          | some p =>
            rcases p with ⟨p1, p2⟩
            change (if h : p1 = Fin.last k then 0 else if p1.castPred h = i then y.1 (some p2) else 0) =
              (if p1 = i.castSucc then y.1 (some p2) else 0)
            by_cases hp : p1 = Fin.last k
            · subst hp; simp [(Fin.castSucc_ne_last i).symm]
            · simp only [hp, ↓reduceDIte]
              have hiff : p1.castPred hp = i ↔ p1 = i.castSucc := by
                constructor
                · intro h; rw [← Fin.castSucc_castPred p1 hp, h]
                · intro h; subst h; exact Fin.castPred_castSucc
              simp [hiff]
        have hhom := congrArg (fun f => ((integralSingularHomology n).map f) (v i.castSucc)) hmap
        simpa [Functor.map_comp, eHU, integralHomologyHomotopyIso] using hhom.symm
      · have hmap : TopCat.ofHom liftV ≫ subspaceInclusion V =
            TopCat.ofHom (inclW n (k + 1) (Fin.last k)) := rfl
        have hhom := congrArg (fun f => ((integralSingularHomology n).map f) (v (Fin.last k))) hmap
        simpa [Functor.map_comp, eHV, integralHomologyHomotopyIso] using hhom.symm
    rw [hcomp_eq]
    exact hAdd.comp (hpair_bij.comp splitEquiv.bijective)

private lemma wedge_pinch_bijective (n r1 : ℕ) (hn : 2 ≤ n) :
    Function.Bijective (fun z : (integralSingularHomology n).obj (TopCat.of ↥(bdW n r1)) =>
      fun i : Fin r1 => (integralSingularHomology n).map (TopCat.ofHom (pinchW n r1 i)) z) := by
  let Φ : (Fin r1 → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) →
      (integralSingularHomology n).obj (TopCat.of ↥(bdW n r1)) :=
    fun v => ∑ i : Fin r1, (integralSingularHomology n).map (TopCat.ofHom (inclW n r1 i)) (v i)
  let Pmap : (integralSingularHomology n).obj (TopCat.of ↥(bdW n r1)) →
      (Fin r1 → (integralSingularHomology n).obj (TopCat.of ↥(bdO n))) :=
    fun z i => (integralSingularHomology n).map (TopCat.ofHom (pinchW n r1 i)) z
  have hΦ : Function.Bijective Φ := wedge_incl_bijective n r1 hn
  have hPΦ : ∀ v, Pmap (Φ v) = v := by
    intro v
    funext i
    dsimp only [Pmap, Φ]
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · have h1 : TopCat.ofHom (inclW n r1 i) ≫ TopCat.ofHom (pinchW n r1 i) =
          𝟙 (TopCat.of ↥(bdO n)) := by
        exact congrArg TopCat.ofHom (pinchW_comp_inclW_self n r1 i)
      have h2 := congrArg (fun f => ((integralSingularHomology n).map f) (v i)) h1
      simpa [Functor.map_comp] using h2
    · intro i' _ hi'
      have h1 : TopCat.ofHom (inclW n r1 i') ≫ TopCat.ofHom (pinchW n r1 i) =
          TopCat.ofHom (ContinuousMap.const ↥(bdO n) _) :=
        congrArg TopCat.ofHom (pinchW_comp_inclW_ne n r1 hi'.symm)
      have h2 : (integralSingularHomology n).map (TopCat.ofHom (inclW n r1 i')) ≫
          (integralSingularHomology n).map (TopCat.ofHom (pinchW n r1 i)) = 0 := by
        rw [← Functor.map_comp, h1]
        exact integralSingularHomology_const _ (by omega)
      have h3 := ConcreteCategory.congr_hom h2 (v i')
      simpa [ModuleCat.comp_apply] using h3
    · intro hi; exact absurd (Finset.mem_univ i) hi
  obtain ⟨Φinv, hL, hR⟩ := Function.bijective_iff_has_inverse.mp hΦ
  have hP_eq : Pmap = Φinv := by
    funext z
    have h1 := hPΦ (Φinv z)
    rw [hR z] at h1
    exact h1
  change Function.Bijective Pmap
  rw [hP_eq]
  exact Function.bijective_iff_has_inverse.mpr ⟨Φ, hR, hL⟩


/-! ### Mapping cone open cover, deformation retractions, and H3 proof -/

private def simpRealFin (m : ℕ) (S : Finset (Finset (Fin m))) : Set (Fin m → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}

open Classical in
private noncomputable def kModelFin (n r1 r2 m : ℕ)
    (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1))) :
    Finset (Finset (Option (Fin r1 × Fin (n + 1)) ⊕ Fin r2 × Option (Fin m))) :=
  univ.filter fun s =>
    s.Nonempty ∧ (s ∈ (finW n r1).image (Finset.image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))

private def kReal (n r1 r2 m : ℕ)
    (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1))) :
    Set ((Option (Fin r1 × Fin (n + 1)) ⊕ Fin r2 × Option (Fin m)) → ℝ) :=
  {x | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ kModelFin n r1 r2 m S f, ∀ u, 0 < x u → u ∈ σ}

private lemma compactSpace_simpRealFin (m : ℕ) (S : Finset (Finset (Fin m))) :
    CompactSpace ↥(simpRealFin m S) := by
  have heq : simpRealFin m S =
      stdSimplex ℝ (Fin m) ∩ ⋃ σ ∈ S, ⋂ (u : Fin m) (_ : u ∉ σ), Set.ofPred (fun x : Fin m → ℝ => x u = 0) := by
    ext x
    simp only [simpRealFin, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx, σ, hσ, hsupp⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hne
      exact hu (hsupp u (lt_of_le_of_ne (hx.1 u) (Ne.symm hne)))
    · rintro ⟨hx, σ, hσ, hzero⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hnot
      exact (ne_of_gt hu) (hzero u hnot)
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ (Fin m)) ?_
  refine S.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply u) continuous_const

open Classical in
private lemma cellular_boundary_bijective
    (n r1 r2 m : ℕ) (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1)))
    (A : Matrix (Fin r1) (Fin r2) ℤ) (hn : 2 ≤ n)
    (hSf : ∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧
      σ.image (f j) ∈ finW n r1)
    (hdeg : ∃ (ψ : Fin r2 → Fin m → Option (Fin (n + 1)) → ℝ)
      (hΨ : ∀ j, C(↥(simpRealFin m (S j)), ↥(bdO n)))
      (hpf : Fin r1 → ∀ j, C(↥(simpRealFin m (S j)), ↥(bdO n))),
      (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧
      (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
      (∀ j, Bijective (hΨ j)) ∧
      (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
        (hpf i j x).1 = fun a =>
          match a with
          | none => 1 - ∑ k, q k
          | some k => q k) ∧
      ∀ i j, (integralSingularHomology n).map (TopCat.ofHom (hpf i j)) =
        A i j • (integralSingularHomology n).map (TopCat.ofHom (hΨ j)))
    (hcontrK : ContractibleSpace ↥(kReal n r1 r2 m S f)) :
    Function.Bijective (Matrix.mulVec A) := by
  classical
  let V := Option (Fin r1 × Fin (n + 1))
  let Z := V ⊕ Fin r2 × Option (Fin m)
  let K : Finset (Finset Z) := univ.filter fun s : Finset Z =>
    s.Nonempty ∧ (s ∈ (finW n r1).image (Finset.image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let XK : Set (Z → ℝ) := {x | x ∈ stdSimplex ℝ Z ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ}
  let R : Fin r2 → Set (Fin m → ℝ) := fun j =>
    {x | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
  obtain ⟨ψ, hΨ, hpf, _, _, hΨbij, hpf_eq, hdeg_eq⟩ := hdeg
  -- Basic structural properties of simplices in K containing inr (j, none)
  have hK_apex : ∀ {σK : Finset Z} {j : Fin r2}, σK ∈ K → inr (j, none) ∈ σK →
      ∃ σ ∈ S j, σK ⊆ insert (inr (j, none)) (σ.image fun u => inr (j, some u)) := by
    intro σK j hσK hj
    have hmem := (Finset.mem_filter.mp hσK).2.2
    rcases hmem with hW | ⟨j', σ, hσ, hcone | ⟨k, hcyl⟩⟩
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hj
      cases hv
    · have hj' := hcone hj
      rcases Finset.mem_insert.mp hj' with heq | himg
      · have : j = j' := (Prod.mk.inj (Sum.inr.inj heq)).1
        subst this
        exact ⟨σ, hσ, hcone⟩
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp himg
        have hopt := (Prod.mk.inj (Sum.inr.inj hu)).2
        cases hopt
    · have hj' := hcyl hj
      rcases Finset.mem_union.mp hj' with h1 | h2
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1
        have hopt := (Prod.mk.inj (Sum.inr.inj hu)).2
        cases hopt
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h2
        cases hu
  have hK_some : ∀ {σK : Finset Z} {j : Fin r2} {u : Fin m}, σK ∈ K → inr (j, some u) ∈ σK →
      ∃ σ ∈ S j, u ∈ σ ∧
        (σK ⊆ insert (inr (j, none)) (σ.image fun u' => inr (j, some u')) ∨
         ∃ k, u ≤ k ∧ σK ⊆ (σ.filter (· ≤ k)).image (fun u' => inr (j, some u')) ∪
           (σ.filter (k ≤ ·)).image (inl ∘ f j)) := by
    intro σK j u hσK hu
    have hmem := (Finset.mem_filter.mp hσK).2.2
    rcases hmem with hW | ⟨j', σ, hσ, hcone | ⟨k, hcyl⟩⟩
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hu
      cases hv
    · have hu' := hcone hu
      rcases Finset.mem_insert.mp hu' with heq | himg
      · have hopt := (Prod.mk.inj (Sum.inr.inj heq)).2
        cases hopt
      · obtain ⟨u', hu'σ, heq⟩ := Finset.mem_image.mp himg
        have hp := Prod.mk.inj (Sum.inr.inj heq)
        have hj' : j' = j := hp.1
        have hu'' : u' = u := Option.some.inj hp.2
        subst hj'; subst hu''
        exact ⟨σ, hσ, hu'σ, Or.inl hcone⟩
    · have hu' := hcyl hu
      rcases Finset.mem_union.mp hu' with h1 | h2
      · obtain ⟨u', hu'f, heq⟩ := Finset.mem_image.mp h1
        have hp := Prod.mk.inj (Sum.inr.inj heq)
        have hj' : j' = j := hp.1
        have hu'' : u' = u := Option.some.inj hp.2
        subst hj'; subst hu''
        have hu'f' := Finset.mem_filter.mp hu'f
        exact ⟨σ, hσ, hu'f'.1, Or.inr ⟨k, hu'f'.2, hcyl⟩⟩
      · obtain ⟨u', _, heq⟩ := Finset.mem_image.mp h2
        cases heq
  -- Each S j is nonempty because R j bijects to bdO n which is nonempty
  have hS_ne : ∀ j : Fin r2, ∃ σ, σ ∈ S j := by
    intro j
    let b0 : ↥(bdO n) := ⟨Pi.single none 1, ⟨⟨fun a => by cases a <;> simp, by simp⟩,
      ⟨some 0, by simp [Pi.single_eq_of_ne]⟩⟩⟩
    obtain ⟨x, _⟩ := (hΨbij j).2 b0
    obtain ⟨σ, hσ, _⟩ := x.2.2
    exact ⟨σ, hσ⟩
  -- Open cover (UK, VK) of ↥XK
  let UK : Set ↥XK := {x | ∀ j : Fin r2, x.1 (inr (j, none)) < 1}
  let VK : Set ↥XK := {x | ∃ j : Fin r2, 0 < x.1 (inr (j, none))}
  have hUK_open : IsOpen UK := by
    have heq : UK = ⋂ j : Fin r2, Set.ofPred (fun x : ↥XK => x.1 (inr (j, none)) < 1) := by
      ext x; simp [UK]
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply (inr (j, none) : Z)).comp continuous_subtype_val) continuous_const
  have hVK_open : IsOpen VK := by
    have heq : VK = ⋃ j : Fin r2, Set.ofPred (fun x : ↥XK => 0 < x.1 (inr (j, none))) := by
      ext x; simp [VK]
    rw [heq]
    exact isOpen_iUnion fun j =>
      isOpen_lt continuous_const ((continuous_apply (inr (j, none) : Z)).comp continuous_subtype_val)
  have hUKVK_univ : UK ∪ VK = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, UK, VK, Set.mem_ofPred_eq]
    by_cases h : ∃ j : Fin r2, 0 < x.1 (inr (j, none))
    · exact Or.inr h
    · left
      push Not at h
      intro j
      linarith [h j]
  -- Support uniqueness on VK
  have hVK_unique : ∀ (x : ↥XK) (j1 j2 : Fin r2),
      0 < x.1 (inr (j1, none)) → 0 < x.1 (inr (j2, none)) → j1 = j2 := by
    intro x j1 j2 h1 h2
    obtain ⟨σK, hσK, hsupp⟩ := x.2.2
    obtain ⟨σ, _, hsub⟩ := hK_apex hσK (hsupp _ h1)
    have hmem2 := hsub (hsupp _ h2)
    rcases Finset.mem_insert.mp hmem2 with heq | himg
    · exact (Prod.mk.inj (Sum.inr.inj heq)).1.symm
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp himg
      have hopt := (Prod.mk.inj (Sum.inr.inj hu)).2
      cases hopt
  have hVK_supp_only : ∀ (x : ↥XK) (j : Fin r2), 0 < x.1 (inr (j, none)) →
      (∀ v : V, x.1 (inl v) = 0) ∧
      (∀ j' : Fin r2, j' ≠ j → ∀ y : Option (Fin m), x.1 (inr (j', y)) = 0) := by
    intro x j hj
    obtain ⟨σK, hσK, hsupp⟩ := x.2.2
    obtain ⟨σ, _, hsub⟩ := hK_apex hσK (hsupp _ hj)
    constructor
    · intro v
      by_contra hne
      have hm := hsub (hsupp (inl v) (lt_of_le_of_ne (x.2.1.1 _) (Ne.symm hne)))
      rcases Finset.mem_insert.mp hm with heq | himg
      · cases heq
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp himg
        cases hu
    · intro j' hj' y
      by_contra hne
      have hm := hsub (hsupp (inr (j', y)) (lt_of_le_of_ne (x.2.1.1 _) (Ne.symm hne)))
      rcases Finset.mem_insert.mp hm with heq | himg
      · exact hj' (Prod.mk.inj (Sum.inr.inj heq)).1
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp himg
        exact hj' (Prod.mk.inj (Sum.inr.inj hu)).1.symm
  -- Homotopy equivalence VK ≃ₕ Fin r2, hence IsZero (H_n(VK))
  have hVK_zero : IsZero ((integralSingularHomology n).obj (TopCat.of ↥VK)) := by
    let apexPt : Fin r2 → ↥VK := fun j =>
      ⟨⟨Pi.single (inr (j, none)) 1, by
        refine ⟨⟨fun z => by by_cases hz : z = inr (j, none) <;> simp [hz, Pi.single_eq_of_ne], by simp⟩, ?_⟩
        obtain ⟨σ, hσ⟩ := hS_ne j
        refine ⟨{inr (j, none)}, ?_, fun z hz => ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.singleton_nonempty _,
            Or.inr ⟨j, σ, hσ, Or.inl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))⟩⟩
        · by_contra hne
          have hne' : z ≠ inr (j, none) := fun h => hne (Finset.mem_singleton.mpr h)
          simp [Pi.single_eq_of_ne hne'] at hz⟩,
        ⟨j, by simp⟩⟩
    let toFin : ↥VK → Fin r2 := fun x => Classical.choose x.2
    have htoFin_pos : ∀ x : ↥VK, 0 < x.1.1 (inr (toFin x, none)) := fun x => Classical.choose_spec x.2
    have htoFin_eq : ∀ (x : ↥VK) (j : Fin r2), 0 < x.1.1 (inr (j, none)) → toFin x = j :=
      fun x j hj => hVK_unique x.1 (toFin x) j (htoFin_pos x) hj
    have htoFin_cont : Continuous toFin := by
      rw [continuous_discrete_rng]
      intro j
      have heq : toFin ⁻¹' {j} = Set.ofPred (fun x : ↥VK => 0 < x.1.1 (inr (j, none))) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · intro h; rw [← h]; exact htoFin_pos x
        · intro h; exact htoFin_eq x j h
      rw [heq]
      exact isOpen_lt continuous_const
        ((continuous_apply (inr (j, none) : Z)).comp (continuous_subtype_val.comp continuous_subtype_val))
    let toF : C(↥VK, Fin r2) := ⟨toFin, htoFin_cont⟩
    let invF : C(Fin r2, ↥VK) := ⟨apexPt, continuous_of_discreteTopology⟩
    have hright : toF.comp invF = ContinuousMap.id (Fin r2) := by
      apply ContinuousMap.ext
      intro j
      exact htoFin_eq (apexPt j) j (by simp [apexPt])
    let hV_raw : unitInterval × ↥VK → Z → ℝ := fun p z =>
      (1 - (p.1 : ℝ)) * (apexPt (toFin p.2)).1.1 z + (p.1 : ℝ) * p.2.1.1 z
    have hV_mem : ∀ p : unitInterval × ↥VK, hV_raw p ∈ XK ∧ 0 < hV_raw p (inr (toFin p.2, none)) := by
      intro ⟨t, x⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hjpos : 0 < x.1.1 (inr (toFin x, none)) := htoFin_pos x
      refine ⟨⟨⟨fun z => add_nonneg (mul_nonneg (by linarith) ((apexPt (toFin x)).1.2.1.1 z))
          (mul_nonneg ht0 (x.1.2.1.1 z)), ?_⟩, ?_⟩, ?_⟩
      · simp only [hV_raw, Finset.sum_add_distrib, ← Finset.mul_sum,
          (apexPt (toFin x)).1.2.1.2, x.1.2.1.2]
        ring
      · obtain ⟨σK, hσK, hsupp⟩ := x.1.2.2
        have hjmem : inr (toFin x, none) ∈ σK := hsupp _ hjpos
        refine ⟨σK, hσK, fun z hz => ?_⟩
        by_cases hzeq : z = inr (toFin x, none)
        · exact hzeq ▸ hjmem
        · dsimp only [hV_raw, apexPt] at hz
          simp only [Pi.single_eq_of_ne hzeq, mul_zero, zero_add] at hz
          exact hsupp z (pos_of_mul_pos_right hz ht0)
      · dsimp only [hV_raw, apexPt]
        simp only [Pi.single_eq_same, mul_one]
        by_cases htpos : 0 < (t : ℝ)
        · linarith [mul_nonneg (by linarith : 0 ≤ 1 - (t : ℝ)) (le_rfl : (0 : ℝ) ≤ 0), mul_pos htpos hjpos]
        · have htzero : (t : ℝ) = 0 := le_antisymm (le_of_not_gt htpos) ht0
          rw [htzero]; norm_num
    have hV_cont : Continuous hV_raw := by
      refine continuous_pi fun z => ?_
      have hc_t : Continuous (fun p : unitInterval × ↥VK => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hc_a : Continuous (fun p : unitInterval × ↥VK => (apexPt (toFin p.2)).1.1 z) :=
        (continuous_apply z).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          (invF.continuous.comp (toF.continuous.comp continuous_snd))))
      have hc_x : Continuous (fun p : unitInterval × ↥VK => p.2.1.1 z) :=
        (continuous_apply z).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub hc_t).mul hc_a).add (hc_t.mul hc_x)
    let eVK : ↥VK ≃ₕ Fin r2 :=
      { toFun := toF
        invFun := invF
        left_inv := ⟨{
          toFun := fun p => ⟨⟨hV_raw p, (hV_mem p).1⟩, ⟨toFin p.2, (hV_mem p).2⟩⟩
          continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hV_cont _) _
          map_zero_left := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext z; dsimp only [hV_raw]; simp [toF, invF]
          map_one_left := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext z; dsimp only [hV_raw]; simp }⟩
        right_inv := ⟨hright ▸ ContinuousMap.Homotopy.refl _⟩ }
    haveI : TotallyDisconnectedSpace (TopCat.of (Fin r2)) := inferInstance
    have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of (Fin r2)) (by omega)
    exact hz.of_iso (integralHomologyHomotopyIso eVK n)
  -- Homotopy equivalence eUV : (Σ j : Fin r2, ↥(R j)) ≃ₕ ↥(UK ∩ VK)
  let invUV_raw : (Σ j : Fin r2, ↥(R j)) → Z → ℝ := fun ⟨j, y⟩ z =>
    match z with
    | inl _ => 0
    | inr (j', none) => if j' = j then 1 / 2 else 0
    | inr (j', some u) => if j' = j then y.1 u / 2 else 0
  have hinvUV_mem : ∀ p : Σ j : Fin r2, ↥(R j),
      invUV_raw p ∈ XK ∧ (∀ j', invUV_raw p (inr (j', none)) < 1) ∧
      ∃ j', 0 < invUV_raw p (inr (j', none)) := by
    intro ⟨j, y⟩
    refine ⟨⟨⟨fun z => ?_, ?_⟩, ?_⟩, ?_, ⟨j, by simp [invUV_raw]⟩⟩
    · cases z with
      | inl _ => exact le_rfl
      | inr q =>
        rcases q with ⟨q1, o⟩
        cases o with
        | none => dsimp only [invUV_raw]; split_ifs <;> norm_num
        | some u =>
          dsimp only [invUV_raw]
          split_ifs
          · exact div_nonneg (y.2.1.1 u) (by norm_num)
          · exact le_rfl
    · rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun _ _ => rfl), zero_add, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Fintype.sum_option]
        simp only [invUV_raw, ↓reduceIte, ← Finset.sum_div, y.2.1.2]
        norm_num
      · intro j' _ hj'
        rw [Fintype.sum_option]; simp [invUV_raw, hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · obtain ⟨σ, hσ, hsupp⟩ := y.2.2
      let σK : Finset Z := insert (inr (j, none)) (σ.image fun u => inr (j, some u))
      refine ⟨σK, ?_, fun z hz => ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨j, σ, hσ, Or.inl subset_rfl⟩⟩
      · cases z with
        | inl _ => exact absurd hz (lt_irrefl 0)
        | inr q =>
          rcases q with ⟨q1, o⟩
          cases o with
          | none =>
            dsimp only [invUV_raw] at hz
            split_ifs at hz with hq
            · subst hq; exact Finset.mem_insert_self _ _
            · exact absurd hz (lt_irrefl 0)
          | some u =>
            dsimp only [invUV_raw] at hz
            split_ifs at hz with hq
            · subst hq
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hsupp u (by linarith), rfl⟩)
            · exact absurd hz (lt_irrefl 0)
    · intro j'; dsimp only [invUV_raw]; split_ifs <;> norm_num
  have hinvUV_cont : Continuous invUV_raw := by
    rw [continuous_sigma_iff]
    intro j
    refine continuous_pi fun z => ?_
    cases z with
    | inl _ => exact continuous_const
    | inr q =>
      rcases q with ⟨q1, o⟩
      cases o with
      | none => exact continuous_const
      | some u =>
        dsimp only [invUV_raw]
        split_ifs
        · exact ((continuous_apply u).comp continuous_subtype_val).div_const 2
        · exact continuous_const
  let invUV : C(Σ j : Fin r2, ↥(R j), ↥(UK ∩ VK)) :=
    ⟨fun p => ⟨⟨invUV_raw p, (hinvUV_mem p).1⟩, (hinvUV_mem p).2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk hinvUV_cont _) _⟩
  let toUV_idx : ↥(UK ∩ VK) → Fin r2 := fun x => Classical.choose x.2.2
  have htoUV_pos : ∀ x : ↥(UK ∩ VK), 0 < x.1.1 (inr (toUV_idx x, none)) :=
    fun x => Classical.choose_spec x.2.2
  have htoUV_idx_eq : ∀ (x : ↥(UK ∩ VK)) (j : Fin r2), 0 < x.1.1 (inr (j, none)) → toUV_idx x = j :=
    fun x j hj => hVK_unique x.1 (toUV_idx x) j (htoUV_pos x) hj
  let toUV_vec : ∀ x : ↥(UK ∩ VK), ↥(R (toUV_idx x)) := fun x =>
    ⟨fun u => x.1.1 (inr (toUV_idx x, some u)) / (1 - x.1.1 (inr (toUV_idx x, none))), by
      have hden : 0 < 1 - x.1.1 (inr (toUV_idx x, none)) := sub_pos.mpr (x.2.1 (toUV_idx x))
      have honly := hVK_supp_only x.1 (toUV_idx x) (htoUV_pos x)
      refine ⟨⟨fun u => div_nonneg (x.1.2.1.1 _) (le_of_lt hden), ?_⟩, ?_⟩
      · rw [← Finset.sum_div]
        have htot := x.1.2.1.2
        rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun v _ => honly.1 v), zero_add,
          Fintype.sum_prod_type] at htot
        rw [Finset.sum_eq_single (toUV_idx x)] at htot
        · rw [Fintype.sum_option] at htot
          have hrest : ∑ u : Fin m, x.1.1 (inr (toUV_idx x, some u)) =
              1 - x.1.1 (inr (toUV_idx x, none)) := by linarith
          rw [hrest, div_self (ne_of_gt hden)]
        · intro j' _ hj'
          rw [Fintype.sum_option]
          simp [honly.2 j' hj']
        · intro h; exact absurd (Finset.mem_univ _) h
      · obtain ⟨σK, hσK, hsupp⟩ := x.1.2.2
        obtain ⟨σ, hσ, hsub⟩ := hK_apex hσK (hsupp _ (htoUV_pos x))
        refine ⟨σ, hσ, fun u hu => ?_⟩
        have hpos_u : 0 < x.1.1 (inr (toUV_idx x, some u)) := (div_pos_iff_of_pos_right hden).mp hu
        have hmem := hsub (hsupp _ hpos_u)
        rcases Finset.mem_insert.mp hmem with heq | himg
        · have hopt := (Prod.mk.inj (Sum.inr.inj heq)).2
          cases hopt
        · obtain ⟨u', hu'σ, heq⟩ := Finset.mem_image.mp himg
          have : u' = u := Option.some.inj (Prod.mk.inj (Sum.inr.inj heq)).2
          exact this ▸ hu'σ⟩
  have htoUV_cont : Continuous (fun x : ↥(UK ∩ VK) => (⟨toUV_idx x, toUV_vec x⟩ : Σ j : Fin r2, ↥(R j))) := by
    rw [continuous_iff_continuousAt]
    intro x0
    let j0 := toUV_idx x0
    let U0 : Set ↥(UK ∩ VK) := {x | 0 < x.1.1 (inr (j0, none))}
    have hU0_open : IsOpen U0 :=
      isOpen_lt continuous_const
        ((continuous_apply (inr (j0, none) : Z)).comp (continuous_subtype_val.comp continuous_subtype_val))
    have hx0U0 : x0 ∈ U0 := htoUV_pos x0
    refine ContinuousOn.continuousAt ?_ (hU0_open.mem_nhds hx0U0)
    rw [continuousOn_iff_continuous_domRestrict]
    let f0 : ↥U0 → ↥(R j0) := fun z =>
      ⟨fun u => z.1.1.1 (inr (j0, some u)) / (1 - z.1.1.1 (inr (j0, none))), by
        have hjeq : toUV_idx z.1 = j0 := htoUV_idx_eq z.1 j0 z.2
        exact hjeq ▸ (toUV_vec z.1).2⟩
    have hf0_cont : Continuous f0 := by
      refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
      have hc1 : Continuous (fun z : ↥U0 => z.1.1.1 (inr (j0, some u))) :=
        (continuous_apply (inr (j0, some u) : Z)).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
      have hc2 : Continuous (fun z : ↥U0 => z.1.1.1 (inr (j0, none))) :=
        (continuous_apply (inr (j0, none) : Z)).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
      exact hc1.div (continuous_const.sub hc2) (fun z => sub_ne_zero.mpr (ne_of_gt (z.1.2.1 j0)))
    have hrestrict_eq : U0.domRestrict (fun x : ↥(UK ∩ VK) => (⟨toUV_idx x, toUV_vec x⟩ : Σ j : Fin r2, ↥(R j))) =
        (Sigma.mk j0) ∘ f0 := by
      funext z
      have hjeq : toUV_idx z.1 = j0 := htoUV_idx_eq z.1 j0 z.2
      simp only [Set.domRestrict_apply, Function.comp_apply]
      refine Sigma.ext hjeq ?_
      have hheq : ∀ (j' : Fin r2) (h : j' = j0) (v : ↥(R j')),
          (∀ u, v.1 u = (f0 z).1 u) → HEq v (f0 z) := by
        intro j' h v hv; subst h; exact heq_of_eq (Subtype.ext (funext hv))
      refine hheq (toUV_idx z.1) hjeq (toUV_vec z.1) fun u => ?_
      change z.1.1.1 (inr (toUV_idx z.1, some u)) / (1 - z.1.1.1 (inr (toUV_idx z.1, none))) =
        z.1.1.1 (inr (j0, some u)) / (1 - z.1.1.1 (inr (j0, none)))
      rw [hjeq]
    rw [hrestrict_eq]
    exact continuous_sigmaMk.comp hf0_cont
  let toUV : C(↥(UK ∩ VK), Σ j : Fin r2, ↥(R j)) := ⟨fun x => ⟨toUV_idx x, toUV_vec x⟩, htoUV_cont⟩
  have hto_invUV : toUV.comp invUV = ContinuousMap.id (Σ j : Fin r2, ↥(R j)) := by
    apply ContinuousMap.ext
    rintro ⟨j, y⟩
    have hj : toUV_idx (invUV ⟨j, y⟩) = j := htoUV_idx_eq (invUV ⟨j, y⟩) j (by simp [invUV, invUV_raw])
    refine Sigma.ext hj ?_
    have hheq : ∀ (j' : Fin r2) (h : j' = j) (v : ↥(R j')),
        (∀ u, v.1 u = y.1 u) → HEq v y := by
      intro j' h v hv; subst h; exact heq_of_eq (Subtype.ext (funext hv))
    refine hheq (toUV_idx (invUV ⟨j, y⟩)) hj (toUV_vec (invUV ⟨j, y⟩)) fun u => ?_
    change (invUV ⟨j, y⟩).1.1 (inr (toUV_idx (invUV ⟨j, y⟩), some u)) /
        (1 - (invUV ⟨j, y⟩).1.1 (inr (toUV_idx (invUV ⟨j, y⟩), none))) = y.1 u
    rw [hj]
    change (if j = j then y.1 u / 2 else 0) / (1 - (if j = j then (1 / 2 : ℝ) else 0)) = y.1 u
    simp; ring
  let hUV_raw : unitInterval × ↥(UK ∩ VK) → Z → ℝ := fun p z =>
    (1 - (p.1 : ℝ)) * (invUV (toUV p.2)).1.1 z + (p.1 : ℝ) * p.2.1.1 z
  have hUV_mem : ∀ p : unitInterval × ↥(UK ∩ VK),
      hUV_raw p ∈ XK ∧ (∀ j', hUV_raw p (inr (j', none)) < 1) ∧ ∃ j', 0 < hUV_raw p (inr (j', none)) := by
    intro ⟨t, x⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    let j0 := toUV_idx x
    have hjpos : 0 < x.1.1 (inr (j0, none)) := htoUV_pos x
    have hjlt1 : x.1.1 (inr (j0, none)) < 1 := x.2.1 j0
    have hinv_j0 : (invUV (toUV x)).1.1 (inr (j0, none)) = 1 / 2 := by
      simp [invUV, invUV_raw, toUV, j0]
    refine ⟨⟨⟨fun z => add_nonneg (mul_nonneg (by linarith) ((invUV (toUV x)).1.2.1.1 z))
        (mul_nonneg ht0 (x.1.2.1.1 z)), ?_⟩, ?_⟩, ?_, ⟨j0, ?_⟩⟩
    · simp only [hUV_raw, Finset.sum_add_distrib, ← Finset.mul_sum,
        (invUV (toUV x)).1.2.1.2, x.1.2.1.2]
      ring
    · obtain ⟨σK, hσK, hsupp⟩ := x.1.2.2
      refine ⟨σK, hσK, fun z hz => ?_⟩
      by_cases hxpos : 0 < x.1.1 z
      · exact hsupp z hxpos
      · have hx0 : x.1.1 z = 0 := le_antisymm (le_of_not_gt hxpos) (x.1.2.1.1 z)
        dsimp only [hUV_raw] at hz
        rw [hx0, mul_zero, add_zero] at hz
        have hinvpos : 0 < (invUV (toUV x)).1.1 z := pos_of_mul_pos_right hz (by linarith)
        cases z with
        | inl _ => simp [invUV, invUV_raw] at hinvpos
        | inr q =>
          rcases q with ⟨q1, o⟩
          cases o with
          | none =>
            change 0 < (if q1 = toUV_idx x then (1 / 2 : ℝ) else 0) at hinvpos
            split_ifs at hinvpos with hq
            · subst hq; exact hsupp _ hjpos
            · exact absurd hinvpos (lt_irrefl 0)
          | some u =>
            change 0 < (if q1 = toUV_idx x then
              (x.1.1 (inr (toUV_idx x, some u)) / (1 - x.1.1 (inr (toUV_idx x, none)))) / 2 else 0) at hinvpos
            split_ifs at hinvpos with hq
            · subst hq
              have hden : 0 < 1 - x.1.1 (inr (toUV_idx x, none)) := sub_pos.mpr (x.2.1 (toUV_idx x))
              have hu_pos : 0 < x.1.1 (inr (toUV_idx x, some u)) := by
                have h1 : 0 < x.1.1 (inr (toUV_idx x, some u)) / (1 - x.1.1 (inr (toUV_idx x, none))) := by linarith
                exact (div_pos_iff_of_pos_right hden).mp h1
              exact hsupp _ hu_pos
            · exact absurd hinvpos (lt_irrefl 0)
    · intro j'
      dsimp only [hUV_raw]
      have h1 : (invUV (toUV x)).1.1 (inr (j', none)) ≤ 1 / 2 := by
        change (if j' = toUV_idx x then (1 / 2 : ℝ) else 0) ≤ 1 / 2
        split_ifs <;> norm_num
      have h2 : x.1.1 (inr (j', none)) < 1 := x.2.1 j'
      by_cases ht1' : (t : ℝ) < 1
      · have ha : (1 - (t : ℝ)) * (invUV (toUV x)).1.1 (inr (j', none)) < (1 - (t : ℝ)) * 1 :=
          mul_lt_mul_of_pos_left (by linarith) (by linarith)
        have hb : (t : ℝ) * x.1.1 (inr (j', none)) ≤ (t : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt h2) ht0
        linarith
      · have htone : (t : ℝ) = 1 := le_antisymm ht1 (le_of_not_gt ht1')
        rw [htone]; linarith
    · dsimp only [hUV_raw]
      rw [hinv_j0]
      by_cases htpos : 0 < (t : ℝ)
      · have h1 : 0 ≤ (1 - (t : ℝ)) * (1 / 2 : ℝ) := mul_nonneg (by linarith) (by norm_num)
        have h2 : 0 < (t : ℝ) * x.1.1 (inr (j0, none)) := mul_pos htpos hjpos
        linarith
      · have htzero : (t : ℝ) = 0 := le_antisymm (le_of_not_gt htpos) ht0
        rw [htzero]; norm_num
  have hUV_cont : Continuous hUV_raw := by
    refine continuous_pi fun z => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥(UK ∩ VK) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_i : Continuous (fun p : unitInterval × ↥(UK ∩ VK) => (invUV (toUV p.2)).1.1 z) :=
      (continuous_apply z).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        ((invUV.continuous.comp toUV.continuous).comp continuous_snd)))
    have hc_x : Continuous (fun p : unitInterval × ↥(UK ∩ VK) => p.2.1.1 z) :=
      (continuous_apply z).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub hc_t).mul hc_i).add (hc_t.mul hc_x)
  let eUV : (Σ j : Fin r2, ↥(R j)) ≃ₕ ↥(UK ∩ VK) :=
    { toFun := invUV
      invFun := toUV
      left_inv := ⟨hto_invUV ▸ ContinuousMap.Homotopy.refl _⟩
      right_inv := ⟨{
        toFun := fun p => ⟨⟨hUV_raw p, (hUV_mem p).1⟩, (hUV_mem p).2⟩
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hUV_cont _) _
        map_zero_left := fun x => by
          apply Subtype.ext; apply Subtype.ext; funext z; dsimp only [hUV_raw]; simp
        map_one_left := fun x => by
          apply Subtype.ext; apply Subtype.ext; funext z; dsimp only [hUV_raw]; simp }⟩ }
  -- Step A: Deformation retraction UK ≃ₕ MK (where all cone apexes are 0)
  let MK : Set ↥XK := {x | ∀ j : Fin r2, x.1 (inr (j, none)) = 0}
  let r1_raw : ↥UK → Z → ℝ := fun x z =>
    match z with
    | inl v => x.1.1 (inl v)
    | inr (_, none) => 0
    | inr (j, some u) => x.1.1 (inr (j, some u)) / (1 - x.1.1 (inr (j, none)))
  have hr1_mem : ∀ x : ↥UK, r1_raw x ∈ XK ∧ ∀ j : Fin r2, r1_raw x (inr (j, none)) = 0 := by
    intro x
    refine ⟨?_, fun _ => rfl⟩
    by_cases hex : ∃ j0 : Fin r2, 0 < x.1.1 (inr (j0, none))
    · obtain ⟨j0, hj0⟩ := hex
      have hden : 0 < 1 - x.1.1 (inr (j0, none)) := sub_pos.mpr (x.2 j0)
      have honly := hVK_supp_only x.1 j0 hj0
      refine ⟨⟨fun z => ?_, ?_⟩, ?_⟩
      · cases z with
        | inl v => exact x.1.2.1.1 (inl v)
        | inr q =>
          rcases q with ⟨q1, o⟩
          cases o with
          | none => exact le_rfl
          | some u => exact div_nonneg (x.1.2.1.1 _) (le_of_lt (sub_pos.mpr (x.2 q1)))
      · rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun v _ => honly.1 v), zero_add,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j0]
        · rw [Fintype.sum_option]
          simp only [r1_raw, zero_add, ← Finset.sum_div]
          have htot := x.1.2.1.2
          rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun v _ => honly.1 v), zero_add,
            Fintype.sum_prod_type] at htot
          rw [Finset.sum_eq_single j0] at htot
          · rw [Fintype.sum_option] at htot
            have hrest : ∑ u : Fin m, x.1.1 (inr (j0, some u)) = 1 - x.1.1 (inr (j0, none)) := by linarith
            rw [hrest, div_self (ne_of_gt hden)]
          · intro j' _ hj'; rw [Fintype.sum_option]; simp [honly.2 j' hj']
          · intro h; exact absurd (Finset.mem_univ j0) h
        · intro j' _ hj'
          rw [Fintype.sum_option]
          simp [r1_raw, honly.2 j' hj']
        · intro h; exact absurd (Finset.mem_univ j0) h
      · obtain ⟨σK, hσK, hsupp⟩ := x.1.2.2
        refine ⟨σK, hσK, fun z hz => ?_⟩
        cases z with
        | inl v => exact hsupp (inl v) hz
        | inr q =>
          rcases q with ⟨q1, o⟩
          cases o with
          | none => exact absurd hz (lt_irrefl 0)
          | some u =>
            dsimp only [r1_raw] at hz
            exact hsupp _ ((div_pos_iff_of_pos_right (sub_pos.mpr (x.2 q1))).mp hz)
    · push Not at hex
      have heq : r1_raw x = x.1.1 := by
        funext z
        cases z with
        | inl _ => rfl
        | inr q =>
          rcases q with ⟨q1, o⟩
          have hq0 : x.1.1 (inr (q1, none)) = 0 := le_antisymm (hex q1) (x.1.2.1.1 _)
          cases o with
          | none => exact hq0.symm
          | some u => simp [r1_raw, hq0]
      rw [heq]; exact x.1.2
  have hr1_cont : Continuous r1_raw := by
    refine continuous_pi fun z => ?_
    cases z with
    | inl v => exact (continuous_apply (inl v : Z)).comp (continuous_subtype_val.comp continuous_subtype_val)
    | inr q =>
      rcases q with ⟨q1, o⟩
      cases o with
      | none => exact continuous_const
      | some u =>
        have hc1 : Continuous (fun x : ↥UK => x.1.1 (inr (q1, some u))) :=
          (continuous_apply (inr (q1, some u) : Z)).comp (continuous_subtype_val.comp continuous_subtype_val)
        have hc2 : Continuous (fun x : ↥UK => x.1.1 (inr (q1, none))) :=
          (continuous_apply (inr (q1, none) : Z)).comp (continuous_subtype_val.comp continuous_subtype_val)
        exact hc1.div (continuous_const.sub hc2) (fun x => sub_ne_zero.mpr (ne_of_gt (x.2 q1)))
  let r1Map : C(↥UK, ↥MK) :=
    ⟨fun x => ⟨⟨r1_raw x, (hr1_mem x).1⟩, (hr1_mem x).2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk hr1_cont _) _⟩
  let inclMK : C(↥MK, ↥UK) :=
    ⟨fun x => ⟨x.1, fun j => by rw [x.2 j]; norm_num⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have hr1_incl : r1Map.comp inclMK = ContinuousMap.id ↥MK := by
    ext x z
    cases z with
    | inl _ => rfl
    | inr q =>
      rcases q with ⟨q1, o⟩
      cases o with
      | none => exact (x.2 q1).symm
      | some u =>
        change x.1.1 (inr (q1, some u)) / (1 - x.1.1 (inr (q1, none))) = x.1.1 (inr (q1, some u))
        rw [x.2 q1]; simp
  let hU1_raw : unitInterval × ↥UK → Z → ℝ := fun p z =>
    (1 - (p.1 : ℝ)) * r1_raw p.2 z + (p.1 : ℝ) * p.2.1.1 z
  have hU1_mem : ∀ p : unitInterval × ↥UK, hU1_raw p ∈ XK ∧ ∀ j : Fin r2, hU1_raw p (inr (j, none)) < 1 := by
    intro ⟨t, x⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨⟨⟨fun z => add_nonneg (mul_nonneg (by linarith) ((hr1_mem x).1.1.1 z))
        (mul_nonneg ht0 (x.1.2.1.1 z)), ?_⟩, ?_⟩, ?_⟩
    · simp only [hU1_raw, Finset.sum_add_distrib, ← Finset.mul_sum, (hr1_mem x).1.1.2, x.1.2.1.2]
      ring
    · obtain ⟨σK, hσK, hsupp⟩ := x.1.2.2
      refine ⟨σK, hσK, fun z hz => ?_⟩
      by_cases hxpos : 0 < x.1.1 z
      · exact hsupp z hxpos
      · have hx0 : x.1.1 z = 0 := le_antisymm (le_of_not_gt hxpos) (x.1.2.1.1 z)
        dsimp only [hU1_raw] at hz
        rw [hx0, mul_zero, add_zero] at hz
        have hrpos : 0 < r1_raw x z := pos_of_mul_pos_right hz (by linarith)
        cases z with
        | inl v => exact absurd hrpos (by dsimp only [r1_raw]; linarith)
        | inr q =>
          rcases q with ⟨q1, o⟩
          cases o with
          | none => exact absurd hrpos (lt_irrefl 0)
          | some u =>
            dsimp only [r1_raw] at hrpos
            exact absurd ((div_pos_iff_of_pos_right (sub_pos.mpr (x.2 q1))).mp hrpos) (by linarith)
    · intro j
      dsimp only [hU1_raw, r1_raw]
      rw [mul_zero, zero_add]
      have hle := mul_le_of_le_one_left (x.1.2.1.1 (inr (j, none))) ht1
      linarith [x.2 j]
  have hU1_cont : Continuous hU1_raw := by
    refine continuous_pi fun z => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥UK => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_r : Continuous (fun p : unitInterval × ↥UK => r1_raw p.2 z) :=
      (continuous_apply z).comp (hr1_cont.comp continuous_snd)
    have hc_x : Continuous (fun p : unitInterval × ↥UK => p.2.1.1 z) :=
      (continuous_apply z).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub hc_t).mul hc_r).add (hc_t.mul hc_x)
  let eUK_MK : ↥UK ≃ₕ ↥MK :=
    { toFun := r1Map
      invFun := inclMK
      left_inv := ⟨{
        toFun := fun p => ⟨⟨hU1_raw p, (hU1_mem p).1⟩, (hU1_mem p).2⟩
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hU1_cont _) _
        map_zero_left := fun x => by
          apply Subtype.ext; apply Subtype.ext; funext z; dsimp only [hU1_raw]; simp [inclMK, r1Map]
        map_one_left := fun x => by
          apply Subtype.ext; apply Subtype.ext; funext z; dsimp only [hU1_raw]; simp }⟩
      right_inv := ⟨hr1_incl ▸ ContinuousMap.Homotopy.refl _⟩ }
  -- Step B: Slide retraction M_d ≃ₕ M_0 by induction on d ≤ m
  let Md : ℕ → Set ↥XK := fun d =>
    {x | (∀ j : Fin r2, x.1 (inr (j, none)) = 0) ∧
         (∀ (j : Fin r2) (u : Fin m), d ≤ u.1 → x.1 (inr (j, some u)) = 0)}
  let retrRaw : ∀ (d : ℕ), ↥(Md d) → Z → ℝ := fun d x z =>
    match z with
    | inl v => x.1.1 (inl v) + ∑ j : Fin r2, ∑ u : Fin m with u.1 < d ∧ f j u = v, x.1.1 (inr (j, some u))
    | inr _ => 0
  have hMd_slide : ∀ d : ℕ, d ≤ m →
      ∃ e : ↥(Md d) ≃ₕ ↥(Md 0), ∀ (x : ↥(Md d)) (z : Z), (e.toFun x).1.1 z = retrRaw d x z := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨ContinuousMap.HomotopyEquiv.refl ↥(Md 0), fun x z => ?_⟩
      change x.1.1 z = retrRaw 0 x z
      cases z with
      | inl v => simp [retrRaw]
      | inr q =>
        rcases q with ⟨q1, o⟩
        cases o with
        | none => exact x.2.1 q1
        | some u => exact x.2.2 q1 u (Nat.zero_le _)
    | succ d ih =>
      intro hdm
      have hd_lt : d < m := Nat.lt_of_succ_le hdm
      let ud : Fin m := ⟨d, hd_lt⟩
      obtain ⟨eIH, heIH⟩ := ih (Nat.le_of_succ_le hdm)
      let slide_raw : ↥(Md (d + 1)) → Z → ℝ := fun x z =>
        match z with
        | inl v => x.1.1 (inl v) + ∑ j : Fin r2, if f j ud = v then x.1.1 (inr (j, some ud)) else 0
        | inr (_, none) => 0
        | inr (j, some u) => if u = ud then 0 else x.1.1 (inr (j, some u))
      have hslide_homotopy_mem : ∀ (t : unitInterval) (x : ↥(Md (d + 1))),
          let w : Z → ℝ := fun z => (1 - (t : ℝ)) * slide_raw x z + (t : ℝ) * x.1.1 z
          w ∈ XK ∧ (∀ j, w (inr (j, none)) = 0) ∧
            (∀ (j : Fin r2) (u : Fin m), d + 1 ≤ u.1 → w (inr (j, some u)) = 0) := by
        intro t x w
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hslide_nn : ∀ z, 0 ≤ slide_raw x z := by
          intro z
          cases z with
          | inl v =>
            refine add_nonneg (x.1.2.1.1 _) (Finset.sum_nonneg fun j _ => ?_)
            split_ifs
            · exact x.1.2.1.1 _
            · exact le_rfl
          | inr q =>
            rcases q with ⟨q1, o⟩
            cases o with
            | none => exact le_rfl
            | some u =>
              dsimp only [slide_raw]
              split_ifs
              · exact le_rfl
              · exact x.1.2.1.1 _
        have hslide_sum : ∑ z : Z, slide_raw x z = 1 := by
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
          have hL : ∑ v : V, slide_raw x (inl v) =
              (∑ v : V, x.1.1 (inl v)) + ∑ j : Fin r2, x.1.1 (inr (j, some ud)) := by
            simp only [slide_raw, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_ite_eq Finset.univ (f j ud)]
            simp
          have hR : ∑ j : Fin r2, ∑ y : Option (Fin m), slide_raw x (inr (j, y)) =
              (∑ j : Fin r2, ∑ y : Option (Fin m), x.1.1 (inr (j, y))) -
              ∑ j : Fin r2, x.1.1 (inr (j, some ud)) := by
            have hstep : ∀ j : Fin r2,
                (∑ y : Option (Fin m), slide_raw x (inr (j, y))) + x.1.1 (inr (j, some ud)) =
                ∑ y : Option (Fin m), x.1.1 (inr (j, y)) := by
              intro j
              rw [Fintype.sum_option, Fintype.sum_option, x.2.1 j]
              simp only [slide_raw, zero_add]
              rw [← Finset.add_sum_erase Finset.univ (fun u : Fin m => x.1.1 (inr (j, some u))) (Finset.mem_univ ud)]
              rw [← Finset.add_sum_erase Finset.univ (fun u : Fin m => if u = ud then 0 else x.1.1 (inr (j, some u)))
                (Finset.mem_univ ud)]
              simp only [↓reduceIte, zero_add]
              have hrest : ∑ u ∈ Finset.univ.erase ud, (if u = ud then 0 else x.1.1 (inr (j, some u))) =
                  ∑ u ∈ Finset.univ.erase ud, x.1.1 (inr (j, some u)) :=
                Finset.sum_congr rfl fun u hu => if_neg (Finset.ne_of_mem_erase hu)
              rw [hrest]; ring
            have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hstep j
            rw [Finset.sum_add_distrib] at htot
            linarith
          have horig := x.1.2.1.2
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at horig
          linarith
        have hzero_none : ∀ j, w (inr (j, none)) = 0 := fun j => by
          simp [w, slide_raw, x.2.1 j]
        have hzero_ge : ∀ (j : Fin r2) (u : Fin m), d + 1 ≤ u.1 → w (inr (j, some u)) = 0 := fun j u hu => by
          have hne : u ≠ ud := fun h => by rw [h] at hu; simp [ud] at hu
          simp [w, slide_raw, hne, x.2.2 j u hu]
        refine ⟨⟨⟨fun z => add_nonneg (mul_nonneg (by linarith) (hslide_nn z)) (mul_nonneg ht0 (x.1.2.1.1 z)), ?_⟩, ?_⟩,
          hzero_none, hzero_ge⟩
        · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hslide_sum, x.1.2.1.2]; ring
        · by_cases hex : ∃ j0 : Fin r2, 0 < x.1.1 (inr (j0, some ud))
          · obtain ⟨j0, hj0⟩ := hex
            obtain ⟨σK, hσK, hsupp⟩ := x.1.2.2
            obtain ⟨σ, hσ, hudσ, hcase⟩ := hK_some hσK (hsupp _ hj0)
            let τK : Finset Z := (σ.filter (· ≤ ud)).image (fun u => inr (j0, some u)) ∪
              (σ.filter (ud ≤ ·)).image (inl ∘ f j0)
            have hτK_mem : τK ∈ K := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, Or.inr ⟨j0, σ, hσ, Or.inr ⟨ud, subset_rfl⟩⟩⟩
              exact ⟨inr (j0, some ud), Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨ud, Finset.mem_filter.mpr ⟨hudσ, le_rfl⟩, rfl⟩)⟩
            -- Note: no other j ≠ j0 can have positive weight at ud
            have hother_j : ∀ j' : Fin r2, j' ≠ j0 → x.1.1 (inr (j', some ud)) = 0 := by
              intro j' hj'
              by_contra hne
              have hm := hsupp _ (lt_of_le_of_ne (x.1.2.1.1 _) (Ne.symm hne))
              rcases hcase with hcone | ⟨k, _, hcyl⟩
              · rcases Finset.mem_insert.mp (hcone hm) with heq | himg
                · have hopt := (Prod.mk.inj (Sum.inr.inj heq)).2
                  cases hopt
                · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp himg
                  exact hj' (Prod.mk.inj (Sum.inr.inj hu)).1.symm
              · rcases Finset.mem_union.mp (hcyl hm) with h1 | h2
                · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp h1
                  exact hj' (Prod.mk.inj (Sum.inr.inj hu)).1.symm
                · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp h2
                  cases hu
            refine ⟨τK, hτK_mem, fun z hz => ?_⟩
            cases z with
            | inl v =>
              have hor : 0 < x.1.1 (inl v) ∨ 0 < ∑ j : Fin r2, if f j ud = v then x.1.1 (inr (j, some ud)) else 0 := by
                by_contra hno
                push Not at hno
                have h1 : x.1.1 (inl v) = 0 := le_antisymm hno.1 (x.1.2.1.1 _)
                have h2 : (∑ j : Fin r2, if f j ud = v then x.1.1 (inr (j, some ud)) else 0) = 0 :=
                  le_antisymm hno.2 (Finset.sum_nonneg fun j _ => by
                    split_ifs
                    · exact x.1.2.1.1 _
                    · exact le_rfl)
                dsimp only [w, slide_raw] at hz
                rw [h1, h2] at hz
                linarith
              rcases hor with hxv | hsumv
              · have hm := hsupp (inl v) hxv
                rcases hcase with hcone | ⟨k, hudk, hcyl⟩
                · rcases Finset.mem_insert.mp (hcone hm) with heq | himg
                  · cases heq
                  · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp himg
                    cases hu
                · rcases Finset.mem_union.mp (hcyl hm) with h1 | h2
                  · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp h1
                    cases hu
                  · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp h2
                    have hu'' := Finset.mem_filter.mp hu'
                    exact Finset.mem_union_right _ (Finset.mem_image.mpr
                      ⟨u', Finset.mem_filter.mpr ⟨hu''.1, hudk.trans hu''.2⟩, heq⟩)
              · have hfj0 : f j0 ud = v := by
                  by_contra hne
                  have hz0 : (∑ j : Fin r2, if f j ud = v then x.1.1 (inr (j, some ud)) else 0) = 0 := by
                    refine Finset.sum_eq_zero fun j _ => ?_
                    by_cases hjj0 : j = j0
                    · subst hjj0; simp [hne]
                    · simp [hother_j j hjj0]
                  linarith
                exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨ud, Finset.mem_filter.mpr ⟨hudσ, le_rfl⟩, by simp [Function.comp, hfj0]⟩)
            | inr q =>
              rcases q with ⟨q1, o⟩
              cases o with
              | none => rw [hzero_none q1] at hz; exact absurd hz (lt_irrefl 0)
              | some u =>
                have hxu : 0 < x.1.1 (inr (q1, some u)) := by
                  by_contra hno
                  have h0 : x.1.1 (inr (q1, some u)) = 0 := le_antisymm (le_of_not_gt hno) (x.1.2.1.1 _)
                  dsimp only [w, slide_raw] at hz
                  rw [h0] at hz
                  split_ifs at hz <;> linarith
                have hu_le : u ≤ ud := by
                  by_contra hgt
                  have hge : d + 1 ≤ u.1 := by
                    have : ud < u := lt_of_not_ge hgt
                    exact this
                  exact (ne_of_gt hxu) (x.2.2 q1 u hge)
                have hm := hsupp _ hxu
                rcases hcase with hcone | ⟨k, _, hcyl⟩
                · rcases Finset.mem_insert.mp (hcone hm) with heq | himg
                  · have hopt := (Prod.mk.inj (Sum.inr.inj heq)).2
                    cases hopt
                  · obtain ⟨u', hu'σ, heq⟩ := Finset.mem_image.mp himg
                    have hp := Prod.mk.inj (Sum.inr.inj heq)
                    have hq1 : j0 = q1 := hp.1
                    have hu'eq : u' = u := Option.some.inj hp.2
                    subst hq1; subst hu'eq
                    exact Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨u', Finset.mem_filter.mpr ⟨hu'σ, hu_le⟩, rfl⟩)
                · rcases Finset.mem_union.mp (hcyl hm) with h1 | h2
                  · obtain ⟨u', hu'f, heq⟩ := Finset.mem_image.mp h1
                    have hp := Prod.mk.inj (Sum.inr.inj heq)
                    have hq1 : j0 = q1 := hp.1
                    have hu'eq : u' = u := Option.some.inj hp.2
                    subst hq1; subst hu'eq
                    exact Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨u', Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu'f).1, hu_le⟩, rfl⟩)
                  · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
                    cases heq
          · push Not at hex
            have hslide_eq : slide_raw x = x.1.1 := by
              funext z
              cases z with
              | inl v =>
                dsimp only [slide_raw]
                have h0 : (∑ j : Fin r2, if f j ud = v then x.1.1 (inr (j, some ud)) else 0) = 0 :=
                  Finset.sum_eq_zero fun j _ => by
                    split_ifs
                    · exact le_antisymm (hex j) (x.1.2.1.1 _)
                    · rfl
                rw [h0, add_zero]
              | inr q =>
                rcases q with ⟨q1, o⟩
                cases o with
                | none => exact (x.2.1 q1).symm
                | some u =>
                  dsimp only [slide_raw]
                  split_ifs with hu
                  · subst hu; exact (le_antisymm (hex q1) (x.1.2.1.1 _)).symm
                  · rfl
            have hw_eq : w = x.1.1 := by funext z; dsimp only [w]; rw [hslide_eq]; ring
            rw [hw_eq]; exact x.1.2.2
      have hslide_cont : Continuous slide_raw := by
        refine continuous_pi fun z => ?_
        cases z with
        | inl v =>
          exact ((continuous_apply (inl v : Z)).comp (continuous_subtype_val.comp continuous_subtype_val)).add
            (continuous_finsetSum Finset.univ fun j _ => by
              split_ifs
              · exact (continuous_apply (inr (j, some ud) : Z)).comp (continuous_subtype_val.comp continuous_subtype_val)
              · exact continuous_const)
        | inr q =>
          rcases q with ⟨q1, o⟩
          cases o with
          | none => exact continuous_const
          | some u =>
            dsimp only [slide_raw]
            split_ifs
            · exact continuous_const
            · exact (continuous_apply (inr (q1, some u) : Z)).comp (continuous_subtype_val.comp continuous_subtype_val)
      let slideMap : C(↥(Md (d + 1)), ↥(Md d)) :=
        ⟨fun x =>
          have h0 := hslide_homotopy_mem 0 x
          have heq : (fun z => (1 - ((0 : unitInterval) : ℝ)) * slide_raw x z + ((0 : unitInterval) : ℝ) * x.1.1 z) =
              slide_raw x := by funext z; simp
          ⟨⟨slide_raw x, heq ▸ h0.1⟩, fun j => rfl, fun j u hu => by
            by_cases hud : u = ud
            · simp [slide_raw, hud]
            · have hge : d + 1 ≤ u.1 := by
                have hne : u.1 ≠ d := fun h => hud (Fin.ext h)
                omega
              simp [slide_raw, hud, x.2.2 j u hge]⟩,
          Continuous.subtype_mk (Continuous.subtype_mk hslide_cont _) _⟩
      let inclStep : C(↥(Md d), ↥(Md (d + 1))) :=
        ⟨fun x => ⟨x.1, x.2.1, fun j u hu => x.2.2 j u (Nat.le_of_succ_le hu)⟩,
          Continuous.subtype_mk continuous_subtype_val _⟩
      have hslide_incl : slideMap.comp inclStep = ContinuousMap.id ↥(Md d) := by
        ext x z
        cases z with
        | inl v =>
          change x.1.1 (inl v) + (∑ j : Fin r2, if f j ud = v then x.1.1 (inr (j, some ud)) else 0) = x.1.1 (inl v)
          have h0 : (∑ j : Fin r2, if f j ud = v then x.1.1 (inr (j, some ud)) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              split_ifs
              · exact x.2.2 j ud le_rfl
              · rfl
          rw [h0, add_zero]
        | inr q =>
          rcases q with ⟨q1, o⟩
          cases o with
          | none => exact (x.2.1 q1).symm
          | some u =>
            change (if u = ud then 0 else x.1.1 (inr (q1, some u))) = x.1.1 (inr (q1, some u))
            split_ifs with hu
            · subst hu; exact (x.2.2 q1 ud le_rfl).symm
            · rfl
      have hHstep_cont : Continuous (fun p : unitInterval × ↥(Md (d + 1)) => fun z : Z =>
          (1 - (p.1 : ℝ)) * slide_raw p.2 z + (p.1 : ℝ) * p.2.1.1 z) := by
        refine continuous_pi fun z => ?_
        have hc_t : Continuous (fun p : unitInterval × ↥(Md (d + 1)) => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hc_s : Continuous (fun p : unitInterval × ↥(Md (d + 1)) => slide_raw p.2 z) :=
          (continuous_apply z).comp (hslide_cont.comp continuous_snd)
        have hc_x : Continuous (fun p : unitInterval × ↥(Md (d + 1)) => p.2.1.1 z) :=
          (continuous_apply z).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
        exact ((continuous_const.sub hc_t).mul hc_s).add (hc_t.mul hc_x)
      let eStep : ↥(Md (d + 1)) ≃ₕ ↥(Md d) :=
        { toFun := slideMap
          invFun := inclStep
          left_inv := ⟨{
            toFun := fun p => ⟨⟨fun z => (1 - (p.1 : ℝ)) * slide_raw p.2 z + (p.1 : ℝ) * p.2.1.1 z,
              (hslide_homotopy_mem p.1 p.2).1⟩, (hslide_homotopy_mem p.1 p.2).2⟩
            continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hHstep_cont _) _
            map_zero_left := fun x => by
              apply Subtype.ext; apply Subtype.ext; funext z; simp [inclStep, slideMap]
            map_one_left := fun x => by
              apply Subtype.ext; apply Subtype.ext; funext z; simp }⟩
          right_inv := ⟨hslide_incl ▸ ContinuousMap.Homotopy.refl _⟩ }
      refine ⟨eStep.trans eIH, fun x z => ?_⟩
      change (eIH.toFun (slideMap x)).1.1 z = retrRaw (d + 1) x z
      rw [heIH (slideMap x) z]
      cases z with
      | inl v =>
        change (x.1.1 (inl v) + ∑ j : Fin r2, if f j ud = v then x.1.1 (inr (j, some ud)) else 0) +
            ∑ j : Fin r2, ∑ u : Fin m with u.1 < d ∧ f j u = v, (if u = ud then 0 else x.1.1 (inr (j, some u))) =
          x.1.1 (inl v) + ∑ j : Fin r2, ∑ u : Fin m with u.1 < d + 1 ∧ f j u = v, x.1.1 (inr (j, some u))
        rw [add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpart : (Finset.univ.filter fun u : Fin m => u.1 < d + 1 ∧ f j u = v) =
            (if f j ud = v then {ud} else ∅) ∪
            (Finset.univ.filter fun u : Fin m => u.1 < d ∧ f j u = v) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          split_ifs with hfv
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hlt, hfu⟩
              by_cases hud : u = ud
              · exact Or.inl hud
              · right
                have hne : u.1 ≠ d := fun h => hud (Fin.ext h)
                exact ⟨by omega, hfu⟩
            · rintro (rfl | ⟨hlt, hfu⟩)
              · exact ⟨by simp [ud], hfv⟩
              · exact ⟨by omega, hfu⟩
          · simp only [Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨hlt, hfu⟩
              have hne : u.1 ≠ d := by
                intro h
                have : u = ud := Fin.ext h
                subst this; exact hfv hfu
              exact ⟨by omega, hfu⟩
            · rintro ⟨hlt, hfu⟩; exact ⟨by omega, hfu⟩
        have hdisj : Disjoint (if f j ud = v then ({ud} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun u : Fin m => u.1 < d ∧ f j u = v) := by
          split_ifs
          · rw [Finset.disjoint_singleton_left]
            simp [ud]
          · exact Finset.disjoint_empty_left _
        rw [hpart, Finset.sum_union hdisj]
        congr 1
        · split_ifs <;> simp
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hne : u ≠ ud := fun h => by
            have := (Finset.mem_filter.mp hu).2.1
            rw [h] at this; simp [ud] at this
          simp [hne]
      | inr _ => rfl
  obtain ⟨eMm, heMm⟩ := hMd_slide m le_rfl
  -- Homeomorphisms MK ≃ₜ Md m and Md 0 ≃ₜ bdW n r1
  let eMK_Mm : ↥MK ≃ₜ ↥(Md m) :=
    { toFun := fun x => ⟨x.1, x.2, fun _ u hu => absurd u.2 (not_lt.mpr hu)⟩
      invFun := fun x => ⟨x.1, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  let eM0_W : ↥(Md 0) ≃ₜ ↥(bdW n r1) :=
    { toFun := fun x => ⟨fun v => x.1.1 (inl v), by
        refine ⟨⟨fun v => x.1.2.1.1 (inl v), ?_⟩, ?_⟩
        · have htot := x.1.2.1.2
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at htot
          have hr0 : ∑ j : Fin r2, ∑ y : Option (Fin m), x.1.1 (inr (j, y)) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [Fintype.sum_option, x.2.1 j, zero_add]
              exact Finset.sum_eq_zero fun u _ => x.2.2 j u (Nat.zero_le _)
          linarith
        · let τ : Finset V := Finset.univ.filter fun v => 0 < x.1.1 (inl v)
          have hτ_ne : τ.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            have hz : ∀ v : V, x.1.1 (inl v) = 0 := fun v => by
              by_contra hne
              have hm : v ∈ τ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ v, lt_of_le_of_ne (x.1.2.1.1 _) (Ne.symm hne)⟩
              rw [h] at hm; simp at hm
            have htot := x.1.2.1.2
            rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun v _ => hz v), zero_add,
              Fintype.sum_prod_type] at htot
            have hr0 : ∑ j : Fin r2, ∑ y : Option (Fin m), x.1.1 (inr (j, y)) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                rw [Fintype.sum_option, x.2.1 j, zero_add]
                exact Finset.sum_eq_zero fun u _ => x.2.2 j u (Nat.zero_le _)
            linarith
          obtain ⟨σK, hσK, hsupp⟩ := x.1.2.2
          have hKmem := (Finset.mem_filter.mp hσK).2.2
          have hτ_W : τ ∈ finW n r1 := by
            rcases hKmem with hW | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hW
              have hw' := (Finset.mem_filter.mp hw).2
              have hsub : τ ⊆ w := fun v hv => by
                have hm := hsupp (inl v) (Finset.mem_filter.mp hv).2
                obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hm
                exact (Sum.inl.inj heq) ▸ hv'
              rw [finW, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hτ_ne, (Finset.card_le_card hsub).trans hw'.2.1,
                fun a b ha hb => hw'.2.2 a b (hsub ha) (hsub hb)⟩
            · obtain ⟨v0, hv0⟩ := hτ_ne
              have hm := hcone (hsupp (inl v0) (Finset.mem_filter.mp hv0).2)
              rcases Finset.mem_insert.mp hm with heq | himg
              · cases heq
              · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp himg
                cases hu
            · have hw := (Finset.mem_filter.mp (hSf j σ hσ).2.2).2
              have hsub : τ ⊆ σ.image (f j) := fun v hv => by
                have hm := hcyl (hsupp (inl v) (Finset.mem_filter.mp hv).2)
                rcases Finset.mem_union.mp hm with h1 | h2
                · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp h1
                  cases hu
                · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
                  exact Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, Sum.inl.inj heq⟩
              rw [finW, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hτ_ne, (Finset.card_le_card hsub).trans hw.2.1,
                fun a b ha hb => hw.2.2 a b (hsub ha) (hsub hb)⟩
          exact ⟨τ, hτ_W, fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩⟩
      invFun := fun y => ⟨⟨Sum.elim y.1 (fun _ => 0), by
        refine ⟨⟨fun z => ?_, ?_⟩, ?_⟩
        · cases z with
          | inl v => exact y.2.1.1 v
          | inr _ => exact le_rfl
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
          exact y.2.1.2
        · obtain ⟨w, hw, hsupp⟩ := y.2.2
          refine ⟨w.image inl, ?_, fun z hz => ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1.image inl,
              Or.inl (Finset.mem_image_of_mem _ hw)⟩
          · cases z with
            | inl v => exact Finset.mem_image_of_mem _ (hsupp v hz)
            | inr _ => exact absurd hz (lt_irrefl 0)⟩, fun _ => rfl, fun _ _ _ => rfl⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext z
        cases z with
        | inl _ => rfl
        | inr q =>
          rcases q with ⟨q1, o⟩
          cases o with
          | none => exact (x.2.1 q1).symm
          | some u => exact (x.2.2 q1 u (Nat.zero_le _)).symm
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_pi fun v => (continuous_apply (inl v : Z)).comp
          ((continuous_subtype_val : Continuous fun x : ↥XK => x.1).comp
            (continuous_subtype_val : Continuous fun x : ↥(Md 0) => x.1))
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine continuous_pi fun z => ?_
        cases z with
        | inl v => exact (continuous_apply v).comp continuous_subtype_val
        | inr _ => exact continuous_const }
  let eUK_W : ↥UK ≃ₕ ↥(bdW n r1) :=
    eUK_MK.trans (eMK_Mm.toHomotopyEquiv.trans (eMm.trans eM0_W.toHomotopyEquiv))
  -- Exact pointwise identity: pinchW i (eUK_W (incl_U (invUV ⟨j, y⟩))) = hpf i j y
  have hpointwise : ∀ (i : Fin r1) (j : Fin r2),
      TopCat.ofHom (sigmaMkMap (fun j' => ↥(R j')) j) ≫
        TopCat.ofHom eUV.toFun ≫
        subspaceInclusionOfLE (Set.inter_subset_left : UK ∩ VK ⊆ UK) ≫
        TopCat.ofHom eUK_W.toFun ≫
        TopCat.ofHom (pinchW n r1 i) =
      TopCat.ofHom (hpf i j) := by
    intro i j
    ext y a
    have hvalW : ∀ v : V, (eUK_W.toFun ⟨(invUV ⟨j, y⟩).1, (invUV ⟨j, y⟩).2.1⟩).1 v =
        ∑ u : Fin m with f j u = v, y.1 u := by
      intro v
      have h1 : (eUK_W.toFun ⟨(invUV ⟨j, y⟩).1, (invUV ⟨j, y⟩).2.1⟩).1 v =
          (eMm.toFun (eMK_Mm (r1Map ⟨(invUV ⟨j, y⟩).1, (invUV ⟨j, y⟩).2.1⟩))).1.1 (inl v) := rfl
      rw [h1, heMm]
      change 0 + ∑ j' : Fin r2, ∑ u : Fin m with u.1 < m ∧ f j' u = v,
          (if j' = j then y.1 u / 2 else 0) / (1 - if j' = j then (1 / 2 : ℝ) else 0) =
        ∑ u : Fin m with f j u = v, y.1 u
      rw [zero_add]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hfilt : (Finset.univ.filter fun u : Fin m => u.1 < m ∧ f j u = v) =
            (Finset.univ.filter fun u : Fin m => f j u = v) := by
          ext u; simp [u.2]
        rw [hfilt]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
      · intro j' _ hj'
        exact Finset.sum_eq_zero fun u _ => by simp [hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    change (pinchW n r1 i (eUK_W.toFun ⟨(invUV ⟨j, y⟩).1, (invUV ⟨j, y⟩).2.1⟩)).1 a = (hpf i j y).1 a
    rw [hpf_eq i j y]
    cases a with
    | none =>
      dsimp only [pinchW, ContinuousMap.coe_mk]
      simp_rw [hvalW]
      rfl
    | some k =>
      dsimp only [pinchW, ContinuousMap.coe_mk]
      exact hvalW (some (i, k))
  -- Assemble all bijections to show Matrix.mulVec A is bijective
  obtain ⟨eB_simp⟩ := bdSimplex_homology_diag n (by omega)
  let eB : (integralSingularHomology n).obj (TopCat.of ↥(bdO n)) ≅ ModuleCat.of ℤ ℤ :=
    integralHomologyHomotopyIso (optionBdSimplex_homeo n).toHomotopyEquiv n ≪≫ eB_simp
  let hΨ_homeo : ∀ j : Fin r2, ↥(R j) ≃ₜ ↥(bdO n) := fun j => by
    haveI : CompactSpace ↥(R j) := compactSpace_simpRealFin m (S j)
    exact (hΨ j).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (hΨ j) (hΨbij j))
  let eHΨ : ∀ j : Fin r2, (integralSingularHomology n).obj (TopCat.of ↥(R j)) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(bdO n)) :=
    fun j => integralHomologyHomotopyIso (hΨ_homeo j).toHomotopyEquiv n
  have heHΨ_hom : ∀ j : Fin r2, (eHΨ j).hom = (integralSingularHomology n).map (TopCat.ofHom (hΨ j)) :=
    fun _ => rfl
  have h1_bij : Function.Bijective (fun v : Fin r2 → ℤ =>
      fun j : Fin r2 => (eHΨ j).inv.hom (eB.inv.hom (v j))) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun w j => eB.hom.hom ((eHΨ j).hom.hom (w j)), fun v => ?_, fun w => ?_⟩
    · funext j
      dsimp only
      have c1 := ConcreteCategory.congr_hom (eHΨ j).inv_hom_id (eB.inv.hom (v j))
      change (eHΨ j).hom.hom ((eHΨ j).inv.hom (eB.inv.hom (v j))) = eB.inv.hom (v j) at c1
      rw [c1]
      exact ConcreteCategory.congr_hom eB.inv_hom_id (v j)
    · funext j
      dsimp only
      have c1 := ConcreteCategory.congr_hom eB.hom_inv_id ((eHΨ j).hom.hom (w j))
      change eB.inv.hom (eB.hom.hom ((eHΨ j).hom.hom (w j))) = (eHΨ j).hom.hom (w j) at c1
      rw [c1]
      exact ConcreteCategory.congr_hom (eHΨ j).hom_inv_id (w j)
  have h2_bij := sigma_homology_bijective r2 (fun j => ↥(R j)) n (by omega)
  let eHUV := integralHomologyHomotopyIso eUV n
  have h3_bij : Function.Bijective eHUV.hom.hom :=
    Function.bijective_iff_has_inverse.mpr ⟨eHUV.inv.hom,
      fun x => ConcreteCategory.congr_hom eHUV.hom_inv_id x,
      fun y => ConcreteCategory.congr_hom eHUV.inv_hom_id y⟩
  haveI : ContractibleSpace ↥XK := hcontrK
  have h4_bij : Function.Bijective ((integralSingularHomology n).map
      (subspaceInclusionOfLE (Set.inter_subset_left : UK ∩ VK ⊆ UK))).hom :=
    openCover_homology_inclLeft_bijective UK VK hUK_open hVK_open hUKVK_univ n
      (integralSingularHomology_isZero_contractible ↥XK (n + 1) (Nat.succ_ne_zero n))
      (integralSingularHomology_isZero_contractible ↥XK n (by omega))
      hVK_zero
  let eHUW := integralHomologyHomotopyIso eUK_W n
  have h5_bij : Function.Bijective eHUW.hom.hom :=
    Function.bijective_iff_has_inverse.mpr ⟨eHUW.inv.hom,
      fun x => ConcreteCategory.congr_hom eHUW.hom_inv_id x,
      fun y => ConcreteCategory.congr_hom eHUW.inv_hom_id y⟩
  have h6_bij := wedge_pinch_bijective n r1 hn
  have h7_bij : Function.Bijective (fun w : Fin r1 → (integralSingularHomology n).obj (TopCat.of ↥(bdO n)) =>
      fun i : Fin r1 => eB.hom.hom (w i)) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun u i => eB.inv.hom (u i),
      fun w => funext fun i => ConcreteCategory.congr_hom eB.hom_inv_id (w i),
      fun u => funext fun i => ConcreteCategory.congr_hom eB.inv_hom_id (u i)⟩
  have hmulVec_eq : Matrix.mulVec A =
      (fun w : Fin r1 → (integralSingularHomology n).obj (TopCat.of ↥(bdO n)) => fun i => eB.hom.hom (w i)) ∘
      (fun z => fun i => ((integralSingularHomology n).map (TopCat.ofHom (pinchW n r1 i))).hom z) ∘
      eHUW.hom.hom ∘
      ((integralSingularHomology n).map (subspaceInclusionOfLE (Set.inter_subset_left : UK ∩ VK ⊆ UK))).hom ∘
      eHUV.hom.hom ∘
      (fun w : (∀ j : Fin r2, (integralSingularHomology n).obj (TopCat.of ↥(R j))) =>
        ∑ j : Fin r2, ((integralSingularHomology n).map
          (TopCat.ofHom (sigmaMkMap (fun j' => ↥(R j')) j))).hom (w j)) ∘
      (fun v : Fin r2 → ℤ => fun j : Fin r2 => (eHΨ j).inv.hom (eB.inv.hom (v j))) := by
    funext v i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomp_hom := congrArg (fun g => ((integralSingularHomology n).map g).hom ((eHΨ j).inv.hom (eB.inv.hom (v j))))
      (hpointwise i j)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp_hom
    have hdeg_ij : ((integralSingularHomology n).map (TopCat.ofHom (hpf i j))).hom
        ((eHΨ j).inv.hom (eB.inv.hom (v j))) =
        A i j • ((eHΨ j).hom.hom ((eHΨ j).inv.hom (eB.inv.hom (v j)))) :=
      ConcreteCategory.congr_hom (hdeg_eq i j) ((eHΨ j).inv.hom (eB.inv.hom (v j)))
    have hstep1 : eB.hom.hom (((integralSingularHomology n).map (TopCat.ofHom (pinchW n r1 i))).hom
      (((integralSingularHomology n).map (TopCat.ofHom eUK_W.toFun)).hom
        (((integralSingularHomology n).map (subspaceInclusionOfLE (Set.inter_subset_left : UK ∩ VK ⊆ UK))).hom
          (((integralSingularHomology n).map (TopCat.ofHom eUV.toFun)).hom
            (((integralSingularHomology n).map
              (TopCat.ofHom (sigmaMkMap (fun j' => ↥(R j')) j))).hom
                ((eHΨ j).inv.hom (eB.inv.hom (v j)))))))) =
        eB.hom.hom (A i j • ((eHΨ j).hom.hom ((eHΨ j).inv.hom (eB.inv.hom (v j))))) :=
      congrArg eB.hom.hom (hcomp_hom.trans hdeg_ij)
    have hstep2 : eB.hom.hom (A i j • ((eHΨ j).hom.hom ((eHΨ j).inv.hom (eB.inv.hom (v j))))) = A i j * v j := by
      have c1 := ConcreteCategory.congr_hom (eHΨ j).inv_hom_id (eB.inv.hom (v j))
      change (eHΨ j).hom.hom ((eHΨ j).inv.hom (eB.inv.hom (v j))) = eB.inv.hom (v j) at c1
      rw [c1, map_zsmul]
      have c2 := ConcreteCategory.congr_hom eB.inv_hom_id (v j)
      change eB.hom.hom (eB.inv.hom (v j)) = v j at c2
      rw [c2, zsmul_eq_mul, Int.cast_id]
    exact (hstep1.trans hstep2).symm
  rw [hmulVec_eq]
  exact h7_bij.comp (h6_bij.comp (h5_bij.comp (h4_bij.comp (h3_bij.comp (h2_bij.comp h1_bij)))))

end CellularBoundaryBijectivity

end

end OMA.P_mo_361723_R1_H4_R1_H1_R2_H3

theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H1_R2.H3 := by
  intro n r1 r2 m S f A hn
  dsimp only
  intro hSf hdeg hcontrK
  exact OMA.P_mo_361723_R1_H4_R1_H1_R2_H3.cellular_boundary_bijective
    n r1 r2 m S f A hn hSf hdeg hcontrK
