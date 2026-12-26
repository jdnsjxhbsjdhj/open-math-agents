import OMAStatements.S_mo_312420
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Homotopy.Basic

/-!
# Disproof of MathOverflow 312420

We refute both parts of Alexander Woo's question (MathOverflow 312420) on the rational singular
cohomology of singular non-compact complex quasi-projective varieties equipped with a paving by
affine spaces compatible with their irreducible components:

1. **Refutation of `TotalCohomologyRankEqCells`**: the surface `X₄ ⊆ ℙ⁴(ℂ)` cut out by
   `z₃ z₄ = 0` and `z₀ (z₃ + z₄) = z₁ z₂` with `[1 : 0 : 0 : 0 : 0]` removed is a singular
   non-compact complex quasi-projective surface admitting a 4-cell affine paving
   (`ℂ¹`, `ℂ¹`, `ℂ²`, `ℂ²`) compatible with both irreducible components, yet its rational singular
   Betti numbers satisfy `b₀(X₄) ≥ 1`, `b₁(X₄) ≥ 1`, and `b₂(X₄) ≥ 4`, so
   `∑ₖ dim_ℚ Hᵏ(X₄; ℚ) ≥ 6 > 4`.

2. **Refutation of `CohomologyRanksDetermined`**: letting `Z̄ ⊆ ℙ¹¹(ℂ)` be two copies of the
   two-point blowup `Bl_{p₁, p₂}(ℙ²)` glued along a chain of three `ℙ¹` boundary lines, removing
   either an interior node `p₁` (`Z_A`) or an outer endpoint `p₀` (`Z_B`) of the chain yields two
   singular non-compact complex quasi-projective surfaces with identical 5-cell compatible affine
   paving data (`ℂ¹`, `ℂ¹`, `ℂ¹`, `ℂ²`, `ℂ²`, both components of Krull dimension `2`, with the
   same cell-to-component incidences), yet `b₁(Z_A) ≥ 1` whereas `b₁(Z_B) = 0`.
-/

namespace MO312420

open OMA.S_mo_312420

section Cohomology

open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

noncomputable abbrev singularComplex (T : Type) [TopologicalSpace T] :
    ChainComplex (ModuleCat ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of T)

abbrev TopSimplex (k : ℕ) : Type := stdSimplex ℝ (Fin (k + 1))

def simplexV {k : ℕ} (i : Fin (k + 1)) : TopSimplex k :=
  ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp⟩

abbrev FChain (T : Type) [TopologicalSpace T] (k : ℕ) : Type :=
  C(TopSimplex k, T) →₀ ℚ

noncomputable def simplexFace {k : ℕ} (i : Fin (k + 2)) : C(TopSimplex k, TopSimplex (k + 1)) :=
  ⟨stdSimplex.map (SimplexCategory.δ i), stdSimplex.continuous_map (SimplexCategory.δ i)⟩

noncomputable def fBoundary {T : Type} [TopologicalSpace T] (k : ℕ) :
    FChain T (k + 1) →ₗ[ℚ] FChain T k :=
  Finsupp.linearCombination ℚ fun σ : C(TopSimplex (k + 1), T) =>
    ∑ i : Fin (k + 2), (-1 : ℚ) ^ (i : ℕ) • Finsupp.single (σ.comp (simplexFace i)) (1 : ℚ)

lemma fBoundary_single {T : Type} [TopologicalSpace T] (k : ℕ) (σ : C(TopSimplex (k + 1), T)) :
    fBoundary k (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), (-1 : ℚ) ^ (i : ℕ) • Finsupp.single (σ.comp (simplexFace i)) 1 := by
  simp [fBoundary]

noncomputable def fMap {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (k : ℕ) : FChain S k →ₗ[ℚ] FChain T k :=
  Finsupp.lmapDomain ℚ ℚ (fun σ : C(TopSimplex k, S) => f.comp σ)

lemma fMap_single {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (k : ℕ) (σ : C(TopSimplex k, S)) (a : ℚ) :
    fMap f k (Finsupp.single σ a) = Finsupp.single (f.comp σ) a :=
  Finsupp.mapDomain_single

lemma fBoundary_fMap {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (k : ℕ) (c : FChain S (k + 1)) :
    fBoundary k (fMap f (k + 1) c) = fMap f k (fBoundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ (1 : ℚ) := by simp
    rw [h1, map_smul, map_smul, map_smul, map_smul, fMap_single, fBoundary_single,
      fBoundary_single, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, fMap_single]; rfl

noncomputable def ssetSimplexEquiv (T : Type) [TopologicalSpace T] (k : ℕ) :
    (TopCat.toSSet.obj (TopCat.of T)) _⦋k⦌ ≃ C(TopSimplex k, T) where
  toFun s := ⟨fun x => s.down.hom ⟨x⟩, s.down.hom.continuous.comp continuous_uliftUp⟩
  invFun σ := ⟨TopCat.ofHom ⟨fun x => σ x.down, σ.continuous.comp continuous_uliftDown⟩⟩
  left_inv s := by cases s; rfl
  right_inv σ := by ext x; rfl

noncomputable def chainsToFChain (T : Type) [TopologicalSpace T] (k : ℕ) :
    SingularChains T k ⟶ ModuleCat.of ℚ (FChain T k) :=
  Sigma.desc (f := fun _ : (TopCat.toSSet.obj (TopCat.of T)) _⦋k⦌ => ModuleCat.of ℚ ℚ)
    fun s => ModuleCat.ofHom (Finsupp.lsingle (ssetSimplexEquiv T k s))

noncomputable def fChainToChainsMor (T : Type) [TopologicalSpace T] (k : ℕ) :
    ModuleCat.of ℚ (FChain T k) ⟶ SingularChains T k :=
  let f0 : (TopCat.toSSet.obj (TopCat.of T)) _⦋k⦌ → ModuleCat ℚ := fun _ => ModuleCat.of ℚ ℚ
  have h : ∐ f0 = SingularChains T k := rfl
  h ▸ ModuleCat.ofHom (Finsupp.linearCombination ℚ fun g : C(TopSimplex k, T) =>
    (Sigma.ι f0 ((ssetSimplexEquiv T k).symm g)).hom (1 : ℚ))

noncomputable def singularChainsIso (T : Type) [TopologicalSpace T] (k : ℕ) :
    SingularChains T k ≅ ModuleCat.of ℚ (FChain T k) where
  hom := chainsToFChain T k
  inv := fChainToChainsMor T k
  hom_inv_id := by
    let f0 : (TopCat.toSSet.obj (TopCat.of T)) _⦋k⦌ → ModuleCat ℚ := fun _ => ModuleCat.of ℚ ℚ
    let cMor : ∐ f0 ⟶ ModuleCat.of ℚ (FChain T k) := chainsToFChain T k
    let fMor : ModuleCat.of ℚ (FChain T k) ⟶ ∐ f0 := fChainToChainsMor T k
    show cMor ≫ fMor = 𝟙 (∐ f0)
    apply Sigma.hom_ext; intro s
    have h1 : Sigma.ι f0 s ≫ cMor =
        ModuleCat.ofHom (Finsupp.lsingle (ssetSimplexEquiv T k s)) := Sigma.ι_desc _ s
    rw [Category.comp_id, ← Category.assoc, h1]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (Finsupp.linearCombination ℚ fun g : C(TopSimplex k, T) =>
      (Sigma.ι f0 ((ssetSimplexEquiv T k).symm g)).hom (1 : ℚ))
        (Finsupp.single (ssetSimplexEquiv T k s) 1) = (Sigma.ι f0 s).hom 1
    rw [Finsupp.linearCombination_single, one_smul, Equiv.symm_apply_apply]
  inv_hom_id := by
    let f0 : (TopCat.toSSet.obj (TopCat.of T)) _⦋k⦌ → ModuleCat ℚ := fun _ => ModuleCat.of ℚ ℚ
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'; intro g
    apply LinearMap.ext_ring
    have h1 : (fChainToChainsMor T k).hom (Finsupp.single g 1) =
        (Sigma.ι f0 ((ssetSimplexEquiv T k).symm g)).hom (1 : ℚ) := by
      change (Finsupp.linearCombination ℚ fun g' : C(TopSimplex k, T) =>
        (Sigma.ι f0 ((ssetSimplexEquiv T k).symm g')).hom (1 : ℚ)) (Finsupp.single g 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
    have hdesc : Sigma.ι f0 ((ssetSimplexEquiv T k).symm g) ≫
        (chainsToFChain T k : ∐ f0 ⟶ ModuleCat.of ℚ (FChain T k)) =
        ModuleCat.ofHom (Finsupp.lsingle (ssetSimplexEquiv T k ((ssetSimplexEquiv T k).symm g))) :=
      Sigma.ι_desc _ ((ssetSimplexEquiv T k).symm g)
    have h2 := ConcreteCategory.congr_hom hdesc (1 : ℚ)
    change (chainsToFChain T k).hom ((fChainToChainsMor T k).hom (Finsupp.single g 1)) =
      Finsupp.single g 1
    rw [h1]
    exact h2.trans (by simp)

noncomputable def singularChainsEquiv (T : Type) [TopologicalSpace T] (k : ℕ) :
    (SingularChains T k : Type) ≃ₗ[ℚ] FChain T k :=
  (singularChainsIso T k).toLinearEquiv

lemma singularChainsEquiv_d (T : Type) [TopologicalSpace T] (k : ℕ)
    (x : SingularChains T (k + 1)) :
    singularChainsEquiv T k (((singularComplex T).d (k + 1) k).hom x) =
      fBoundary k (singularChainsEquiv T (k + 1) x) := by
  let f1 : (TopCat.toSSet.obj (TopCat.of T)) _⦋k + 1⦌ → ModuleCat ℚ := fun _ => ModuleCat.of ℚ ℚ
  let f0 : (TopCat.toSSet.obj (TopCat.of T)) _⦋k⦌ → ModuleCat ℚ := fun _ => ModuleCat.of ℚ ℚ
  let dMor : ∐ f1 ⟶ ∐ f0 := (singularComplex T).d (k + 1) k
  let c1 : ∐ f1 ⟶ ModuleCat.of ℚ (FChain T (k + 1)) := chainsToFChain T (k + 1)
  let c0 : ∐ f0 ⟶ ModuleCat.of ℚ (FChain T k) := chainsToFChain T k
  suffices h : dMor ≫ c0 = c1 ≫ ModuleCat.ofHom (fBoundary k) by
    exact ConcreteCategory.congr_hom h x
  have hd : dMor = ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      Sigma.desc (f := f1) (fun t =>
        Sigma.ι f0 ((TopCat.toSSet.obj (TopCat.of T)).δ i t)) := by
    simp [dMor, singularComplex, singularChainComplexFunctor, SSet.chainComplexFunctor,
      alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
    rfl
  apply Sigma.hom_ext; intro s
  have hrhs : Sigma.ι f1 s ≫ c1 ≫ ModuleCat.ofHom (fBoundary k) =
      ModuleCat.ofHom (Finsupp.lsingle (ssetSimplexEquiv T (k + 1) s)) ≫
        ModuleCat.ofHom (fBoundary k) := by
    rw [← Category.assoc]; congr 1; exact Sigma.ι_desc _ s
  rw [hrhs, hd, Preadditive.sum_comp, Preadditive.comp_sum]
  have hterm : ∀ i : Fin (k + 2),
      Sigma.ι f1 s ≫ ((-1 : ℤ) ^ (i : ℕ) • Sigma.desc (f := f1)
        (fun t => Sigma.ι f0 ((TopCat.toSSet.obj (TopCat.of T)).δ i t))) ≫ c0 =
      (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom
        (Finsupp.lsingle ((ssetSimplexEquiv T (k + 1) s).comp (simplexFace i))) := by
    intro i
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]; congr 1
    rw [← Category.assoc, Sigma.ι_desc]
    have hface : ssetSimplexEquiv T k ((TopCat.toSSet.obj (TopCat.of T)).δ i s) =
        (ssetSimplexEquiv T (k + 1) s).comp (simplexFace i) := by ext y; rfl
    rw [← hface]; exact Sigma.ι_desc _ _
  simp_rw [hterm]
  ext
  simp [fBoundary_single, zsmul_eq_mul]

lemma singularChainsEquiv_map {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (k : ℕ) (x : SingularChains S k) :
    singularChainsEquiv T k
        (((((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom f)).f k).hom x) =
      fMap f k (singularChainsEquiv S k x) := by
  let fS : (TopCat.toSSet.obj (TopCat.of S)) _⦋k⦌ → ModuleCat ℚ := fun _ => ModuleCat.of ℚ ℚ
  let fT : (TopCat.toSSet.obj (TopCat.of T)) _⦋k⦌ → ModuleCat ℚ := fun _ => ModuleCat.of ℚ ℚ
  let mMor : ∐ fS ⟶ ∐ fT :=
    (((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).f k
  let cS : ∐ fS ⟶ ModuleCat.of ℚ (FChain S k) := chainsToFChain S k
  let cT : ∐ fT ⟶ ModuleCat.of ℚ (FChain T k) := chainsToFChain T k
  suffices h : mMor ≫ cT = cS ≫ ModuleCat.ofHom (fMap f k) by
    exact ConcreteCategory.congr_hom h x
  apply Sigma.hom_ext; intro s
  have hm : Sigma.ι fS s ≫ mMor =
      Sigma.ι fT ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋k⦌) s) :=
    Sigma.ι_desc _ s
  rw [← Category.assoc, hm, ← Category.assoc]
  have h1 : Sigma.ι fT ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋k⦌) s) ≫ cT =
      ModuleCat.ofHom (Finsupp.lsingle
        (ssetSimplexEquiv T k ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋k⦌) s))) :=
    Sigma.ι_desc _ _
  have h2 : Sigma.ι fS s ≫ cS = ModuleCat.ofHom (Finsupp.lsingle (ssetSimplexEquiv S k s)) :=
    Sigma.ι_desc _ _
  rw [h1, h2]
  ext
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Finsupp.lsingle_apply, fMap_single]
  rfl

lemma fBoundary_comp_fBoundary (T : Type) [TopologicalSpace T] (k : ℕ) (c : FChain T (k + 2)) :
    fBoundary k (fBoundary (k + 1) c) = 0 := by
  let x : SingularChains T (k + 2) := (singularChainsEquiv T (k + 2)).symm c
  have hx : singularChainsEquiv T (k + 2) x = c :=
    (singularChainsEquiv T (k + 2)).apply_symm_apply c
  let y : SingularChains T (k + 1) := ((singularComplex T).d (k + 2) (k + 1)).hom x
  have h1 : fBoundary (k + 1) c = singularChainsEquiv T (k + 1) y := by
    rw [← hx, ← singularChainsEquiv_d T (k + 1) x]
  have h2 : fBoundary k (singularChainsEquiv T (k + 1) y) =
      singularChainsEquiv T k (((singularComplex T).d (k + 1) k).hom y) :=
    (singularChainsEquiv_d T k y).symm
  have hdd : ((singularComplex T).d (k + 1) k).hom y = (0 : SingularChains T k) :=
    ConcreteCategory.congr_hom ((singularComplex T).d_comp_d (k + 2) (k + 1) k) x
  rw [h1, h2, hdd, map_zero]

lemma fMap_homotopic {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {f g : C(S, T)} (H : ContinuousMap.Homotopic f g) (k : ℕ)
    (z : FChain S (k + 1)) (hz : fBoundary k z = 0) :
    ∃ w : FChain T (k + 2), fBoundary (k + 1) w = fMap f (k + 1) z - fMap g (k + 1) z := by
  rcases H with ⟨h⟩
  let hTop : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) :=
    { toContinuousMap := h.toContinuousMap
      map_zero_left := h.apply_zero
      map_one_left := h.apply_one }
  let ch := hTop.singularChainComplexFunctorObjMap (ModuleCat.of ℚ ℚ)
  have heq := ch.comm (k + 1)
  rw [dNext_eq ch.hom (show (ComplexShape.down ℕ).Rel (k + 1) k by simp),
    prevD_eq ch.hom (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) by simp)] at heq
  set x := (singularChainsEquiv S (k + 1)).symm z
  have hx : singularChainsEquiv S (k + 1) x = z :=
    (singularChainsEquiv S (k + 1)).apply_symm_apply z
  have hdx : ((singularComplex S).d (k + 1) k).hom x = 0 := by
    apply (singularChainsEquiv S k).injective
    rw [singularChainsEquiv_d, hx, hz]; exact ((singularChainsEquiv S k).map_zero).symm
  have h1 := ConcreteCategory.congr_hom heq x
  let w0 : SingularChains T (k + 2) := (ch.hom (k + 1) (k + 2)).hom x
  refine ⟨singularChainsEquiv T (k + 2) w0, ?_⟩
  let fx : SingularChains T (k + 1) :=
    ((((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom f)).f (k + 1)).hom x
  let gx : SingularChains T (k + 1) :=
    ((((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom g)).f (k + 1)).hom x
  have hfg : fMap f (k + 1) z - fMap g (k + 1) z =
      singularChainsEquiv T (k + 1) (fx - gx) := by
    rw [map_sub, ← hx, ← singularChainsEquiv_map f (k + 1) x,
      ← singularChainsEquiv_map g (k + 1) x]
  rw [← singularChainsEquiv_d T (k + 1) w0, hfg]
  apply congrArg (singularChainsEquiv T (k + 1))
  have h2 : ((((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom f)).f (k + 1)).hom x =
      ((ch.hom k (k + 1)).hom (((singularComplex S).d (k + 1) k).hom x)) +
      (((singularComplex T).d (k + 2) (k + 1)).hom ((ch.hom (k + 1) (k + 2)).hom x)) +
      ((((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom g)).f (k + 1)).hom x := by
    exact h1
  rw [hdx, map_zero, zero_add] at h2
  exact eq_sub_of_add_eq h2.symm

/-! ### Rank bounds for singular cohomology via `FChain` -/

lemma one_le_rank_zero (T : Type) [TopologicalSpace T] [Nonempty T] :
    (1 : Cardinal) ≤ singularCohomologyRank T 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty T›
  let aug : FChain T 0 →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))
  let φ : Module.Dual ℚ (SingularChains T 0) := aug.comp (singularChainsEquiv T 0).toLinearMap
  have haug_bd : ∀ c : FChain T 1, aug (fBoundary 0 c) = 0 := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single σ a =>
      have hsc : Finsupp.single σ a = a • Finsupp.single σ (1 : ℚ) := by simp
      rw [hsc, map_smul, map_smul, fBoundary_single, Fin.sum_univ_two]
      simp [aug]
  have hφ : φ ∈ LinearMap.ker (singularCoboundary T 0) := by
    ext x
    change aug (singularChainsEquiv T 0 (((singularComplex T).d 1 0).hom x)) = 0
    rw [singularChainsEquiv_d]; exact haug_bd _
  have hne : (Submodule.Quotient.mk ⟨φ, hφ⟩ :
      LinearMap.ker (singularCoboundary T 0) ⧸ singularCoboundaries T 0) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    simp only [singularCoboundaries, Submodule.mem_bot, Subtype.ext_iff] at h0
    have := LinearMap.congr_fun h0
      ((singularChainsEquiv T 0).symm (Finsupp.single (ContinuousMap.const _ x₀) 1))
    simp [φ, aug] at this
  have hli : LinearIndependent ℚ
      (fun _ : Unit => (Submodule.Quotient.mk ⟨φ, hφ⟩ :
        LinearMap.ker (singularCoboundary T 0) ⧸ singularCoboundaries T 0)) :=
    Fintype.linearIndependent_iff.mpr fun a ha _ => by
      simp only [Fintype.sum_unique, smul_eq_zero] at ha
      exact ha.resolve_right hne
  simpa [singularCohomologyRank] using hli.cardinal_lift_le_rank

lemma natCast_le_rank_succ {T : Type} [TopologicalSpace T] (m n : ℕ)
    (z : Fin n → FChain T (m + 1))
    (hz : ∀ i, fBoundary m (z i) = 0)
    (hind : ∀ c : Fin n → ℚ,
      (∃ w : FChain T (m + 2), fBoundary (m + 1) w = ∑ i, c i • z i) → c = 0) :
    (n : Cardinal) ≤ singularCohomologyRank T (m + 1) := by
  let K := LinearMap.ker (fBoundary (T := T) m)
  let B : Submodule ℚ K := (LinearMap.range (fBoundary (T := T) (m + 1))).comap K.subtype
  let cls : Fin n → K ⧸ B := fun i => Submodule.Quotient.mk ⟨z i, hz i⟩
  have hli : LinearIndependent ℚ cls := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcz : fBoundary m (∑ i, c i • z i) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hz i, smul_zero]
    have hmem : (⟨∑ i, c i • z i, hcz⟩ : K) ∈ B := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have hmk : (Submodule.Quotient.mk ⟨∑ i, c i • z i, hcz⟩ : K ⧸ B) = ∑ i, c i • cls i := by
        have heq : (⟨∑ i, c i • z i, hcz⟩ : K) = ∑ i, c i • (⟨z i, hz i⟩ : K) := by ext; simp
        rw [heq]; exact map_sum B.mkQ _ _ |>.trans (Finset.sum_congr rfl fun i _ =>
          map_smul B.mkQ (c i) ⟨z i, hz i⟩)
      rw [hmk, hc]
    rcases hmem with ⟨w, hw⟩
    exact congrFun (hind c ⟨w, hw⟩)
  -- Build a surjective linear map `H^{m+1}(T; ℚ) →ₗ[ℚ] (Fin n → ℚ)`
  let ev : LinearMap.ker (singularCoboundary T (m + 1)) →ₗ[ℚ] (Fin n → ℚ) :=
    LinearMap.pi fun i =>
      { toFun := fun φ => φ.1 ((singularChainsEquiv T (m + 1)).symm (z i))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hker : singularCoboundaries T (m + 1) ≤ LinearMap.ker ev := by
    rintro ⟨φ, hφ⟩ hmem
    rcases hmem with ⟨ψ, hψ⟩
    change singularCoboundary T m ψ = φ at hψ
    subst hψ
    ext i
    change ψ (((singularComplex T).d (m + 1) m).hom
      ((singularChainsEquiv T (m + 1)).symm (z i))) = 0
    have hd : ((singularComplex T).d (m + 1) m).hom
        ((singularChainsEquiv T (m + 1)).symm (z i)) = 0 := by
      apply (singularChainsEquiv T m).injective
      rw [singularChainsEquiv_d, (singularChainsEquiv T (m + 1)).apply_symm_apply, hz i]
      exact ((singularChainsEquiv T m).map_zero).symm
    rw [hd]; exact ψ.map_zero
  let desc := (singularCoboundaries T (m + 1)).liftQ ev hker
  have hsurj : Function.Surjective desc := by
    intro v
    let bcls := Module.Basis.span hli
    let g₀ : Submodule.span ℚ (Set.range cls) →ₗ[ℚ] ℚ := bcls.constr ℚ v
    obtain ⟨g₁, hg₁⟩ := g₀.exists_extend
    let g₂ : K →ₗ[ℚ] ℚ := g₁.comp B.mkQ
    obtain ⟨g₃, hg₃⟩ := g₂.exists_extend
    let φ : Module.Dual ℚ (SingularChains T (m + 1)) :=
      g₃.comp (singularChainsEquiv T (m + 1)).toLinearMap
    have hφ : φ ∈ LinearMap.ker (singularCoboundary T (m + 1)) := by
      ext x
      change g₃ (singularChainsEquiv T (m + 1)
        (((singularComplex T).d (m + 2) (m + 1)).hom x)) = 0
      rw [singularChainsEquiv_d]
      set w := fBoundary (m + 1) (singularChainsEquiv T (m + 2) x)
      have hwK : w ∈ K := fBoundary_comp_fBoundary T m (singularChainsEquiv T (m + 2) x)
      have h3 : g₃ w = g₂ ⟨w, hwK⟩ := LinearMap.congr_fun hg₃ ⟨w, hwK⟩
      rw [h3]
      have hwB : (⟨w, hwK⟩ : K) ∈ B := ⟨singularChainsEquiv T (m + 2) x, rfl⟩
      change g₁ (Submodule.Quotient.mk ⟨w, hwK⟩) = 0
      rw [(Submodule.Quotient.mk_eq_zero B).mpr hwB, map_zero]
    refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, ?_⟩
    ext i
    simp only [desc, Submodule.liftQ_apply, ev, LinearMap.pi_apply, LinearMap.coe_mk,
      AddHom.coe_mk, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    have h3 : g₃ (z i) = g₂ ⟨z i, hz i⟩ := LinearMap.congr_fun hg₃ ⟨z i, hz i⟩
    rw [h3]
    change g₁ (cls i) = v i
    have h1 : g₁ (cls i) = g₀ (bcls i) := by
      simpa [bcls, Module.Basis.span_apply] using
        LinearMap.congr_fun hg₁ ⟨cls i, Submodule.subset_span ⟨i, rfl⟩⟩
    rw [h1]
    exact bcls.constr_basis ℚ v i
  have hle := LinearMap.lift_rank_le_of_surjective desc hsurj
  simpa [singularCohomologyRank] using hle

def H1Trivial (T : Type) [TopologicalSpace T] : Prop :=
  ∀ z : FChain T 1, fBoundary 0 z = 0 → ∃ w : FChain T 2, fBoundary 1 w = z

lemma rank_one_eq_zero_of_h1Trivial {T : Type} [TopologicalSpace T] (h : H1Trivial T) :
    singularCohomologyRank T 1 = 0 := by
  suffices hzero : ∀ q : LinearMap.ker (singularCoboundary T 1) ⧸ singularCoboundaries T 1,
      q = 0 by
    have : Subsingleton (LinearMap.ker (singularCoboundary T 1) ⧸ singularCoboundaries T 1) :=
      ⟨fun a b => (hzero a).trans (hzero b).symm⟩
    exact rank_subsingleton' ℚ _
  intro q
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  let α : FChain T 1 →ₗ[ℚ] ℚ := φ.comp (singularChainsEquiv T 1).symm.toLinearMap
  have hker : LinearMap.ker (fBoundary (T := T) 0) ≤ LinearMap.ker α := by
    intro z hz
    obtain ⟨w, rfl⟩ := h z hz
    have h0 := LinearMap.congr_fun hφ ((singularChainsEquiv T 2).symm w)
    have hd : ((singularComplex T).d 2 1).hom ((singularChainsEquiv T 2).symm w) =
        (singularChainsEquiv T 1).symm (fBoundary 1 w) := by
      apply (singularChainsEquiv T 1).injective
      simp [singularChainsEquiv_d]
    change φ (((singularComplex T).d 2 1).hom ((singularChainsEquiv T 2).symm w)) = 0 at h0
    rwa [hd] at h0
  let β₀ : LinearMap.range (fBoundary (T := T) 0) →ₗ[ℚ] ℚ :=
    ((LinearMap.ker (fBoundary (T := T) 0)).liftQ α hker).comp
      (fBoundary (T := T) 0).quotKerEquivRange.symm.toLinearMap
  obtain ⟨β, hβ⟩ := β₀.exists_extend
  refine ⟨β.comp (singularChainsEquiv T 0).toLinearMap, ?_⟩
  ext x
  change β (singularChainsEquiv T 0 (((singularComplex T).d 1 0).hom x)) = φ x
  rw [singularChainsEquiv_d]
  set z := singularChainsEquiv T 1 x
  have h1 : β (fBoundary 0 z) = β₀ ⟨fBoundary 0 z, ⟨z, rfl⟩⟩ :=
    LinearMap.congr_fun hβ ⟨fBoundary 0 z, ⟨z, rfl⟩⟩
  rw [h1]
  have h2 : (fBoundary (T := T) 0).quotKerEquivRange.symm ⟨fBoundary 0 z, ⟨z, rfl⟩⟩ =
      Submodule.Quotient.mk z :=
    (fBoundary (T := T) 0).quotKerEquivRange.injective
      (by rw [LinearEquiv.apply_symm_apply]; rfl)
  change ((LinearMap.ker (fBoundary (T := T) 0)).liftQ α hker)
    ((fBoundary (T := T) 0).quotKerEquivRange.symm ⟨fBoundary 0 z, ⟨z, rfl⟩⟩) = φ x
  rw [h2]; simp [α, z]

/-! ### Circle winding 1-cocycle and `b_1 ≥ 1` -/

lemma circle_exp_eq_iff (a b : ℝ) :
    Circle.exp a = Circle.exp b ↔ ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  rw [← Circle.coe_inj, Circle.coe_exp, Circle.coe_exp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : ((a : ℂ) - b) * Complex.I = (k * (2 * Real.pi) : ℂ) * Complex.I := by
      linear_combination hk
    have h2 := mul_right_cancel₀ Complex.I_ne_zero this
    exact_mod_cast h2
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (a : ℂ) - b = k * (2 * Real.pi) := by exact_mod_cast hk
    linear_combination h2 * Complex.I

lemma continuous_arg_near_one :
    ContinuousOn Complex.arg (Metric.ball (1 : ℂ) 1) := by
  intro z hz
  refine (Complex.continuousAt_arg ?_).continuousWithinAt
  rw [Complex.mem_slitPlane_iff]; left
  have h1 : ‖z - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h2 := abs_le.mp (Complex.abs_re_le_norm (z - 1))
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith

lemma circle_exp_arg (u : Circle) :
    Circle.exp (Complex.arg (u : ℂ)) = u := by
  apply Subtype.ext
  have h1 := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  simp only [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
  rw [Circle.coe_exp]; exact h1

/-- Every continuous map from a standard simplex `TopSimplex k` to `Circle` admits a continuous
real lift along `Circle.exp`. -/
lemma simplex_lift_circle {k : ℕ} (σ : C(TopSimplex k, Circle)) :
    ∃ g : C(TopSimplex k, ℝ), ∀ x, Circle.exp (g x) = σ x := by
  let x₀ : TopSimplex k := simplexV 0
  have hconv : Convex ℝ (stdSimplex ℝ (Fin (k + 1))) := convex_stdSimplex ℝ (Fin (k + 1))
  let ray : unitInterval × TopSimplex k → TopSimplex k := fun p =>
    ⟨(1 - (p.1 : ℝ)) • x₀.1 + (p.1 : ℝ) • p.2.1,
      hconv x₀.2 p.2.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)⟩
  have hray : Continuous ray := by fun_prop
  let F : unitInterval × TopSimplex k → ℂ := fun p => (σ (ray p) : ℂ)
  have hF : UniformContinuous F :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp (σ.continuous.comp
      hray))
  rw [Metric.uniformContinuous_iff] at hF
  obtain ⟨δ, hδ, hFδ⟩ := hF 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < 1 / δ := div_pos zero_lt_one hδ
    have : (0 : ℝ) < N := lt_trans this hN
    exact_mod_cast this
  have hstep : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ (by exact_mod_cast hNpos)]
    rwa [div_lt_iff₀ hδ, mul_comm] at hN
  let pt (m : ℕ) (x : TopSimplex k) : unitInterval × TopSimplex k :=
    (⟨min ((m : ℝ) / N) 1, by positivity, min_le_right _ _⟩, x)
  have hpt_cont (m : ℕ) : Continuous (pt m) := by
    refine Continuous.prodMk continuous_const continuous_id
  have hclose (m : ℕ) (x : TopSimplex k) :
      ‖((σ (ray (pt (m + 1) x)) * (σ (ray (pt m x)))⁻¹ : Circle) : ℂ) - 1‖ < 1 := by
    have hd : dist (pt (m + 1) x) (pt m x) < δ := by
      have hd1 : dist (pt (m + 1) x) (pt m x) =
          |min (((m + 1 : ℕ) : ℝ) / N) 1 - min ((m : ℝ) / N) 1| := by
        simp [pt, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
      rw [hd1]
      have h1 : (m : ℝ) / N ≤ ((m + 1 : ℕ) : ℝ) / N := by gcongr; linarith
      have h2 : min (((m + 1 : ℕ) : ℝ) / N) 1 - min ((m : ℝ) / N) 1 ≤
          ((m + 1 : ℕ) : ℝ) / N - (m : ℝ) / N := by
        cases le_total (((m + 1 : ℕ) : ℝ) / N) 1 <;> cases le_total ((m : ℝ) / N) 1 <;>
          simp only [min_eq_left, min_eq_right, *] <;> linarith
      have h3 : 0 ≤ min (((m + 1 : ℕ) : ℝ) / N) 1 - min ((m : ℝ) / N) 1 :=
        sub_nonneg.mpr (min_le_min_right 1 h1)
      have h4 : ((m + 1 : ℕ) : ℝ) / N - (m : ℝ) / N = 1 / N := by push_cast; ring
      rw [abs_of_nonneg h3]; linarith
    have hf : ‖F (pt (m + 1) x) - F (pt m x)‖ < 1 := by
      simpa [dist_eq_norm] using hFδ hd
    have hmul : ((σ (ray (pt (m + 1) x)) * (σ (ray (pt m x)))⁻¹ : Circle) : ℂ) - 1 =
        (F (pt (m + 1) x) - F (pt m x)) * ((σ (ray (pt m x)))⁻¹ : Circle) := by
      simp [F, sub_mul]
    rw [hmul, norm_mul, Circle.norm_coe, mul_one]
    exact hf
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (σ x₀)
  let liftStep : ℕ → C(TopSimplex k, ℝ) := fun m =>
    Nat.rec ⟨fun _ => θ₀, continuous_const⟩
      (fun j prev =>
        ⟨fun x => prev x +
            Complex.arg (((σ (ray (pt (j + 1) x)) * (σ (ray (pt j x)))⁻¹ : Circle) : ℂ)),
         prev.continuous.add <| continuous_arg_near_one.comp_continuous
           (continuous_subtype_val.comp <|
             (σ.continuous.comp (hray.comp (hpt_cont (j + 1)))).mul
               (σ.continuous.comp (hray.comp (hpt_cont j))).inv)
           (fun x => Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hclose j x))⟩) m
  have hlift : ∀ m x, Circle.exp (liftStep m x) = σ (ray (pt m x)) := by
    intro m; induction m with
    | zero =>
      intro x
      have : ray (pt 0 x) = x₀ := by ext i; simp [ray, pt]
      simp [liftStep, this, hθ₀]
    | succ j ih =>
      intro x
      change Circle.exp (liftStep j x + _) = _
      rw [Circle.exp_add, ih x, circle_exp_arg _, mul_comm (σ (ray (pt j x))), inv_mul_cancel_right]
  refine ⟨liftStep N, fun x => ?_⟩
  rw [hlift N x]
  have hN1 : (N : ℝ) / N = 1 := div_self (by exact_mod_cast hNpos.ne')
  have : ray (pt N x) = x := by ext i; simp [ray, pt, hN1]
  rw [this]

lemma lift_diff_unique {k : ℕ} {g₁ g₂ : C(TopSimplex k, ℝ)}
    (h : ∀ x, Circle.exp (g₁ x) = Circle.exp (g₂ x)) (x y : TopSimplex k) :
    g₁ y - g₁ x = g₂ y - g₂ x := by
  have hdiff : ∀ z, ∃ m : ℤ, (g₁ z - g₂ z) / (2 * Real.pi) = m := by
    intro z
    obtain ⟨m, hm⟩ := (circle_exp_eq_iff _ _).mp (h z)
    refine ⟨m, ?_⟩
    rw [div_eq_iff (by positivity)]; exact hm
  let q : TopSimplex k → ℝ := fun z => (g₁ z - g₂ z) / (2 * Real.pi)
  have hq : Continuous q := (g₁.continuous.sub g₂.continuous).div_const _
  have hconn : _root_.IsPreconnected (Set.range q) := isPreconnected_range hq
  have hqx_eq : q y = q x := by
    by_contra hne
    obtain ⟨mx, hmx⟩ := hdiff x
    obtain ⟨my, hmy⟩ := hdiff y
    wlog hlt : q x < q y generalizing x y mx my
    · exact this y x (Ne.symm hne) my hmy mx hmx (lt_of_le_of_ne (not_lt.mp hlt) hne)
    have hm_lt : mx < my := by
      have : (mx : ℝ) < my := by linarith
      exact_mod_cast this
    have hmid : (mx : ℝ) + 1 / 2 ∈ Set.Icc (q x) (q y) := by
      have : (mx : ℝ) + 1 ≤ my := by exact_mod_cast hm_lt
      constructor <;> linarith
    have hmem : (mx : ℝ) + 1 / 2 ∈ Set.range q :=
      IsPreconnected.Icc_subset hconn (Set.mem_range_self x) (Set.mem_range_self y) hmid
    rcases hmem with ⟨z, hz⟩
    obtain ⟨mz, hmz⟩ := hdiff z
    have h1 : (mz : ℝ) = (mx : ℝ) + 1 / 2 := by linarith
    have h2 : (2 * mz : ℤ) = 2 * mx + 1 := by
      have : ((2 * mz : ℤ) : ℝ) = ((2 * mx + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have h2 : g₁ y - g₂ y = g₁ x - g₂ x := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have := (div_eq_div_iff hpi hpi).mp hqx_eq
    exact mul_right_cancel₀ hpi this
  linarith

noncomputable def circleWind1 (σ : C(TopSimplex 1, Circle)) : ℝ :=
  let g := (simplex_lift_circle σ).choose
  g (simplexV 1) - g (simplexV 0)

lemma circleWind1_eq_of_lift (σ : C(TopSimplex 1, Circle)) (g : C(TopSimplex 1, ℝ))
    (hg : ∀ x, Circle.exp (g x) = σ x) :
    circleWind1 σ = g (simplexV 1) - g (simplexV 0) :=
  lift_diff_unique (fun x => by rw [(simplex_lift_circle σ).choose_spec x, hg x]) _ _

noncomputable def circleWind : FChain Circle 1 →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ circleWind1

lemma simplexFace_apply {k : ℕ} (i : Fin (k + 2)) (x : TopSimplex k) (j : Fin (k + 2)) :
    (simplexFace i x).1 j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.succAbove r = j), x.1 r := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.1 j = _
  rw [FunOnFinite.linearMap_apply_apply]

lemma simplexFace_simplexV {k : ℕ} (i : Fin (k + 2)) (r : Fin (k + 1)) :
    simplexFace i (simplexV r) = simplexV (i.succAbove r) := by
  ext j
  change (simplexFace i (simplexV r)).1 j = (simplexV (i.succAbove r)).1 j
  rw [simplexFace_apply]
  simp only [simplexV, Pi.single_apply]
  by_cases h : i.succAbove r = j
  · subst h
    rw [if_pos rfl]
    have hsum : (∑ s with i.succAbove s = i.succAbove r,
        if s = r then (1 : ℝ) else 0) = if r = r then (1 : ℝ) else 0 :=
      Finset.sum_eq_single_of_mem r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩)
        fun s _ hsr => if_neg hsr
    exact hsum.trans (if_pos rfl)
  · rw [if_neg (Ne.symm h)]
    exact Finset.sum_eq_zero fun s hs =>
      if_neg fun hsr : s = r => h (hsr ▸ (Finset.mem_filter.mp hs).2)

lemma face2_apply (i : Fin 3) (x : TopSimplex 1) (j : Fin 3) :
    (simplexFace i x).1 j = (if i.succAbove 0 = j then x.1 0 else 0) +
      (if i.succAbove 1 = j then x.1 1 else 0) := by
  rw [simplexFace_apply, Finset.sum_filter, Fin.sum_univ_two]

lemma face2_vals (x : TopSimplex 1) :
    ((simplexFace 0 x).1 0 = 0 ∧ (simplexFace 0 x).1 1 = x.1 0 ∧ (simplexFace 0 x).1 2 = x.1 1) ∧
    ((simplexFace 1 x).1 0 = x.1 0 ∧ (simplexFace 1 x).1 1 = 0 ∧ (simplexFace 1 x).1 2 = x.1 1) ∧
    ((simplexFace 2 x).1 0 = x.1 0 ∧ (simplexFace 2 x).1 1 = x.1 1 ∧ (simplexFace 2 x).1 2 = 0) :=
      by
  have h00 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have h10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  simp only [face2_apply, h00, h01, h10, h11, h20, h21]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp

lemma circleWind_fBoundary (c : FChain Circle 2) : circleWind (fBoundary 1 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single τ a =>
    have ha : Finsupp.single τ a = a • Finsupp.single τ (1 : ℚ) := by simp
    rw [ha, map_smul, map_smul, fBoundary_single, Fin.sum_univ_three, map_add, map_add]
    obtain ⟨g, hg⟩ := simplex_lift_circle τ
    have hf (i : Fin 3) : circleWind1 (τ.comp (simplexFace i)) =
        g (simplexFace i (simplexV 1)) - g (simplexFace i (simplexV 0)) :=
      circleWind1_eq_of_lift _ (g.comp (simplexFace i)) (fun x => hg _)
    have hv00 : simplexFace (0 : Fin 3) (simplexV 0) = simplexV 1 := simplexFace_simplexV 0 0
    have hv01 : simplexFace (0 : Fin 3) (simplexV 1) = simplexV 2 := simplexFace_simplexV 0 1
    have hv10 : simplexFace (1 : Fin 3) (simplexV 0) = simplexV 0 := simplexFace_simplexV 1 0
    have hv11 : simplexFace (1 : Fin 3) (simplexV 1) = simplexV 2 := simplexFace_simplexV 1 1
    have hv20 : simplexFace (2 : Fin 3) (simplexV 0) = simplexV 0 := simplexFace_simplexV 2 0
    have hv21 : simplexFace (2 : Fin 3) (simplexV 1) = simplexV 1 := simplexFace_simplexV 2 1
    simp only [map_smul, circleWind, Finsupp.linearCombination_single, one_smul, hf,
      hv00, hv01, hv10, hv11, hv20, hv21, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      pow_one, even_two, Even.neg_pow, one_pow, Rat.smul_def]
    ring

def simplex1ToI : C(TopSimplex 1, unitInterval) where
  toFun x := ⟨x.1 1, x.2.1 1, by
    have h := x.2.2; rw [Fin.sum_univ_two] at h; linarith [x.2.1 0]⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _

lemma simplex1ToI_single0 : simplex1ToI (simplexV 0) = 0 := by
  ext; simp [simplex1ToI, simplexV]

lemma simplex1ToI_single1 : simplex1ToI (simplexV 1) = 1 := by
  ext; simp [simplex1ToI, simplexV]

lemma fBoundary0_single {T : Type} [TopologicalSpace T] (σ : C(TopSimplex 1, T)) :
    fBoundary 0 (Finsupp.single σ 1) =
      Finsupp.single (ContinuousMap.const _ (σ (simplexV 1))) 1 -
      Finsupp.single (ContinuousMap.const _ (σ (simplexV 0))) 1 := by
  rw [fBoundary_single, Fin.sum_univ_two]
  have hpt : ∀ x : TopSimplex 0, x = simplexV 0 := fun x => by
    ext r; fin_cases r
    have hx : x.1 0 = 1 := by simpa [Fin.sum_univ_one] using x.2.2
    change x.1 0 = (simplexV 0).1 0; rw [hx]; simp [simplexV]
  have h0 : σ.comp (simplexFace 0) = ContinuousMap.const _ (σ (simplexV 1)) := by
    ext x; change σ (simplexFace 0 x) = σ (simplexV 1)
    rw [hpt x, simplexFace_simplexV]; rfl
  have h1 : σ.comp (simplexFace 1) = ContinuousMap.const _ (σ (simplexV 0)) := by
    ext x; change σ (simplexFace 1 x) = σ (simplexV 0)
    rw [hpt x, simplexFace_simplexV]; rfl
  simp [h0, h1, sub_eq_add_neg]

lemma one_le_rank_one_of_circle {T : Type} [TopologicalSpace T]
    (f : C(T, Circle)) (γ₁ γ₂ : C(unitInterval, T)) (g₁ g₂ : C(unitInterval, ℝ))
    (h12 : γ₁ 1 = γ₂ 0) (h21 : γ₂ 1 = γ₁ 0)
    (hg10 : g₁ 0 = 0) (hg11 : g₁ 1 = 1) (hg20 : g₂ 0 = 1) (hg21 : g₂ 1 = 2)
    (hf1 : ∀ s : unitInterval, f (γ₁ s) = Circle.exp (Real.pi * g₁ s))
    (hf2 : ∀ s : unitInterval, f (γ₂ s) = Circle.exp (Real.pi * g₂ s)) :
    (1 : Cardinal) ≤ singularCohomologyRank T 1 := by
  let σ₁ : C(TopSimplex 1, T) := γ₁.comp simplex1ToI
  let σ₂ : C(TopSimplex 1, T) := γ₂.comp simplex1ToI
  let z : FChain T 1 := Finsupp.single σ₁ 1 + Finsupp.single σ₂ 1
  have hz : fBoundary 0 z = 0 := by
    simp only [z, map_add, fBoundary0_single, σ₁, σ₂, ContinuousMap.comp_apply,
      simplex1ToI_single0, simplex1ToI_single1, h12, h21]
    abel
  have hwind : circleWind (fMap f 1 z) = 2 * Real.pi := by
    simp only [z, map_add, fMap_single, circleWind, Finsupp.linearCombination_single, one_smul]
    have hw1 : circleWind1 (f.comp σ₁) = Real.pi := by
      rw [circleWind1_eq_of_lift _ ⟨fun x => Real.pi * g₁ (simplex1ToI x), by fun_prop⟩
        (fun x => (hf1 (simplex1ToI x)).symm)]
      simp [simplex1ToI_single0, simplex1ToI_single1, hg10, hg11]
    have hw2 : circleWind1 (f.comp σ₂) = Real.pi := by
      rw [circleWind1_eq_of_lift _ ⟨fun x => Real.pi * g₂ (simplex1ToI x), by fun_prop⟩
        (fun x => (hf2 (simplex1ToI x)).symm)]
      simp [simplex1ToI_single0, simplex1ToI_single1, hg20, hg21]; ring
    linarith
  have h := natCast_le_rank_succ (T := T) 0 1 (fun _ => z) (fun _ => hz) fun c ⟨w, hw⟩ => by
    ext i; fin_cases i
    simp only [Fin.sum_univ_one] at hw
    have h1 := congrArg (fun u => circleWind (fMap f 1 u)) hw
    rw [← fBoundary_fMap, circleWind_fBoundary, map_smul, map_smul, hwind, Rat.smul_def] at h1
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hc0 : (c 0 : ℝ) = 0 := (mul_eq_zero.mp h1.symm).resolve_right hpi
    exact_mod_cast hc0
  simpa using h

/-! ### Van Kampen for `H_1` (`b_1 = 0`) -/

lemma h1Trivial_of_contractible {T : Type} [TopologicalSpace T] (x₀ : T)
    (H : C(unitInterval × T, T)) (h0 : ∀ x, H (0, x) = x₀) (h1 : ∀ x, H (1, x) = x) :
    H1Trivial T := by
  intro z hz
  have hhom : ContinuousMap.Homotopic (ContinuousMap.id T) (ContinuousMap.const T x₀) :=
    ⟨{ toFun := fun p => H (unitInterval.symm p.1, p.2)
       continuous_toFun := H.continuous.comp
         (unitInterval.continuous_symm.comp continuous_fst |>.prodMk continuous_snd)
       map_zero_left := fun x => by simp [h1 x]
       map_one_left := fun x => by simp [h0 x] }⟩
  obtain ⟨w₁, hw₁⟩ := fMap_homotopic hhom 0 z hz
  have hid : ∀ u : FChain T 1, fMap (ContinuousMap.id T) 1 u = u := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb]
    | single σ a => rw [fMap_single]; rfl
  let c₁ : C(TopSimplex 1, T) := ContinuousMap.const _ x₀
  let c₂ : C(TopSimplex 2, T) := ContinuousMap.const _ x₀
  have hconst : ∀ u : FChain T 1,
      fMap (ContinuousMap.const T x₀) 1 u = (u.sum (fun _ a => a)) • Finsupp.single c₁ 1 :=
    fun u => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, ha, hb, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_smul]
      | single σ a =>
        rw [fMap_single, Finsupp.sum_single_index rfl]
        have : (ContinuousMap.const T x₀).comp σ = c₁ := by ext; rfl
        simp [this]
  have hbd_c₂ : fBoundary 1 (Finsupp.single c₂ 1) = Finsupp.single c₁ 1 := by
    rw [fBoundary_single, Fin.sum_univ_three]
    have hf : ∀ i : Fin 3, c₂.comp (simplexFace i) = c₁ := fun _ => by ext; rfl
    simp [hf]
  refine ⟨w₁ + (z.sum (fun _ a => a)) • Finsupp.single c₂ 1, ?_⟩
  rw [map_add, hw₁, hid z, hconst z, map_smul, hbd_c₂, sub_add_cancel]

def segSimplex (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    C(TopSimplex 1, TopSimplex 1) where
  toFun x :=
    let s := (1 - x.1 1) * a + x.1 1 * b
    have hx0 : 0 ≤ x.1 0 := x.2.1 0
    have hx1 : 0 ≤ x.1 1 := x.2.1 1
    have hsum : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    have h1x : 1 - x.1 1 = x.1 0 := by linarith
    have hs0 : 0 ≤ s := by dsimp [s]; rw [h1x]; positivity
    have hs1 : s ≤ 1 := by
      dsimp [s]; rw [h1x]
      nlinarith
    ⟨![1 - s, s], fun i => by fin_cases i <;> simp <;> linarith,
      by simp [Fin.sum_univ_two]⟩
  continuous_toFun := by
    have hc1 : Continuous (fun x : TopSimplex 1 => x.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hs : Continuous (fun x : TopSimplex 1 => (1 - x.1 1) * a + x.1 1 * b) :=
      ((continuous_const.sub hc1).mul continuous_const).add (hc1.mul continuous_const)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const.sub hs
    · exact hs

lemma segSimplex_subdiv {T : Type} [TopologicalSpace T] (σ : C(TopSimplex 1, T))
    (a b c : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ w : FChain T 2, fBoundary 1 w =
      Finsupp.single (σ.comp (segSimplex b c hb hb1 hc hc1)) 1 -
      Finsupp.single (σ.comp (segSimplex a c ha ha1 hc hc1)) 1 +
      Finsupp.single (σ.comp (segSimplex a b ha ha1 hb hb1)) 1 := by
  let τ : C(TopSimplex 2, TopSimplex 1) :=
    { toFun := fun x =>
        let s := x.1 0 * a + x.1 1 * b + x.1 2 * c
        have h0 := x.2.1 0; have h1 := x.2.1 1; have h2 := x.2.1 2
        have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
          simpa [Fin.sum_univ_three, add_assoc] using x.2.2
        ⟨![1 - s, s],
          fun i => by fin_cases i <;> simp [s] <;> nlinarith,
          by simp [Fin.sum_univ_two]⟩
      continuous_toFun := by
        have hc0 : Continuous (fun x : TopSimplex 2 => x.1 0) :=
          (continuous_apply 0).comp continuous_subtype_val
        have hc1 : Continuous (fun x : TopSimplex 2 => x.1 1) :=
          (continuous_apply 1).comp continuous_subtype_val
        have hc2 : Continuous (fun x : TopSimplex 2 => x.1 2) :=
          (continuous_apply 2).comp continuous_subtype_val
        have hs : Continuous (fun x : TopSimplex 2 => x.1 0 * a + x.1 1 * b + x.1 2 * c) :=
          ((hc0.mul continuous_const).add (hc1.mul continuous_const)).add
            (hc2.mul continuous_const)
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact continuous_const.sub hs
        · exact hs }
  refine ⟨Finsupp.single (σ.comp τ) 1, ?_⟩
  rw [fBoundary_single, Fin.sum_univ_three]
  have hf0 : (σ.comp τ).comp (simplexFace 0) = σ.comp (segSimplex b c hb hb1 hc hc1) := by
    ext x; change σ (τ (simplexFace 0 x)) = σ (segSimplex b c hb hb1 hc hc1 x)
    congr 1; ext j
    have hsum : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    have h1x : 1 - x.1 1 = x.1 0 := by linarith
    rcases (face2_vals x).1 with ⟨v0, v1, v2⟩
    have hs : (simplexFace 0 x).1 0 * a + (simplexFace 0 x).1 1 * b + (simplexFace 0 x).1 2 * c =
        (1 - x.1 1) * b + x.1 1 * c := by rw [v0, v1, v2, h1x]; ring
    fin_cases j <;> simp [τ, segSimplex, hs]
  have hf1 : (σ.comp τ).comp (simplexFace 1) = σ.comp (segSimplex a c ha ha1 hc hc1) := by
    ext x; change σ (τ (simplexFace 1 x)) = σ (segSimplex a c ha ha1 hc hc1 x)
    congr 1; ext j
    have hsum : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    have h1x : 1 - x.1 1 = x.1 0 := by linarith
    rcases (face2_vals x).2.1 with ⟨v0, v1, v2⟩
    have hs : (simplexFace 1 x).1 0 * a + (simplexFace 1 x).1 1 * b + (simplexFace 1 x).1 2 * c =
        (1 - x.1 1) * a + x.1 1 * c := by rw [v0, v1, v2, h1x]; ring
    fin_cases j <;> simp [τ, segSimplex, hs]
  have hf2 : (σ.comp τ).comp (simplexFace 2) = σ.comp (segSimplex a b ha ha1 hb hb1) := by
    ext x; change σ (τ (simplexFace 2 x)) = σ (segSimplex a b ha ha1 hb hb1 x)
    congr 1; ext j
    have hsum : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    have h1x : 1 - x.1 1 = x.1 0 := by linarith
    rcases (face2_vals x).2.2 with ⟨v0, v1, v2⟩
    have hs : (simplexFace 2 x).1 0 * a + (simplexFace 2 x).1 1 * b + (simplexFace 2 x).1 2 * c =
        (1 - x.1 1) * a + x.1 1 * b := by rw [v0, v1, v2, h1x]; ring
    fin_cases j <;> simp [τ, segSimplex, hs]
  simp [hf0, hf1, hf2, sub_eq_add_neg]

lemma simplex_split_open_cover {T : Type} [TopologicalSpace T] {U V : Set T}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    (σ : C(TopSimplex 1, T)) :
    ∃ (cU : FChain U 1) (cV : FChain V 1) (w : FChain T 2),
      Finsupp.single σ 1 =
        fMap ⟨Subtype.val, continuous_subtype_val⟩ 1 cU +
        fMap ⟨Subtype.val, continuous_subtype_val⟩ 1 cV + fBoundary 1 w := by
  let path : ℝ → TopSimplex 1 := fun t =>
    let s := max 0 (min 1 t)
    ⟨![1 - s, s],
      fun i => by
        have hle : s ≤ 1 := max_le zero_le_one (min_le_left 1 t)
        fin_cases i
        · exact sub_nonneg.mpr hle
        · exact le_max_left 0 _,
      by simp [Fin.sum_univ_two]⟩
  have hpath : Continuous path := by
    have hs : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
      continuous_const.max (continuous_const.min continuous_id)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const.sub hs
    · exact hs
  let c : Bool → Set ℝ := fun b => if b then (σ ∘ path) ⁻¹' U else (σ ∘ path) ⁻¹' V
  have hcopen : ∀ b, IsOpen (c b) := fun b => by
    cases b <;> simp [c]
    · exact hV.preimage (σ.continuous.comp hpath)
    · exact hU.preimage (σ.continuous.comp hpath)
  have hccov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ b, c b := by
    intro t _
    have : (σ ∘ path) t ∈ U ∪ V := hcov.symm ▸ Set.mem_univ _
    rcases this with h | h
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hcopen hccov
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one hδ) hN
    exact_mod_cast this
  have hstep : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ (by exact_mod_cast hNpos)]
    rwa [div_lt_iff₀ hδ, mul_comm] at hN
  have hNle (m : ℕ) (hm : m ≤ N) : (m : ℝ) / N ≤ 1 :=
    (div_le_one (by exact_mod_cast hNpos)).mpr (by exact_mod_cast hm)
  -- Each piece `[j/N, (j+1)/N]` lands in `U` or in `V`
  have hpiece : ∀ j : ℕ, (hj : j + 1 ≤ N) →
      ∃ (cU : FChain U 1) (cV : FChain V 1),
        Finsupp.single (σ.comp (segSimplex ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)
          (by positivity) (hNle j (by omega)) (by positivity) (hNle (j + 1) hj))) 1 =
          fMap ⟨Subtype.val, continuous_subtype_val⟩ 1 cU +
          fMap ⟨Subtype.val, continuous_subtype_val⟩ 1 cV := by
    intro j hj
    let σj := σ.comp (segSimplex ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)
      (by positivity) (hNle j (by omega)) (by positivity) (hNle (j + 1) hj))
    have hjI : (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hNle j (by omega)⟩
    obtain ⟨b, hb⟩ := hleb ((j : ℝ) / N) hjI
    have himg : ∀ x : TopSimplex 1, σj x ∈ (if b then U else V) := by
      intro x
      set s := (1 - x.1 1) * ((j : ℝ) / N) + x.1 1 * (((j + 1 : ℕ) : ℝ) / N)
      have hx0 : 0 ≤ x.1 0 := x.2.1 0
      have hx1 : 0 ≤ x.1 1 := x.2.1 1
      have hsum : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
      have hx1le : x.1 1 ≤ 1 := by linarith
      have hs_lo : (j : ℝ) / N ≤ s := by
        have : s - (j : ℝ) / N = x.1 1 * (1 / N) := by dsimp [s]; push_cast; ring
        have : 0 ≤ x.1 1 * (1 / N) := by positivity
        linarith
      have hs_hi : s ≤ ((j + 1 : ℕ) : ℝ) / N := by
        have : ((j + 1 : ℕ) : ℝ) / N - s = (1 - x.1 1) * (1 / N) := by dsimp [s]; push_cast; ring
        have : 0 ≤ (1 - x.1 1) * (1 / N) := by positivity
        linarith
      have hs0 : 0 ≤ s := le_trans (by positivity) hs_lo
      have hs1 : s ≤ 1 := le_trans hs_hi (hNle (j + 1) hj)
      have hball : s ∈ Metric.ball ((j : ℝ) / N) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_lo)]
        have : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by push_cast; ring
        linarith
      have hmem := hb hball
      have hpeq : path s = segSimplex ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)
          (by positivity) (hNle j (by omega)) (by positivity) (hNle (j + 1) hj) x := by
        have hms : max (0 : ℝ) (min 1 s) = s := by rw [min_eq_right hs1, max_eq_right hs0]
        ext i; fin_cases i
        · change 1 - max (0 : ℝ) (min 1 s) = 1 - s; rw [hms]
        · change max (0 : ℝ) (min 1 s) = s; rw [hms]
      cases b <;> simpa [c, Function.comp_apply, hpeq, σj] using hmem
    cases b
    · let lift : C(TopSimplex 1, V) := ⟨fun x => ⟨σj x, himg x⟩, σj.continuous.subtype_mk _⟩
      refine ⟨0, Finsupp.single lift 1, ?_⟩
      simp only [map_zero, zero_add, fMap_single]; congr 1
    · let lift : C(TopSimplex 1, U) := ⟨fun x => ⟨σj x, himg x⟩, σj.continuous.subtype_mk _⟩
      refine ⟨Finsupp.single lift 1, 0, ?_⟩
      simp only [map_zero, add_zero, fMap_single]; congr 1
  -- Induct on `m ≤ N` for `[0, m/N]`
  have hind : ∀ m : ℕ, (hm : m ≤ N) →
      ∃ (cU : FChain U 1) (cV : FChain V 1) (w : FChain T 2),
        Finsupp.single (σ.comp (segSimplex 0 ((m : ℝ) / N) le_rfl zero_le_one
          (by positivity) (hNle m hm))) 1 =
          fMap ⟨Subtype.val, continuous_subtype_val⟩ 1 cU +
          fMap ⟨Subtype.val, continuous_subtype_val⟩ 1 cV + fBoundary 1 w := by
    intro m; induction m with
    | zero =>
      intro hm
      obtain ⟨w₀, hw₀⟩ := segSimplex_subdiv σ 0 0 0 le_rfl zero_le_one le_rfl zero_le_one
        le_rfl zero_le_one
      refine ⟨0, 0, w₀, ?_⟩
      simp only [CharP.cast_eq_zero, zero_div, map_zero, add_zero, zero_add]
      rw [hw₀]; abel
    | succ j ih =>
      intro hj
      obtain ⟨cU₁, cV₁, w₁, hw₁⟩ := ih (by omega)
      obtain ⟨cU₂, cV₂, hw₂⟩ := hpiece j hj
      obtain ⟨w₃, hw₃⟩ := segSimplex_subdiv σ 0 ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)
        le_rfl zero_le_one (by positivity) (hNle j (by omega)) (by positivity) (hNle (j + 1) hj)
      refine ⟨cU₁ + cU₂, cV₁ + cV₂, w₁ - w₃, ?_⟩
      let iU' : C(U, T) := ⟨Subtype.val, continuous_subtype_val⟩
      let iV' : C(V, T) := ⟨Subtype.val, continuous_subtype_val⟩
      change _ = fMap iU' 1 (cU₁ + cU₂) + fMap iV' 1 (cV₁ + cV₂) + fBoundary 1 (w₁ - w₃)
      have hsub1 : fMap iU' 1 cU₁ + fMap iV' 1 cV₁ + fBoundary 1 w₁ =
          Finsupp.single (σ.comp (segSimplex 0 ((j : ℝ) / N) le_rfl zero_le_one
            (by positivity) (hNle j (by omega)))) 1 := hw₁.symm
      have hsub2 : fMap iU' 1 cU₂ + fMap iV' 1 cV₂ =
          Finsupp.single (σ.comp (segSimplex ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)
            (by positivity) (hNle j (by omega)) (by positivity) (hNle (j + 1) hj))) 1 := hw₂.symm
      calc Finsupp.single (σ.comp (segSimplex 0 (((j + 1 : ℕ) : ℝ) / N)
              le_rfl zero_le_one (by positivity) (hNle (j + 1) hj))) 1
          = (fMap iU' 1 cU₁ + fMap iV' 1 cV₁ + fBoundary 1 w₁) +
            (fMap iU' 1 cU₂ + fMap iV' 1 cV₂) - fBoundary 1 w₃ := by
              rw [hsub1, hsub2, hw₃]; abel
        _ = fMap iU' 1 (cU₁ + cU₂) + fMap iV' 1 (cV₁ + cV₂) + fBoundary 1 (w₁ - w₃) := by
              rw [map_add, map_add, map_sub]; abel
  obtain ⟨cU, cV, w, hw⟩ := hind N le_rfl
  have hseg01 : σ.comp (segSimplex 0 ((N : ℝ) / N) le_rfl zero_le_one
      (by positivity) (hNle N le_rfl)) = σ := by
    have hN1 : (N : ℝ) / N = 1 := div_self (by exact_mod_cast hNpos.ne')
    ext x; change σ (segSimplex 0 ((N : ℝ) / N) _ _ _ _ x) = σ x
    congr 1; ext i
    have hsum : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    fin_cases i
    · change 1 - ((1 - x.1 1) * 0 + x.1 1 * ((N : ℝ) / N)) = x.1 0
      rw [hN1]; linarith
    · change (1 - x.1 1) * 0 + x.1 1 * ((N : ℝ) / N) = x.1 1
      rw [hN1]; ring
  rw [hseg01] at hw
  exact ⟨cU, cV, w, hw⟩

lemma h1Trivial_of_open_cover {T : Type} [TopologicalSpace T] {U V : Set T}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    (hpc : IsPathConnected (U ∩ V)) (h1U : H1Trivial U) (h1V : H1Trivial V) :
    H1Trivial T := by
  let iU : C(U, T) := ⟨Subtype.val, continuous_subtype_val⟩
  let iV : C(V, T) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsplit : ∀ u : FChain T 1, ∃ (cU : FChain U 1) (cV : FChain V 1) (w : FChain T 2),
      u = fMap iU 1 cU + fMap iV 1 cV + fBoundary 1 w := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add a b ha hb =>
      rcases ha with ⟨u1, v1, w1, rfl⟩
      rcases hb with ⟨u2, v2, w2, rfl⟩
      refine ⟨u1 + u2, v1 + v2, w1 + w2, by simp [map_add]; abel⟩
    | single σ a =>
      obtain ⟨u, v, w, hw⟩ := simplex_split_open_cover hU hV hcov σ
      refine ⟨a • u, a • v, a • w, ?_⟩
      have hsc : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
      rw [hsc, hw]; simp [iU, iV, smul_add]
  intro z hz
  obtain ⟨cU, cV, w, rfl⟩ := hsplit z
  have hbd : fBoundary 0 (fMap iU 1 cU) = -fBoundary 0 (fMap iV 1 cV) := by
    rw [map_add, map_add, fBoundary_comp_fBoundary, add_zero] at hz
    exact eq_neg_of_add_eq_zero_left hz
  let pt0 : TopSimplex 0 := simplexV 0
  have hmap_range : ∀ {W : Set T} (iW : C(W, T)) (c : FChain W 0) (s : C(TopSimplex 0, T)),
      s ∈ (fMap iW 0 c).support → ∃ sW : C(TopSimplex 0, W), iW.comp sW = s := by
    intro W iW c s hs
    by_contra hno
    exact Finsupp.mem_support_iff.mp hs (Finsupp.mapDomain_of_notMem_range c s hno)
  have hsupp_in : ∀ s ∈ (fBoundary 0 (fMap iU 1 cU)).support, s pt0 ∈ U ∩ V := by
    intro s hs
    have hsU : s ∈ (fMap iU 0 (fBoundary 0 cU)).support := by rwa [← fBoundary_fMap]
    have hsV : s ∈ (fMap iV 0 (fBoundary 0 cV)).support := by
      rw [← fBoundary_fMap]
      have : s ∈ (-fBoundary 0 (fMap iV 1 cV)).support := hbd ▸ hs
      rwa [Finsupp.support_neg] at this
    obtain ⟨sU, rfl⟩ := hmap_range iU _ s hsU
    obtain ⟨sV, hsVeq⟩ := hmap_range iV _ _ hsV
    refine ⟨(sU pt0).2, ?_⟩
    have : (iV.comp sV) pt0 = (iU.comp sU) pt0 := congrFun (congrArg DFunLike.coe hsVeq) pt0
    rw [← this]; exact (sV pt0).2
  let d0 := fBoundary 0 (fMap iU 1 cU)
  have haug : d0.sum (fun _ a => a) = 0 := by
    let aug : FChain T 0 →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))
    have heq : d0.sum (fun _ a => a) = aug d0 := by
      simp [aug, Finsupp.linearCombination_apply]
    rw [heq]
    have hbd0 : ∀ u : FChain T 1, aug (fBoundary 0 u) = 0 := fun u => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | single σ a =>
        have hsc : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
        rw [hsc, map_smul, map_smul, fBoundary0_single]; simp [aug]
    exact hbd0 _
  obtain ⟨p₀, hp₀, hjoin⟩ := hpc
  have hpath_of : ∀ x : T, x ∈ U ∩ V →
      ∃ (γU : C(TopSimplex 1, U)) (γV : C(TopSimplex 1, V)),
        iU.comp γU = iV.comp γV ∧
        (γU (simplexV 0)).1 = p₀ ∧ (γU (simplexV 1)).1 = x := by
    intro x hx
    obtain ⟨γ, hγ⟩ := hjoin hx
    let γU : C(TopSimplex 1, U) :=
      ⟨fun y => ⟨γ (simplex1ToI y), (hγ (simplex1ToI y)).1⟩,
       (γ.continuous.comp simplex1ToI.continuous).subtype_mk _⟩
    let γV : C(TopSimplex 1, V) :=
      ⟨fun y => ⟨γ (simplex1ToI y), (hγ (simplex1ToI y)).2⟩,
       (γ.continuous.comp simplex1ToI.continuous).subtype_mk _⟩
    refine ⟨γU, γV, by ext y; rfl, ?_, ?_⟩
    · simp [γU, simplex1ToI_single0]
    · simp [γU, simplex1ToI_single1]
  let chooseU : (s : C(TopSimplex 0, T)) → s ∈ d0.support → C(TopSimplex 1, U) :=
    fun s hs => (hpath_of (s pt0) (hsupp_in s hs)).choose
  let chooseV : (s : C(TopSimplex 0, T)) → s ∈ d0.support → C(TopSimplex 1, V) :=
    fun s hs => (hpath_of (s pt0) (hsupp_in s hs)).choose_spec.choose
  let rU : FChain U 1 := ∑ s ∈ d0.support.attach, d0 s.1 • Finsupp.single (chooseU s.1 s.2) 1
  let rV : FChain V 1 := ∑ s ∈ d0.support.attach, d0 s.1 • Finsupp.single (chooseV s.1 s.2) 1
  have hrUV : fMap iU 1 rU = fMap iV 1 rV := by
    simp only [rU, rV, map_sum, map_smul, fMap_single]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(hpath_of (s.1 pt0) (hsupp_in s.1 s.2)).choose_spec.choose_spec.1]
  have hconst0 : ∀ s : C(TopSimplex 0, T), ContinuousMap.const _ (s pt0) = s := by
    intro s; ext y
    have hpt : pt0 = y := by
      ext r; fin_cases r
      have hy : y.1 0 = 1 := by simpa [Fin.sum_univ_one] using y.2.2
      change (simplexV 0).1 0 = y.1 0; rw [hy]; simp [simplexV]
    exact congrArg s hpt
  have hr_bd : fBoundary 0 (fMap iU 1 rU) = d0 := by
    simp only [rU, map_sum, map_smul, fMap_single, fBoundary0_single]
    have hspec : ∀ s : {x // x ∈ d0.support},
        (iU.comp (chooseU s.1 s.2)) (simplexV 0) = p₀ ∧
        (iU.comp (chooseU s.1 s.2)) (simplexV 1) = s.1 pt0 := fun s =>
      (hpath_of (s.1 pt0) (hsupp_in s.1 s.2)).choose_spec.choose_spec.2
    calc ∑ s ∈ d0.support.attach, d0 s.1 •
          (Finsupp.single (ContinuousMap.const _ ((iU.comp (chooseU s.1 s.2)) (simplexV 1))) 1 -
           Finsupp.single (ContinuousMap.const _ ((iU.comp (chooseU s.1 s.2)) (simplexV 0))) 1)
        = (∑ s ∈ d0.support.attach, d0 s.1 • Finsupp.single s.1 1) -
          (∑ s ∈ d0.support.attach, d0 s.1) • Finsupp.single (ContinuousMap.const _ p₀) 1 := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [(hspec s).1, (hspec s).2, hconst0 s.1, smul_sub]
      _ = d0 := by
          rw [Finset.sum_attach d0.support (fun s => d0 s • Finsupp.single s 1),
            Finset.sum_attach d0.support (fun s => d0 s)]
          have hsum0 : ∑ s ∈ d0.support, d0 s = 0 := haug
          rw [hsum0, zero_smul, sub_zero]
          conv_rhs => rw [← Finsupp.sum_single d0]
          exact Finset.sum_congr rfl fun s _ => by simp
  have hfMap_inj {W : Set T} (iW : C(W, T)) (hiW : Function.Injective iW) :
      Function.Injective (fMap iW 0) :=
    Finsupp.mapDomain_injective fun a b hab =>
      ContinuousMap.ext fun y => hiW (congrFun (congrArg DFunLike.coe hab) y)
  have hcU_cyc : fBoundary 0 (cU - rU) = 0 := by
    apply hfMap_inj iU Subtype.val_injective
    rw [map_zero, ← fBoundary_fMap, map_sub, map_sub, hr_bd, sub_self]
  have hcV_cyc : fBoundary 0 (cV + rV) = 0 := by
    apply hfMap_inj iV Subtype.val_injective
    rw [map_zero, ← fBoundary_fMap, map_add, map_add, ← hrUV, hr_bd]
    change fBoundary 0 (fMap iV 1 cV) + d0 = 0
    simp [d0, hbd]
  obtain ⟨wU, hwU⟩ := h1U (cU - rU) hcU_cyc
  obtain ⟨wV, hwV⟩ := h1V (cV + rV) hcV_cyc
  refine ⟨fMap iU 2 wU + fMap iV 2 wV + w, ?_⟩
  rw [map_add, map_add, fBoundary_fMap, fBoundary_fMap, hwU, hwV, map_sub, map_add, hrUV]
  abel

lemma h1Trivial_of_open_union {T : Type} [TopologicalSpace T] {U V : Set T}
    (hU : IsOpen U) (hV : IsOpen V) (hpc : IsPathConnected (U ∩ V))
    (h1U : H1Trivial U) (h1V : H1Trivial V) : H1Trivial ↥(U ∪ V) := by
  let U' : Set ↥(U ∪ V) := {x | x.1 ∈ U}
  let V' : Set ↥(U ∪ V) := {x | x.1 ∈ V}
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have hcov : U' ∪ V' = Set.univ := by ext ⟨x, hx⟩; simpa [U', V'] using hx
  have hpc' : IsPathConnected (U' ∩ V') := by
    rcases hpc with ⟨p₀, hp₀, hjoin⟩
    refine ⟨⟨p₀, Or.inl hp₀.1⟩, hp₀, ?_⟩
    rintro ⟨x, _⟩ hx
    obtain ⟨γ, hγ⟩ := hjoin hx
    refine ⟨{ toFun := fun t => ⟨γ t, Or.inl (hγ t).1⟩
              continuous_toFun := γ.continuous.subtype_mk _
              source' := by ext; exact γ.source
              target' := by ext; exact γ.target },
      fun t => hγ t⟩
  have htr {W : Set T} {W' : Set ↥(U ∪ V)} (hW : ∀ x : ↥(U ∪ V), x ∈ W' ↔ x.1 ∈ W)
      (hsub : W ⊆ U ∪ V) (h1 : H1Trivial W) : H1Trivial W' := by
    let e : C(W', W) := ⟨fun x => ⟨x.1.1, (hW x.1).mp x.2⟩, by fun_prop⟩
    let einv : C(W, W') :=
      ⟨fun x => ⟨⟨x.1, hsub x.2⟩, (hW _).mpr x.2⟩, by fun_prop⟩
    intro z hz
    have hzc : fBoundary 0 (fMap e 1 z) = 0 := by rw [fBoundary_fMap, hz, map_zero]
    obtain ⟨w, hw⟩ := h1 (fMap e 1 z) hzc
    refine ⟨fMap einv 2 w, ?_⟩
    have hback : ∀ u : FChain W' 1, fMap einv 1 (fMap e 1 u) = u := fun u => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | single σ a => rw [fMap_single, fMap_single]; rfl
    rw [fBoundary_fMap, hw, hback z]
  exact h1Trivial_of_open_cover hU' hV' hcov hpc'
    (htr (fun _ => Iff.rfl) Set.subset_union_left h1U)
    (htr (fun _ => Iff.rfl) Set.subset_union_right h1V)

/-! ### Barycentric subdivision `sd`, `H_2(S^2; ℚ) ≠ 0`, and `b_2 ≥ n` -/

def affineSimplex {m k : ℕ} (v : Fin (m + 1) → TopSimplex k) :
    C(TopSimplex m, TopSimplex k) where
  toFun x := ⟨fun j => ∑ i : Fin (m + 1), x.1 i * (v i).1 j,
    ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (x.2.1 i) ((v i).2.1 j),
     by
      rw [Finset.sum_comm]
      calc ∑ i : Fin (m + 1), ∑ j : Fin (k + 1), x.1 i * (v i).1 j
          = ∑ i : Fin (m + 1), x.1 i * ∑ j : Fin (k + 1), (v i).1 j := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        _ = ∑ i : Fin (m + 1), x.1 i := by simp [(v _).2.2]
        _ = 1 := x.2.2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_pi_iff]; intro j
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

lemma mem_support_single_one {α : Type*} {a b : α}
    (h : a ∈ (Finsupp.single b (1 : ℚ)).support) : a = b := by
  by_contra hne
  exact Finsupp.mem_support_iff.mp h (Finsupp.single_eq_of_ne hne)

lemma mem_support_sum_finset {ι β : Type*} {S : Finset ι} {g : ι → β →₀ ℚ} {b : β}
    (hb : b ∈ (∑ i ∈ S, g i).support) : ∃ i ∈ S, b ∈ (g i).support := by
  classical
  have hne : (∑ i ∈ S, g i) b ≠ 0 := Finsupp.mem_support_iff.mp hb
  rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨i, hi, hgi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨i, hi, Finsupp.mem_support_iff.mpr hgi⟩

lemma mem_support_linearCombination {α β : Type*} {f : α → β →₀ ℚ} {c : α →₀ ℚ} {b : β}
    (hb : b ∈ (Finsupp.linearCombination ℚ f c).support) :
    ∃ a ∈ c.support, b ∈ (f a).support := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hb
  obtain ⟨a, ha, hba⟩ := mem_support_sum_finset hb
  exact ⟨a, ha, Finsupp.support_smul hba⟩

lemma affineSimplex_face {m k : ℕ} (v : Fin (m + 2) → TopSimplex k) (r : Fin (m + 2)) :
    (affineSimplex v).comp (simplexFace r) = affineSimplex (v ∘ r.succAbove) := by
  ext x j
  change ∑ i : Fin (m + 2), (simplexFace r x).1 i * (v i).1 j =
    ∑ s : Fin (m + 1), x.1 s * (v (r.succAbove s)).1 j
  simp_rw [simplexFace_apply, Finset.sum_filter]
  rw [Fin.sum_univ_succAbove _ r]
  have hr0 : (∑ s : Fin (m + 1), if r.succAbove s = r then x.1 s else 0) = 0 :=
    Finset.sum_eq_zero fun s _ => if_neg (Fin.succAbove_ne r s)
  rw [hr0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (∑ t : Fin (m + 1), if r.succAbove t = r.succAbove s then x.1 t else 0) = x.1 s := by
    simp [(Fin.succAbove_right_injective (p := r)).eq_iff]
  rw [hs]

noncomputable def barycenter {m k : ℕ} (v : Fin (m + 1) → TopSimplex k) : TopSimplex k :=
  ⟨fun j => (∑ i : Fin (m + 1), (v i).1 j) / (m + 1 : ℝ),
   ⟨fun j => div_nonneg (Finset.sum_nonneg fun i _ => (v i).2.1 j) (by positivity),
    by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∑ i : Fin (m + 1), ∑ j : Fin (k + 1), (v i).1 j = (m + 1 : ℝ) := by
        simp [(v _).2.2]
      rw [h1, mul_inv_cancel₀ (by positivity)]⟩⟩

noncomputable def coneChain {m k : ℕ} (b : TopSimplex k) :
    ((Fin (m + 1) → TopSimplex k) →₀ ℚ) →ₗ[ℚ] ((Fin (m + 2) → TopSimplex k) →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons b v) 1

noncomputable def vBoundary {m k : ℕ} :
    ((Fin (m + 2) → TopSimplex k) →₀ ℚ) →ₗ[ℚ] ((Fin (m + 1) → TopSimplex k) →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ r : Fin (m + 2), (-1 : ℚ) ^ (r : ℕ) • Finsupp.single (v ∘ r.succAbove) 1

lemma vBoundary_cone {m k : ℕ} (b : TopSimplex k)
    (c : (Fin (m + 2) → TopSimplex k) →₀ ℚ) :
    vBoundary (coneChain b c) = c - coneChain b (vBoundary c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single v a =>
    have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [ha, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simp only [coneChain, vBoundary, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    have h0 : Fin.cons b v ∘ Fin.succAbove 0 = v := by ext i; simp
    have hsucc : ∀ r : Fin (m + 2),
        Fin.cons b v ∘ r.succ.succAbove = Fin.cons b (v ∘ r.succAbove) := by
      intro r; ext i; refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp [Fin.succ_succAbove_succ]
    rw [h0, sub_eq_add_neg, add_right_inj, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hsucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

lemma vBoundary_vBoundary {m k : ℕ} (c : (Fin (m + 3) → TopSimplex k) →₀ ℚ) :
    vBoundary (vBoundary c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [ha, map_smul, map_smul, smul_eq_zero]; right
    simp only [vBoundary, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [← Finset.sum_product']
    let inv : Fin (m + 3) × Fin (m + 2) → Fin (m + 3) × Fin (m + 2) := fun p =>
      if h : (p.1 : ℕ) ≤ (p.2 : ℕ) then
        (p.2.succ, ⟨p.1, Nat.lt_of_le_of_lt h p.2.isLt⟩)
      else
        (p.2.castSucc, ⟨p.1 - 1, by omega⟩)
    refine Finset.sum_involution (fun p _ => inv p) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · rintro ⟨r, s⟩ _
      dsimp only [inv]
      split_ifs with h
      · have hcomm : (v ∘ r.succAbove) ∘ s.succAbove =
            (v ∘ s.succ.succAbove) ∘
              (⟨r.val, Nat.lt_of_le_of_lt h s.isLt⟩ : Fin (m + 2)).succAbove :=
          funext fun i => congrArg v <| Fin.ext <| by
            simp only [Fin.succAbove]
            split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
        have hsign : (-1 : ℚ) ^ (r : ℕ) * (-1 : ℚ) ^ (s : ℕ) +
            (-1 : ℚ) ^ (s.succ : ℕ) * (-1 : ℚ) ^ (r : ℕ) = 0 := by
          rw [Fin.val_succ, pow_succ]; ring
        dsimp only; rw [hcomm, ← add_smul, hsign, zero_smul]
      · have hcomm : (v ∘ r.succAbove) ∘ s.succAbove =
            (v ∘ s.castSucc.succAbove) ∘
              (⟨r.val - 1, by omega⟩ : Fin (m + 2)).succAbove :=
          funext fun i => congrArg v <| Fin.ext <| by
            simp only [Fin.succAbove]
            split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
        have hsign : (-1 : ℚ) ^ (r : ℕ) * (-1 : ℚ) ^ (s : ℕ) +
            (-1 : ℚ) ^ (s.castSucc : ℕ) * (-1 : ℚ) ^ (r.val - 1) = 0 := by
          set t : ℕ := r.val - 1
          have hr1 : (r : ℕ) = t + 1 := by omega
          rw [Fin.val_castSucc, hr1, pow_succ]; ring
        dsimp only; rw [hcomm, ← add_smul, hsign, zero_smul]
    · rintro ⟨r, s⟩ _ _
      dsimp only [inv]; split_ifs with h <;> intro heq <;>
        have h1 := congrArg (fun p => (p.1 : ℕ)) heq <;> simp at h1 <;> omega
    · rintro ⟨r, s⟩ _
      by_cases h : (r : ℕ) ≤ (s : ℕ)
      · have h1 : inv (r, s) = (s.succ, ⟨r.val, Nat.lt_of_le_of_lt h s.isLt⟩) := dif_pos h
        have h2 : ¬ ((s.succ : ℕ) ≤ r.val) := by simp; omega
        rw [h1]; dsimp only [inv]; rw [dif_neg h2]; ext <;> simp
      · have h1 : inv (r, s) = (s.castSucc, ⟨r.val - 1, by omega⟩) := dif_neg h
        have h2 : (s.castSucc : ℕ) ≤ r.val - 1 := by simp; omega
        rw [h1]; dsimp only [inv]; rw [dif_pos h2]; ext <;> (simp; try omega)

noncomputable def vSd (m k : ℕ) : ((Fin (m + 1) → TopSimplex k) →₀ ℚ) →ₗ[ℚ]
    ((Fin (m + 1) → TopSimplex k) →₀ ℚ) :=
  match m with
  | 0 => LinearMap.id
  | m + 1 => Finsupp.linearCombination ℚ fun v =>
      coneChain (barycenter v) (vSd m k (vBoundary (Finsupp.single v 1)))

lemma vSd_zero (k : ℕ) (c : (Fin 1 → TopSimplex k) →₀ ℚ) : vSd 0 k c = c := rfl

lemma vSd_succ_single (m k : ℕ) (v : Fin (m + 2) → TopSimplex k) :
    vSd (m + 1) k (Finsupp.single v 1) =
      coneChain (barycenter v) (vSd m k (vBoundary (Finsupp.single v 1))) := by
  simp [vSd]

lemma vBoundary_vSd (m k : ℕ) (c : (Fin (m + 2) → TopSimplex k) →₀ ℚ) :
    vBoundary (vSd (m + 1) k c) = vSd m k (vBoundary c) := by
  cases m with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
      rw [vSd_succ_single, vSd_zero]
      have hvbd : vBoundary (Finsupp.single v 1) =
          Finsupp.single (v ∘ Fin.succAbove 0) 1 - Finsupp.single (v ∘ Fin.succAbove 1) 1 := by
        simp [vBoundary, Fin.sum_univ_two, sub_eq_add_neg]
      rw [hvbd, map_sub, map_sub]
      simp only [coneChain, vBoundary, Finsupp.linearCombination_single, one_smul]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
      have h00 : Fin.cons (barycenter v) (v ∘ Fin.succAbove 0) ∘ Fin.succAbove 0 =
          v ∘ Fin.succAbove 0 := by ext i; simp
      have h01 : Fin.cons (barycenter v) (v ∘ Fin.succAbove 0) ∘ Fin.succAbove 1 =
          fun _ => barycenter v := by ext i; fin_cases i; rfl
      have h10 : Fin.cons (barycenter v) (v ∘ Fin.succAbove 1) ∘ Fin.succAbove 0 =
          v ∘ Fin.succAbove 1 := by ext i; simp
      have h11 : Fin.cons (barycenter v) (v ∘ Fin.succAbove 1) ∘ Fin.succAbove 1 =
          fun _ => barycenter v := by ext i; fin_cases i; rfl
      rw [h00, h01, h10, h11]; abel
  | succ m =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
      rw [vSd_succ_single, vBoundary_cone, vBoundary_vSd m k, vBoundary_vBoundary,
        map_zero, map_zero, sub_zero]

def vMesh {m k : ℕ} (v : Fin (m + 1) → TopSimplex k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (m + 1) × Fin (m + 1) => dist (v p.1) (v p.2)

lemma dist_le_vMesh {m k : ℕ} (v : Fin (m + 1) → TopSimplex k) (i j : Fin (m + 1)) :
    dist (v i) (v j) ≤ vMesh v :=
  Finset.le_sup' (fun p : Fin (m + 1) × Fin (m + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

lemma vMesh_le_iff {m k : ℕ} (v : Fin (m + 1) → TopSimplex k) {D : ℝ} :
    vMesh v ≤ D ↔ ∀ i j, dist (v i) (v j) ≤ D := by
  simp [vMesh]

lemma dist_barycenter_le {m k : ℕ} (v : Fin (m + 1) → TopSimplex k) (i : Fin (m + 1)) :
    dist (barycenter v) (v i) ≤ ((m : ℝ) / (m + 1)) * vMesh v := by
  have hm0 : 0 ≤ vMesh v := le_trans dist_nonneg (dist_le_vMesh v 0 0)
  rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
  intro j
  simp only [barycenter, Real.dist_eq]
  have h1 : (∑ r : Fin (m + 1), (v r).1 j) / (m + 1 : ℝ) - (v i).1 j =
      (∑ r : Fin (m + 1), ((v r).1 j - (v i).1 j)) / (m + 1 : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 1),
    div_le_iff₀ (by positivity)]
  calc |∑ r : Fin (m + 1), ((v r).1 j - (v i).1 j)|
      ≤ ∑ r : Fin (m + 1), |(v r).1 j - (v i).1 j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.univ.erase i, |(v r).1 j - (v i).1 j| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, abs_zero, zero_add]
    _ ≤ ∑ _r ∈ Finset.univ.erase i, vMesh v := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact le_trans (dist_le_pi_dist (v r).1 (v i).1 j) (dist_le_vMesh v r i)
    _ = (m : ℝ) * vMesh v := by
        simp [Finset.card_erase_of_mem]
    _ = (m : ℝ) / (m + 1) * vMesh v * (m + 1) := by field_simp

lemma vSd_support_mesh (m k : ℕ) : ∀ (v : Fin (m + 1) → TopSimplex k)
    (w : Fin (m + 1) → TopSimplex k),
    w ∈ (vSd m k (Finsupp.single v 1)).support →
    (∀ i, (w i).1 ∈ convexHull ℝ (Set.range fun j => (v j).1)) ∧
      vMesh w ≤ ((m : ℝ) / (m + 1)) * vMesh v := by
  induction m with
  | zero =>
    intro v w hw
    have hweq : w = v := mem_support_single_one (by rwa [vSd_zero] at hw)
    rw [hweq]
    refine ⟨fun i => subset_convexHull ℝ (Set.range fun j => (v j).1) ⟨i, rfl⟩, ?_⟩
    simp only [CharP.cast_eq_zero, zero_div, zero_mul]
    rw [vMesh_le_iff]; intro i j; rw [show i = j from Fin.ext (by omega), dist_self]
  | succ m ihm =>
    intro v w hw
    rw [vSd_succ_single] at hw
    simp only [vBoundary, Finsupp.linearCombination_single, one_smul, map_sum, map_smul] at hw
    rcases mem_support_sum_finset hw with ⟨r, _, hwr⟩
    have hwr' := Finsupp.support_smul hwr
    rcases mem_support_linearCombination hwr' with ⟨u, hu, hwu⟩
    have hwueq := mem_support_single_one hwu
    subst hwueq
    obtain ⟨hu_conv, hu_mesh⟩ := ihm (v ∘ r.succAbove) u hu
    have hsub : convexHull ℝ (Set.range fun j => ((v ∘ r.succAbove) j).1) ⊆
        convexHull ℝ (Set.range fun j => (v j).1) :=
      convexHull_mono (by rintro _ ⟨j, rfl⟩; exact ⟨r.succAbove j, rfl⟩)
    have hb_conv : (barycenter v).1 ∈ convexHull ℝ (Set.range fun j => (v j).1) := by
      have hsum1 : ∑ _i : Fin (m + 2), (1 : ℝ) / (m + 2) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      have hsm := (convex_convexHull ℝ (Set.range fun j => (v j).1)).sum_mem
        (t := Finset.univ) (w := fun _ : Fin (m + 2) => (1 : ℝ) / (m + 2))
        (z := fun j => (v j).1) (fun _ _ => by positivity) hsum1
        (fun j _ => subset_convexHull ℝ (Set.range fun j => (v j).1) ⟨j, rfl⟩)
      convert hsm using 1
      ext j
      simp only [barycenter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        div_eq_inv_mul, Finset.mul_sum, Nat.cast_add, Nat.cast_one]
      refine Finset.sum_congr rfl fun i _ => by ring
    let wu : Fin (m + 2) → TopSimplex k := Fin.cons (barycenter v) u
    have hw_conv : ∀ i : Fin (m + 2),
        (wu i).1 ∈ convexHull ℝ (Set.range fun j => (v j).1) := by
      intro i; refine Fin.cases ?_ (fun j => ?_) i
      · exact hb_conv
      · exact hsub (hu_conv j)
    have hfac_mesh : vMesh (v ∘ r.succAbove) ≤ vMesh v := by
      rw [vMesh_le_iff]; intro i j; exact dist_le_vMesh v _ _
    have hbd_u : ∀ j : Fin (m + 1),
        dist (barycenter v) (u j) ≤ (((m + 1 : ℕ) : ℝ) / (m + 2)) * vMesh v := by
      intro j
      set R : ℝ := (((m + 1 : ℕ) : ℝ) / (m + 2)) * vMesh v
      have hball : Set.range (fun i => (v i).1) ⊆ Metric.closedBall (barycenter v).1 R := by
        rintro _ ⟨i, rfl⟩
        rw [Metric.mem_closedBall, dist_comm, ← Subtype.dist_eq]
        refine le_trans (dist_barycenter_le v i) (le_of_eq ?_)
        dsimp [R]; push_cast; ring
      have hcb : Convex ℝ (Metric.closedBall (barycenter v).1 R) := by
        intro a ha b hb p q hp hq hpq
        rw [Metric.mem_closedBall, dist_eq_norm] at ha hb ⊢
        have heq : p • a + q • b - (barycenter v).1 =
            p • (a - (barycenter v).1) + q • (b - (barycenter v).1) := by
          calc p • a + q • b - (barycenter v).1
              = p • a + q • b - (p + q) • (barycenter v).1 := by rw [hpq, one_smul]
            _ = p • (a - (barycenter v).1) + q • (b - (barycenter v).1) := by
              simp [smul_sub, add_smul]; abel
        rw [heq]
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
        calc p * ‖a - (barycenter v).1‖ + q * ‖b - (barycenter v).1‖
            ≤ p * R + q * R :=
              add_le_add (mul_le_mul_of_nonneg_left ha hp) (mul_le_mul_of_nonneg_left hb hq)
          _ = R := by rw [← add_mul, hpq, one_mul]
      have hmem := mem_convexHull_iff.mp (hsub (hu_conv j)) _ hball hcb
      rwa [Metric.mem_closedBall, dist_comm, ← Subtype.dist_eq] at hmem
    refine ⟨hw_conv, ?_⟩
    rw [vMesh_le_iff]
    have hfrac : (m : ℝ) / (m + 1) ≤ ((m + 1 : ℕ) : ℝ) / (m + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
    have hm0 : 0 ≤ vMesh v := le_trans dist_nonneg (dist_le_vMesh v 0 0)
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cons_zero, dist_self]; positivity
    · refine le_trans (hbd_u j') (le_of_eq (by push_cast; ring))
    · rw [dist_comm]; refine le_trans (hbd_u i') (le_of_eq (by push_cast; ring))
    · simp only [Fin.cons_succ]
      calc dist (u i') (u j') ≤ vMesh u := dist_le_vMesh u i' j'
        _ ≤ (m : ℝ) / (m + 1) * vMesh (v ∘ r.succAbove) := hu_mesh
        _ ≤ (m : ℝ) / (m + 1) * vMesh v :=
            mul_le_mul_of_nonneg_left hfac_mesh (by positivity)
        _ ≤ ((m + 1 : ℕ) : ℝ) / (m + 2) * vMesh v :=
            mul_le_mul_of_nonneg_right hfrac hm0
        _ = ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1) * vMesh v := by push_cast; ring

lemma dist_affineSimplex_le_vMesh {m k : ℕ} (v : Fin (m + 1) → TopSimplex k)
    (x y : TopSimplex m) :
    dist (affineSimplex v x) (affineSimplex v y) ≤ vMesh v := by
  have hm0 : 0 ≤ vMesh v := le_trans dist_nonneg (dist_le_vMesh v 0 0)
  rw [Subtype.dist_eq, dist_pi_le_iff hm0]; intro j
  have h1 : ∀ a : TopSimplex m, ∑ i, a.1 i * (v i).1 j - (v 0).1 j =
      ∑ i, a.1 i * ((v i).1 j - (v 0).1 j) := by
    intro a; simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, a.2.2]
  have hlo : ∀ a : TopSimplex m, (affineSimplex v a).1 j ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => (v i).1 j) := by
    intro a
    calc ∑ i, a.1 i * (v i).1 j
        ≤ ∑ i, a.1 i * Finset.univ.sup' Finset.univ_nonempty (fun r => (v r).1 j) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r => (v r).1 j) (Finset.mem_univ i))
              (a.2.1 i)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun r => (v r).1 j) := by
          rw [← Finset.sum_mul, a.2.2, one_mul]
  have hhi : ∀ a : TopSimplex m,
      Finset.univ.inf' Finset.univ_nonempty (fun i => (v i).1 j) ≤ (affineSimplex v a).1 j := by
    intro a
    calc Finset.univ.inf' Finset.univ_nonempty (fun r => (v r).1 j)
        = ∑ i, a.1 i * Finset.univ.inf' Finset.univ_nonempty (fun r => (v r).1 j) := by
          rw [← Finset.sum_mul, a.2.2, one_mul]
      _ ≤ ∑ i, a.1 i * (v i).1 j :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le (fun r => (v r).1 j) (Finset.mem_univ i))
              (a.2.1 i)
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => (v i).1 j)
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => (v i).1 j)
  have hgap : (v imax).1 j - (v imin).1 j ≤ vMesh v :=
    le_trans (le_abs_self _)
      (le_trans (dist_le_pi_dist (v imax).1 (v imin).1 j) (dist_le_vMesh v imax imin))
  rw [Real.dist_eq, abs_le]
  have hxlo := hlo x; have hxhi := hhi x; have hylo := hlo y; have hyhi := hhi y
  rw [himax] at hxlo hylo; rw [himin] at hxhi hyhi
  constructor <;> linarith

noncomputable def stdVerts (k : ℕ) : Fin (k + 1) → TopSimplex k := fun i => simplexV i

lemma affineSimplex_stdVerts (k : ℕ) :
    affineSimplex (stdVerts k) = ContinuousMap.id (TopSimplex k) := by
  ext x j; simp [affineSimplex, stdVerts, simplexV, Pi.single_apply]

noncomputable def vSdIter (n k : ℕ) : (Fin (k + 1) → TopSimplex k) →₀ ℚ :=
  (vSd k k)^[n] (Finsupp.single (stdVerts k) 1)

lemma vSdIter_mesh (n k : ℕ) (w : Fin (k + 1) → TopSimplex k)
    (hw : w ∈ (vSdIter n k).support) :
    vMesh w ≤ ((k : ℝ) / (k + 1)) ^ n * vMesh (stdVerts k) := by
  induction n generalizing w with
  | zero =>
    have hweq : w = stdVerts k := mem_support_single_one hw
    rw [hweq, pow_zero, one_mul]
  | succ n ih =>
    have hw' : w ∈ (vSd k k (vSdIter n k)).support := by
      simpa [vSdIter, Function.iterate_succ_apply'] using hw
    have hsd_supp : ∀ c : (Fin (k + 1) → TopSimplex k) →₀ ℚ,
        w ∈ (vSd k k c).support →
          ∃ u ∈ c.support, w ∈ (vSd k k (Finsupp.single u 1)).support := by
      intro c hc
      have hce : vSd k k c = c.sum (fun u a => a • vSd k k (Finsupp.single u 1)) := by
        conv_lhs => rw [← Finsupp.sum_single c]
        rw [map_finsuppSum]
        refine Finsupp.sum_congr fun u _ => ?_
        have : Finsupp.single u (c u) = c u • Finsupp.single u 1 := by simp
        rw [this, map_smul]
      rw [hce, Finsupp.sum] at hc
      rcases mem_support_sum_finset hc with ⟨u, hu, hwu⟩
      exact ⟨u, hu, Finsupp.support_smul hwu⟩
    rcases hsd_supp (vSdIter n k) hw' with ⟨u, hu, hwu'⟩
    have h1 := (vSd_support_mesh k k u w hwu').2
    have h2 := ih u hu
    calc vMesh w ≤ (k : ℝ) / (k + 1) * vMesh u := h1
      _ ≤ (k : ℝ) / (k + 1) * (((k : ℝ) / (k + 1)) ^ n * vMesh (stdVerts k)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((k : ℝ) / (k + 1)) ^ (n + 1) * vMesh (stdVerts k) := by rw [pow_succ']; ring

noncomputable def sdIter {T : Type} [TopologicalSpace T] (n k : ℕ) :
    FChain T k →ₗ[ℚ] FChain T k :=
  Finsupp.linearCombination ℚ fun σ =>
    (vSdIter n k).sum fun v a =>
      a • Finsupp.single (σ.comp (affineSimplex v)) 1

noncomputable def vPush {m k l : ℕ} (A : Fin (k + 1) → TopSimplex l) :
    ((Fin (m + 1) → TopSimplex k) →₀ ℚ) →ₗ[ℚ] ((Fin (m + 1) → TopSimplex l) →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (fun v => affineSimplex A ∘ v)

lemma barycenter_affine {m k l : ℕ} (A : Fin (k + 1) → TopSimplex l)
    (v : Fin (m + 1) → TopSimplex k) :
    barycenter (affineSimplex A ∘ v) = affineSimplex A (barycenter v) := by
  ext j
  change (∑ i : Fin (m + 1), ∑ r : Fin (k + 1), (v i).1 r * (A r).1 j) / (m + 1 : ℝ) =
    ∑ r : Fin (k + 1), ((∑ i : Fin (m + 1), (v i).1 r) / (m + 1 : ℝ)) * (A r).1 j
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

lemma vBoundary_vPush {m k l : ℕ} (A : Fin (k + 1) → TopSimplex l)
    (c : (Fin (m + 2) → TopSimplex k) →₀ ℚ) :
    vBoundary (vPush A c) = vPush A (vBoundary c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
    simp only [vPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vBoundary,
      Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    rfl

lemma coneChain_vPush {m k l : ℕ} (A : Fin (k + 1) → TopSimplex l) (b : TopSimplex k)
    (c : (Fin (m + 1) → TopSimplex k) →₀ ℚ) :
    coneChain (affineSimplex A b) (vPush A c) = vPush A (coneChain b c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
    simp only [vPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, coneChain,
      Finsupp.linearCombination_single, one_smul]
    congr 1; ext i; refine Fin.cases rfl (fun _ => rfl) i

lemma vSd_vPush (m k l : ℕ) (A : Fin (k + 1) → TopSimplex l) :
    ∀ (c : (Fin (m + 1) → TopSimplex k) →₀ ℚ),
      vSd m l (vPush A c) = vPush A (vSd m k c) := by
  induction m with
  | zero => intro _; rfl
  | succ m ihm =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
      have hs : vPush A (Finsupp.single v (1 : ℚ)) = Finsupp.single (affineSimplex A ∘ v) 1 :=
        Finsupp.mapDomain_single
      rw [hs, vSd_succ_single, vSd_succ_single, barycenter_affine, ← hs, vBoundary_vPush, ihm,
        coneChain_vPush]

lemma vSdIter_vPush {k l : ℕ} (n : ℕ) (A : Fin (k + 1) → TopSimplex l) :
    (vSd k l)^[n] (Finsupp.single A 1) = vPush A (vSdIter n k) := by
  have hA : A = affineSimplex A ∘ stdVerts k := by
    ext i j; change (A i).1 j = (affineSimplex A (stdVerts k i)).1 j
    simp [affineSimplex, stdVerts, simplexV, Pi.single_apply]
  induction n with
  | zero =>
    simp only [vSdIter, Function.iterate_zero, id_eq, vPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rw [← hA]
  | succ n ih =>
    simp only [vSdIter, Function.iterate_succ_apply', ih, vSd_vPush]

lemma affineSimplex_comp {m k l : ℕ} (A : Fin (k + 1) → TopSimplex l)
    (v : Fin (m + 1) → TopSimplex k) :
    (affineSimplex A).comp (affineSimplex v) = affineSimplex (affineSimplex A ∘ v) := by
  ext x j
  change ∑ s : Fin (k + 1), (∑ i : Fin (m + 1), x.1 i * (v i).1 s) * (A s).1 j =
    ∑ i : Fin (m + 1), x.1 i * ∑ s : Fin (k + 1), (v i).1 s * (A s).1 j
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

noncomputable def vEval {T : Type} [TopologicalSpace T] {m k : ℕ} (σ : C(TopSimplex k, T)) :
    ((Fin (m + 1) → TopSimplex k) →₀ ℚ) →ₗ[ℚ] FChain T m :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (σ.comp (affineSimplex v)) 1

lemma fBoundary_vEval {T : Type} [TopologicalSpace T] {m k : ℕ} (σ : C(TopSimplex k, T))
    (c : (Fin (m + 2) → TopSimplex k) →₀ ℚ) :
    fBoundary m (vEval σ c) = vEval σ (vBoundary c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
    simp only [vEval, vBoundary, Finsupp.linearCombination_single, one_smul, fBoundary_single,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ContinuousMap.comp_assoc, affineSimplex_face]

lemma vEval_vPush {T : Type} [TopologicalSpace T] {m k l : ℕ} (σ : C(TopSimplex l, T))
    (A : Fin (k + 1) → TopSimplex l) (c : (Fin (m + 1) → TopSimplex k) →₀ ℚ) :
    vEval σ (vPush A c) = vEval (σ.comp (affineSimplex A)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have ha : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [ha, map_smul, map_smul, map_smul]; congr 1
    simp only [vPush, vEval, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, one_smul]
    congr 1; rw [ContinuousMap.comp_assoc, affineSimplex_comp]

lemma fBoundary_sdIter' {T : Type} [TopologicalSpace T] (n k : ℕ) (c : FChain T (k + 1)) :
    fBoundary k (sdIter n (k + 1) c) = sdIter n k (fBoundary k c) := by
  have hcomm : ∀ m, vBoundary ((vSd (k + 1) (k + 1))^[m]
      (Finsupp.single (stdVerts (k + 1)) 1)) =
      (vSd k (k + 1))^[m] (vBoundary (Finsupp.single (stdVerts (k + 1)) 1)) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', vBoundary_vSd, ih]
  have hlin : ∀ (a b m : ℕ),
      ∃ L : ((Fin (a + 1) → TopSimplex b) →₀ ℚ) →ₗ[ℚ] ((Fin (a + 1) → TopSimplex b) →₀ ℚ),
        ⇑L = (vSd a b)^[m] := by
    intro a b m; induction m with
    | zero => exact ⟨LinearMap.id, rfl⟩
    | succ m ih =>
      rcases ih with ⟨L, hL⟩
      exact ⟨(vSd a b).comp L, by ext x; simp [hL, Function.iterate_succ_apply']⟩
  have hsd_eval : ∀ {m : ℕ} (τ : C(TopSimplex m, T)),
      sdIter n m (Finsupp.single τ 1) = vEval τ (vSdIter n m) := fun τ => by
    simp [sdIter, vEval, Finsupp.linearCombination_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have ha : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [hsd_eval, fBoundary_vEval, vSdIter, hcomm n]
    obtain ⟨L, hL⟩ := hlin k (k + 1) n
    rw [← hL]
    simp only [vBoundary, Finsupp.linearCombination_single, one_smul, fBoundary_single,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [hL, vSdIter_vPush, vEval_vPush, hsd_eval]
    have hface : simplexFace r = affineSimplex (stdVerts (k + 1) ∘ r.succAbove) := by
      rw [← affineSimplex_face, affineSimplex_stdVerts, ContinuousMap.id_comp]
    rw [← hface]

lemma sdIter_fMap {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (n k : ℕ) (c : FChain S k) :
    sdIter n k (fMap f k c) = fMap f k (sdIter n k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have ha : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [ha, map_smul, map_smul, map_smul, map_smul, fMap_single]
    simp only [sdIter, Finsupp.linearCombination_single, map_finsuppSum, map_smul, fMap_single]
    rfl

lemma circleWind_sdIter (n : ℕ) (c : FChain Circle 1) :
    circleWind (sdIter n 1 c) = circleWind c := by
  have hsd_eval : ∀ (m : ℕ) (τ : C(TopSimplex 1, Circle)),
      sdIter m 1 (Finsupp.single τ 1) = vEval τ (vSdIter m 1) := fun m τ => by
    simp [sdIter, vEval, Finsupp.linearCombination_apply]
  have h1 : ∀ d : FChain Circle 1, circleWind (sdIter 1 1 d) = circleWind d := by
    intro d; induction d using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ a =>
      have ha : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
      rw [ha, map_smul, map_smul, map_smul]; congr 1
      obtain ⟨g, hg⟩ := simplex_lift_circle σ
      rw [hsd_eval]
      have hrhs : circleWind (Finsupp.single σ 1) = circleWind1 σ := by
        simp [circleWind]
      rw [hrhs]
      change circleWind (vEval σ (vSd 1 1 (Finsupp.single (stdVerts 1) 1))) = circleWind1 σ
      have hexp : vSd 1 1 (Finsupp.single (stdVerts 1) 1) =
          Finsupp.single (Fin.cons (barycenter (stdVerts 1))
            (stdVerts 1 ∘ Fin.succAbove 0)) 1 -
          Finsupp.single (Fin.cons (barycenter (stdVerts 1))
            (stdVerts 1 ∘ Fin.succAbove 1)) 1 := by
        rw [vSd_succ_single, vSd_zero]
        simp [vBoundary, coneChain, Fin.sum_univ_two, sub_eq_add_neg]
      rw [hexp, map_sub, map_sub]
      simp only [vEval, circleWind, Finsupp.linearCombination_single, one_smul]
      have hw (v : Fin 2 → TopSimplex 1) :
          circleWind1 (σ.comp (affineSimplex v)) = g (v 1) - g (v 0) := by
        rw [circleWind1_eq_of_lift _ (g.comp (affineSimplex v)) (fun x => hg _)]
        have hv1 : affineSimplex v (simplexV 1) = v 1 := by
          ext j; simp [affineSimplex, simplexV]
        have hv0 : affineSimplex v (simplexV 0) = v 0 := by
          ext j; simp [affineSimplex, simplexV]
        simp [hv1, hv0]
      rw [hw, hw]
      have hs0 : (0 : Fin 2).succAbove 0 = 1 := rfl
      have hs1 : (1 : Fin 2).succAbove 0 = 0 := rfl
      simp only [Fin.cons_zero, Fin.cons_one, Function.comp_apply, hs0, hs1, stdVerts,
        circleWind1_eq_of_lift σ g hg]
      ring
  have hcomp : ∀ m (d : FChain Circle 1), sdIter (m + 1) 1 d = sdIter 1 1 (sdIter m 1 d) := by
    intro m d; induction d using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ a =>
      have ha : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
      rw [ha, map_smul, map_smul, map_smul]; congr 1
      rw [hsd_eval, hsd_eval]
      have hvm : vSdIter (m + 1) 1 = vSd 1 1 (vSdIter m 1) := by
        simp [vSdIter, Function.iterate_succ_apply']
      rw [hvm]
      have hstep : ∀ u : (Fin 2 → TopSimplex 1) →₀ ℚ,
          vEval σ (vSd 1 1 u) = sdIter 1 1 (vEval σ u) := fun u => by
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [hx, hy]
        | single v b =>
          have hb : Finsupp.single v b = b • Finsupp.single v 1 := by simp
          rw [hb, map_smul, map_smul, map_smul, map_smul]; congr 1
          have hv : v = affineSimplex v ∘ stdVerts 1 := by
            ext i j; change (v i).1 j = (affineSimplex v (stdVerts 1 i)).1 j
            fin_cases i <;> simp [affineSimplex, stdVerts, simplexV]
          have hs : Finsupp.single v (1 : ℚ) = vPush v (Finsupp.single (stdVerts 1) 1) := by
            rw [vPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← hv]
          rw [hs, vSd_vPush 1 1 1, vEval_vPush]
          have h1s : vEval σ (Finsupp.single v 1) =
              Finsupp.single (σ.comp (affineSimplex v)) 1 := by simp [vEval]
          rw [← hs, h1s, hsd_eval]; rfl
      exact hstep (vSdIter m 1)
  induction n with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ a =>
      have ha : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
      rw [ha, map_smul]; congr 1
      rw [hsd_eval, vSdIter, Function.iterate_zero, id_eq]
      simp only [vEval, Finsupp.linearCombination_single, one_smul, affineSimplex_stdVerts]
      rfl
  | succ m ih => rw [hcomp, h1, ih]

lemma sdIter_support_subset {T : Type} [TopologicalSpace T] {U : Set T}
    (n k : ℕ) (c : FChain T k) (hc : ∀ σ ∈ c.support, Set.range σ ⊆ U) :
    ∀ τ ∈ (sdIter n k c).support, Set.range τ ⊆ U := by
  intro τ hτ
  rcases mem_support_linearCombination hτ with ⟨σ, hσ, hτσ⟩
  rw [Finsupp.sum] at hτσ
  rcases mem_support_sum_finset hτσ with ⟨v, _, hτv⟩
  have hτv' := mem_support_single_one (Finsupp.support_smul hτv)
  subst hτv'
  rintro _ ⟨x, rfl⟩
  exact hc σ hσ ⟨affineSimplex v x, rfl⟩

lemma sdIter_eventually_small {T : Type} [TopologicalSpace T] {U V : Set T}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    (k : ℕ) (c : FChain T k) :
    ∃ n : ℕ, ∀ τ ∈ (sdIter n k c).support, Set.range τ ⊆ U ∨ Set.range τ ⊆ V := by
  have hsingle : ∀ σ : C(TopSimplex k, T), ∃ N : ℕ, ∀ n ≥ N,
      ∀ v ∈ (vSdIter n k).support,
        Set.range (σ.comp (affineSimplex v)) ⊆ U ∨ Set.range (σ.comp (affineSimplex v)) ⊆ V := by
    intro σ
    let cov : Bool → Set (TopSimplex k) := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
    have hopen : ∀ b, IsOpen (cov b) := fun b => by
      cases b <;> simp [cov, hU.preimage σ.continuous, hV.preimage σ.continuous]
    have hucov : (Set.univ : Set (TopSimplex k)) ⊆ ⋃ b, cov b := by
      intro x _
      rcases (hcov.symm ▸ Set.mem_univ (σ x) : σ x ∈ U ∪ V) with h | h
      · exact Set.mem_iUnion.mpr ⟨true, h⟩
      · exact Set.mem_iUnion.mpr ⟨false, h⟩
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hucov
    have hr : (k : ℝ) / (k + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hlim : Filter.Tendsto (fun n : ℕ => ((k : ℝ) / (k + 1)) ^ n * vMesh (stdVerts k))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).mul_const
        (vMesh (stdVerts k))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim δ hδ)
    refine ⟨N, fun n hn v hv => ?_⟩
    have hm : vMesh v < δ := by
      have h1 := vSdIter_mesh n k v hv
      have h2 := hN n hn
      have hpos : 0 ≤ ((k : ℝ) / (k + 1)) ^ n * vMesh (stdVerts k) :=
        mul_nonneg (by positivity) (le_trans dist_nonneg (dist_le_vMesh _ 0 0))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at h2
      linarith
    let x₀ : TopSimplex k := simplexV 0
    obtain ⟨b, hb⟩ := hleb (affineSimplex v x₀) (Set.mem_univ _)
    have hall : ∀ x : TopSimplex k, affineSimplex v x ∈ cov b := fun x =>
      hb (Metric.mem_ball.mpr (lt_of_le_of_lt (dist_affineSimplex_le_vMesh v x x₀) hm))
    cases b
    · right; rintro _ ⟨x, rfl⟩; exact hall x
    · left; rintro _ ⟨x, rfl⟩; exact hall x
  choose N hN using hsingle
  let M := c.support.sup N
  refine ⟨M, fun τ hτ => ?_⟩
  rcases mem_support_linearCombination hτ with ⟨σ, hσ, hτσ⟩
  rw [Finsupp.sum] at hτσ
  rcases mem_support_sum_finset hτσ with ⟨v, hv, hτv⟩
  have hτv' := mem_support_single_one (Finsupp.support_smul hτv)
  subst hτv'
  exact hN σ M (Finset.le_sup hσ) v hv

/-- The unit 2-sphere `S^2 ⊆ ℝ × ℂ`. -/
noncomputable def Sphere2 : Type := {p : ℝ × ℂ // p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}

noncomputable instance : TopologicalSpace Sphere2 := instTopologicalSpaceSubtype

lemma sphere2_h2_nontrivial :
    ∃ z : FChain Sphere2 2, fBoundary 1 z = 0 ∧
      ¬ ∃ w : FChain Sphere2 3, fBoundary 2 w = z := by
  let U : Set Sphere2 := {p | -1 / 2 < p.1.1}
  let V : Set Sphere2 := {p | p.1.1 < 1 / 2}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  have hV : IsOpen V := isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  have hcov : U ∪ V = Set.univ := by
    ext p; simp only [U, V, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_contra h; push Not at h; linarith
  -- Construct northern cap `τ⁺` and southern cap `τ⁻` from two halves of the equator
  let cap (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (θ₀ : ℝ) : C(TopSimplex 2, Sphere2) :=
    { toFun := fun x =>
        let r := x.1 1 + x.1 2
        let φ : ℝ := if r = 0 then 0 else Real.pi * (θ₀ + x.1 2 / r)
        let t := sgn * Real.sqrt (max 0 (1 - r ^ 2))
        let w : ℂ := (r : ℂ) * (Circle.exp φ : ℂ)
        ⟨(t, w), by
          have h0 := x.2.1 0; have h1 := x.2.1 1; have h2 := x.2.1 2
          have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
            simpa [Fin.sum_univ_three, add_assoc] using x.2.2
          have hr0 : 0 ≤ r := by dsimp [r]; linarith
          have hr1 : r ≤ 1 := by dsimp [r]; linarith
          have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
          simp only [t, w, mul_pow, hsgn, one_mul, max_eq_right h1r, Real.sq_sqrt h1r,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
          ring⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact continuous_const.mul (Real.continuous_sqrt.comp
            (continuous_const.max (continuous_const.sub
              (((continuous_apply 1).comp continuous_subtype_val |>.add
                ((continuous_apply 2).comp continuous_subtype_val)).pow 2))))
        · let g : TopSimplex 2 → ℂ := fun x =>
            let r := x.1 1 + x.1 2
            (r : ℂ) * (Circle.exp (if r = 0 then 0 else Real.pi * (θ₀ + x.1 2 / r)) : ℂ)
          change Continuous g
          rw [continuous_iff_continuousAt]; intro x
          by_cases hr : x.1 1 + x.1 2 = 0
          · rw [Metric.continuousAt_iff]; intro ε hε
            refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
            have hg0 : g x = 0 := by
              change ((x.1 1 + x.1 2 : ℝ) : ℂ) * _ = 0
              rw [hr, Complex.ofReal_zero, zero_mul]
            rw [hg0, dist_zero_right]
            have hx1 : x.1 1 = 0 := by linarith [x.2.1 1, x.2.1 2]
            have hx2 : x.1 2 = 0 := by linarith [x.2.1 1, x.2.1 2]
            have hyr0 : 0 ≤ y.1 1 + y.1 2 := add_nonneg (y.2.1 1) (y.2.1 2)
            have hng : ‖g y‖ = y.1 1 + y.1 2 := by
              dsimp only [g]
              rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
                Real.norm_of_nonneg hyr0]
            have hd1 : |y.1 1 - x.1 1| < ε / 2 :=
              lt_of_le_of_lt (dist_le_pi_dist y.1 x.1 1) hy
            have hd2 : |y.1 2 - x.1 2| < ε / 2 :=
              lt_of_le_of_lt (dist_le_pi_dist y.1 x.1 2) hy
            rw [hx1, sub_zero, abs_of_nonneg (y.2.1 1)] at hd1
            rw [hx2, sub_zero, abs_of_nonneg (y.2.1 2)] at hd2
            rw [hng]; linarith
          · have hrc : Continuous (fun y : TopSimplex 2 => y.1 1 + y.1 2) :=
              ((continuous_apply 1).comp continuous_subtype_val).add
                ((continuous_apply 2).comp continuous_subtype_val)
            have hne : ∀ᶠ y in nhds x, y.1 1 + y.1 2 ≠ 0 :=
              hrc.continuousAt.eventually_ne hr
            have hgc : ContinuousAt (fun y : TopSimplex 2 =>
                ((y.1 1 + y.1 2 : ℝ) : ℂ) *
                  (Circle.exp (Real.pi * (θ₀ + y.1 2 / (y.1 1 + y.1 2))) : ℂ)) x := by
              refine (Complex.continuous_ofReal.continuousAt.comp hrc.continuousAt).mul ?_
              refine (continuous_subtype_val.comp Circle.exp.continuous).continuousAt.comp ?_
              refine continuousAt_const.mul (continuousAt_const.add ?_)
              exact ((continuous_apply 2).comp continuous_subtype_val).continuousAt.div
                hrc.continuousAt hr
            exact hgc.congr (hne.mono fun y hy => by simp [g, hy]) }
  let zPlus : FChain Sphere2 2 :=
    Finsupp.single (cap 1 (one_pow 2) 0) 1 + Finsupp.single (cap 1 (one_pow 2) 1) 1
  let zMinus : FChain Sphere2 2 :=
    Finsupp.single (cap (-1) (by norm_num) 0) 1 + Finsupp.single (cap (-1) (by norm_num) 1) 1
  have hcap_fst (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (θ₀ : ℝ) (y : TopSimplex 2) :
      ((cap sgn hsgn θ₀ y).1).1 = sgn * Real.sqrt (max 0 (1 - (y.1 1 + y.1 2) ^ 2)) := rfl
  have hcap_snd (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (θ₀ : ℝ) (y : TopSimplex 2) :
      ((cap sgn hsgn θ₀ y).1).2 = ((y.1 1 + y.1 2 : ℝ) : ℂ) *
        (Circle.exp (if y.1 1 + y.1 2 = 0 then 0 else
          Real.pi * (θ₀ + y.1 2 / (y.1 1 + y.1 2))) : ℂ) := rfl
  let eqArc (θ₀ : ℝ) : C(TopSimplex 1, Sphere2) :=
    have hmem_eq : ∀ x : TopSimplex 1,
        (0 : ℝ) ^ 2 + ‖(Circle.exp (Real.pi * (θ₀ + x.1 1)) : ℂ)‖ ^ 2 = 1 := fun x => by
      rw [Circle.norm_coe]; norm_num
    { toFun := fun x => ⟨(0, (Circle.exp (Real.pi * (θ₀ + x.1 1)) : ℂ)), hmem_eq x⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const : Continuous fun _ : TopSimplex 1 => (0 : ℝ)).prodMk
          (continuous_subtype_val.comp (Circle.exp.continuous.comp
            (continuous_const.mul (continuous_const.add
              ((continuous_apply 1).comp continuous_subtype_val))))))
        hmem_eq }
  have hface0 (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (θ₀ : ℝ) :
      (cap sgn hsgn θ₀).comp (simplexFace 0) = eqArc θ₀ := by
    ext x
    have hr : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    rcases (face2_vals x).1 with ⟨_, h1, h2⟩
    apply Subtype.ext; apply Prod.ext
    · exact (hcap_fst sgn hsgn θ₀ (simplexFace 0 x)).trans (by rw [h1, h2, hr]; simp; rfl)
    · have hs2 := hcap_snd sgn hsgn θ₀ (simplexFace 0 x)
      rw [h1, h2, hr, if_neg one_ne_zero, div_one, Complex.ofReal_one, one_mul] at hs2
      exact hs2
  have hmer1 (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      (cap sgn hsgn 0).comp (simplexFace 1) = (cap sgn hsgn 1).comp (simplexFace 2) := by
    ext x
    rcases (face2_vals x).2.1 with ⟨_, hf11, hf12⟩
    rcases (face2_vals x).2.2 with ⟨_, hf21, hf22⟩
    apply Subtype.ext; apply Prod.ext
    · exact (hcap_fst sgn hsgn 0 (simplexFace 1 x)).trans
        ((by rw [hf11, hf12, hf21, hf22, zero_add, add_zero] : _ = _).trans
          (hcap_fst sgn hsgn 1 (simplexFace 2 x)).symm)
    · refine (hcap_snd sgn hsgn 0 (simplexFace 1 x)).trans
        (Eq.trans ?_ (hcap_snd sgn hsgn 1 (simplexFace 2 x)).symm)
      rw [hf11, hf12, hf21, hf22, zero_add, add_zero]
      by_cases hx : x.1 1 = 0 <;> simp [hx]
  have hmer2 (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      (cap sgn hsgn 1).comp (simplexFace 1) = (cap sgn hsgn 0).comp (simplexFace 2) := by
    ext x
    rcases (face2_vals x).2.1 with ⟨_, hf11, hf12⟩
    rcases (face2_vals x).2.2 with ⟨_, hf21, hf22⟩
    apply Subtype.ext; apply Prod.ext
    · exact (hcap_fst sgn hsgn 1 (simplexFace 1 x)).trans
        ((by rw [hf11, hf12, hf21, hf22, zero_add, add_zero] : _ = _).trans
          (hcap_fst sgn hsgn 0 (simplexFace 2 x)).symm)
    · refine (hcap_snd sgn hsgn 1 (simplexFace 1 x)).trans
        (Eq.trans ?_ (hcap_snd sgn hsgn 0 (simplexFace 2 x)).symm)
      rw [hf11, hf12, hf21, hf22, zero_add, add_zero]
      by_cases hx : x.1 1 = 0
      · simp [hx]
      · simp only [if_neg hx, div_self hx, zero_div, add_zero]
        have hexp : Circle.exp (Real.pi * (1 + 1)) = Circle.exp (Real.pi * 0) :=
          (circle_exp_eq_iff _ _).mpr ⟨1, by push_cast; ring⟩
        rw [hexp]
  have hbd_cap (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      fBoundary 1 (Finsupp.single (cap sgn hsgn 0) 1 + Finsupp.single (cap sgn hsgn 1) 1) =
        Finsupp.single (eqArc 0) 1 + Finsupp.single (eqArc 1) 1 := by
    rw [map_add, fBoundary_single, fBoundary_single, Fin.sum_univ_three, Fin.sum_univ_three,
      hface0 sgn hsgn 0, hface0 sgn hsgn 1, hmer1 sgn hsgn, hmer2 sgn hsgn]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two,
      Even.neg_pow, one_pow, one_smul, neg_smul]
    abel
  have hmem_add {α : Type} {a b : α →₀ ℚ} {x : α} (hx : x ∈ (a + b).support) :
      x ∈ a.support ∨ x ∈ b.support := by
    classical exact Finset.mem_union.mp (Finsupp.support_add hx)
  have hzPlusU : ∀ σ ∈ zPlus.support, Set.range σ ⊆ U := by
    intro σ hσ
    rcases hmem_add hσ with h | h <;>
      rcases mem_support_single_one h with rfl <;>
      (rintro _ ⟨x, rfl⟩; change (-1 : ℝ) / 2 < 1 * Real.sqrt _
       linarith [Real.sqrt_nonneg (max 0 (1 - (x.1 1 + x.1 2) ^ 2))])
  have hzMinusV : ∀ σ ∈ zMinus.support, Set.range σ ⊆ V := by
    intro σ hσ
    rcases hmem_add hσ with h | h <;>
      rcases mem_support_single_one h with rfl <;>
      (rintro _ ⟨x, rfl⟩; change (-1) * Real.sqrt _ < (1 : ℝ) / 2
       linarith [Real.sqrt_nonneg (max 0 (1 - (x.1 1 + x.1 2) ^ 2))])
  refine ⟨zPlus - zMinus, ?_, ?_⟩
  · rw [map_sub, hbd_cap 1 (one_pow 2), hbd_cap (-1) (by norm_num), sub_self]
  · rintro ⟨w, hw⟩
    obtain ⟨n, hn⟩ := sdIter_eventually_small hU hV hcov 3 w
    classical
    let c := sdIter n 3 w
    let cU : FChain Sphere2 3 :=
      ∑ τ ∈ c.support, if Set.range τ ⊆ U then Finsupp.single τ (c τ) else 0
    let cV : FChain Sphere2 3 :=
      ∑ τ ∈ c.support, if Set.range τ ⊆ U then 0 else Finsupp.single τ (c τ)
    have hcUV : cU + cV = c := by
      rw [← Finset.sum_add_distrib]
      have h1 : (∑ τ ∈ c.support,
          ((if Set.range τ ⊆ U then Finsupp.single τ (c τ) else 0) +
           (if Set.range τ ⊆ U then 0 else Finsupp.single τ (c τ)))) =
          ∑ τ ∈ c.support, Finsupp.single τ (c τ) :=
        Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
      rw [h1]; exact Finsupp.sum_single c
    have hcU_in : ∀ τ ∈ cU.support, Set.range τ ⊆ U := fun τ hτ => by
      rcases mem_support_sum_finset hτ with ⟨τ', _, h⟩
      split_ifs at h with hU'
      · have : τ = τ' := by
          by_contra hne; exact Finsupp.mem_support_iff.mp h (Finsupp.single_eq_of_ne hne)
        rwa [this]
      · simp at h
    have hcV_in : ∀ τ ∈ cV.support, Set.range τ ⊆ V := fun τ hτ => by
      rcases mem_support_sum_finset hτ with ⟨τ', hτ'c, h⟩
      split_ifs at h with hU'
      · simp at h
      · have : τ = τ' := by
          by_contra hne; exact Finsupp.mem_support_iff.mp h (Finsupp.single_eq_of_ne hne)
        subst this; exact (hn τ hτ'c).resolve_left hU'
    have hbd_in {W : Set Sphere2} (d : FChain Sphere2 3)
        (hd : ∀ τ ∈ d.support, Set.range τ ⊆ W) :
        ∀ σ ∈ (fBoundary 2 d).support, Set.range σ ⊆ W := by
      intro σ hσ
      rcases mem_support_linearCombination hσ with ⟨τ, hτ, hστ⟩
      rcases mem_support_sum_finset hστ with ⟨i, _, hσi⟩
      rcases mem_support_single_one (Finsupp.support_smul hσi) with rfl
      rintro _ ⟨x, rfl⟩; exact hd τ hτ ⟨simplexFace i x, rfl⟩
    let u : FChain Sphere2 2 := sdIter n 2 zPlus - fBoundary 2 cU
    have hu_eq : u = sdIter n 2 zMinus + fBoundary 2 cV := by
      have h1 := congrArg (sdIter n 2) hw
      rw [← fBoundary_sdIter', show sdIter n 3 w = c from rfl, ← hcUV, map_add, map_sub] at h1
      dsimp [u]
      exact sub_eq_iff_eq_add.mpr (by
        calc sdIter n 2 zPlus
            = (sdIter n 2 zPlus - sdIter n 2 zMinus) + sdIter n 2 zMinus :=
                (sub_add_cancel _ _).symm
          _ = (fBoundary 2 cU + fBoundary 2 cV) + sdIter n 2 zMinus := by rw [← h1]
          _ = sdIter n 2 zMinus + fBoundary 2 cV + fBoundary 2 cU := by abel)
    have hu_UV : ∀ σ ∈ u.support, Set.range σ ⊆ U ∩ V := by
      intro σ hσ
      have hinU : Set.range σ ⊆ U := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hσ) with h | h
        · exact sdIter_support_subset n 2 zPlus hzPlusU σ h
        · exact hbd_in cU hcU_in σ h
      have hinV : Set.range σ ⊆ V := by
        rw [hu_eq] at hσ
        rcases hmem_add hσ with h | h
        · exact sdIter_support_subset n 2 zMinus hzMinusV σ h
        · exact hbd_in cV hcV_in σ h
      exact Set.subset_inter hinU hinV
    have hw_ne : ∀ p : ↥(U ∩ V), p.1.1.2 ≠ 0 := by
      intro p hp
      have hsq := p.1.2
      have h1 : -1 / 2 < p.1.1.1 := p.2.1
      have h2 : p.1.1.1 < 1 / 2 := p.2.2
      simp only [hp, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at hsq
      nlinarith
    have hw_cont : Continuous (fun p : ↥(U ∩ V) => p.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    let rad : C(↥(U ∩ V), Circle) :=
      ⟨fun p => ⟨p.1.1.2 / ↑‖p.1.1.2‖, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.mpr (hw_ne p))])⟩,
       Continuous.subtype_mk
        (hw_cont.div (Complex.continuous_ofReal.comp hw_cont.norm)
          (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne p)))) _⟩
    let iUV : C(↥(U ∩ V), Sphere2) := ⟨Subtype.val, continuous_subtype_val⟩
    let uLift : FChain ↥(U ∩ V) 2 :=
      ∑ s ∈ u.support.attach, u s.1 •
        Finsupp.single ⟨fun x => ⟨s.1 x, hu_UV s.1 s.2 ⟨x, rfl⟩⟩, s.1.continuous.subtype_mk _⟩ 1
    have huLift : fMap iUV 2 uLift = u := by
      simp only [uLift, map_sum, map_smul, fMap_single]
      have hsub : ∀ s : {x // x ∈ u.support},
          iUV.comp ⟨fun x => ⟨s.1 x, hu_UV s.1 s.2 ⟨x, rfl⟩⟩, s.1.continuous.subtype_mk _⟩ = s.1 :=
        fun _ => by ext; rfl
      simp only [hsub]
      rw [Finset.sum_attach u.support (fun s => u s • Finsupp.single s 1)]
      conv_rhs => rw [← Finsupp.sum_single u]
      exact Finset.sum_congr rfl fun s _ => by simp
    -- Compute `∂_1 u = sdIter n 1 (eqArc 0 + eqArc 1)`
    have hdu : fBoundary 1 u =
        sdIter n 1 (Finsupp.single (eqArc 0) 1 + Finsupp.single (eqArc 1) 1) := by
      simp only [u, map_sub, fBoundary_comp_fBoundary, sub_zero, fBoundary_sdIter', zPlus, hbd_cap]
    let eqC (θ₀ : ℝ) : C(TopSimplex 1, ↥(U ∩ V)) :=
      ⟨fun x => ⟨eqArc θ₀ x, ⟨by show (-1 : ℝ) / 2 < 0; norm_num,
        by show (0 : ℝ) < 1 / 2; norm_num⟩⟩,
       (eqArc θ₀).continuous.subtype_mk _⟩
    have heq_map : fMap iUV 1 (sdIter n 1 (Finsupp.single (eqC 0) 1 + Finsupp.single (eqC 1) 1)) =
        fBoundary 1 (fMap iUV 2 uLift) := by
      rw [huLift, hdu, ← sdIter_fMap, map_add, fMap_single, fMap_single]; rfl
    have hinj1 : Function.Injective (fMap iUV 1) :=
      Finsupp.mapDomain_injective fun a b hab =>
        ContinuousMap.ext fun y => Subtype.ext (congrFun (congrArg DFunLike.coe hab) y)
    have heq_uv : sdIter n 1 (Finsupp.single (eqC 0) 1 + Finsupp.single (eqC 1) 1) =
        fBoundary 1 uLift :=
      hinj1 (by rw [heq_map, fBoundary_fMap])
    have h0 : circleWind (fMap rad 1
        (sdIter n 1 (Finsupp.single (eqC 0) 1 + Finsupp.single (eqC 1) 1))) = 0 := by
      rw [heq_uv, ← fBoundary_fMap, circleWind_fBoundary]
    rw [← sdIter_fMap, circleWind_sdIter, map_add, fMap_single, fMap_single, map_add] at h0
    have hrad (θ₀ : ℝ) : circleWind (Finsupp.single (rad.comp (eqC θ₀)) 1) = Real.pi := by
      simp only [circleWind, Finsupp.linearCombination_single, one_smul]
      rw [circleWind1_eq_of_lift _
        ⟨fun x => Real.pi * (θ₀ + x.1 1),
          continuous_const.mul (continuous_const.add
            ((continuous_apply 1).comp continuous_subtype_val))⟩
        (fun x => by
          apply Subtype.ext
          have hrc : ((rad.comp (eqC θ₀)) x : ℂ) =
              (Circle.exp (Real.pi * (θ₀ + x.1 1)) : ℂ) /
                ↑‖(Circle.exp (Real.pi * (θ₀ + x.1 1)) : ℂ)‖ := rfl
          rw [hrc, Circle.norm_coe, Complex.ofReal_one, div_one]; rfl)]
      simp [simplexV]; ring
    rw [hrad 0, hrad 1] at h0
    linarith [Real.pi_pos]

lemma natCast_le_rank_two_of_sphere2 {T : Type} [TopologicalSpace T] {n : ℕ}
    (ι : Fin n → C(Sphere2, T)) (p : Fin n → C(T, Sphere2))
    (hdiag : ∀ i, (p i).comp (ι i) = ContinuousMap.id Sphere2)
    (hoff : ∀ i j, i ≠ j → ∃ pt : Sphere2,
      ContinuousMap.Homotopic ((p i).comp (ι j)) (ContinuousMap.const Sphere2 pt)) :
    (n : Cardinal) ≤ singularCohomologyRank T 2 := by
  obtain ⟨e, he0, he_not_bd⟩ := sphere2_h2_nontrivial
  have hconst_bd : ∀ pt : Sphere2, ∃ w : FChain Sphere2 3,
      fBoundary 2 w = fMap (ContinuousMap.const Sphere2 pt) 2 e := by
    intro pt
    let c₂ : C(TopSimplex 2, Sphere2) := ContinuousMap.const _ pt
    let c₃ : C(TopSimplex 3, Sphere2) := ContinuousMap.const _ pt
    have hsum : ∀ u : FChain Sphere2 2, fMap (ContinuousMap.const Sphere2 pt) 2 u =
        (u.sum fun _ a => a) • Finsupp.single c₂ 1 := fun u => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, ha, hb, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_smul]
      | single σ a =>
        rw [fMap_single, Finsupp.sum_single_index rfl]
        have : (ContinuousMap.const Sphere2 pt).comp σ = c₂ := by ext; rfl
        simp [this]
    let c₁ : C(TopSimplex 1, Sphere2) := ContinuousMap.const _ pt
    have hbd2 : fBoundary 1 (Finsupp.single c₂ 1) = Finsupp.single c₁ 1 := by
      rw [fBoundary_single, Fin.sum_univ_three]
      have hf : ∀ i : Fin 3, c₂.comp (simplexFace i) = c₁ := fun _ => by ext; rfl
      simp [hf]
    have h0 : fBoundary 1 (fMap (ContinuousMap.const Sphere2 pt) 2 e) = 0 := by
      rw [fBoundary_fMap, he0, map_zero]
    rw [hsum e, map_smul, hbd2] at h0
    have hq0 : (e.sum fun _ a => a) = 0 := by
      have := Finsupp.ext_iff.mp h0 c₁; simpa using this
    exact ⟨0, by rw [hsum e, hq0, zero_smul, map_zero]⟩
  refine natCast_le_rank_succ 1 n (fun j => fMap (ι j) 2 e)
    (fun j => by rw [fBoundary_fMap, he0, map_zero]) ?_
  intro c ⟨w, hw⟩
  ext i
  have h1 := congrArg (fMap (p i) 2) hw
  rw [← fBoundary_fMap, map_sum] at h1
  have hcomp_map : ∀ (j : Fin n) (u : FChain Sphere2 2),
      fMap (p i) 2 (fMap (ι j) 2 u) = fMap ((p i).comp (ι j)) 2 u := fun j u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single σ a => simp only [fMap_single]; rfl
  have hid_map : ∀ u : FChain Sphere2 2, fMap (ContinuousMap.id Sphere2) 2 u = u := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb]
    | single σ a => rw [fMap_single]; rfl
  have hoff_bd : ∀ j, j ≠ i →
      ∃ wj : FChain Sphere2 3, fBoundary 2 wj = c j • fMap ((p i).comp (ι j)) 2 e := by
    intro j hji
    obtain ⟨pt, hhom⟩ := hoff i j hji.symm
    obtain ⟨w₁, hw₁⟩ := fMap_homotopic hhom 1 e he0
    obtain ⟨w₂, hw₂⟩ := hconst_bd pt
    refine ⟨c j • (w₁ + w₂), ?_⟩
    rw [map_smul, map_add, hw₁, hw₂, sub_add_cancel]
  choose wj hwj using fun j : {x : Fin n // x ∈ Finset.univ.erase i} =>
    hoff_bd j.1 (Finset.ne_of_mem_erase j.2)
  have hsum_eq : ∑ j : Fin n, fMap (p i) 2 (c j • fMap (ι j) 2 e) =
      c i • e + fBoundary 2 (∑ j ∈ (Finset.univ.erase i).attach, wj j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), map_smul, hcomp_map, hdiag i,
      hid_map, map_sum]
    congr 1
    rw [← Finset.sum_attach (Finset.univ.erase i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hcomp_map, ← hwj j]
  rw [hsum_eq] at h1
  by_contra hci
  refine he_not_bd ⟨(c i)⁻¹ • (fMap (p i) 3 w - ∑ j ∈ (Finset.univ.erase i).attach, wj j), ?_⟩
  rw [map_smul, map_sub, h1, add_sub_cancel_right, inv_smul_smul₀ hci]

end Cohomology

open MvPolynomial

lemma isHomogeneous_eval_smul {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) (c : ℂ) (v : Fin n → ℂ) :
    MvPolynomial.eval (c • v) f = c ^ d * MvPolynomial.eval v f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin n, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma mem_homogZeroLocus_mk {N : ℕ} {S : Set (MvPolynomial (Fin (N + 1)) ℂ)}
    (hS : ∀ f ∈ S, ∃ d : ℕ, f.IsHomogeneous d) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ HomogZeroLocus S ↔ ∀ f ∈ S, MvPolynomial.eval v f = 0 := by
  refine ⟨fun h f hf => h f hf v hv rfl, fun h f hf w hw hmk => ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  obtain ⟨d, hd⟩ := hS f hf
  rw [show w = (c : ℂ) • v from hc.symm, isHomogeneous_eval_smul hd (c : ℂ) v, h f hf, mul_zero]

lemma isProjZariskiClosed_empty (N : ℕ) : IsProjZariskiClosed (∅ : Set (ProjSpace N)) := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf; rw [Set.mem_singleton_iff.mp hf]; exact ⟨0, isHomogeneous_one (Fin (N + 1)) ℂ⟩
  · ext p; induction p using Projectivization.ind with | h v hv =>
    simp only [Set.mem_empty_iff_false, HomogZeroLocus, Set.mem_ofPred_eq, false_iff, not_forall]
    exact ⟨1, rfl, v, hv, rfl, by simp⟩

lemma isProjZariskiClosed_univ (N : ℕ) : IsProjZariskiClosed (Set.univ : Set (ProjSpace N)) :=
  ⟨∅, fun _ h => h.elim, by ext p; simp [HomogZeroLocus]⟩

lemma isProjZariskiClosed_inter {N : ℕ} {A B : Set (ProjSpace N)}
    (hA : IsProjZariskiClosed A) (hB : IsProjZariskiClosed B) :
    IsProjZariskiClosed (A ∩ B) := by
  rcases hA with ⟨SA, hSA, rfl⟩; rcases hB with ⟨SB, hSB, rfl⟩
  refine ⟨SA ∪ SB, fun f hf => hf.elim (hSA f) (hSB f), ?_⟩
  ext p; simp only [Set.mem_inter_iff, HomogZeroLocus, Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun ⟨h1, h2⟩ f hf => hf.elim (h1 f) (h2 f),
    fun h => ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩⟩

lemma isProjZariskiClosed_iInter {N : ℕ} {ι : Sort*} {F : ι → Set (ProjSpace N)}
    (hF : ∀ i, IsProjZariskiClosed (F i)) : IsProjZariskiClosed (⋂ i, F i) := by
  by_cases hne : Nonempty ι
  · choose S hS heq using hF
    refine ⟨⋃ i, S i, ?_, ?_⟩
    · rintro f hf; rcases Set.mem_iUnion.mp hf with ⟨i, hi⟩; exact hS i f hi
    · ext p; simp only [heq, Set.mem_iInter, HomogZeroLocus, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h f ⟨i, hi⟩ => h i f hi, fun h i f hi => h f ⟨i, hi⟩⟩
  · have : (⋂ i, F i) = Set.univ := by ext p; simp [not_nonempty_iff.mp hne]
    rw [this]; exact isProjZariskiClosed_univ N

lemma isProjZariskiClosed_union {N : ℕ} {A B : Set (ProjSpace N)}
    (hA : IsProjZariskiClosed A) (hB : IsProjZariskiClosed B) :
    IsProjZariskiClosed (A ∪ B) := by
  rcases hA with ⟨SA, hSA, rfl⟩; rcases hB with ⟨SB, hSB, rfl⟩
  refine ⟨{h | ∃ f ∈ SA, ∃ g ∈ SB, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨d1, hd1⟩ := hSA f hf; obtain ⟨d2, hd2⟩ := hSB g hg
    exact ⟨d1 + d2, hd1.mul hd2⟩
  · ext p; induction p using Projectivization.ind with | h v hv =>
    have hmul : ∀ h ∈ {h | ∃ f ∈ SA, ∃ g ∈ SB, h = f * g}, ∃ d, h.IsHomogeneous d := by
      rintro _ ⟨f, hf, g, hg, rfl⟩
      obtain ⟨d1, hd1⟩ := hSA f hf; obtain ⟨d2, hd2⟩ := hSB g hg
      exact ⟨d1 + d2, hd1.mul hd2⟩
    rw [Set.mem_union, mem_homogZeroLocus_mk hSA, mem_homogZeroLocus_mk hSB,
      mem_homogZeroLocus_mk hmul]
    constructor
    · rintro (h | h) _ ⟨f, hf, g, hg, rfl⟩ <;> simp [h _ ‹_›]
    · intro h; by_contra hno; push Not at hno
      rcases hno with ⟨⟨f, hf, hfv⟩, ⟨g, hg, hgv⟩⟩
      have := h (f * g) ⟨f, hf, g, hg, rfl⟩
      rw [map_mul] at this
      exact mul_ne_zero hfv hgv this

lemma isProjZariskiClosed_single {N : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) : IsProjZariskiClosed (HomogZeroLocus {f}) :=
  ⟨{f}, fun _ h => ⟨d, (Set.mem_singleton_iff.mp h) ▸ hf⟩, rfl⟩

lemma isProjZariskiClosed_coord {N : ℕ} (k : Fin (N + 1)) :
    IsProjZariskiClosed
      {p : ProjSpace N | ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p → v k = 0} := by
  convert isProjZariskiClosed_single (N := N) (d := 1) (isHomogeneous_X ℂ k) using 1
  ext p; simp [HomogZeroLocus]

noncomputable def stdPt {N : ℕ} (k : Fin (N + 1)) : ProjSpace N :=
  Projectivization.mk ℂ (Pi.single k (1 : ℂ))
    (fun h => one_ne_zero (by simpa using congrFun h k : (1 : ℂ) = 0))

lemma mk_eq_stdPt_iff {N : ℕ} (k : Fin (N + 1)) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv = stdPt k ↔ ∀ j ≠ k, v j = 0 := by
  constructor
  · intro h j hj
    rw [stdPt] at h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
    have := congrFun hc j
    have h0 : (c : ℂ) * v j = 0 := by simpa [Pi.single_eq_of_ne hj] using this.symm
    exact (mul_eq_zero.mp h0).resolve_left c.ne_zero
  · intro h
    have hvk : v k ≠ 0 := by
      intro hk; apply hv; ext j; by_cases hjk : j = k
      · subst hjk; exact hk
      · exact h j hjk
    rw [stdPt, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v k) hvk, ?_⟩
    ext j; by_cases hjk : j = k
    · subst hjk; simp
    · simp [Pi.single_eq_of_ne hjk, h j hjk]

lemma isProjZariskiClosed_singleton_stdPt {N : ℕ} (k : Fin (N + 1)) :
    IsProjZariskiClosed ({stdPt k} : Set (ProjSpace N)) := by
  refine ⟨{f | ∃ j ≠ k, f = MvPolynomial.X j}, ?_, ?_⟩
  · rintro _ ⟨j, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ j⟩
  · ext p; induction p using Projectivization.ind with | h v hv =>
    rw [Set.mem_singleton_iff, mk_eq_stdPt_iff,
      mem_homogZeroLocus_mk (by rintro _ ⟨j, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ j⟩)]
    constructor
    · rintro h _ ⟨j, hj, rfl⟩; simp [h j hj]
    · intro h j hj; simpa using h (X j) ⟨j, hj, rfl⟩

lemma isQuasiProjVariety_of_closed_in {N : ℕ} {X Z : Set (ProjSpace N)}
    (hX : IsQuasiProjVariety X) (hZ : IsZariskiClosedIn X Z) : IsQuasiProjVariety Z := by
  rcases hX with ⟨V, W, hV, hW, rfl⟩
  rcases hZ with ⟨_, F, hF, rfl⟩
  refine ⟨V ∩ F, W, isProjZariskiClosed_inter hV hF, hW, ?_⟩
  ext p; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto

lemma isQuasiProjVariety_diff {N : ℕ} {X F : Set (ProjSpace N)}
    (hX : IsQuasiProjVariety X) (hF : IsProjZariskiClosed F) : IsQuasiProjVariety (X \ F) := by
  rcases hX with ⟨V, W, hV, hW, rfl⟩
  exact ⟨V, W ∪ F, hV, isProjZariskiClosed_union hW hF, Set.sdiff_sdiff⟩

lemma isZariskiOpen_iff {N : ℕ} (X : Set (ProjSpace N)) (U : Set X) :
    @IsOpen X (zariskiTopology X) U ↔
      ∃ F : Set (ProjSpace N), IsProjZariskiClosed F ∧ U = {x : X | x.1 ∉ F} := by
  let B : Set (Set X) :=
    {U | ∃ F : Set (ProjSpace N), IsProjZariskiClosed F ∧ U = {x : X | x.1 ∉ F}}
  refine ⟨fun h => ?_, fun h => TopologicalSpace.isOpen_generateFrom_of_mem h⟩
  induction h with
  | basic U hU => exact hU
  | univ => exact ⟨∅, isProjZariskiClosed_empty N, by ext; simp⟩
  | inter U₁ U₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hF₁, rfl⟩; rcases ih₂ with ⟨F₂, hF₂, rfl⟩
    exact ⟨F₁ ∪ F₂, isProjZariskiClosed_union hF₁ hF₂, by ext; simp [not_or]⟩
  | sUnion S _ ih =>
    choose F hF heq using fun U : S => ih U.1 U.2
    refine ⟨⋂ U : S, F U, isProjZariskiClosed_iInter hF, ?_⟩
    ext x; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_iInter, not_forall]
    constructor
    · rintro ⟨U, hU, hx⟩
      refine ⟨⟨U, hU⟩, ?_⟩
      have : x ∈ {y : X | y.1 ∉ F ⟨U, hU⟩} := heq ⟨U, hU⟩ ▸ hx
      exact this
    · rintro ⟨⟨U, hU⟩, hx⟩
      refine ⟨U, hU, ?_⟩
      have hUeq : U = {y : X | y.1 ∉ F ⟨U, hU⟩} := heq ⟨U, hU⟩; rw [hUeq]; exact hx

lemma isZariskiClosed_iff {N : ℕ} (X : Set (ProjSpace N)) (Z : Set X) :
    @IsClosed X (zariskiTopology X) Z ↔
      ∃ F : Set (ProjSpace N), IsProjZariskiClosed F ∧ Z = {x : X | x.1 ∈ F} := by
  rw [← @isOpen_compl_iff X Z (zariskiTopology X), isZariskiOpen_iff]
  constructor
  · rintro ⟨F, hF, h⟩
    refine ⟨F, hF, ?_⟩
    ext x; have hx := Set.ext_iff.mp h x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢; tauto
  · rintro ⟨F, hF, h⟩
    refine ⟨F, hF, ?_⟩
    ext x; have hx := Set.ext_iff.mp h x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢; tauto

lemma mvPoly_continuous_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : Fin n → ℂ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

/-! ### Analytic topology helpers: continuity, non-compactness -/

lemma proj_lift_continuous {N : ℕ} {X : Set (ProjSpace N)} {T : Type*} [TopologicalSpace T]
    (g : {w : Fin (N + 1) → ℂ // w ≠ 0} → T)
    (hscale : ∀ (c : ℂˣ) (v : {w : Fin (N + 1) → ℂ // w ≠ 0}),
      g ⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ = g v)
    (hcont : ContinuousOn g {v | Projectivization.mk ℂ v.1 v.2 ∈ X}) :
    ∃ f : X → T,
      @Continuous X T (analyticSubspaceTopology X) _ f ∧
      ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) (hx : Projectivization.mk ℂ v hv ∈ X),
        f ⟨Projectivization.mk ℂ v hv, hx⟩ = g ⟨v, hv⟩ := by
  let : TopologicalSpace (ProjSpace N) := projAnalyticTopology N
  let : TopologicalSpace X := analyticSubspaceTopology X
  let q : {w : Fin (N + 1) → ℂ // w ≠ 0} → ProjSpace N := fun v => Projectivization.mk ℂ v.1 v.2
  let f : X → T := fun x =>
    g ⟨x.1.rep, x.1.rep_nonzero⟩
  have hfeq : ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) (hx : Projectivization.mk ℂ v hv ∈ X),
      f ⟨Projectivization.mk ℂ v hv, hx⟩ = g ⟨v, hv⟩ := by
    intro v hv hx
    have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ v hv).rep
        (Projectivization.mk ℂ v hv).rep_nonzero = Projectivization.mk ℂ v hv :=
      Projectivization.mk_rep _
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
    rw [Units.smul_def] at hc
    have h1 := hscale c ⟨v, hv⟩
    change g ⟨(Projectivization.mk ℂ v hv).rep, _⟩ = g ⟨v, hv⟩
    rw [← h1]; congr 1; exact Subtype.ext hc.symm
  refine ⟨f, ?_, hfeq⟩
  rw [continuous_def]; intro U hU
  let SubV := {w : Fin (N + 1) → ℂ // w ≠ 0}
  rcases continuousOn_iff'.mp hcont U hU with ⟨W, hWopen, hWinter⟩
  let Wsat : Set SubV :=
    ⋃ c : ℂˣ, (fun v : SubV =>
      (⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ : SubV)) ⁻¹' W
  have hWsat_open : IsOpen Wsat := isOpen_iUnion fun c => by
    have hc : Continuous (fun v : SubV =>
        (⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ : SubV)) :=
      Continuous.subtype_mk (by fun_prop) _
    exact hWopen.preimage hc
  let V : Set (ProjSpace N) := {p | ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = p → (⟨v, hv⟩ : SubV) ∈ Wsat}
  have hqV : q ⁻¹' V = Wsat := by
    ext ⟨v, hv⟩
    simp only [Set.mem_preimage, q, V, Set.mem_ofPred_eq, Wsat, Set.mem_iUnion]
    constructor
    · intro h; exact h v hv rfl
    · rintro ⟨c, hc⟩ w hw hmk
      obtain ⟨c', hc'⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk.symm
      rw [Units.smul_def] at hc'
      refine ⟨c * c', ?_⟩
      convert hc using 1; ext j
      have hj := congrFun hc'.symm j
      simp only [Units.val_mul, Pi.smul_apply, smul_eq_mul, hj, mul_assoc]
  have hVopen : IsOpen V := by
    rw [isOpen_coinduced]; exact hqV.symm ▸ hWsat_open
  have hpre : f ⁻¹' U = Subtype.val ⁻¹' V := by
    ext ⟨p, hp⟩
    induction p using Projectivization.ind with | h v hv =>
    simp only [Set.mem_preimage, hfeq v hv hp]
    have hvS : (⟨v, hv⟩ : SubV) ∈ {u : SubV | q u ∈ X} := hp
    have hiff : g ⟨v, hv⟩ ∈ U ↔ (⟨v, hv⟩ : SubV) ∈ W :=
      ⟨fun hU => ((Set.ext_iff.mp hWinter ⟨v, hv⟩).mp ⟨hU, hvS⟩).1,
       fun hW => ((Set.ext_iff.mp hWinter ⟨v, hv⟩).mpr ⟨hW, hvS⟩).1⟩
    rw [hiff]
    have hvV : Projectivization.mk ℂ v hv ∈ V ↔ (⟨v, hv⟩ : SubV) ∈ Wsat :=
      Set.ext_iff.mp hqV ⟨v, hv⟩
    rw [hvV]
    constructor
    · intro hW; exact Set.mem_iUnion.mpr ⟨1, by simpa using hW⟩
    · intro hWs
      rcases Set.mem_iUnion.mp hWs with ⟨c, hc⟩
      have hsc : (⟨(c : ℂ) • v, smul_ne_zero c.ne_zero hv⟩ : SubV) ∈ {u : SubV | q u ∈ X} := by
        have : Projectivization.mk ℂ ((c : ℂ) • v) (smul_ne_zero c.ne_zero hv) =
            Projectivization.mk ℂ v hv :=
          (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
            ⟨c, by rw [Units.smul_def]⟩
        change Projectivization.mk ℂ ((c : ℂ) • v) _ ∈ X; rwa [this]
      have h2 := (Set.ext_iff.mp hWinter ⟨(c : ℂ) • v, smul_ne_zero c.ne_zero hv⟩).mpr ⟨hc, hsc⟩
      have h21 : g ⟨(c : ℂ) • v, smul_ne_zero c.ne_zero hv⟩ ∈ U := h2.1
      rw [hscale c ⟨v, hv⟩] at h21
      exact hiff.mp h21
  rw [hpre]; exact hVopen.preimage continuous_subtype_val

lemma not_isAnalyticCompact_of_unbounded {N : ℕ} {X : Set (ProjSpace N)} (k : Fin (N + 1))
    (hdenom : ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ X → 0 < ∑ j ∈ Finset.univ.erase k, ‖v j‖)
    (hseq : ∀ n : ℕ, ∃ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ X ∧ ‖v k‖ = n ∧ ∑ j ∈ Finset.univ.erase k, ‖v j‖ = 1) :
    ¬ IsAnalyticCompact X := by
  let : TopologicalSpace (ProjSpace N) := projAnalyticTopology N
  let : TopologicalSpace X := analyticSubspaceTopology X
  intro hcomp
  have : CompactSpace X := isCompact_iff_compactSpace.mp hcomp
  let g : {w : Fin (N + 1) → ℂ // w ≠ 0} → ℝ := fun v =>
    ‖v.1 k‖ / ∑ j ∈ Finset.univ.erase k, ‖v.1 j‖
  have hsc : ∀ (c : ℂˣ) (v : {w : Fin (N + 1) → ℂ // w ≠ 0}),
      g ⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ = g v := by
    intro c v
    simp only [g, Pi.smul_apply, norm_smul, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr c.ne_zero)
  have hcont : ContinuousOn g {v | Projectivization.mk ℂ v.1 v.2 ∈ X} := by
    refine ContinuousOn.div ((continuous_apply k).comp continuous_subtype_val).norm.continuousOn
      (continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).norm).continuousOn ?_
    intro v hv; exact (hdenom v.1 v.2 hv).ne'
  obtain ⟨f, hf, hfeq⟩ := proj_lift_continuous g hsc hcont
  have hfim : IsCompact (Set.range f) := isCompact_range hf
  obtain ⟨M, hM⟩ := hfim.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨v, hv, hvX, hvk, hvs⟩ := hseq n
  have h1 := hM (f ⟨Projectivization.mk ℂ v hv, hvX⟩) ⟨_, rfl⟩
  rw [hfeq v hv hvX] at h1
  simp only [g, hvk, hvs, div_one, Real.norm_natCast] at h1
  linarith

lemma isAnalyticClosed_homog {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ))
    (hS : ∀ f ∈ S, ∃ d : ℕ, f.IsHomogeneous d) :
    @IsClosed (ProjSpace N) (projAnalyticTopology N) (HomogZeroLocus S) := by
  let : TopologicalSpace (ProjSpace N) := projAnalyticTopology N
  rw [← isOpen_compl_iff, isOpen_coinduced]
  have hpre : (fun v : {w : Fin (N + 1) → ℂ // w ≠ 0} => Projectivization.mk ℂ v.1 v.2) ⁻¹'
      (HomogZeroLocus S)ᶜ =
      (⋂ f ∈ S, {v : {w : Fin (N + 1) → ℂ // w ≠ 0} | MvPolynomial.eval v.1 f = 0})ᶜ := by
    ext ⟨v, hv⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact not_congr (mem_homogZeroLocus_mk hS v hv)
  rw [hpre, isOpen_compl_iff]
  refine isClosed_biInter fun f _ => isClosed_eq ?_ continuous_const
  exact (mvPoly_continuous_eval f).comp continuous_subtype_val

lemma isAnalyticOpen_coord_ne {N : ℕ} (k : Fin (N + 1)) :
    @IsOpen (ProjSpace N) (projAnalyticTopology N)
      {p | ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p → v k ≠ 0} := by
  let : TopologicalSpace (ProjSpace N) := projAnalyticTopology N
  rw [isOpen_coinduced]
  have h : (fun v : {w : Fin (N + 1) → ℂ // w ≠ 0} => Projectivization.mk ℂ v.1 v.2) ⁻¹'
      {p | ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p → v k ≠ 0} =
      {v : {w : Fin (N + 1) → ℂ // w ≠ 0} | v.1 k ≠ 0} := by
    ext ⟨v, hv⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun h => h v hv rfl, fun h w hw hmk => ?_⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
    have := congrFun hc.symm k
    rw [this]; exact mul_ne_zero c.ne_zero h
  rw [h]; exact isOpen_ne_fun ((continuous_apply k).comp continuous_subtype_val) continuous_const

/-! ### Singular point lemma via `HasStrictFDerivAt.implicitFunction` -/

lemma mvPoly_hasStrictFDerivAt {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    HasStrictFDerivAt (fun y : Fin n → ℂ => MvPolynomial.eval y p)
      (∑ c : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv c p) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ c : Fin n, eval x (pderiv c (C a)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c) = 0 := by
      ext v; simp
    rw [h0]; simpa using hasStrictFDerivAt_const a x
  | add p q hp hq =>
    have heq : (∑ c : Fin n, eval x (pderiv c (p + q)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c) =
      (∑ c : Fin n, eval x (pderiv c p) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c) +
      (∑ c : Fin n, eval x (pderiv c q) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c) := by
      ext v; simp [add_mul, Finset.sum_add_distrib]
    have h1 := hp.add hq
    rw [← heq] at h1
    have hfn : (fun y : Fin n → ℂ => eval y p) + (fun y : Fin n → ℂ => eval y q) =
        fun y => eval y (p + q) := by ext y; simp
    rwa [hfn] at h1
  | mul_X p i hp =>
    have hxi : HasStrictFDerivAt (fun y : Fin n → ℂ => y i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).hasStrictFDerivAt
    have h1 := hp.mul hxi
    have hfn : (fun y : Fin n → ℂ => eval y p * y i) =
        fun y => eval y (p * X i) := by ext y; simp
    have hlin : (∑ c : Fin n, eval x (pderiv c (p * X i)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c) =
      eval x p • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i +
      x i • ∑ c : Fin n, eval x (pderiv c p) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c := by
      ext v
      have hlhs : (∑ c : Fin n, eval x (pderiv c (p * X i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c) v =
        ∑ c : Fin n, eval x (pderiv c (p * X i)) * v c := by simp
      have hrhs : (eval x p • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i +
          x i • ∑ c : Fin n, eval x (pderiv c p) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c) v =
        eval x p * v i + x i * ∑ c : Fin n, eval x (pderiv c p) * v c := by simp
      rw [hlhs, hrhs]
      simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, map_add, map_mul,
        eval_X, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · simp [apply_ite (eval x), mul_comm]
      · exact Finset.sum_congr rfl fun c _ => by ring
    rw [← hlin] at h1; exact hfn ▸ h1

lemma not_isNonsingular_of_two_curves {N : ℕ} {X : Set (ProjSpace N)}
    (i : Fin (N + 1)) (x₀ w₁ w₂ : Fin N → ℂ) (γ₁ γ₂ : ℂ → Fin N → ℂ) (c₁ c₂ : Fin N)
    (hx₀ : x₀ ∈ affineChartSlice X i)
    (hγ₁₀ : γ₁ 0 = x₀) (hγ₂₀ : γ₂ 0 = x₀)
    (hd₁ : HasDerivAt γ₁ w₁ 0) (hd₂ : HasDerivAt γ₂ w₂ 0)
    (hbr₁ : ∀ᶠ t : ℂ in nhds 0, γ₁ t ∈ affineChartSlice X i)
    (hbr₂ : ∀ᶠ t : ℂ in nhds 0, γ₂ t ∈ affineChartSlice X i)
    (hw₁ : (w₁ + w₂) c₁ ≠ 0) (hw₂ : (w₁ + w₂) c₂ ≠ 0)
    (hprod : ∀ y ∈ affineChartSlice X i, y c₁ * y c₂ = 0) :
    ¬ IsNonsingular X := by
  intro hns
  obtain ⟨g, m, f, hgx, hloc, hli⟩ := hns i x₀ hx₀
  let J : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun r =>
      ∑ c : Fin N, MvPolynomial.eval x₀ (MvPolynomial.pderiv c (f r)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) c
  let F : (Fin N → ℂ) → (Fin m → ℂ) := fun y r => MvPolynomial.eval y (f r)
  have hF : HasStrictFDerivAt F J x₀ :=
    hasStrictFDerivAt_pi.mpr fun r => mvPoly_hasStrictFDerivAt (f r) x₀
  have hFx₀ : F x₀ = 0 := by
    have : x₀ ∈ {y | MvPolynomial.eval y g ≠ 0 ∧ ∀ r, MvPolynomial.eval y (f r) = 0} := by
      rw [← hloc]; exact ⟨hx₀, hgx⟩
    ext r; exact this.2 r
  have hg_cont : Continuous (fun y : Fin N → ℂ => MvPolynomial.eval y g) :=
    mvPoly_continuous_eval g
  have hker_of : ∀ (γ : ℂ → Fin N → ℂ) (w : Fin N → ℂ),
      γ 0 = x₀ → HasDerivAt γ w 0 →
      (∀ᶠ t : ℂ in nhds 0, γ t ∈ affineChartSlice X i) → J w = 0 := by
    intro γ w hγ₀ hd hbr
    have hF' : HasFDerivAt F J (γ 0) := hγ₀ ▸ hF.hasFDerivAt
    have hcomp : HasDerivAt (F ∘ γ) (J w) 0 := hF'.comp_hasDerivAt 0 hd
    have hgnz : ∀ᶠ t : ℂ in nhds (0 : ℂ), MvPolynomial.eval (γ t) g ≠ 0 := by
      have hc : ContinuousAt (fun t : ℂ => MvPolynomial.eval (γ t) g) 0 :=
        hg_cont.continuousAt.comp hd.continuousAt
      exact hc.eventually_ne (by simpa [hγ₀] using hgx)
    have hzero : F ∘ γ =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [hbr, hgnz] with t ht hgt
      have : γ t ∈ {y | MvPolynomial.eval y g ≠ 0 ∧ ∀ r, MvPolynomial.eval y (f r) = 0} := by
        rw [← hloc]; exact ⟨ht, hgt⟩
      ext r; exact this.2 r
    have h0 : HasDerivAt (F ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : Fin m → ℂ)).congr_of_eventuallyEq hzero
    exact hcomp.unique h0
  have hJw : w₁ + w₂ ∈ LinearMap.ker J.toLinearMap := by
    change J (w₁ + w₂) = 0
    rw [map_add, hker_of γ₁ w₁ hγ₁₀ hd₁ hbr₁, hker_of γ₂ w₂ hγ₂₀ hd₂ hbr₂, add_zero]
  have hJsurj : LinearMap.range J.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    -- `J` is the transpose of the injective map `(Fin m → ℂ) →ₗ[ℂ] (Fin N → ℂ)`
    let M : (Fin m → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
      { toFun := fun u c => ∑ r : Fin m, u r * MvPolynomial.eval x₀ (MvPolynomial.pderiv c (f r))
        map_add' := fun u v => by ext c; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a u => by ext c; simp [mul_assoc, Finset.mul_sum] }
    have hMinj : Function.Injective M := by
      intro u v huv
      have h0 : ∑ r : Fin m, (u r - v r) •
          (fun c : Fin N => MvPolynomial.eval x₀ (MvPolynomial.pderiv c (f r))) = 0 := by
        ext c
        have hc := congrFun huv c
        simp only [M, LinearMap.coe_mk, AddHom.coe_mk] at hc
        simp [Finset.sum_apply, sub_mul, Finset.sum_sub_distrib, hc]
      ext r; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 r)
    intro b
    let φ : Module.Dual ℂ (Fin m → ℂ) :=
      ∑ r : Fin m, b r • LinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) r
    let ψ₀ : LinearMap.range M →ₗ[ℂ] ℂ :=
      φ.comp (LinearEquiv.ofInjective M hMinj).symm.toLinearMap
    obtain ⟨ψ, hψ⟩ := ψ₀.exists_extend
    refine ⟨fun c => ψ (Pi.single c 1), ?_⟩
    ext r
    have hr : ψ (M (Pi.single r 1)) = φ (Pi.single r 1) := by
      have h1 := LinearMap.congr_fun hψ ⟨M (Pi.single r 1), ⟨Pi.single r 1, rfl⟩⟩
      have h2 : (LinearEquiv.ofInjective M hMinj).symm ⟨M (Pi.single r 1), ⟨Pi.single r 1, rfl⟩⟩ =
          Pi.single r 1 :=
        (LinearEquiv.ofInjective M hMinj).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
      have h1' : ψ (M (Pi.single r 1)) = ψ₀ ⟨M (Pi.single r 1), ⟨Pi.single r 1, rfl⟩⟩ := h1
      rw [h1']; simp [ψ₀, h2]
    have hMr : M (Pi.single r 1) =
        ∑ c : Fin N, MvPolynomial.eval x₀ (MvPolynomial.pderiv c (f r)) • Pi.single c (1 : ℂ) := by
      ext c; simp [M, Pi.single_apply]
    have hφr : φ (Pi.single r 1) = b r := by simp [φ, Pi.single_apply]
    rw [hMr, map_sum, hφr] at hr
    simp only [map_smul, smul_eq_mul] at hr
    simpa [J] using hr
  let imp := hF.implicitFunction F J hJsurj
  have himp_has : HasStrictFDerivAt (imp (F x₀)) J.ker.subtypeL 0 :=
    hF.to_implicitFunction hJsurj
  have himp0 : imp (F x₀) 0 = x₀ := by simp [imp]
  have himp_eq : ∀ᶠ u : J.ker in nhds 0, F (imp (F x₀) u) = F x₀ := by
    have h1 := hF.map_implicitFunction_eq hJsurj
    have hcont_p : ContinuousAt (fun u : J.ker => (F x₀, u)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    exact hcont_p.eventually h1
  let wK : J.ker := ⟨w₁ + w₂, hJw⟩
  let γ : ℂ → Fin N → ℂ := fun t => imp (F x₀) (t • wK)
  have hγ_deriv : HasDerivAt γ (w₁ + w₂) 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t • wK) wK 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const wK
    have himp' : HasFDerivAt (imp (F x₀)) J.ker.subtypeL ((0 : ℂ) • wK) := by
      simpa only [zero_smul] using himp_has.hasFDerivAt
    exact himp'.comp_hasDerivAt 0 h1
  have hγ0 : γ 0 = x₀ := by simp [γ, himp0]
  have hFγ : ∀ᶠ t : ℂ in nhds (0 : ℂ), F (γ t) = 0 := by
    have hc : ContinuousAt (fun t : ℂ => t • wK) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hev : ∀ᶠ t : ℂ in nhds (0 : ℂ), F (imp (F x₀) (t • wK)) = F x₀ :=
      hc.eventually (by simpa only [zero_smul] using himp_eq)
    exact hev.mono fun t ht => ht.trans hFx₀
  have hgγ : ∀ᶠ t : ℂ in nhds (0 : ℂ), MvPolynomial.eval (γ t) g ≠ 0 := by
    have hc : ContinuousAt (fun t : ℂ => MvPolynomial.eval (γ t) g) 0 :=
      (show ContinuousAt (fun y => eval y g) (γ 0) from hγ0.symm ▸ hg_cont.continuousAt).comp
        hγ_deriv.continuousAt
    exact hc.eventually_ne (by simpa [hγ0] using hgx)
  have hγX : ∀ᶠ t : ℂ in nhds (0 : ℂ), γ t ∈ affineChartSlice X i := by
    filter_upwards [hFγ, hgγ] with t hFt hgt
    have : γ t ∈ {y | y ∈ affineChartSlice X i ∧ MvPolynomial.eval y g ≠ 0} := by
      rw [hloc]; exact ⟨hgt, fun r => congrFun hFt r⟩
    exact this.1
  have hprod0 : (fun t : ℂ => γ t c₁ * γ t c₂) =ᶠ[nhds 0] fun _ => 0 :=
    hγX.mono fun t ht => hprod (γ t) ht
  have hne_coord : ∀ c : Fin N, (w₁ + w₂) c ≠ 0 → ∀ᶠ t : ℂ in nhdsWithin 0 {(0 : ℂ)}ᶜ,
      γ t c ≠ 0 := by
    intro c hwc
    have hd := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) c).hasFDerivAt
      |>.comp_hasDerivAt 0 hγ_deriv
    by_cases hxc : x₀ c = 0
    · have hsl := hd.tendsto_slope_zero
      have hev := hsl.eventually_ne (show (ContinuousLinearMap.proj c) (w₁ + w₂) ≠ 0 from hwc)
      rw [eventually_nhdsWithin_iff] at hev ⊢
      filter_upwards [hev] with t ht ht0
      have h1 := ht ht0
      simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hγ0, hxc,
        sub_zero] at h1
      exact fun h0 => h1 (by simp [h0])
    · exact (hd.continuousAt.eventually_ne (by simpa [hγ0] using hxc)).filter_mono
        nhdsWithin_le_nhds
  have hboth : ∀ᶠ t : ℂ in nhdsWithin 0 {(0 : ℂ)}ᶜ,
      γ t c₁ ≠ 0 ∧ γ t c₂ ≠ 0 ∧ γ t c₁ * γ t c₂ = 0 :=
    (hne_coord c₁ hw₁).and ((hne_coord c₂ hw₂).and (hprod0.filter_mono nhdsWithin_le_nhds))
  have hnt : (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ).NeBot := inferInstance
  rcases hboth.exists with ⟨t, h1, h2, h3⟩
  exact mul_ne_zero h1 h2 h3

/-! ### Global affine cell isomorphism helper -/

lemma isIsoToAffineSpace_of_global {N d : ℕ} {C : Set (ProjSpace N)}
    (hC : IsQuasiProjVariety C)
    (P : Fin (N + 1) → MvPolynomial (Fin d) ℂ)
    (b : Fin (N + 1)) (a : Fin d → Fin (N + 1))
    (hPb : P b = 1) (hPa : ∀ j, P (a j) = MvPolynomial.X j)
    (hmem : ∀ x : Fin d → ℂ, ∀ h : (fun k => MvPolynomial.eval x (P k)) ≠ 0,
      Projectivization.mk ℂ (fun k => MvPolynomial.eval x (P k)) h ∈ C)
    (hsurj : ∀ p ∈ C, ∃ x : Fin d → ℂ, ∀ h : (fun k => MvPolynomial.eval x (P k)) ≠ 0,
      Projectivization.mk ℂ (fun k => MvPolynomial.eval x (P k)) h = p) :
    IsIsoToAffineSpace C d := by
  have hnz : ∀ x : Fin d → ℂ, (fun k => MvPolynomial.eval x (P k)) ≠ 0 := fun x h =>
    one_ne_zero (by simpa [hPb] using congrFun h b : (1 : ℂ) = 0)
  let fwd : (Fin d → ℂ) → C := fun x =>
    ⟨Projectivization.mk ℂ (fun k => MvPolynomial.eval x (P k)) (hnz x), hmem x (hnz x)⟩
  have hinj : Function.Injective fwd := by
    intro x y hxy
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (congrArg Subtype.val hxy)
    rw [Units.smul_def] at hc
    have hcb : (c : ℂ) = 1 := by
      have := congrFun hc b; simpa [hPb] using this
    ext j
    have := congrFun hc (a j)
    simpa [hPa j, hcb] using this.symm
  have hsu : Function.Surjective fwd := fun ⟨p, hp⟩ => by
    obtain ⟨x, hx⟩ := hsurj p hp
    exact ⟨x, Subtype.ext (hx (hnz x))⟩
  let e : (Fin d → ℂ) ≃ C := Equiv.ofBijective fwd ⟨hinj, hsu⟩
  refine ⟨hC, e, ?_, ?_⟩
  · intro _
    exact ⟨1, P, by simp, fun x _ => ⟨hnz x, rfl⟩⟩
  · intro p j
    refine ⟨1, MvPolynomial.X (a j), MvPolynomial.X b,
      isHomogeneous_X ℂ (a j), isHomogeneous_X ℂ b, ?_, ?_⟩
    · intro v hv hvp
      have hp_eq : fwd (e.symm p) = p := e.apply_symm_apply p
      have hmk : Projectivization.mk ℂ v hv =
          Projectivization.mk ℂ (fun k => MvPolynomial.eval (e.symm p) (P k)) (hnz _) := by
        rw [hvp]; exact (congrArg Subtype.val hp_eq).symm
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
      rw [Units.smul_def] at hc
      have : v b = (c : ℂ) := by
        have := congrFun hc b; simpa [hPb] using this.symm
      rw [eval_X, this]; exact c.ne_zero
    · intro q v hv hvq _
      have hq_eq : fwd (e.symm q) = q := e.apply_symm_apply q
      have hmk : Projectivization.mk ℂ v hv =
          Projectivization.mk ℂ (fun k => MvPolynomial.eval (e.symm q) (P k)) (hnz _) := by
        rw [hvq]; exact (congrArg Subtype.val hq_eq).symm
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
      rw [Units.smul_def] at hc
      have hvb : v b = (c : ℂ) := by
        have := congrFun hc b; simpa [hPb] using this.symm
      have hva : v (a j) = (c : ℂ) * e.symm q j := by
        have := congrFun hc (a j); simpa [hPa j] using this.symm
      simp only [eval_X, hva, hvb]
      exact (mul_div_cancel_left₀ _ c.ne_zero).symm

/-! ### Zariski irreducibility, `irreducibleComponents`, and `topologicalKrullDim = 2` -/

lemma eval_bind₁_eq {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)
    (f : MvPolynomial (Fin m) ℂ) (x : Fin n → ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ P f) =
      MvPolynomial.eval (fun k => MvPolynomial.eval x (P k)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma mvPoly_eq_zero_of_eval_zero {d : ℕ} {f : MvPolynomial (Fin d) ℂ}
    (h : ∀ x : Fin d → ℂ, MvPolynomial.eval x f = 0) : f = 0 := by
  have hmem : f ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (⊥ : Ideal (MvPolynomial (Fin d) ℂ))) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]; intro x _; simpa using h x
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem
  rcases hmem with ⟨n, hn⟩
  rw [Ideal.mem_bot] at hn
  exact eq_zero_of_pow_eq_zero hn

lemma isZariskiIrreducible_of_dense_poly {N d : ℕ} {X : Set (ProjSpace N)} (U : Set X)
    (P : Fin (N + 1) → MvPolynomial (Fin d) ℂ)
    (hnz : ∀ x : Fin d → ℂ, (fun k => MvPolynomial.eval x (P k)) ≠ 0)
    (hmem : ∀ x : Fin d → ℂ,
      ∃ hx : Projectivization.mk ℂ (fun k => MvPolynomial.eval x (P k)) (hnz x) ∈ X,
        (⟨_, hx⟩ : X) ∈ U)
    (hdense : ∀ F : Set (ProjSpace N), IsProjZariskiClosed F →
      (∀ x : Fin d → ℂ, Projectivization.mk ℂ (fun k => MvPolynomial.eval x (P k)) (hnz x) ∈ F) →
      ∀ u ∈ U, u.1 ∈ F) :
    @IsIrreducible X (zariskiTopology X) U := by
  let : TopologicalSpace X := zariskiTopology X
  refine ⟨⟨⟨_, (hmem 0).choose⟩, (hmem 0).choose_spec⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro A B hA hB hAB
  rw [isZariskiClosed_iff] at hA hB
  rcases hA with ⟨FA, hFA, rfl⟩; rcases hB with ⟨FB, hFB, rfl⟩
  by_contra hno; push Not at hno
  simp only [Set.not_subset] at hno
  rcases hno with ⟨⟨uA, huA, hnotA⟩, ⟨uB, huB, hnotB⟩⟩
  have hexA : ∃ x, Projectivization.mk ℂ (fun k => eval x (P k)) (hnz x) ∉ FA := by
    by_contra hall; push Not at hall; exact hnotA (hdense FA hFA hall uA huA)
  have hexB : ∃ x, Projectivization.mk ℂ (fun k => eval x (P k)) (hnz x) ∉ FB := by
    by_contra hall; push Not at hall; exact hnotB (hdense FB hFB hall uB huB)
  rcases hFA with ⟨SA, hSA, rfl⟩; rcases hFB with ⟨SB, hSB, rfl⟩
  rcases hexA with ⟨xA, hxA⟩; rcases hexB with ⟨xB, hxB⟩
  have hxA' : ∃ f ∈ SA, eval (fun k => eval xA (P k)) f ≠ 0 := by
    by_contra h; push Not at h; exact hxA ((mem_homogZeroLocus_mk hSA _ (hnz xA)).mpr h)
  replace hxA := hxA'
  have hxB' : ∃ f ∈ SB, eval (fun k => eval xB (P k)) f ≠ 0 := by
    by_contra h; push Not at h; exact hxB ((mem_homogZeroLocus_mk hSB _ (hnz xB)).mpr h)
  replace hxB := hxB'
  rcases hxA with ⟨fA, hfA, hfAx⟩; rcases hxB with ⟨fB, hfB, hfBx⟩
  let gA : MvPolynomial (Fin d) ℂ := MvPolynomial.bind₁ P fA
  let gB : MvPolynomial (Fin d) ℂ := MvPolynomial.bind₁ P fB
  have hprod : ∀ x : Fin d → ℂ, eval x (gA * gB) = 0 := by
    intro x
    obtain ⟨hxX, hxU⟩ := hmem x
    rcases hAB hxU with h | h
    · rw [map_mul, show eval x gA = 0 from ?_, zero_mul]
      simpa [gA, eval_bind₁_eq] using (mem_homogZeroLocus_mk hSA _ (hnz x)).mp h fA hfA
    · rw [map_mul, show eval x gB = 0 from ?_, mul_zero]
      simpa [gB, eval_bind₁_eq] using (mem_homogZeroLocus_mk hSB _ (hnz x)).mp h fB hfB
  rcases mul_eq_zero.mp (mvPoly_eq_zero_of_eval_zero hprod) with h0 | h0
  · apply hfAx; have := congrArg (eval xA) h0; simpa [gA, eval_bind₁_eq] using this
  · apply hfBx; have := congrArg (eval xB) h0; simpa [gB, eval_bind₁_eq] using this

lemma irreducibleComponents_pair {N : ℕ} {X : Set (ProjSpace N)} (U₁ U₂ : Set X)
    (hcov : U₁ ∪ U₂ = Set.univ)
    (hc₁ : @IsClosed X (zariskiTopology X) U₁) (hc₂ : @IsClosed X (zariskiTopology X) U₂)
    (hi₁ : @IsIrreducible X (zariskiTopology X) U₁) (hi₂ : @IsIrreducible X (zariskiTopology X) U₂)
    (h12 : ¬ U₁ ⊆ U₂) (h21 : ¬ U₂ ⊆ U₁) :
    @irreducibleComponents X (zariskiTopology X) = {U₁, U₂} := by
  let : TopologicalSpace X := zariskiTopology X
  have hsub : ∀ S : Set X, IsIrreducible S → S ⊆ U₁ ∨ S ⊆ U₂ := fun S hS =>
    isPreirreducible_iff_isClosed_union_isClosed.mp hS.2 U₁ U₂ hc₁ hc₂
      (by rw [hcov]; exact Set.subset_univ S)
  ext S
  change (IsIrreducible S ∧ ∀ T, IsIrreducible T → S ⊆ T → T ⊆ S) ↔ S = U₁ ∨ S = U₂
  constructor
  · rintro ⟨hS, hmax⟩
    rcases hsub S hS with h | h
    · left; exact Set.Subset.antisymm h (hmax U₁ hi₁ h)
    · right; exact Set.Subset.antisymm h (hmax U₂ hi₂ h)
  · rintro (rfl | rfl)
    · refine ⟨hi₁, fun T hT hUT => ?_⟩
      rcases hsub T hT with h | h
      · exact h
      · exact (h12 (hUT.trans h)).elim
    · refine ⟨hi₂, fun T hT hUT => ?_⟩
      rcases hsub T hT with h | h
      · exact (h21 (hUT.trans h)).elim
      · exact h

/-- Affine Zariski topology on `ℂ^2`. -/
abbrev affine2Zariski : TopologicalSpace (Fin 2 → ℂ) :=
  TopologicalSpace.generateFrom
    {U | ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), U = (MvPolynomial.zeroLocus ℂ I)ᶜ}

lemma affine2_isClosed_iff (Z : Set (Fin 2 → ℂ)) :
    @IsClosed (Fin 2 → ℂ) affine2Zariski Z ↔
      ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), Z = MvPolynomial.zeroLocus ℂ I := by
  rw [← @isOpen_compl_iff _ Z affine2Zariski]
  have hgen : ∀ W : Set (Fin 2 → ℂ), @IsOpen (Fin 2 → ℂ) affine2Zariski W →
      ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), W = (MvPolynomial.zeroLocus ℂ I)ᶜ := by
    intro W h
    induction h with
    | basic U hU => exact hU
    | univ => exact ⟨⊤, by simp [MvPolynomial.zeroLocus_top]⟩
    | inter A B _ _ ihA ihB =>
      rcases ihA with ⟨IA, rfl⟩; rcases ihB with ⟨IB, rfl⟩
      refine ⟨IA * IB, ?_⟩
      rw [← Set.compl_union]; congr 1
      have hleA : IA * IB ≤ IA := Ideal.mul_le_left
      have hleB : IA * IB ≤ IB := Ideal.mul_le_right
      ext x; refine ⟨?_, ?_⟩
      · rintro (hA | hB) p hp
        · exact hA p (hleA hp)
        · exact hB p (hleB hp)
      · intro hx
        by_cases hA : x ∈ MvPolynomial.zeroLocus ℂ IA
        · exact Or.inl hA
        · right; intro pB hpB
          change ¬ ∀ p ∈ IA, aeval x p = 0 at hA; push Not at hA
          rcases hA with ⟨pA, hpA, hneA⟩
          have h0 : aeval x (pA * pB) = 0 := hx (pA * pB) (Ideal.mul_mem_mul hpA hpB)
          rw [map_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left hneA
    | sUnion S _ ih =>
      choose I hI using fun U : S => ih U.1 U.2
      refine ⟨⨆ U : S, I U, ?_⟩
      have hsup : MvPolynomial.zeroLocus ℂ (⨆ U : S, I U) =
          ⋂ U : S, MvPolynomial.zeroLocus ℂ (I U) := by
        ext x; simp only [Set.mem_iInter]
        refine ⟨fun hx u p hp => hx p (Ideal.mem_iSup_of_mem u hp), fun hx p hp => ?_⟩
        exact Submodule.iSup_induction I (motive := fun q => aeval x q = 0) hp
          (fun u q hq => hx u q hq) (map_zero _) (fun _ _ h1 h2 => by rw [map_add, h1, h2,
            add_zero])
      rw [hsup, Set.compl_iInter]
      ext x; simp only [Set.mem_sUnion, Set.mem_iUnion]
      exact ⟨fun ⟨U, hU, hx⟩ => ⟨⟨U, hU⟩, hI ⟨U, hU⟩ ▸ hx⟩, fun ⟨⟨U, hU⟩, hx⟩ =>
        ⟨U, hU, by have heq : U = (zeroLocus ℂ (I ⟨U, hU⟩))ᶜ := hI ⟨U, hU⟩; rwa [heq]⟩⟩
  refine ⟨fun h => ?_, ?_⟩
  · rcases hgen Zᶜ h with ⟨I, hI⟩; exact ⟨I, compl_injective hI⟩
  · rintro ⟨I, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨I, rfl⟩

lemma vanishingIdeal_isPrime_of_irred {Z : Set (Fin 2 → ℂ)}
    (hZ : @IsIrreducible (Fin 2 → ℂ) affine2Zariski Z) :
    (MvPolynomial.vanishingIdeal ℂ Z).IsPrime := by
  let : TopologicalSpace (Fin 2 → ℂ) := affine2Zariski
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f g} hfg => ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hZ.1
    have h1 : (1 : MvPolynomial (Fin 2) ℂ) ∈ vanishingIdeal ℂ Z := htop ▸ Submodule.mem_top
    exact one_ne_zero (by simpa using mem_vanishingIdeal_iff.mp h1 x hx : (1 : ℂ) = 0)
  · have hc (p : MvPolynomial (Fin 2) ℂ) : IsClosed (zeroLocus ℂ (Ideal.span {p})) :=
      (affine2_isClosed_iff _).mpr ⟨_, rfl⟩
    have hsub : Z ⊆ zeroLocus ℂ (Ideal.span {f}) ∪ zeroLocus ℂ (Ideal.span {g}) := by
      intro x hx
      have := mem_vanishingIdeal_iff.mp hfg x hx
      rw [map_mul] at this
      rcases mul_eq_zero.mp this with h | h
      · left; intro p hp
        rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
        simp [map_mul, h]
      · right; intro p hp
        rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
        simp [map_mul, h]
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hZ.2 _ _ (hc f) (hc g) hsub with h | h
    · left; rw [mem_vanishingIdeal_iff]; intro x hx
      exact h hx f (Ideal.subset_span rfl)
    · right; rw [mem_vanishingIdeal_iff]; intro x hx
      exact h hx g (Ideal.subset_span rfl)

lemma zeroLocus_vanishingIdeal_of_closed {Z : Set (Fin 2 → ℂ)}
    (hZ : @IsClosed (Fin 2 → ℂ) affine2Zariski Z) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z) = Z := by
  rcases (affine2_isClosed_iff Z).mp hZ with ⟨J, rfl⟩
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  ext x; refine ⟨fun hx p hp => hx p (Ideal.le_radical hp), fun hx p hp => ?_⟩
  rcases hp with ⟨n, hn⟩
  exact eq_zero_of_pow_eq_zero (by simpa [map_pow] using hx (p ^ n) hn)

/-- Compute `topologicalKrullDim U = 2` for an irreducible subset `U ⊆ X` covered by monomial
affine `ℂ^2` principal open charts and containing a strict chain `{pt} ⊂ L ⊂ U` of irreducible
closed subsets. -/
lemma krullDim_eq_two_of_charts {N : ℕ} {X : Set (ProjSpace N)} (U : Set X)
    (hU_irred : @IsIrreducible X (zariskiTopology X) U)
    -- Lower bound witness: `{pt} ⊂ L ⊂ U`
    (p₀ : U) (L : Set U)
    (hL_closed : @IsClosed U (@instTopologicalSpaceSubtype X U (zariskiTopology X)) L)
    (hL_irred : @IsIrreducible U (@instTopologicalSpaceSubtype X U (zariskiTopology X)) L)
    (hp₀L : p₀ ∈ L) (hL_nontriv : ∃ q ∈ L, q ≠ p₀) (hL_lt_U : ∃ r : U, r ∉ L)
    -- Upper bound witness: every `u ∈ U` lies in a principal chart `{v k ≠ 0}` parameterized by
    -- polynomials `P : Fin (N + 1) → MvPolynomial (Fin 2) ℂ` with `P k = 1` and linear coords
    -- `a₀, a₁`
    (hchart : ∀ u : U, ∃ (k a₀ a₁ : Fin (N + 1)) (P : Fin (N + 1) → MvPolynomial (Fin 2) ℂ),
      P k = 1 ∧ P a₀ = MvPolynomial.X 0 ∧ P a₁ = MvPolynomial.X 1 ∧
      (∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = u.1.1 → v k ≠ 0) ∧
      (∀ (w : U) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = w.1.1 → v k ≠ 0 →
        ∀ h : (fun j => eval ![v a₀ / v k, v a₁ / v k] (P j)) ≠ 0,
          Projectivization.mk ℂ (fun j => eval ![v a₀ / v k, v a₁ / v k] (P j)) h = w.1.1) ∧
      (∃ G : Set (Fin 2 → ℂ), @IsOpen (Fin 2 → ℂ) affine2Zariski G ∧
        ∀ x : Fin 2 → ℂ, x ∈ G ↔
          ∀ h : (fun j => eval x (P j)) ≠ 0,
            ∃ hx : Projectivization.mk ℂ (fun j => eval x (P j)) h ∈ X, (⟨_, hx⟩ : X) ∈ U)) :
    @topologicalKrullDim U (@instTopologicalSpaceSubtype X U (zariskiTopology X)) = 2 := by
  let tX : TopologicalSpace X := zariskiTopology X
  let tU : TopologicalSpace U := @instTopologicalSpaceSubtype X U tX
  have hdim_poly : ringKrullDim (MvPolynomial (Fin 2) ℂ) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  apply le_antisymm
  · -- Upper bound `≤ 2`
    rw [topologicalKrullDim, Order.krullDim, iSup_le_iff]
    intro s
    suffices hs : (s.length : WithBot ℕ∞) ≤ 2 by exact hs
    by_cases hlen : s.length ≤ 2
    · exact_mod_cast hlen
    · exfalso
      have h3 : 3 ≤ s.length := by omega
      -- Extract strictly increasing chain `Z₀ < Z₁ < Z₂ < Z₃` in `irreducibleCloseds U`
      let Z : Fin 4 → TopologicalSpace.IrreducibleCloseds U := fun i =>
        s ⟨i.val, by omega⟩
      have hZlt : ∀ i : Fin 3, (Z i.castSucc : Set U) ⊂ (Z i.succ : Set U) := fun i =>
        s.strictMono (show (⟨i.val, by omega⟩ : Fin (s.length + 1)) < ⟨i.val + 1, by omega⟩ by
          simp [Fin.lt_def])
      obtain ⟨u₀, hu₀⟩ := (Z 0).isIrreducible'.1
      obtain ⟨k, a₀, a₁, P, hPk, hPa0, hPa1, hu₀k, hparam, G, hGopen, hGiff⟩ := hchart u₀
      have hnz : ∀ x : Fin 2 → ℂ, (fun j => eval x (P j)) ≠ 0 := fun x h =>
        one_ne_zero (by simpa [hPk] using congrFun h k : (1 : ℂ) = 0)
      -- Open chart `W = {w : U | v k ≠ 0}` in `U`
      let Fk : Set (ProjSpace N) :=
        {p | ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p → v k = 0}
      have hFk : IsProjZariskiClosed Fk := isProjZariskiClosed_coord k
      let W : Set U := {w : U | w.1.1 ∉ Fk}
      have hWopen : IsOpen W := by
        have h1 : @IsOpen X tX {x : X | x.1 ∉ Fk} := (isZariskiOpen_iff X _).mpr ⟨Fk, hFk, rfl⟩
        exact h1.preimage continuous_subtype_val
      have hu₀W : u₀ ∈ W := by
        let v := u₀.1.1.rep
        have hv : v ≠ 0 := u₀.1.1.rep_nonzero
        have hmk : Projectivization.mk ℂ v hv = u₀.1.1 := u₀.1.1.mk_rep
        intro h; exact hu₀k v hv hmk (h v hv hmk)
      -- Map `φ : G → U` landing onto `W`
      let φ : ∀ x ∈ G, U := fun x hx =>
        ⟨⟨_, ((hGiff x).mp hx (hnz x)).choose⟩, ((hGiff x).mp hx (hnz x)).choose_spec⟩
      have hφW : ∀ x (hx : x ∈ G), φ x hx ∈ W := by
        intro x hx h
        have := h (fun j => eval x (P j)) (hnz x) rfl
        simp [hPk] at this
      have hφ_pre_closed : ∀ A : Set U, IsClosed A →
          @IsClosed (Fin 2 → ℂ) affine2Zariski
            (@closure (Fin 2 → ℂ) affine2Zariski {x | ∃ hx : x ∈ G, φ x hx ∈ A}) :=
        fun _ _ => @isClosed_closure _ affine2Zariski _
      have hφ_pull : ∀ A : Set U, IsClosed A →
          ∃ J : Ideal (MvPolynomial (Fin 2) ℂ),
            {x | ∃ hx : x ∈ G, φ x hx ∈ A} = G ∩ MvPolynomial.zeroLocus ℂ J := by
        intro A hA
        rw [isClosed_induced_iff] at hA
        rcases hA with ⟨A', hA', rfl⟩
        rcases (isZariskiClosed_iff X A').mp hA' with ⟨FA, ⟨SA, hSA, rfl⟩, rfl⟩
        refine ⟨Ideal.span ((MvPolynomial.bind₁ P) '' SA), ?_⟩
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hφA⟩
          refine ⟨hx, fun p hp => Submodule.span_induction
            (p := fun q _ => aeval x q = 0)
            (fun q hq => ?_) (map_zero _)
            (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
            (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hp⟩
          rcases hq with ⟨f, hf, rfl⟩
          have h0 : eval (fun j => eval x (P j)) f = 0 :=
            (mem_homogZeroLocus_mk hSA _ (hnz x)).mp hφA f hf
          change eval x (bind₁ P f) = 0
          rwa [eval_bind₁_eq]
        · rintro ⟨hx, hI⟩
          exact ⟨hx, (mem_homogZeroLocus_mk hSA _ (hnz x)).mpr fun f hf =>
            (eval_bind₁_eq P f x).symm.trans
              (hI (bind₁ P f) (Ideal.subset_span ⟨f, hf, rfl⟩))⟩
      -- Surjectivity of `φ` onto `W`
      have hφ_surj : ∀ w ∈ W, ∃ (x : Fin 2 → ℂ) (hx : x ∈ G), φ x hx = w := by
        intro w hw
        let v := w.1.1.rep
        have hv : v ≠ 0 := w.1.1.rep_nonzero
        have hmk : Projectivization.mk ℂ v hv = w.1.1 := w.1.1.mk_rep
        have hvk : v k ≠ 0 := by
          by_contra h0; apply hw; intro v' hv' hmk'
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (hmk'.trans hmk.symm)
          rw [Units.smul_def] at hc
          have := congrFun hc.symm k; simp [h0] at this; exact this
        let x : Fin 2 → ℂ := ![v a₀ / v k, v a₁ / v k]
        have hxeq : Projectivization.mk ℂ (fun j => eval x (P j)) (hnz x) = w.1.1 :=
          hparam w v hv hmk hvk (hnz x)
        have hxG : x ∈ G := (hGiff x).mpr fun h =>
          ⟨(hparam w v hv hmk hvk h).symm ▸ w.1.2, by
            convert w.2 using 1; exact Subtype.ext (hparam w v hv hmk hvk h)⟩
        refine ⟨x, hxG, ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact hxeq
      -- Pull back `Z i` to `Y i = closure_{affine2Zariski} {x ∈ G | φ x ∈ Z i}`
      let S₀ : Fin 4 → Set (Fin 2 → ℂ) := fun i => {x | ∃ hx : x ∈ G, φ x hx ∈ (Z i : Set U)}
      let Y : Fin 4 → Set (Fin 2 → ℂ) := fun i => @closure (Fin 2 → ℂ) affine2Zariski (S₀ i)
      have hS₀_eq : ∀ i, G ∩ Y i = S₀ i := by
        intro i
        obtain ⟨J, hI⟩ := hφ_pull (Z i) (Z i).isClosed'
        have hcl : @IsClosed (Fin 2 → ℂ) affine2Zariski (zeroLocus ℂ J) :=
          (affine2_isClosed_iff _).mpr ⟨J, rfl⟩
        have hsubJ : S₀ i ⊆ zeroLocus ℂ J := fun y hy => ((Set.ext_iff.mp hI y).mp hy).2
        apply Set.Subset.antisymm
        · intro x ⟨hxG, hxY⟩
          have hxI : x ∈ zeroLocus ℂ J :=
            (@closure_minimal _ affine2Zariski _ _ hsubJ hcl) hxY
          exact (Set.ext_iff.mp hI x).mpr ⟨hxG, hxI⟩
        · intro x hx
          exact ⟨hx.choose, @subset_closure _ affine2Zariski (S₀ i) x hx⟩
      have hY_irred : ∀ i : Fin 4, @IsIrreducible (Fin 2 → ℂ) affine2Zariski (Y i) := by
        intro i
        have hne : (S₀ i).Nonempty := by
          have hu₀i : u₀ ∈ (Z i : Set U) := by
            fin_cases i
            · exact hu₀
            · exact (hZlt 0).1 hu₀
            · exact (hZlt 1).1 ((hZlt 0).1 hu₀)
            · exact (hZlt 2).1 ((hZlt 1).1 ((hZlt 0).1 hu₀))
          obtain ⟨x, hx, hφx⟩ := hφ_surj u₀ hu₀W
          exact ⟨x, hx, hφx.symm ▸ hu₀i⟩
        refine @IsIrreducible.closure _ affine2Zariski (S₀ i) ⟨hne,
          @isPreirreducible_iff_isClosed_union_isClosed _ affine2Zariski (S₀ i) |>.mpr ?_⟩
        intro A B hA hB hAB
        rcases (affine2_isClosed_iff A).mp hA with ⟨IA, rfl⟩
        rcases (affine2_isClosed_iff B).mp hB with ⟨IB, rfl⟩
        -- Map `zeroLocus IA` to a Zariski-closed set of `U` via `x = (v a₀ / v k, v a₁ / v k)`
        let homOf (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin (N + 1)) ℂ :=
          ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
            MvPolynomial.X a₀ ^ (m 0) * MvPolynomial.X a₁ ^ (m 1) *
            MvPolynomial.X k ^ (p.totalDegree - m 0 - m 1)
        have hhom_deg : ∀ p : MvPolynomial (Fin 2) ℂ, (homOf p).IsHomogeneous p.totalDegree := by
          intro p
          refine IsHomogeneous.sum _ _ _ fun m hm => ?_
          have hle : m 0 + m 1 ≤ p.totalDegree := by
            have := MvPolynomial.le_totalDegree hm
            simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
          have h1 := ((isHomogeneous_C (Fin (N + 1)) (p.coeff m)).mul
            ((isHomogeneous_X ℂ a₀).pow (m 0))).mul ((isHomogeneous_X ℂ a₁).pow (m 1))
          have h2 := h1.mul ((isHomogeneous_X ℂ k).pow (p.totalDegree - m 0 - m 1))
          convert h2 using 1; omega
        have hhom_eval : ∀ (p : MvPolynomial (Fin 2) ℂ) (x : Fin 2 → ℂ),
            eval (fun j => eval x (P j)) (homOf p) = eval x p := by
          intro p x
          simp only [homOf, map_sum, map_mul, map_pow, eval_C, eval_X, hPk, hPa0, hPa1,
            map_one, one_pow, mul_one]
          rw [MvPolynomial.eval_eq']
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [Fin.prod_univ_two, mul_assoc]
        let clOf (J : Ideal (MvPolynomial (Fin 2) ℂ)) : Set U :=
          {w : U | w.1.1 ∈ HomogZeroLocus (homOf '' (J : Set _))}
        have hclOf : ∀ J, IsClosed (clOf J) := fun J => by
          have hF : IsProjZariskiClosed (HomogZeroLocus (homOf '' (J : Set _))) :=
            ⟨_, by rintro _ ⟨p, _, rfl⟩; exact ⟨p.totalDegree, hhom_deg p⟩, rfl⟩
          have hX : @IsClosed X tX {x : X | x.1 ∈ HomogZeroLocus (homOf '' (J : Set _))} :=
            (isZariskiClosed_iff X _).mpr ⟨_, hF, rfl⟩
          exact hX.preimage continuous_subtype_val
        have hZcov : ((Z i : Set U) ∩ W) ⊆ clOf IA ∪ clOf IB := by
          rintro w ⟨hwZ, hwW⟩
          obtain ⟨x, hxG, rfl⟩ := hφ_surj w hwW
          have hhomI : ∀ J : Ideal (MvPolynomial (Fin 2) ℂ),
              x ∈ zeroLocus ℂ J → φ x hxG ∈ clOf J := by
            intro J hxI
            show (φ x hxG).1.1 ∈ HomogZeroLocus (homOf '' (J : Set _))
            dsimp only [φ]
            rw [mem_homogZeroLocus_mk (by rintro _ ⟨p, _, rfl⟩; exact ⟨_, hhom_deg p⟩)]
            rintro _ ⟨p, hp, rfl⟩
            rw [hhom_eval]; exact hxI p hp
          rcases hAB ⟨hxG, hwZ⟩ with h | h
          · exact Or.inl (hhomI IA h)
          · exact Or.inr (hhomI IB h)
        have hZfull : (Z i : Set U) ⊆ (clOf IA ∪ clOf IB) ∪ Wᶜ := by
          intro w hw
          by_cases hwW : w ∈ W
          · exact Or.inl (hZcov ⟨hw, hwW⟩)
          · exact Or.inr hwW
        have hnotWc : ¬ (Z i : Set U) ⊆ Wᶜ := by
          intro h
          obtain ⟨x, hxG, hxZ⟩ := hne
          exact h hxZ (hφW x hxG)
        have hZin : (Z i : Set U) ⊆ clOf IA ∨ (Z i : Set U) ⊆ clOf IB := by
          rcases isPreirreducible_iff_isClosed_union_isClosed.mp (Z i).isIrreducible'.2 _ _
            ((hclOf IA).union (hclOf IB)) hWopen.isClosed_compl hZfull with h | h
          · exact isPreirreducible_iff_isClosed_union_isClosed.mp (Z i).isIrreducible'.2 _ _
              (hclOf IA) (hclOf IB) h
          · exact (hnotWc h).elim
        have hback : ∀ J : Ideal (MvPolynomial (Fin 2) ℂ),
            (Z i : Set U) ⊆ clOf J → S₀ i ⊆ zeroLocus ℂ J := by
          intro J hsub x ⟨hxG, hxZ⟩ p hp
          have h1 : (φ x hxG).1.1 ∈ HomogZeroLocus (homOf '' (J : Set _)) := hsub hxZ
          dsimp only [φ] at h1
          rw [mem_homogZeroLocus_mk (by rintro _ ⟨q, _, rfl⟩; exact ⟨_, hhom_deg q⟩)] at h1
          change eval x p = 0
          rw [← hhom_eval]; exact h1 _ ⟨p, hp, rfl⟩
        exact hZin.imp (hback IA) (hback IB)
      have hY_lt : ∀ i : Fin 3, Y i.castSucc ⊂ Y i.succ := by
        intro i
        have hsub : Y i.castSucc ⊆ Y i.succ :=
          @closure_mono _ affine2Zariski (S₀ i.castSucc) (S₀ i.succ)
            fun x ⟨hxG, hxZ⟩ => ⟨hxG, (hZlt i).1 hxZ⟩
        refine lt_of_le_of_ne hsub fun heq => ?_
        have hSW : ((Z i.succ : Set U) ∩ W) ⊆ (Z i.castSucc : Set U) := by
          rintro w ⟨hwZ, hwW⟩
          obtain ⟨x, hxG, rfl⟩ := hφ_surj w hwW
          have : x ∈ S₀ i.castSucc := by
            rw [← hS₀_eq, heq, hS₀_eq]; exact ⟨hxG, hwZ⟩
          exact this.choose_spec
        have hcovZ : (Z i.succ : Set U) ⊆ (Z i.castSucc : Set U) ∪ Wᶜ := fun w hw => by
          by_cases hwW : w ∈ W
          · exact Or.inl (hSW ⟨hw, hwW⟩)
          · exact Or.inr hwW
        rcases isPreirreducible_iff_isClosed_union_isClosed.mp (Z i.succ).isIrreducible'.2 _ _
          (Z i.castSucc).isClosed' hWopen.isClosed_compl hcovZ with h | h
        · exact (hZlt i).2 h
        · have hu₀s : u₀ ∈ (Z i.succ : Set U) := by
            fin_cases i
            · exact (hZlt 0).1 hu₀
            · exact (hZlt 1).1 ((hZlt 0).1 hu₀)
            · exact (hZlt 2).1 ((hZlt 1).1 ((hZlt 0).1 hu₀))
          exact h hu₀s hu₀W
      -- Build strictly increasing chain of 4 prime ideals `P₀ < P₁ < P₂ < P₃`
      let P' : Fin 4 → PrimeSpectrum (MvPolynomial (Fin 2) ℂ) := fun i =>
        ⟨vanishingIdeal ℂ (Y i.rev), vanishingIdeal_isPrime_of_irred (hY_irred i.rev)⟩
      have hP'_lt : StrictMono P' := by
        refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
        have hj : ∃ j : Fin 3, j.castSucc = i.succ.rev ∧ j.succ = i.castSucc.rev :=
          ⟨⟨2 - i.val, by omega⟩, by ext; simp [Fin.rev], by ext; simp [Fin.rev]; omega⟩
        rcases hj with ⟨j, hj1, hj2⟩
        have hYss : Y i.succ.rev ⊂ Y i.castSucc.rev := by rw [← hj1, ← hj2]; exact hY_lt j
        have hle : vanishingIdeal ℂ (Y i.castSucc.rev) ≤ vanishingIdeal ℂ (Y i.succ.rev) :=
          MvPolynomial.vanishingIdeal_anti_mono hYss.1
        refine lt_of_le_of_ne hle fun heq => hYss.2 ?_
        have h1 : zeroLocus ℂ (vanishingIdeal ℂ (Y i.castSucc.rev)) =
            zeroLocus ℂ (vanishingIdeal ℂ (Y i.succ.rev)) :=
          congrArg (fun Q : PrimeSpectrum (MvPolynomial (Fin 2) ℂ) => zeroLocus ℂ Q.asIdeal) heq
        have hc1 : @IsClosed (Fin 2 → ℂ) affine2Zariski (Y i.castSucc.rev) :=
          @isClosed_closure _ affine2Zariski _
        have hc2 : @IsClosed (Fin 2 → ℂ) affine2Zariski (Y i.succ.rev) :=
          @isClosed_closure _ affine2Zariski _
        rw [zeroLocus_vanishingIdeal_of_closed hc1, zeroLocus_vanishingIdeal_of_closed hc2] at h1
        exact h1.subset
      let ps : LTSeries (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) :=
        { length := 3
          toFun := P'
          step := fun i => hP'_lt i.castSucc_lt_succ }
      have hle_dim : (3 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 2) ℂ) :=
        le_iSup (fun t : LTSeries (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) =>
          (t.length : WithBot ℕ∞)) ps
      rw [hdim_poly] at hle_dim
      norm_cast at hle_dim
  · -- Lower bound `≥ 2` from `{p₀} ⊂ L ⊂ univ`
    have hp₀_closed : IsClosed ({p₀} : Set U) := by
      let v := p₀.1.1.rep
      have hv : v ≠ 0 := p₀.1.1.rep_nonzero
      have hmk : Projectivization.mk ℂ v hv = p₀.1.1 := p₀.1.1.mk_rep
      have hFp : IsProjZariskiClosed ({p₀.1.1} : Set (ProjSpace N)) := by
        have hhom : ∀ f ∈ {f : MvPolynomial (Fin (N + 1)) ℂ |
            ∃ a b : Fin (N + 1),
              f = C (v b) * MvPolynomial.X a - C (v a) * MvPolynomial.X b},
            ∃ d : ℕ, f.IsHomogeneous d := by
          rintro _ ⟨a, b, rfl⟩
          refine ⟨1, ?_⟩
          rw [sub_eq_add_neg]
          have h1 : (C (v b) * MvPolynomial.X a).IsHomogeneous 1 := by
            simpa using (isHomogeneous_C (Fin (N + 1)) (v b)).mul (isHomogeneous_X ℂ a)
          have h2 : (C (v a) * MvPolynomial.X b).IsHomogeneous 1 := by
            simpa using (isHomogeneous_C (Fin (N + 1)) (v a)).mul (isHomogeneous_X ℂ b)
          exact h1.add h2.neg
        refine ⟨_, hhom, ?_⟩
        ext q; induction q using Projectivization.ind with | h w hw =>
        rw [Set.mem_singleton_iff, ← hmk, Projectivization.mk_eq_mk_iff, mem_homogZeroLocus_mk hhom]
        constructor
        · rintro ⟨c, hc⟩ _ ⟨a, b, rfl⟩
          rw [Units.smul_def] at hc
          have ha := congrFun hc.symm a; have hb := congrFun hc.symm b
          simp only [Pi.smul_apply, smul_eq_mul] at ha hb
          simp [ha, hb]; ring
        · intro h
          obtain ⟨b, hvb⟩ := Function.ne_iff.mp hv
          have hwb : w b ≠ 0 := by
            intro h0; apply hw; ext a
            have := h _ ⟨a, b, rfl⟩
            simp only [map_sub, map_mul, eval_C, eval_X, h0, mul_zero, sub_zero] at this
            exact (mul_eq_zero.mp this).resolve_left hvb
          refine ⟨Units.mk0 (w b / v b) (div_ne_zero hwb hvb), ?_⟩
          rw [Units.smul_def]; ext a
          have := h _ ⟨a, b, rfl⟩
          simp only [map_sub, map_mul, eval_C, eval_X, sub_eq_zero] at this
          simp only [Pi.smul_apply, Units.val_mk0, smul_eq_mul]
          rw [div_mul_eq_mul_div, mul_comm (w b), ← this, mul_div_cancel_left₀ _ hvb]
      have hX : @IsClosed X tX {x : X | x.1 ∈ ({p₀.1.1} : Set (ProjSpace N))} :=
        (isZariskiClosed_iff X _).mpr ⟨_, hFp, rfl⟩
      convert hX.preimage (continuous_subtype_val : Continuous (Subtype.val : U → X)) using 1
      ext u; simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun h => by rw [h], fun h => Subtype.ext (Subtype.ext h)⟩
    have hU_irred' : IsIrreducible (Set.univ : Set U) := by
      refine ⟨⟨p₀, trivial⟩,
        isPreirreducible_iff_isClosed_union_isClosed.mpr fun A B hA hB hAB => ?_⟩
      rw [isClosed_induced_iff] at hA hB
      rcases hA with ⟨A', hA', rfl⟩; rcases hB with ⟨B', hB', rfl⟩
      have hsub : U ⊆ A' ∪ B' := fun x hx => by
        rcases hAB (Set.mem_univ (⟨x, hx⟩ : U)) with h | h
        · exact Or.inl h
        · exact Or.inr h
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hU_irred.2 A' B' hA' hB' hsub with h
        | h
      · left; intro u _; exact h u.2
      · right; intro u _; exact h u.2
    let c0 : TopologicalSpace.IrreducibleCloseds U := ⟨{p₀}, isIrreducible_singleton, hp₀_closed⟩
    let c1 : TopologicalSpace.IrreducibleCloseds U := ⟨L, hL_irred, hL_closed⟩
    let c2 : TopologicalSpace.IrreducibleCloseds U := ⟨Set.univ, hU_irred', isClosed_univ⟩
    have h01 : c0 < c1 := lt_of_le_of_ne (Set.singleton_subset_iff.mpr hp₀L) fun h => by
      rcases hL_nontriv with ⟨q, hqL, hqp⟩
      have heq : ({p₀} : Set U) = L := congrArg SetLike.coe h
      have hqmem : q ∈ ({p₀} : Set U) := heq.symm ▸ hqL
      exact hqp hqmem
    have h12 : c1 < c2 := lt_of_le_of_ne (Set.subset_univ L) fun h => by
      rcases hL_lt_U with ⟨r, hr⟩
      have heq : L = (Set.univ : Set U) := congrArg SetLike.coe h
      exact hr (heq.symm ▸ Set.mem_univ r)
    let ls : LTSeries (TopologicalSpace.IrreducibleCloseds U) :=
      { length := 2
        toFun := ![c0, c1, c2]
        step := fun i => by fin_cases i; exact h01; exact h12 }
    exact le_iSup (fun t : LTSeries (TopologicalSpace.IrreducibleCloseds U) =>
      (t.length : WithBot ℕ∞)) ls

/-! ### Section 3: Surface `X₄ ⊆ ℙ⁴(ℂ)` refuting `TotalCohomologyRankEqCells` -/

noncomputable def polyX4_1 : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 3 * MvPolynomial.X 4

noncomputable def polyX4_2 : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 0 * (MvPolynomial.X 3 + MvPolynomial.X 4) - MvPolynomial.X 1 * MvPolynomial.X 2

lemma polyX4_1_homog : polyX4_1.IsHomogeneous 2 :=
  (isHomogeneous_X ℂ (3 : Fin 5)).mul (isHomogeneous_X ℂ 4)

lemma polyX4_2_homog : polyX4_2.IsHomogeneous 2 := by
  dsimp [polyX4_2]; rw [sub_eq_add_neg]
  exact ((isHomogeneous_X ℂ (0 : Fin 5)).mul
    ((isHomogeneous_X ℂ 3).add (isHomogeneous_X ℂ 4))).add
    ((isHomogeneous_X ℂ (1 : Fin 5)).mul (isHomogeneous_X ℂ 2)).neg

def X4Bar : Set (ProjSpace 4) := HomogZeroLocus {polyX4_1, polyX4_2}

lemma isProjZariskiClosed_X4Bar : IsProjZariskiClosed X4Bar :=
  ⟨{polyX4_1, polyX4_2}, by
    rintro f (rfl | rfl); exact ⟨2, polyX4_1_homog⟩; exact ⟨2, polyX4_2_homog⟩, rfl⟩

lemma mem_X4Bar_mk (v : Fin 5 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ X4Bar ↔
      v 3 * v 4 = 0 ∧ v 0 * (v 3 + v 4) = v 1 * v 2 := by
  have hS : ∀ f ∈ ({polyX4_1, polyX4_2} : Set (MvPolynomial (Fin 5) ℂ)),
      ∃ d, f.IsHomogeneous d := by
    rintro f (rfl | rfl)
    · exact ⟨2, polyX4_1_homog⟩
    · exact ⟨2, polyX4_2_homog⟩
  exact (mem_homogZeroLocus_mk hS v hv).trans
    (by simp [polyX4_1, polyX4_2, sub_eq_zero])

def X4 : Set (ProjSpace 4) := X4Bar \ {stdPt 0}

lemma mem_X4_mk (v : Fin 5 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ X4 ↔
      (v 3 * v 4 = 0 ∧ v 0 * (v 3 + v 4) = v 1 * v 2) ∧
        (v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 4 ≠ 0) := by
  rw [X4, Set.mem_sdiff, mem_X4Bar_mk, Set.mem_singleton_iff, mk_eq_stdPt_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h; by_contra hno; push Not at hno; apply h
    intro j hj; fin_cases j <;> simp_all
  · rintro (h | h | h | h) hall
    · exact h (hall 1 (Fin.ne_of_val_ne (by norm_num)))
    · exact h (hall 2 (Fin.ne_of_val_ne (by norm_num)))
    · exact h (hall 3 (Fin.ne_of_val_ne (by norm_num)))
    · exact h (hall 4 (Fin.ne_of_val_ne (by norm_num)))

lemma isSingularNoncompact_X4 : IsSingularNoncompactVariety X4 := by
  refine ⟨⟨X4Bar, {stdPt 0}, isProjZariskiClosed_X4Bar, isProjZariskiClosed_singleton_stdPt 0,
    rfl⟩, ?_, ?_⟩
  · refine not_isAnalyticCompact_of_unbounded (0 : Fin 5) ?_ ?_
    · intro v hv hvX
      rcases (mem_X4_mk v hv).mp hvX with ⟨_, hne⟩
      have hpos : 0 < ‖v 1‖ + ‖v 2‖ + ‖v 3‖ + ‖v 4‖ := by
        rcases hne with h | h | h | h
        · linarith [norm_pos_iff.mpr h, norm_nonneg (v 2), norm_nonneg (v 3), norm_nonneg (v 4)]
        · linarith [norm_nonneg (v 1), norm_pos_iff.mpr h, norm_nonneg (v 3), norm_nonneg (v 4)]
        · linarith [norm_nonneg (v 1), norm_nonneg (v 2), norm_pos_iff.mpr h, norm_nonneg (v 4)]
        · linarith [norm_nonneg (v 1), norm_nonneg (v 2), norm_nonneg (v 3), norm_pos_iff.mpr h]
      have he : ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 0, ‖v j‖ =
          ‖v 1‖ + ‖v 2‖ + ‖v 3‖ + ‖v 4‖ := by
        have := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) (fun j => ‖v j‖)
          (Finset.mem_univ 0)
        rw [Fin.sum_univ_five] at this; linarith
      linarith
    · intro n
      let v : Fin 5 → ℂ := ![(n : ℂ), 1, 0, 0, 0]
      have hv : v ≠ 0 := fun h => one_ne_zero (by simpa [v] using congrFun h 1 : (1 : ℂ) = 0)
      refine ⟨v, hv, ?_, by simp [v], ?_⟩
      · rw [mem_X4_mk]; simp [v]
      · have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) (fun j => ‖v j‖)
          (Finset.mem_univ 0)
        rw [Fin.sum_univ_five] at hsum
        have h0 : ‖v 0‖ = (n : ℝ) := by simp [v]
        have h1 : ‖v 1‖ = 1 := by simp [v]
        have h234 : ‖v 2‖ = 0 ∧ ‖v 3‖ = 0 ∧ ‖v 4‖ = 0 := by simp [v]
        linarith
  · let w₁ : Fin 4 → ℂ := ![0, 0, 1, 0]
    let w₂ : Fin 4 → ℂ := ![0, 0, 0, 1]
    have hins : ∀ y : Fin 4 → ℂ, affineChartVec (1 : Fin 5) y = ![y 0, 1, y 1, y 2, y 3] :=
      fun y => by ext k; fin_cases k <;> rfl
    refine not_isNonsingular_of_two_curves (1 : Fin 5) 0 w₁ w₂
      (fun t => t • w₁) (fun t => t • w₂) 2 3
      ?_ (by simp) (by simp)
      (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w₁)
      (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w₂)
      ?_ ?_ (by simp [w₁, w₂]) (by simp [w₁, w₂]) ?_
    · intro h; rw [mem_X4_mk]; simp [hins]
    · exact Filter.Eventually.of_forall fun t h => by
        rw [mem_X4_mk]; simp [hins, w₁]
    · exact Filter.Eventually.of_forall fun t h => by
        rw [mem_X4_mk]; simp [hins, w₂]
    · intro y hy
      have hnz : affineChartVec (1 : Fin 5) y ≠ 0 := fun h =>
        one_ne_zero (by simpa [hins] using congrFun h 1 : (1 : ℂ) = 0)
      have hmem := (mem_X4_mk _ hnz).mp (hy hnz)
      simpa [hins] using hmem.1.1

def coordZero {N : ℕ} (k : Fin (N + 1)) : Set (ProjSpace N) :=
  {p | ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p → v k = 0}

lemma mem_coordZero_mk {N : ℕ} (k : Fin (N + 1)) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ coordZero k ↔ v k = 0 := by
  refine ⟨fun h => h v hv rfl, fun h w hw hmk => ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  rw [Units.smul_def] at hc
  have h0 : (c : ℂ) * w k = 0 := by simpa [h] using (congrFun hc k).symm
  exact (mul_eq_zero.mp h0).resolve_left c.ne_zero

lemma continuousOn_of_closed_cover {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {S A B : Set α} {f fA fB : α → β}
    (hcov : S ⊆ A ∪ B) (hA : IsClosed A) (hB : IsClosed B)
    (hcA : ContinuousOn fA (S ∩ A)) (hcB : ContinuousOn fB (S ∩ B))
    (heqA : ∀ x ∈ S ∩ A, f x = fA x) (heqB : ∀ x ∈ S ∩ B, f x = fB x) :
    ContinuousOn f S := by
  rw [continuousOn_iff_isClosed]
  intro K hK
  rcases continuousOn_iff_isClosed.mp hcA K hK with ⟨CA, hCA, hCAeq⟩
  rcases continuousOn_iff_isClosed.mp hcB K hK with ⟨CB, hCB, hCBeq⟩
  refine ⟨(CA ∩ A) ∪ (CB ∩ B), (hCA.inter hA).union (hCB.inter hB), ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union]
  constructor
  · rintro ⟨hfK, hxS⟩
    refine ⟨?_, hxS⟩
    rcases hcov hxS with hxA | hxB
    · left
      have hfA : fA x ∈ K := heqA x ⟨hxS, hxA⟩ ▸ hfK
      have : x ∈ fA ⁻¹' K ∩ (S ∩ A) := ⟨hfA, hxS, hxA⟩
      rw [hCAeq] at this; exact ⟨this.1, hxA⟩
    · right
      have hfB : fB x ∈ K := heqB x ⟨hxS, hxB⟩ ▸ hfK
      have : x ∈ fB ⁻¹' K ∩ (S ∩ B) := ⟨hfB, hxS, hxB⟩
      rw [hCBeq] at this; exact ⟨this.1, hxB⟩
  · rintro ⟨⟨hxCA, hxA⟩ | ⟨hxCB, hxB⟩, hxS⟩
    · have : x ∈ CA ∩ (S ∩ A) := ⟨hxCA, hxS, hxA⟩
      rw [← hCAeq] at this; exact ⟨by rw [heqA x ⟨hxS, hxA⟩]; exact this.1, hxS⟩
    · have : x ∈ CB ∩ (S ∩ B) := ⟨hxCB, hxS, hxB⟩
      rw [← hCBeq] at this; exact ⟨by rw [heqB x ⟨hxS, hxB⟩]; exact this.1, hxS⟩

def X4Filt : Fin 5 → Set (ProjSpace 4)
  | 0 => ∅
  | 1 => X4 ∩ (coordZero 2 ∩ coordZero 3 ∩ coordZero 4)
  | 2 => X4 ∩ (coordZero 3 ∩ coordZero 4)
  | 3 => X4 ∩ coordZero 4
  | 4 => X4

lemma X4Filt_closed (i : Fin 5) : IsZariskiClosedIn X4 (X4Filt i) := by
  fin_cases i
  · exact ⟨Set.empty_subset _, ∅, isProjZariskiClosed_empty 4, by simp [X4Filt]⟩
  · exact ⟨Set.inter_subset_left, _,
      isProjZariskiClosed_inter (isProjZariskiClosed_inter (isProjZariskiClosed_coord 2)
        (isProjZariskiClosed_coord 3)) (isProjZariskiClosed_coord 4), rfl⟩
  · exact ⟨Set.inter_subset_left, _,
      isProjZariskiClosed_inter (isProjZariskiClosed_coord 3) (isProjZariskiClosed_coord 4), rfl⟩
  · exact ⟨Set.inter_subset_left, _, isProjZariskiClosed_coord 4, rfl⟩
  · exact ⟨Set.Subset.rfl, Set.univ, isProjZariskiClosed_univ 4, by simp [X4Filt]⟩

lemma X4Filt_mono : ∀ ⦃i j : Fin 5⦄, i ≤ j → X4Filt i ⊆ X4Filt j := by
  intro i j hij p hp
  fin_cases i <;> fin_cases j <;> simp_all [X4Filt]

def X4Cell (i : Fin 4) : Set (ProjSpace 4) := X4Filt i.succ \ X4Filt i.castSucc

lemma isQuasiProjVariety_stratum_single {N s : ℕ} {X : Set (ProjSpace N)}
    (hX : IsQuasiProjVariety X) {filt : Fin (s + 1) → Set (ProjSpace N)}
    (hcl : ∀ i, IsZariskiClosedIn X (filt i)) (i : Fin s) :
    IsQuasiProjVariety (filt i.succ \ filt i.castSucc) := by
  rcases hcl i.castSucc with ⟨_, F, hF, hFeq⟩
  have hdiff : filt i.succ \ filt i.castSucc = filt i.succ \ F := by
    ext p; simp only [Set.mem_sdiff, hFeq, Set.mem_inter_iff]
    have hsub : filt i.succ ⊆ X := (hcl i.succ).1
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hFp => h2 ⟨hsub h1, hFp⟩⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, hFp⟩ => h2 hFp⟩⟩
  rw [hdiff]
  exact isQuasiProjVariety_diff (isQuasiProjVariety_of_closed_in hX (hcl i.succ)) hF

lemma mem_coordZero_mk' {N : ℕ} {k : Fin (N + 1)} {v : Fin (N + 1) → ℂ} {hv : v ≠ 0} :
    Projectivization.mk ℂ v hv ∈ coordZero k ↔ v k = 0 :=
  mem_coordZero_mk k v hv

lemma mem_X4_mk' {v : Fin 5 → ℂ} {hv : v ≠ 0} :
    Projectivization.mk ℂ v hv ∈ X4 ↔
      (v 3 * v 4 = 0 ∧ v 0 * (v 3 + v 4) = v 1 * v 2) ∧
        (v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 4 ≠ 0) :=
  mem_X4_mk v hv

lemma X4Cell_affine (i : Fin 4) : IsIsoToAffineSpace (X4Cell i) (![1, 1, 2, 2] i) := by
  have hqp : IsQuasiProjVariety (X4Cell i) :=
    isQuasiProjVariety_stratum_single isSingularNoncompact_X4.1 X4Filt_closed i
  fin_cases i
  · change IsIsoToAffineSpace (X4Cell 0) 1
    refine isIsoToAffineSpace_of_global hqp ![X 0, 1, 0, 0, 0] 1 ![0] rfl
      (fun j => by fin_cases j; rfl) ?_ ?_
    · intro x h; change _ ∈ X4Filt 1 \ X4Filt 0
      dsimp only [X4Filt]; rw [Set.sdiff_empty]
      refine ⟨(mem_X4_mk _ h).mpr (by simp), ⟨(mem_coordZero_mk 2 _ h).mpr (by simp),
        (mem_coordZero_mk 3 _ h).mpr (by simp)⟩, (mem_coordZero_mk 4 _ h).mpr (by simp)⟩
    · intro p hp; induction p using Projectivization.ind with | h v hv =>
      change _ ∈ X4Filt 1 \ X4Filt 0 at hp
      rcases hp with ⟨⟨hX, ⟨hv2, hv3⟩, hv4⟩, _⟩
      rcases (mem_X4_mk v hv).mp hX with ⟨_, hne⟩
      rw [mem_coordZero_mk] at hv2 hv3 hv4
      have hv1 : v 1 ≠ 0 := by simp_all
      refine ⟨![v 0 / v 1], fun h => ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
        ⟨Units.mk0 (v 1) hv1, ?_⟩).symm⟩
      rw [Units.smul_def]; symm; ext k
      fin_cases k <;> (dsimp; simp [hv2, hv3, hv4, mul_div_cancel₀ _ hv1])
  · change IsIsoToAffineSpace (X4Cell 1) 1
    refine isIsoToAffineSpace_of_global hqp ![X 0, 0, 1, 0, 0] 2 ![0] rfl
      (fun j => by fin_cases j; rfl) ?_ ?_
    · intro x h; change _ ∈ X4Filt 2 \ X4Filt 1
      refine ⟨⟨(mem_X4_mk _ h).mpr (by simp), (mem_coordZero_mk 3 _ h).mpr (by simp),
        (mem_coordZero_mk 4 _ h).mpr (by simp)⟩, fun h1 => ?_⟩
      have := (mem_coordZero_mk 2 _ h).mp h1.2.1.1; simp at this
    · intro p hp; induction p using Projectivization.ind with | h v hv =>
      change _ ∈ X4Filt 2 \ X4Filt 1 at hp
      rcases hp with ⟨⟨hX, hv3, hv4⟩, hnot1⟩
      rcases (mem_X4_mk v hv).mp hX with ⟨⟨_, hq⟩, _⟩
      rw [mem_coordZero_mk] at hv3 hv4
      have hv2 : v 2 ≠ 0 := fun h0 => hnot1 ⟨hX, ⟨(mem_coordZero_mk 2 v hv).mpr h0,
        (mem_coordZero_mk 3 v hv).mpr hv3⟩, (mem_coordZero_mk 4 v hv).mpr hv4⟩
      have hv1 : v 1 = 0 := by
        rw [hv3, hv4, add_zero, mul_zero] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_right hv2
      refine ⟨![v 0 / v 2], fun h => ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
        ⟨Units.mk0 (v 2) hv2, ?_⟩).symm⟩
      rw [Units.smul_def]; symm; ext k
      fin_cases k <;> (dsimp; simp [hv1, hv3, hv4, mul_div_cancel₀ _ hv2])
  · change IsIsoToAffineSpace (X4Cell 2) 2
    refine isIsoToAffineSpace_of_global hqp ![X 0 * X 1, X 0, X 1, 1, 0] 3 ![1, 2] rfl
      (fun j => by fin_cases j <;> rfl) ?_ ?_
    · intro x h; change _ ∈ X4Filt 3 \ X4Filt 2
      refine ⟨⟨(mem_X4_mk _ h).mpr (by simp), (mem_coordZero_mk 4 _ h).mpr (by simp)⟩,
        fun h2 => ?_⟩
      have := (mem_coordZero_mk 3 _ h).mp h2.2.1; simp at this
    · intro p hp; induction p using Projectivization.ind with | h v hv =>
      change _ ∈ X4Filt 3 \ X4Filt 2 at hp
      rcases hp with ⟨⟨hX, hv4⟩, hnot2⟩
      rcases (mem_X4_mk v hv).mp hX with ⟨⟨_, hq⟩, _⟩
      rw [mem_coordZero_mk] at hv4
      have hv3 : v 3 ≠ 0 := fun h0 => hnot2 ⟨hX, (mem_coordZero_mk 3 v hv).mpr h0,
        (mem_coordZero_mk 4 v hv).mpr hv4⟩
      rw [hv4, add_zero] at hq
      refine ⟨![v 1 / v 3, v 2 / v 3], fun h => ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
        ⟨Units.mk0 (v 3) hv3, ?_⟩).symm⟩
      rw [Units.smul_def]; symm; ext k
      fin_cases k
      · dsimp; simp only [map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (calc v 3 * (v 1 / v 3 * (v 2 / v 3)) = v 1 * v 2 / v 3 := by field_simp
          _ = v 0 * v 3 / v 3 := by rw [← hq]
          _ = v 0 := mul_div_cancel_right₀ _ hv3).symm
      · dsimp; simp only [eval_X, Matrix.cons_val_zero]; exact (mul_div_cancel₀ _ hv3).symm
      · dsimp; simp only [eval_X, Matrix.cons_val_one]; exact (mul_div_cancel₀ _ hv3).symm
      · simp
      · simp [hv4]
  · change IsIsoToAffineSpace (X4Cell 3) 2
    refine isIsoToAffineSpace_of_global hqp ![X 0 * X 1, X 0, X 1, 0, 1] 4 ![1, 2] rfl
      (fun j => by fin_cases j <;> rfl) ?_ ?_
    · intro x h; change _ ∈ X4Filt 4 \ X4Filt 3
      refine ⟨(mem_X4_mk _ h).mpr (by simp), fun h3 => ?_⟩
      have := (mem_coordZero_mk 4 _ h).mp h3.2; simp at this
    · intro p hp; induction p using Projectivization.ind with | h v hv =>
      change _ ∈ X4Filt 4 \ X4Filt 3 at hp
      rcases hp with ⟨hX, hnot3⟩
      rcases (mem_X4_mk v hv).mp hX with ⟨⟨h34, hq⟩, _⟩
      have hv4 : v 4 ≠ 0 := fun h0 => hnot3 ⟨hX, (mem_coordZero_mk 4 v hv).mpr h0⟩
      have hv3 : v 3 = 0 := (mul_eq_zero.mp h34).resolve_right hv4
      rw [hv3, zero_add] at hq
      refine ⟨![v 1 / v 4, v 2 / v 4], fun h => ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
        ⟨Units.mk0 (v 4) hv4, ?_⟩).symm⟩
      rw [Units.smul_def]; symm; ext k
      fin_cases k
      · dsimp; simp only [map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (calc v 4 * (v 1 / v 4 * (v 2 / v 4)) = v 1 * v 2 / v 4 := by field_simp
          _ = v 0 * v 4 / v 4 := by rw [← hq]
          _ = v 0 := mul_div_cancel_right₀ _ hv4).symm
      · dsimp; simp only [eval_X, Matrix.cons_val_zero]; exact (mul_div_cancel₀ _ hv4).symm
      · dsimp; simp only [eval_X, Matrix.cons_val_one]; exact (mul_div_cancel₀ _ hv4).symm
      · simp [hv3]
      · simp

def X4U1 : Set X4 := {x | x.1 ∈ coordZero 4}

def X4U2 : Set X4 := {x | x.1 ∈ coordZero 3}

lemma tendsto_inv_nat_succ_C :
    Filter.Tendsto (fun n : ℕ => ((n + 1 : ℂ)⁻¹)) Filter.atTop (nhds 0) := by
  have hr : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
  simpa [Function.comp_def] using hc

lemma X4U_irred_aux (b : Bool) :
    @IsIrreducible X4 (zariskiTopology X4) (if b then X4U1 else X4U2) := by
  let P : Fin 5 → MvPolynomial (Fin 2) ℂ :=
    if b then ![X 0 * X 1, X 0, X 1, 1, 0] else ![X 0 * X 1, X 0, X 1, 0, 1]
  have hnz : ∀ x : Fin 2 → ℂ, (fun k => eval x (P k)) ≠ 0 := fun x h => by
    cases b
    · exact one_ne_zero (by simpa [P] using congrFun h 4 : (1 : ℂ) = 0)
    · exact one_ne_zero (by simpa [P] using congrFun h 3 : (1 : ℂ) = 0)
  refine isZariskiIrreducible_of_dense_poly _ P hnz ?_ ?_
  · intro x
    cases b <;> refine ⟨by rw [mem_X4_mk]; simp [P], ?_⟩
    · change Projectivization.mk ℂ _ _ ∈ coordZero 3; rw [mem_coordZero_mk]; simp [P]
    · change Projectivization.mk ℂ _ _ ∈ coordZero 4; rw [mem_coordZero_mk]; simp [P]
  · rintro F ⟨S, hS, rfl⟩ hall ⟨p, hp⟩ hpU
    induction p using Projectivization.ind with | h v hv =>
    have hcl : IsClosed {w : Fin 5 → ℂ | ∀ f ∈ S, eval w f = 0} :=
      by simpa only [Set.ofPred_forall] using isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_eq (mvPoly_continuous_eval f) continuous_const
    rw [mem_homogZeroLocus_mk hS]
    have hvan : ∀ (t : ℂ) (x : Fin 2 → ℂ) (w : Fin 5 → ℂ),
        w = t • (fun k => eval x (P k)) → ∀ f ∈ S, eval w f = 0 := by
      intro t x w hw f hf
      obtain ⟨d, hd⟩ := hS f hf
      rw [hw, isHomogeneous_eval_smul hd,
        (mem_homogZeroLocus_mk hS _ (hnz x)).mp (hall x) f hf, mul_zero]
    rcases (mem_X4_mk v hv).mp hp with ⟨⟨_, hq⟩, hne⟩
    let kC : Fin 5 := if b then 3 else 4
    let kD : Fin 5 := if b then 4 else 3
    have hvD : v kD = 0 := by
      cases b
      · exact (mem_coordZero_mk 3 v hv).mp hpU
      · exact (mem_coordZero_mk 4 v hv).mp hpU
    have hq' : v 0 * v kC = v 1 * v 2 := by
      cases b
      · simp only [kC, kD, Bool.false_eq_true, ↓reduceIte] at hvD ⊢
        rwa [hvD, zero_add] at hq
      · simp only [kC, kD, ↓reduceIte] at hvD ⊢
        rwa [hvD, add_zero] at hq
    by_cases hvC : v kC ≠ 0
    · refine hvan (v kC) ![v 1 / v kC, v 2 / v kC] v ?_
      ext k; simp only [Pi.smul_apply, smul_eq_mul]
      cases b
      · simp only [kC, kD, P, Bool.false_eq_true, ↓reduceIte] at hvC hvD hq' ⊢
        fin_cases k
        · dsimp; simp only [eval_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp; exact hq'
        · simp [mul_div_cancel₀ _ hvC]
        · simp [mul_div_cancel₀ _ hvC]
        · simp [hvD]
        · simp
      · simp only [kC, kD, P, ↓reduceIte] at hvC hvD hq' ⊢
        fin_cases k
        · dsimp; simp only [eval_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp; exact hq'
        · simp [mul_div_cancel₀ _ hvC]
        · simp [mul_div_cancel₀ _ hvC]
        · simp
        · simp [hvD]
    · push Not at hvC
      have h12 : v 1 * v 2 = 0 := by rw [← hq', hvC, mul_zero]
      rcases mul_eq_zero.mp h12 with hv1 | hv2
      · have hv2 : v 2 ≠ 0 := by cases b <;> simp_all [kC, kD]
        let γ : ℕ → Fin 5 → ℂ := fun n =>
          let t : ℂ := (n + 1 : ℂ)⁻¹
          if b then ![v 0, t * v 0 / v 2, v 2, t, 0] else ![v 0, t * v 0 / v 2, v 2, 0, t]
        have hγm : ∀ n, γ n ∈ {w : Fin 5 → ℂ | ∀ f ∈ S, eval w f = 0} := fun n => by
          let t : ℂ := (n + 1 : ℂ)⁻¹
          have ht : t ≠ 0 := inv_ne_zero (Nat.cast_add_one_ne_zero n)
          refine hvan t ![v 0 / v 2, v 2 / t] (γ n) ?_
          ext k; cases b <;> fin_cases k <;>
            (dsimp [γ, P, t]; simp; try field_simp)
        have hlim : Filter.Tendsto γ Filter.atTop (nhds v) := by
          have ht2 := (tendsto_inv_nat_succ_C.mul_const (v 0)).div_const (v 2)
          rw [tendsto_pi_nhds]; intro k
          cases b
          · simp only [kC, kD, Bool.false_eq_true, ↓reduceIte] at hvC hvD
            fin_cases k
            · exact tendsto_const_nhds
            · simpa [γ, hv1] using ht2
            · exact tendsto_const_nhds
            · simpa [γ, hvD] using (tendsto_const_nhds (x := (0 : ℂ)))
            · simpa [γ, hvC] using tendsto_inv_nat_succ_C
          · simp only [kC, kD, ↓reduceIte] at hvC hvD
            fin_cases k
            · exact tendsto_const_nhds
            · simpa [γ, hv1] using ht2
            · exact tendsto_const_nhds
            · simpa [γ, hvC] using tendsto_inv_nat_succ_C
            · simpa [γ, hvD] using (tendsto_const_nhds (x := (0 : ℂ)))
        exact hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hγm)
      · have hv1 : v 1 ≠ 0 := by cases b <;> simp_all [kC, kD]
        let γ : ℕ → Fin 5 → ℂ := fun n =>
          let t : ℂ := (n + 1 : ℂ)⁻¹
          if b then ![v 0, v 1, t * v 0 / v 1, t, 0] else ![v 0, v 1, t * v 0 / v 1, 0, t]
        have hγm : ∀ n, γ n ∈ {w : Fin 5 → ℂ | ∀ f ∈ S, eval w f = 0} := fun n => by
          let t : ℂ := (n + 1 : ℂ)⁻¹
          have ht : t ≠ 0 := inv_ne_zero (Nat.cast_add_one_ne_zero n)
          refine hvan t ![v 1 / t, v 0 / v 1] (γ n) ?_
          ext k; cases b <;> fin_cases k <;>
            (dsimp [γ, P, t]; simp; try field_simp)
        have hlim : Filter.Tendsto γ Filter.atTop (nhds v) := by
          have ht1 := (tendsto_inv_nat_succ_C.mul_const (v 0)).div_const (v 1)
          rw [tendsto_pi_nhds]; intro k
          cases b
          · simp only [kC, kD, Bool.false_eq_true, ↓reduceIte] at hvC hvD
            fin_cases k
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simpa [γ, hv2] using ht1
            · simpa [γ, hvD] using (tendsto_const_nhds (x := (0 : ℂ)))
            · simpa [γ, hvC] using tendsto_inv_nat_succ_C
          · simp only [kC, kD, ↓reduceIte] at hvC hvD
            fin_cases k
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simpa [γ, hv2] using ht1
            · simpa [γ, hvC] using tendsto_inv_nat_succ_C
            · simpa [γ, hvD] using (tendsto_const_nhds (x := (0 : ℂ)))
        exact hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hγm)

lemma stdPt_mem_X4 (k : Fin 5) (hk : k ≠ 0) : stdPt k ∈ X4 := by
  rw [stdPt, mem_X4_mk]
  fin_cases k
  · exact (hk rfl).elim
  all_goals simp

lemma X4_irreducibleComponents :
    @irreducibleComponents X4 (zariskiTopology X4) = {X4U1, X4U2} := by
  refine irreducibleComponents_pair X4U1 X4U2 ?_
    ((isZariskiClosed_iff X4 _).mpr ⟨coordZero 4, isProjZariskiClosed_coord 4, rfl⟩)
    ((isZariskiClosed_iff X4 _).mpr ⟨coordZero 3, isProjZariskiClosed_coord 3, rfl⟩)
    (by simpa using X4U_irred_aux true) (by simpa using X4U_irred_aux false) ?_ ?_
  · ext ⟨p, hp⟩; induction p using Projectivization.ind with | h v hv =>
    simp only [Set.mem_union, Set.mem_univ, iff_true, X4U1, X4U2, Set.mem_ofPred_eq,
      mem_coordZero_mk]
    exact (mul_eq_zero.mp ((mem_X4_mk v hv).mp hp).1.1).symm
  · intro h
    have h3X : stdPt 3 ∈ X4 := stdPt_mem_X4 3 (Fin.ne_of_val_ne (by norm_num))
    have h1 : (⟨stdPt 3, h3X⟩ : X4) ∈ X4U1 := by
      change stdPt 3 ∈ coordZero 4; rw [stdPt, mem_coordZero_mk]; simp
    have h2 : stdPt 3 ∈ coordZero 3 := h h1
    rw [stdPt, mem_coordZero_mk] at h2; simp at h2
  · intro h
    have h4X : stdPt 4 ∈ X4 := stdPt_mem_X4 4 (Fin.ne_of_val_ne (by norm_num))
    have h1 : (⟨stdPt 4, h4X⟩ : X4) ∈ X4U2 := by
      change stdPt 4 ∈ coordZero 3; rw [stdPt, mem_coordZero_mk]; simp
    have h2 : stdPt 4 ∈ coordZero 4 := h h1
    rw [stdPt, mem_coordZero_mk] at h2; simp at h2

noncomputable def X4Paving : CompatibleAffinePaving X4 where
  steps := 4
  filt := X4Filt
  filt_zero := rfl
  filt_last := rfl
  filt_mono := X4Filt_mono
  filt_closed := X4Filt_closed
  numCells := fun _ => 1
  cellDim := fun i _ => ![1, 1, 2, 2] i
  cell := fun i _ => X4Cell i
  stratum_eq := fun i => by ext p; simp [X4Cell]
  cell_pairwise_disjoint := fun _ j₁ j₂ h => (h (Subsingleton.elim j₁ j₂)).elim
  cell_closed_in_stratum := fun i _ =>
    ⟨Set.Subset.rfl, Set.univ, isProjZariskiClosed_univ 4, by simp [X4Cell]⟩
  cell_affine := fun i _ => X4Cell_affine i
  numComps := 2
  comp := ![X4U1, X4U2]
  comp_injective := by
    have hne : X4U1 ≠ X4U2 := fun hab => by
      have h3X : stdPt 3 ∈ X4 := stdPt_mem_X4 3 (Fin.ne_of_val_ne (by norm_num))
      have h1 : (⟨stdPt 3, h3X⟩ : X4) ∈ X4U1 := by
        change stdPt 3 ∈ coordZero 4; rw [stdPt, mem_coordZero_mk]; simp
      have h2 : (⟨stdPt 3, h3X⟩ : X4) ∉ X4U2 := by
        change stdPt 3 ∉ coordZero 3; rw [stdPt, mem_coordZero_mk]; simp
      exact h2 (hab ▸ h1)
    intro a b hab; fin_cases a <;> fin_cases b
    · rfl
    · exact (hne hab).elim
    · exact (hne hab.symm).elim
    · rfl
  comp_range := by
    rw [X4_irreducibleComponents]
    ext S; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp [← hi], ?_⟩
    rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  comp_compatible := by
    intro c i _ hne
    rcases hne with ⟨p, ⟨x, hx, rfl⟩, hpC⟩
    have hsub : ∀ i : Fin 4, ∀ c : Fin 2,
        X4Cell i ⊆ Subtype.val '' (![X4U1, X4U2] c) ∨
        Disjoint (Subtype.val '' (![X4U1, X4U2] c)) (X4Cell i) := by
      intro i' c'
      fin_cases i' <;> fin_cases c'
      · left; intro q hq; exact ⟨⟨q, hq.1.1⟩, hq.1.2.2, rfl⟩
      · left; intro q hq; exact ⟨⟨q, hq.1.1⟩, hq.1.2.1.2, rfl⟩
      · left; intro q hq; exact ⟨⟨q, hq.1.1⟩, hq.1.2.2, rfl⟩
      · left; intro q hq; exact ⟨⟨q, hq.1.1⟩, hq.1.2.1, rfl⟩
      · left; intro q hq; exact ⟨⟨q, hq.1.1⟩, hq.1.2, rfl⟩
      · right; rw [Set.disjoint_left]
        rintro _ ⟨⟨q, hqX⟩, hq3, rfl⟩ hqC
        exact hqC.2 ⟨hqX, hq3, hqC.1.2⟩
      · right; rw [Set.disjoint_left]
        rintro _ ⟨⟨q, hqX⟩, hq4, rfl⟩ hqC
        exact hqC.2 ⟨hqX, hq4⟩
      · left; intro q hq
        induction q using Projectivization.ind with | h v hv =>
        have hX := hq.1
        have hv4 : v 4 ≠ 0 := fun h0 => hq.2 ⟨hX, (mem_coordZero_mk 4 v hv).mpr h0⟩
        have hv3 : v 3 = 0 := (mul_eq_zero.mp ((mem_X4_mk v hv).mp hX).1.1).resolve_right hv4
        exact ⟨⟨_, hX⟩, (mem_coordZero_mk 3 v hv).mpr hv3, rfl⟩
    exact (hsub i c).resolve_right (Set.not_disjoint_iff.mpr ⟨x.1, ⟨x, hx, rfl⟩, hpC⟩)

lemma X4_rank_zero :
    (1 : Cardinal) ≤ @singularCohomologyRank X4 (analyticSubspaceTopology X4) 0 := by
  let : TopologicalSpace X4 := analyticSubspaceTopology X4
  have : Nonempty X4 := ⟨⟨stdPt 1, stdPt_mem_X4 1 (Fin.ne_of_val_ne (by norm_num))⟩⟩
  exact one_le_rank_zero X4

lemma X4_rank_one :
    (1 : Cardinal) ≤ @singularCohomologyRank X4 (analyticSubspaceTopology X4) 1 := by
  let : TopologicalSpace (ProjSpace 4) := projAnalyticTopology 4
  let : TopologicalSpace X4 := analyticSubspaceTopology X4
  let SubV := {w : Fin 5 → ℂ // w ≠ 0}
  let den (v : SubV) : ℝ := ‖v.1 1‖ + ‖v.1 2‖ + ‖v.1 3‖ + ‖v.1 4‖
  have hden_pos : ∀ v : SubV, Projectivization.mk ℂ v.1 v.2 ∈ X4 → 0 < den v := by
    intro v hv
    rcases ((mem_X4_mk v.1 v.2).mp hv).2 with h | h | h | h
    · linarith [norm_pos_iff.mpr h, norm_nonneg (v.1 2), norm_nonneg (v.1 3), norm_nonneg (v.1 4)]
    · linarith [norm_nonneg (v.1 1), norm_pos_iff.mpr h, norm_nonneg (v.1 3), norm_nonneg (v.1 4)]
    · linarith [norm_nonneg (v.1 1), norm_nonneg (v.1 2), norm_pos_iff.mpr h, norm_nonneg (v.1 4)]
    · linarith [norm_nonneg (v.1 1), norm_nonneg (v.1 2), norm_nonneg (v.1 3), norm_pos_iff.mpr h]
  let θ (v : SubV) : ℝ := ‖v.1 1‖ / den v
  have hθ_cont : ContinuousOn θ {v : SubV | Projectivization.mk ℂ v.1 v.2 ∈ X4} := by
    have hc (k : Fin 5) : Continuous (fun v : SubV => ‖v.1 k‖) :=
      ((continuous_apply k).comp continuous_subtype_val).norm
    exact (hc 1).continuousOn.div
      ((((hc 1).add (hc 2)).add (hc 3)).add (hc 4)).continuousOn
      fun v hv => (hden_pos v hv).ne'
  classical
  let g (v : SubV) : Circle :=
    if v.1 4 = 0 then Circle.exp (Real.pi * θ v) else Circle.exp (Real.pi * (2 - θ v))
  have hsc : ∀ (c : ℂˣ) (v : SubV),
      g ⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ = g v := by
    intro c v
    have hθs : θ ⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ = θ v := by
      simp only [θ, den, Pi.smul_apply, norm_smul]
      have : ‖(c : ℂ)‖ * ‖v.1 1‖ + ‖(c : ℂ)‖ * ‖v.1 2‖ + ‖(c : ℂ)‖ * ‖v.1 3‖ +
          ‖(c : ℂ)‖ * ‖v.1 4‖ = ‖(c : ℂ)‖ * den v := by dsimp [den]; ring
      rw [this, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr c.ne_zero)]
    have hc4 : (c : ℂ) * v.1 4 = 0 ↔ v.1 4 = 0 := mul_eq_zero_iff_left c.ne_zero
    simp only [g, Pi.smul_apply, smul_eq_mul, hc4, hθs]
  have hg_cont : ContinuousOn g {v : SubV | Projectivization.mk ℂ v.1 v.2 ∈ X4} := by
    refine continuousOn_of_closed_cover (A := {v : SubV | v.1 4 = 0})
      (B := {v : SubV | v.1 3 = 0})
      (fA := fun v => Circle.exp (Real.pi * θ v))
      (fB := fun v => Circle.exp (Real.pi * (2 - θ v)))
      (fun v hv => (mul_eq_zero.mp ((mem_X4_mk v.1 v.2).mp hv).1.1).symm)
      (isClosed_eq ((continuous_apply 4).comp continuous_subtype_val) continuous_const)
      (isClosed_eq ((continuous_apply 3).comp continuous_subtype_val) continuous_const)
      (Circle.exp.continuous.comp_continuousOn
        (continuousOn_const.mul (hθ_cont.mono Set.inter_subset_left)))
      (Circle.exp.continuous.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.sub (hθ_cont.mono Set.inter_subset_left))))
      (fun v ⟨_, hv4⟩ => if_pos hv4) ?_
    rintro v ⟨hvX, hv3⟩
    dsimp only [g]; split_ifs with hv4
    · rcases (mem_X4_mk v.1 v.2).mp hvX with ⟨⟨_, hq⟩, hne⟩
      have h12 : v.1 1 * v.1 2 = 0 := by rw [← hq, hv3, hv4, add_zero, mul_zero]
      rcases mul_eq_zero.mp h12 with hv1 | hv2
      · have hθ0 : θ v = 0 := by simp [θ, hv1]
        rw [hθ0]; exact (circle_exp_eq_iff _ _).mpr ⟨-1, by push_cast; ring⟩
      · have hv1 : v.1 1 ≠ 0 := by simp_all
        have hθ1 : θ v = 1 := by
          dsimp [θ, den]; rw [hv2, hv3, hv4]; simp [div_self (norm_ne_zero_iff.mpr hv1)]
        rw [hθ1]; congr 1; ring
    · rfl
  obtain ⟨f, hf, hfeq⟩ := proj_lift_continuous g hsc hg_cont
  have hq_cont : Continuous (fun v : SubV => Projectivization.mk ℂ v.1 v.2) :=
    continuous_coinduced_rng
  let v₁ (s : unitInterval) : Fin 5 → ℂ :=
    ![1, (s.1 : ℂ), ((1 - s.1 : ℝ) : ℂ), ((s.1 * (1 - s.1) : ℝ) : ℂ), 0]
  let v₂ (s : unitInterval) : Fin 5 → ℂ :=
    ![1, ((1 - s.1 : ℝ) : ℂ), (s.1 : ℂ), 0, ((s.1 * (1 - s.1) : ℝ) : ℂ)]
  have hv1_nz (s : unitInterval) : v₁ s ≠ 0 := fun h =>
    one_ne_zero (by simpa [v₁] using congrFun h 0 : (1 : ℂ) = 0)
  have hv2_nz (s : unitInterval) : v₂ s ≠ 0 := fun h =>
    one_ne_zero (by simpa [v₂] using congrFun h 0 : (1 : ℂ) = 0)
  have hv1_mem (s : unitInterval) : Projectivization.mk ℂ (v₁ s) (hv1_nz s) ∈ X4 := by
    rw [mem_X4_mk]; refine ⟨⟨by simp [v₁], by simp [v₁]⟩, ?_⟩
    by_cases hs : s.1 = 0
    · right; left; simp [v₁, hs]
    · left; simpa [v₁] using hs
  have hv2_mem (s : unitInterval) : Projectivization.mk ℂ (v₂ s) (hv2_nz s) ∈ X4 := by
    rw [mem_X4_mk]; refine ⟨⟨by simp [v₂], by simp [v₂]; ring⟩, ?_⟩
    by_cases hs : s.1 = 0
    · left; simp [v₂, hs]
    · right; left; simpa [v₂] using hs
  have hv1_cont : Continuous v₁ := by
    refine continuous_pi fun k => ?_
    have hs : Continuous (fun s : unitInterval => s.1) := continuous_subtype_val
    fin_cases k
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp hs
    · exact Complex.continuous_ofReal.comp (continuous_const.sub hs)
    · exact Complex.continuous_ofReal.comp (hs.mul (continuous_const.sub hs))
    · exact continuous_const
  have hv2_cont : Continuous v₂ := by
    refine continuous_pi fun k => ?_
    have hs : Continuous (fun s : unitInterval => s.1) := continuous_subtype_val
    fin_cases k
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (continuous_const.sub hs)
    · exact Complex.continuous_ofReal.comp hs
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (hs.mul (continuous_const.sub hs))
  let γ₁ : C(unitInterval, X4) :=
    ⟨fun s => ⟨Projectivization.mk ℂ (v₁ s) (hv1_nz s), hv1_mem s⟩,
     (hq_cont.comp (hv1_cont.subtype_mk hv1_nz)).subtype_mk hv1_mem⟩
  let γ₂ : C(unitInterval, X4) :=
    ⟨fun s => ⟨Projectivization.mk ℂ (v₂ s) (hv2_nz s), hv2_mem s⟩,
     (hq_cont.comp (hv2_cont.subtype_mk hv2_nz)).subtype_mk hv2_mem⟩
  have hden_s (s : unitInterval) : 0 < 1 + s.1 * (1 - s.1) := by
    have := mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2); linarith
  let g₁ : C(unitInterval, ℝ) :=
    ⟨fun s => s.1 / (1 + s.1 * (1 - s.1)),
     continuous_subtype_val.div
      (continuous_const.add (continuous_subtype_val.mul
        (continuous_const.sub continuous_subtype_val))) fun s => (hden_s s).ne'⟩
  let g₂ : C(unitInterval, ℝ) :=
    ⟨fun s => 2 - (1 - s.1) / (1 + s.1 * (1 - s.1)),
     continuous_const.sub <| (continuous_const.sub continuous_subtype_val).div
      (continuous_const.add (continuous_subtype_val.mul
        (continuous_const.sub continuous_subtype_val))) fun s => (hden_s s).ne'⟩
  refine one_le_rank_one_of_circle ⟨f, hf⟩ γ₁ γ₂ g₁ g₂ ?_ ?_
    (by simp [g₁]) (by simp [g₁]) (by simp [g₂]; norm_num) (by simp [g₂]) ?_ ?_
  · apply Subtype.ext; dsimp only [γ₁, γ₂, ContinuousMap.coe_mk]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨1, by ext k; fin_cases k <;> simp [v₁, v₂]⟩
  · apply Subtype.ext; dsimp only [γ₁, γ₂, ContinuousMap.coe_mk]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨1, by ext k; fin_cases k <;> simp [v₁, v₂]⟩
  · intro s
    change f ⟨Projectivization.mk ℂ (v₁ s) (hv1_nz s), hv1_mem s⟩ = _
    rw [hfeq]
    have h1s : 0 ≤ 1 - s.1 := sub_nonneg.mpr s.2.2
    have hpr : 0 ≤ s.1 * (1 - s.1) := mul_nonneg s.2.1 h1s
    have hθv : θ ⟨v₁ s, hv1_nz s⟩ = g₁ s := by
      change ‖(s.1 : ℂ)‖ / (‖(s.1 : ℂ)‖ + ‖((1 - s.1 : ℝ) : ℂ)‖ +
        ‖((s.1 * (1 - s.1) : ℝ) : ℂ)‖ + ‖(0 : ℂ)‖) = s.1 / (1 + s.1 * (1 - s.1))
      rw [Complex.norm_real, Complex.norm_real, Complex.norm_real, norm_zero,
        Real.norm_of_nonneg s.2.1, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hpr]
      congr 1; ring
    dsimp only [g]; rw [if_pos (by rfl : (v₁ s) 4 = 0), hθv]
  · intro s
    change f ⟨Projectivization.mk ℂ (v₂ s) (hv2_nz s), hv2_mem s⟩ = _
    rw [hfeq]
    have h1s : 0 ≤ 1 - s.1 := sub_nonneg.mpr s.2.2
    have hpr : 0 ≤ s.1 * (1 - s.1) := mul_nonneg s.2.1 h1s
    have hθv : θ ⟨v₂ s, hv2_nz s⟩ = (1 - s.1) / (1 + s.1 * (1 - s.1)) := by
      change ‖((1 - s.1 : ℝ) : ℂ)‖ / (‖((1 - s.1 : ℝ) : ℂ)‖ + ‖(s.1 : ℂ)‖ + ‖(0 : ℂ)‖ +
        ‖((s.1 * (1 - s.1) : ℝ) : ℂ)‖) = (1 - s.1) / (1 + s.1 * (1 - s.1))
      rw [Complex.norm_real, Complex.norm_real, Complex.norm_real, norm_zero,
        Real.norm_of_nonneg s.2.1, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hpr]
      congr 1; ring
    dsimp only [g]; split_ifs with h4
    · have h0 : s.1 * (1 - s.1) = 0 := Complex.ofReal_eq_zero.mp h4
      rcases mul_eq_zero.mp h0 with hs0 | hs1
      · simp only [hθv, g₂, ContinuousMap.coe_mk, hs0, sub_zero, zero_mul, add_zero, div_one]
        congr 1; ring
      · have hs1' : s.1 = 1 := by linarith
        simp only [hθv, g₂, ContinuousMap.coe_mk, hs1', sub_self, zero_div, sub_zero]
        exact (circle_exp_eq_iff _ _).mpr ⟨-1, by push_cast; ring⟩
    · simp [hθv, g₂]

noncomputable def truncSub (a b : ℂ) : ℂ :=
  ((max 0 (‖a‖ - ‖b‖) / ‖a‖ : ℝ) : ℂ) * a

lemma norm_truncSub (a b : ℂ) : ‖truncSub a b‖ = max 0 (‖a‖ - ‖b‖) := by
  by_cases ha : a = 0
  · simp [truncSub, ha]
  · have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hnn : 0 ≤ max 0 (‖a‖ - ‖b‖) / ‖a‖ := by positivity
    rw [truncSub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, div_mul_cancel₀ _ hna.ne']

lemma truncSub_smul (c : ℂ) (a b : ℂ) : truncSub (c * a) (c * b) = c * truncSub a b := by
  by_cases hc : c = 0
  · simp [truncSub, hc]
  · by_cases ha : a = 0
    · simp [truncSub, ha]
    · have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hmax : max 0 (‖c‖ * ‖a‖ - ‖c‖ * ‖b‖) = ‖c‖ * max 0 (‖a‖ - ‖b‖) := by
        rw [← mul_sub, mul_max_of_nonneg _ _ hnc.le, mul_zero]
      simp only [truncSub, norm_mul, hmax, mul_div_mul_left _ _ hnc.ne']
      ring

lemma truncSub_continuous : Continuous (fun p : ℂ × ℂ => truncSub p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨a, b⟩
  by_cases ha : a = 0
  · rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun ⟨a', b'⟩ hd => ?_⟩
    have h0 : truncSub a b = 0 := by simp [truncSub, ha]
    rw [h0, dist_zero_right, norm_truncSub]
    have hda : ‖a'‖ < ε := by
      have h1 : dist a' a < ε := lt_of_le_of_lt (le_max_left (dist a' a) (dist b' b)) hd
      simpa [ha, dist_zero_right] using h1
    have hle : max 0 (‖a'‖ - ‖b'‖) ≤ ‖a'‖ := max_le (norm_nonneg a') (by linarith [norm_nonneg b'])
    linarith
  · have hne : ∀ᶠ p : ℂ × ℂ in nhds (a, b), ‖p.1‖ ≠ 0 :=
      continuous_fst.norm.continuousAt.eventually_ne (norm_ne_zero_iff.mpr ha)
    refine ContinuousAt.mul ?_ continuous_fst.continuousAt
    exact ContinuousAt.comp (g := fun r : ℝ => (r : ℂ))
      (f := fun p : ℂ × ℂ => max 0 (‖p.1‖ - ‖p.2‖) / ‖p.1‖)
      Complex.continuous_ofReal.continuousAt
      (((continuousAt_const.max
        (continuous_fst.norm.continuousAt.sub continuous_snd.norm.continuousAt)).div
        continuous_fst.norm.continuousAt (norm_ne_zero_iff.mpr ha)))

noncomputable def hopfRaw (a b c : ℂ) : ℝ × ℂ :=
  let u := truncSub a b
  (‖u‖ ^ 2 - ‖c‖ ^ 2 - ‖b‖ ^ 2, 2 * u * starRingEnd ℂ c)

lemma hopfRaw_pos {a b c : ℂ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hc0 : c = 0 → a * b = 0) :
    0 < (hopfRaw a b c).1 ^ 2 + ‖(hopfRaw a b c).2‖ ^ 2 := by
  by_contra hle
  have h0 : (hopfRaw a b c).1 ^ 2 + ‖(hopfRaw a b c).2‖ ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle) (by positivity)
  have ht : (hopfRaw a b c).1 = 0 := by nlinarith [sq_nonneg ‖(hopfRaw a b c).2‖]
  have hw : (hopfRaw a b c).2 = 0 := by
    have : ‖(hopfRaw a b c).2‖ ^ 2 = 0 := by nlinarith [sq_nonneg (hopfRaw a b c).1]
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero this)
  by_cases hc : c = 0
  · rcases mul_eq_zero.mp (hc0 hc) with ha | hb
    · simp only [hopfRaw, norm_truncSub, ha, hc, norm_zero, zero_sub] at ht
      have hm : max (0 : ℝ) (-‖b‖) = 0 := max_eq_left (by linarith [norm_nonneg b])
      rw [hm] at ht
      have hb0 : b = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero (by linarith : ‖b‖ ^ 2 = 0))
      simp_all
    · simp only [hopfRaw, norm_truncSub, hb, hc, norm_zero, sub_zero,
        max_eq_right (norm_nonneg a)] at ht
      have ha0 : a = 0 := by simp at ht; exact ht
      simp_all
  · have hcc : starRingEnd ℂ c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
    have hu0 : truncSub a b = 0 := by
      have h1 := (mul_eq_zero.mp hw).resolve_right hcc
      exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
    simp only [hopfRaw, hu0, norm_zero] at ht
    have : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    nlinarith [sq_nonneg ‖b‖]

noncomputable def normSphere2 (p : ℝ × ℂ) : Sphere2 :=
  let R := Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)
  if h : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 then
    ⟨(p.1 / R, p.2 / (R : ℂ)), by
      have hR : R ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      simp only [div_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← add_div, R, Real.sq_sqrt h.le, div_self h.ne']⟩
  else
    ⟨(1, 0), by simp⟩

lemma normSphere2_of_pos {p : ℝ × ℂ} (h : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2) :
    (normSphere2 p).1 =
      (p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2),
       p.2 / (Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) : ℂ)) := by
  simp [normSphere2, h]

lemma normSphere2_scale {p : ℝ × ℂ} {r : ℝ} (hr : 0 < r)
    (hp : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2) :
    normSphere2 (r * p.1, (r : ℂ) * p.2) = normSphere2 p := by
  have hsq : (r * p.1) ^ 2 + ‖(r : ℂ) * p.2‖ ^ 2 = r ^ 2 * (p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; ring
  have hp' : 0 < (r * p.1) ^ 2 + ‖(r : ℂ) * p.2‖ ^ 2 := by rw [hsq]; positivity
  have hrt : Real.sqrt ((r * p.1) ^ 2 + ‖(r : ℂ) * p.2‖ ^ 2) =
      r * Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  apply Subtype.ext
  rw [normSphere2_of_pos hp', normSphere2_of_pos hp, hrt]
  apply Prod.ext
  · exact mul_div_mul_left _ _ hr.ne'
  · rw [Complex.ofReal_mul]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')

lemma normSphere2_continuousAt {p : ℝ × ℂ} (hp : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2) :
    ContinuousAt normSphere2 p := by
  have hR_cont : Continuous (fun q : ℝ × ℂ => q.1 ^ 2 + ‖q.2‖ ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.norm.pow 2)
  have hev : ∀ᶠ q : ℝ × ℂ in nhds p, 0 < q.1 ^ 2 + ‖q.2‖ ^ 2 :=
    hR_cont.continuousAt.eventually (lt_mem_nhds hp)
  have hRne : Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsr : ContinuousAt (fun q : ℝ × ℂ => Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2)) p :=
    Real.continuous_sqrt.continuousAt.comp hR_cont.continuousAt
  have hpair : ContinuousAt (fun q : ℝ × ℂ =>
      (q.1 / Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2),
       q.2 / (Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) : ℂ))) p :=
    (continuous_fst.continuousAt.div hsr hRne).prodMk
      (continuous_snd.continuousAt.div (Complex.continuous_ofReal.continuousAt.comp hsr)
        (Complex.ofReal_ne_zero.mpr hRne))
  have h1 : Filter.Tendsto (fun q => (normSphere2 q).1) (nhds p) (nhds (normSphere2 p).1) := by
    rw [normSphere2_of_pos hp]
    exact hpair.tendsto.congr' (hev.mono fun q hq => (normSphere2_of_pos hq).symm)
  exact tendsto_subtype_rng.mpr h1

noncomputable def arcSphere2 (ρ : ℝ) : Sphere2 :=
  ⟨(Real.cos (Real.pi * ρ), (Real.sin (Real.pi * ρ) : ℂ)), by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]⟩

lemma arcSphere2_continuous : Continuous arcSphere2 :=
  Continuous.subtype_mk
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
      (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))) _

def x4Idx (i : Fin 4) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  match i with
  | 0 => (1, 2, 3, 4)
  | 1 => (2, 1, 3, 4)
  | 2 => (1, 2, 4, 3)
  | 3 => (2, 1, 4, 3)

noncomputable def putPair (kA kC : Fin 5) (a c : ℂ) : Fin 5 → ℂ :=
  fun k => if k = kA then a else if k = kC then c else 0

lemma sphere2_embed_X4 (i : Fin 4) :
    ∃ ι : Sphere2 → X4,
      @Continuous Sphere2 X4 _ (analyticSubspaceTopology X4) ι ∧
      (∀ p : Sphere2, p.1.1 < 1 →
        ∀ h : putPair (x4Idx i).1 (x4Idx i).2.2.1 p.1.2 ((1 - p.1.1 : ℝ) : ℂ) ≠ 0,
          (ι p).1 = Projectivization.mk ℂ _ h) ∧
      (∀ p : Sphere2, -1 < p.1.1 →
        ∀ h : putPair (x4Idx i).1 (x4Idx i).2.2.1 ((1 + p.1.1 : ℝ) : ℂ)
            (starRingEnd ℂ p.1.2) ≠ 0,
          (ι p).1 = Projectivization.mk ℂ _ h) := by
  let : TopologicalSpace (ProjSpace 4) := projAnalyticTopology 4
  let : TopologicalSpace X4 := analyticSubspaceTopology X4
  let kA := (x4Idx i).1
  let kC := (x4Idx i).2.2.1
  have hkAC : kA ≠ kC := by
    fin_cases i <;> exact Fin.ne_of_val_ne (by dsimp [kA, kC, x4Idx]; norm_num)
  have hput_nz {a c : ℂ} (h : a ≠ 0 ∨ c ≠ 0) : putPair kA kC a c ≠ 0 := by
    intro h0; rcases h with ha | hc
    · exact ha (by simpa [putPair] using congrFun h0 kA)
    · exact hc (by simpa [putPair, hkAC.symm] using congrFun h0 kC)
  have hput_mem {a c : ℂ} (h : putPair kA kC a c ≠ 0) :
      Projectivization.mk ℂ (putPair kA kC a c) h ∈ X4 := by
    have hne : a ≠ 0 ∨ c ≠ 0 := by
      by_contra hno; push Not at hno; apply h; ext k; simp [putPair, hno.1, hno.2]
    rw [mem_X4_mk]
    fin_cases i <;> (dsimp only [kA, kC, x4Idx, putPair]; simp; tauto)
  have hput_cont : Continuous (fun q : ℂ × ℂ => putPair kA kC q.1 q.2) := by
    refine continuous_pi fun k => ?_
    dsimp [putPair]; split_ifs
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have h1_nz {p : Sphere2} (hp : p.1.1 < 1) :
      putPair kA kC p.1.2 ((1 - p.1.1 : ℝ) : ℂ) ≠ 0 :=
    hput_nz (Or.inr (Complex.ofReal_ne_zero.mpr (by linarith)))
  have h2_nz {p : Sphere2} (hp : -1 < p.1.1) :
      putPair kA kC ((1 + p.1.1 : ℝ) : ℂ) (starRingEnd ℂ p.1.2) ≠ 0 :=
    hput_nz (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
  have hagree : ∀ (p : Sphere2) (h1 : p.1.1 < 1) (h2 : -1 < p.1.1),
      Projectivization.mk ℂ _ (h1_nz h1) = Projectivization.mk ℂ _ (h2_nz h2) := by
    intro p h1 h2
    have hnw : ‖p.1.2‖ ^ 2 = (1 - p.1.1) * (1 + p.1.1) := by linarith [p.2]
    have hw0 : p.1.2 ≠ 0 := by
      intro h0
      have : (1 - p.1.1) * (1 + p.1.1) > 0 := mul_pos (by linarith) (by linarith)
      rw [h0, norm_zero] at hnw; nlinarith
    have hc_ne : starRingEnd ℂ p.1.2 / ((1 - p.1.1 : ℝ) : ℂ) ≠ 0 :=
      div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hw0)
        (Complex.ofReal_ne_zero.mpr (by linarith))
    have hmul : starRingEnd ℂ p.1.2 * p.1.2 = ((1 - p.1.1 : ℝ) : ℂ) * ((1 + p.1.1 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnw, Complex.ofReal_mul]
    symm; rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (starRingEnd ℂ p.1.2 / ((1 - p.1.1 : ℝ) : ℂ)) hc_ne, ?_⟩
    rw [Units.smul_def]; ext k
    have hd1 : ((1 - p.1.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    by_cases hk1 : k = kA
    · simp only [putPair, hk1, ↓reduceIte, Pi.smul_apply, Units.val_mk0, smul_eq_mul]
      calc starRingEnd ℂ p.1.2 / ((1 - p.1.1 : ℝ) : ℂ) * p.1.2
          = starRingEnd ℂ p.1.2 * p.1.2 / ((1 - p.1.1 : ℝ) : ℂ) := div_mul_eq_mul_div _ _ _
        _ = ((1 - p.1.1 : ℝ) : ℂ) * ((1 + p.1.1 : ℝ) : ℂ) / ((1 - p.1.1 : ℝ) : ℂ) := by rw [hmul]
        _ = ((1 + p.1.1 : ℝ) : ℂ) := mul_div_cancel_left₀ _ hd1
    · by_cases hk2 : k = kC
      · dsimp only [putPair, Pi.smul_apply, Units.val_mk0, smul_eq_mul]
        rw [if_neg hk1, if_pos hk2, if_neg hk1, if_pos hk2]
        exact div_mul_cancel₀ (starRingEnd ℂ p.1.2) hd1
      · simp [putPair, hk1, hk2]
  classical
  let f : Sphere2 → X4 := fun p =>
    if h : p.1.1 < 1 then ⟨Projectivization.mk ℂ _ (h1_nz h), hput_mem (h1_nz h)⟩
    else
      have h2 : -1 < p.1.1 := by linarith
      ⟨Projectivization.mk ℂ _ (h2_nz h2), hput_mem (h2_nz h2)⟩
  have hf1 : ∀ (p : Sphere2) (hp : p.1.1 < 1),
      f p = ⟨Projectivization.mk ℂ _ (h1_nz hp), hput_mem (h1_nz hp)⟩ := fun p hp => dif_pos hp
  have hf2 : ∀ (p : Sphere2) (hp : -1 < p.1.1),
      f p = ⟨Projectivization.mk ℂ _ (h2_nz hp), hput_mem (h2_nz hp)⟩ := fun p hp => by
    dsimp only [f]; split_ifs with h1
    · exact Subtype.ext (hagree p h1 hp)
    · rfl
  let qMap : {w : Fin 5 → ℂ // w ≠ 0} → ProjSpace 4 := fun v => Projectivization.mk ℂ v.1 v.2
  have hq : Continuous qMap := continuous_coinduced_rng
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro p
    by_cases h1 : p.1.1 < 1
    · have hU : IsOpen {q : Sphere2 | q.1.1 < 1} :=
        isOpen_lt (continuous_fst.comp (continuous_subtype_val : Continuous (Subtype.val : Sphere2
          → _)))
          continuous_const
      let g1 : {q : Sphere2 | q.1.1 < 1} → X4 := fun q =>
        ⟨qMap ⟨_, h1_nz q.2⟩, hput_mem (h1_nz q.2)⟩
      have hg1 : Continuous g1 := by
        have hqv : Continuous (fun q : {q : Sphere2 | q.1.1 < 1} => q.1.1) :=
          (continuous_subtype_val : Continuous (Subtype.val : Sphere2 → ℝ × ℂ)).comp
            continuous_subtype_val
        have hpair : Continuous (fun q : {q : Sphere2 | q.1.1 < 1} =>
            (q.1.1.2, ((1 - q.1.1.1 : ℝ) : ℂ))) :=
          (continuous_snd.comp hqv).prodMk
            (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.comp hqv)))
        exact Continuous.subtype_mk
          (hq.comp (Continuous.subtype_mk (hput_cont.comp hpair) fun q => h1_nz q.2))
          fun q => hput_mem (h1_nz q.2)
      have hsub : Continuous (fun q : {q : Sphere2 | q.1.1 < 1} => f q.1) :=
        hg1.congr fun q => (hf1 q.1 q.2).symm
      exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, h1⟩)).mp hsub.continuousAt
    · have h2 : -1 < p.1.1 := by linarith
      have hU : IsOpen {q : Sphere2 | -1 < q.1.1} :=
        isOpen_lt continuous_const
          (continuous_fst.comp (continuous_subtype_val : Continuous (Subtype.val : Sphere2 → _)))
      let g2 : {q : Sphere2 | -1 < q.1.1} → X4 := fun q =>
        ⟨qMap ⟨_, h2_nz q.2⟩, hput_mem (h2_nz q.2)⟩
      have hg2 : Continuous g2 := by
        have hqv : Continuous (fun q : {q : Sphere2 | -1 < q.1.1} => q.1.1) :=
          (continuous_subtype_val : Continuous (Subtype.val : Sphere2 → ℝ × ℂ)).comp
            continuous_subtype_val
        have hpair : Continuous (fun q : {q : Sphere2 | -1 < q.1.1} =>
            (((1 + q.1.1.1 : ℝ) : ℂ), starRingEnd ℂ q.1.1.2)) :=
          (Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.comp hqv))).prodMk
            (Complex.continuous_conj.comp (continuous_snd.comp hqv))
        exact Continuous.subtype_mk
          (hq.comp (Continuous.subtype_mk (hput_cont.comp hpair) fun q => h2_nz q.2))
          fun q => hput_mem (h2_nz q.2)
      have hsub : Continuous (fun q : {q : Sphere2 | -1 < q.1.1} => f q.1) :=
        hg2.congr fun q => (hf2 q.1 q.2).symm
      exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, h2⟩)).mp hsub.continuousAt
  exact ⟨f, hf_cont, fun p hp _ => congrArg Subtype.val (hf1 p hp),
    fun p hp _ => congrArg Subtype.val (hf2 p hp)⟩

lemma sphere2_proj_X4 (i : Fin 4) :
    ∃ pr : X4 → Sphere2,
      @Continuous X4 Sphere2 (analyticSubspaceTopology X4) _ pr ∧
      ∀ (v : Fin 5 → ℂ) (hv : v ≠ 0) (hx : Projectivization.mk ℂ v hv ∈ X4),
        pr ⟨Projectivization.mk ℂ v hv, hx⟩ =
          let (kA, kB, kC, kD) := x4Idx i
          if v kD = 0 then normSphere2 (hopfRaw (v kA) (v kB) (v kC))
          else arcSphere2 (‖v kB‖ / (‖v kA‖ + ‖v kB‖ + ‖v kD‖)) := by
  rcases hidx : x4Idx i with ⟨kA, kB, kC, kD⟩
  have hperm : ∀ v : Fin 5 → ℂ,
      (v 3 * v 4 = 0 ↔ v kC * v kD = 0) ∧
      (v 1 * v 2 = 0 ↔ v kA * v kB = 0) ∧
      ((v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 4 ≠ 0) ↔
        (v kA ≠ 0 ∨ v kB ≠ 0 ∨ v kC ≠ 0 ∨ v kD ≠ 0)) ∧
      (v 3 + v 4 = v kC + v kD) := by
    intro v
    fin_cases i <;> simp only [x4Idx] at hidx <;>
      rcases hidx with ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨Iff.rfl, Iff.rfl, by tauto, rfl⟩
    · exact ⟨Iff.rfl, by rw [mul_comm], by tauto, rfl⟩
    · exact ⟨by rw [mul_comm], Iff.rfl, by tauto, add_comm _ _⟩
    · exact ⟨by rw [mul_comm], by rw [mul_comm], by tauto, add_comm _ _⟩
  let SubV := {w : Fin 5 → ℂ // w ≠ 0}
  classical
  let gA (v : SubV) : Sphere2 := normSphere2 (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC))
  let gB (v : SubV) : Sphere2 := arcSphere2 (‖v.1 kB‖ / (‖v.1 kA‖ + ‖v.1 kB‖ + ‖v.1 kD‖))
  let g (v : SubV) : Sphere2 := if v.1 kD = 0 then gA v else gB v
  have hraw_pos : ∀ v : SubV, Projectivization.mk ℂ v.1 v.2 ∈ X4 → v.1 kD = 0 →
      0 < (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).1 ^ 2 +
          ‖(hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).2‖ ^ 2 := by
    intro v hvX hvD
    rcases (mem_X4_mk v.1 v.2).mp hvX with ⟨⟨_, hq⟩, hne⟩
    obtain ⟨_, h12, hne', h34⟩ := hperm v.1
    have hne3 : v.1 kA ≠ 0 ∨ v.1 kB ≠ 0 ∨ v.1 kC ≠ 0 := by
      have := hne'.mp hne; simp_all
    refine hopfRaw_pos hne3 fun hvC => h12.mp ?_
    rw [← hq, h34, hvC, hvD, add_zero, mul_zero]
  have hsc : ∀ (c : ℂˣ) (v : SubV),
      g ⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ = g v := by
    intro c v
    have hcD : (c : ℂ) * v.1 kD = 0 ↔ v.1 kD = 0 := mul_eq_zero_iff_left c.ne_zero
    dsimp only [g]; simp only [Pi.smul_apply, smul_eq_mul, hcD]
    split_ifs with hvD
    · dsimp only [gA]
      have hr : 0 < ‖(c : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr c.ne_zero)
      have hraw : hopfRaw ((c : ℂ) * v.1 kA) ((c : ℂ) * v.1 kB) ((c : ℂ) * v.1 kC) =
          (‖(c : ℂ)‖ ^ 2 * (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).1,
           ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) * (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).2) := by
        apply Prod.ext
        · simp only [hopfRaw, truncSub_smul, norm_mul]; ring
        · simp only [hopfRaw, truncSub_smul, map_mul]
          have hcc : (c : ℂ) * starRingEnd ℂ (c : ℂ) = ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc 2 * ((c : ℂ) * truncSub (v.1 kA) (v.1 kB)) *
                (starRingEnd ℂ (c : ℂ) * starRingEnd ℂ (v.1 kC))
              = ((c : ℂ) * starRingEnd ℂ (c : ℂ)) *
                (2 * truncSub (v.1 kA) (v.1 kB) * starRingEnd ℂ (v.1 kC)) := by ring
            _ = ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) *
                (2 * truncSub (v.1 kA) (v.1 kB) * starRingEnd ℂ (v.1 kC)) := by rw [hcc]
      change normSphere2 (hopfRaw ((c : ℂ) * v.1 kA) ((c : ℂ) * v.1 kB) ((c : ℂ) * v.1 kC)) = _
      rw [hraw]
      by_cases hp : 0 < (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).1 ^ 2 +
          ‖(hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).2‖ ^ 2
      · exact normSphere2_scale hr hp
      · have h0 : (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).1 ^ 2 +
            ‖(hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).2‖ ^ 2 = 0 :=
          le_antisymm (not_lt.mp hp) (by positivity)
        have h0' : ¬ 0 < (‖(c : ℂ)‖ ^ 2 * (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).1) ^ 2 +
            ‖((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) * (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).2‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
          have : (‖(c : ℂ)‖ ^ 2 * (hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).1) ^ 2 +
              (‖(c : ℂ)‖ ^ 2 * ‖(hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).2‖) ^ 2 =
              (‖(c : ℂ)‖ ^ 2) ^ 2 * ((hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).1 ^ 2 +
                ‖(hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)).2‖ ^ 2) := by ring
          rw [this, h0, mul_zero]; exact lt_irrefl 0
        have hnp : ∀ q : ℝ × ℂ, ¬ 0 < q.1 ^ 2 + ‖q.2‖ ^ 2 →
            normSphere2 q = ⟨(1, 0), by norm_num⟩ := fun q hq => dif_neg hq
        rw [hnp _ h0', hnp _ hp]
    · dsimp only [gB]; congr 1
      simp only [Pi.smul_apply, norm_smul]
      have : ‖(c : ℂ)‖ * ‖v.1 kA‖ + ‖(c : ℂ)‖ * ‖v.1 kB‖ + ‖(c : ℂ)‖ * ‖v.1 kD‖ =
          ‖(c : ℂ)‖ * (‖v.1 kA‖ + ‖v.1 kB‖ + ‖v.1 kD‖) := by ring
      rw [this, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr c.ne_zero)]
  have hraw_cont : Continuous (fun v : SubV => hopfRaw (v.1 kA) (v.1 kB) (v.1 kC)) := by
    have hc (k : Fin 5) : Continuous (fun v : SubV => v.1 k) :=
      (continuous_apply k).comp continuous_subtype_val
    have hu : Continuous (fun v : SubV => truncSub (v.1 kA) (v.1 kB)) :=
      truncSub_continuous.comp ((hc kA).prodMk (hc kB))
    exact (((hu.norm.pow 2).sub ((hc kC).norm.pow 2)).sub ((hc kB).norm.pow 2)).prodMk
      ((continuous_const.mul hu).mul (Complex.continuous_conj.comp (hc kC)))
  have hg_cont : ContinuousOn g {v : SubV | Projectivization.mk ℂ v.1 v.2 ∈ X4} := by
    have hc (k : Fin 5) : Continuous (fun v : SubV => ‖v.1 k‖) :=
      ((continuous_apply k).comp continuous_subtype_val).norm
    refine continuousOn_of_closed_cover (A := {v : SubV | v.1 kD = 0})
      (B := {v : SubV | v.1 kC = 0}) (fA := gA) (fB := gB)
      (fun v hv => (mul_eq_zero.mp
        ((hperm v.1).1.mp ((mem_X4_mk v.1 v.2).mp hv).1.1)).symm)
      (isClosed_eq ((continuous_apply kD).comp continuous_subtype_val) continuous_const)
      (isClosed_eq ((continuous_apply kC).comp continuous_subtype_val) continuous_const)
      (fun v ⟨hvX, hvD⟩ => (ContinuousAt.comp (g := normSphere2)
        (f := fun v : SubV => hopfRaw (v.1 kA) (v.1 kB) (v.1 kC))
        (normSphere2_continuousAt (hraw_pos v hvX hvD))
        hraw_cont.continuousAt).continuousWithinAt)
      (arcSphere2_continuous.comp_continuousOn <| (hc kB).continuousOn.div
        (((hc kA).add (hc kB)).add (hc kD)).continuousOn fun v ⟨hvX, hvC⟩ => by
          show ‖v.1 kA‖ + ‖v.1 kB‖ + ‖v.1 kD‖ ≠ 0
          have hne := (hperm v.1).2.2.1.mp ((mem_X4_mk v.1 v.2).mp hvX).2
          have ha0 := norm_nonneg (v.1 kA)
          have hb0 := norm_nonneg (v.1 kB)
          have hd0 := norm_nonneg (v.1 kD)
          rcases hne with h | h | h | h
          · linarith [norm_pos_iff.mpr h]
          · linarith [norm_pos_iff.mpr h]
          · exact (h hvC).elim
          · linarith [norm_pos_iff.mpr h])
      (fun v ⟨_, hvD⟩ => if_pos hvD) ?_
    rintro v ⟨hvX, hvC⟩
    have hvC0 : v.1 kC = 0 := hvC
    dsimp only [g]; split_ifs with hvD
    · rcases (mem_X4_mk v.1 v.2).mp hvX with ⟨⟨_, hq⟩, hne⟩
      obtain ⟨_, h12, hne', h34⟩ := hperm v.1
      have hAB : v.1 kA * v.1 kB = 0 :=
        h12.mp (by rw [← hq, h34, hvC0, hvD, add_zero, mul_zero])
      rcases mul_eq_zero.mp hAB with hvA | hvB
      · have hvB : v.1 kB ≠ 0 := by have := hne'.mp hne; simp_all
        have hnb : 0 < ‖v.1 kB‖ := norm_pos_iff.mpr hvB
        have hm0 : max (0 : ℝ) (-‖v.1 kB‖) = 0 := max_eq_left (by linarith)
        have hraw : hopfRaw (v.1 kA) (v.1 kB) (v.1 kC) = (-(‖v.1 kB‖ ^ 2), 0) := by
          apply Prod.ext <;> simp [hopfRaw, truncSub, hvA, hvC0]
        apply Subtype.ext; dsimp only [gA, gB]; rw [hraw]
        simp only [hvA, hvD, norm_zero, zero_add, add_zero, div_self hnb.ne',
          arcSphere2, mul_one, Real.cos_pi, Real.sin_pi, Complex.ofReal_zero]
        rw [normSphere2_of_pos (by dsimp; rw [neg_sq, norm_zero]; positivity)]
        simp [Real.sqrt_sq (sq_nonneg ‖v.1 kB‖), hvB]
      · have hvA : v.1 kA ≠ 0 := by have := hne'.mp hne; simp_all
        have hna : 0 < ‖v.1 kA‖ := norm_pos_iff.mpr hvA
        have hraw : hopfRaw (v.1 kA) (v.1 kB) (v.1 kC) = (‖v.1 kA‖ ^ 2, 0) := by
          apply Prod.ext <;> simp [hopfRaw, norm_truncSub, hvB, hvC0]
        apply Subtype.ext; dsimp only [gA, gB]; rw [hraw]
        simp only [hvB, hvD, norm_zero, add_zero, zero_div, arcSphere2, mul_zero,
          Real.cos_zero, Real.sin_zero, Complex.ofReal_zero]
        rw [normSphere2_of_pos (by dsimp; rw [norm_zero]; positivity)]
        simp [Real.sqrt_sq (sq_nonneg ‖v.1 kA‖), hvA]
    · rfl
  obtain ⟨pr, hpr, hpreq⟩ := proj_lift_continuous g hsc hg_cont
  refine ⟨pr, hpr, fun v hv hx => ?_⟩
  rw [hpreq v hv hx]

lemma hopf_normSphere2_eq (a c : ℂ) (hne : a ≠ 0 ∨ c ≠ 0) :
    (normSphere2 (hopfRaw a 0 c)).1 =
      ((‖a‖ ^ 2 - ‖c‖ ^ 2) / (‖a‖ ^ 2 + ‖c‖ ^ 2),
       (2 * a * starRingEnd ℂ c) / ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ)) := by
  have hu : truncSub a 0 = a := by
    by_cases ha : a = 0
    · simp [truncSub, ha]
    · simp [truncSub, div_self (norm_ne_zero_iff.mpr ha)]
  have hraw : hopfRaw a 0 c = (‖a‖ ^ 2 - ‖c‖ ^ 2, 2 * a * starRingEnd ℂ c) := by
    simp [hopfRaw, hu]
  have hsum_pos : 0 < ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
    rcases hne with h | h
    · linarith [sq_pos_of_pos (norm_pos_iff.mpr h), sq_nonneg ‖c‖]
    · linarith [sq_nonneg ‖a‖, sq_pos_of_pos (norm_pos_iff.mpr h)]
  have hsq : (‖a‖ ^ 2 - ‖c‖ ^ 2) ^ 2 + ‖2 * a * starRingEnd ℂ c‖ ^ 2 =
      (‖a‖ ^ 2 + ‖c‖ ^ 2) ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_conj]; ring
  rw [hraw, normSphere2_of_pos (by dsimp; rw [hsq]; positivity)]
  dsimp only
  rw [hsq, Real.sqrt_sq hsum_pos.le]

lemma sphere2_homotopic_const_of_im_zero (f : C(Sphere2, Sphere2))
    (him0 : ∀ q : Sphere2, (f q).1.2.im = 0) :
    ∃ pt : Sphere2, f.Homotopic (ContinuousMap.const Sphere2 pt) := by
  let iPt : Sphere2 := ⟨(0, Complex.I), by simp⟩
  refine ⟨iPt, ⟨{
    toFun := fun p =>
      let s : ℝ := p.1.1
      let y : Sphere2 := f p.2
      normSphere2 ((1 - s) * y.1.1, ((1 - s : ℝ) : ℂ) * y.1.2 + (s : ℂ) * Complex.I)
    continuous_toFun := by
      have hpos : ∀ p : unitInterval × Sphere2,
          let s : ℝ := p.1.1
          let y : Sphere2 := f p.2
          0 < ((1 - s) * y.1.1) ^ 2 +
            ‖((1 - s : ℝ) : ℂ) * y.1.2 + (s : ℂ) * Complex.I‖ ^ 2 := by
        intro p
        set s : ℝ := p.1.1
        by_cases hs : s = 0
        · simp only [hs, sub_zero, one_mul, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
            add_zero, (f p.2).2]
          exact zero_lt_one
        · have hs_pos : 0 < s := lt_of_le_of_ne p.1.2.1 (Ne.symm hs)
          have him : (((1 - s : ℝ) : ℂ) * (f p.2).1.2 + (s : ℂ) * Complex.I).im = s := by
            simp [Complex.add_im, Complex.mul_im, him0 p.2]
          have hle : s ≤ ‖((1 - s : ℝ) : ℂ) * (f p.2).1.2 + (s : ℂ) * Complex.I‖ := by
            have := Complex.im_le_norm
              (((1 - s : ℝ) : ℂ) * (f p.2).1.2 + (s : ℂ) * Complex.I)
            rwa [him] at this
          have : 0 < s ^ 2 := sq_pos_of_pos hs_pos
          nlinarith [sq_nonneg ((1 - s) * (f p.2).1.1)]
      have hrawC : Continuous (fun p : unitInterval × Sphere2 =>
          ((1 - p.1.1) * (f p.2).1.1,
           ((1 - p.1.1 : ℝ) : ℂ) * (f p.2).1.2 + (p.1.1 : ℂ) * Complex.I)) := by
        have hs : Continuous (fun p : unitInterval × Sphere2 => p.1.1) :=
          continuous_subtype_val.comp continuous_fst
        have hy : Continuous (fun p : unitInterval × Sphere2 => (f p.2).1) :=
          continuous_subtype_val.comp (f.continuous.comp continuous_snd)
        exact ((continuous_const.sub hs).mul (continuous_fst.comp hy)).prodMk
          (((Complex.continuous_ofReal.comp (continuous_const.sub hs)).mul
            (continuous_snd.comp hy)).add
            ((Complex.continuous_ofReal.comp hs).mul continuous_const))
      rw [continuous_iff_continuousAt]; intro p
      exact (normSphere2_continuousAt (hpos p)).comp hrawC.continuousAt
    map_zero_left := fun q => by
      apply Subtype.ext
      change (normSphere2 ((1 - 0) * (f q).1.1,
        ((1 - 0 : ℝ) : ℂ) * (f q).1.2 + (0 : ℂ) * Complex.I)).1 = (f q).1
      simp only [sub_zero, one_mul, Complex.ofReal_one, zero_mul, add_zero]
      rw [normSphere2_of_pos (by rw [(f q).2]; exact zero_lt_one)]
      simp [(f q).2]
    map_one_left := fun q => by
      apply Subtype.ext
      change (normSphere2 ((1 - 1) * (f q).1.1,
        ((1 - 1 : ℝ) : ℂ) * (f q).1.2 + (1 : ℂ) * Complex.I)).1 = (0, Complex.I)
      simp only [sub_self, zero_mul, Complex.ofReal_zero, zero_add, one_mul]
      rw [normSphere2_of_pos (by simp)]
      simp }⟩⟩

lemma x4_proj_passive_im_zero (i j : Fin 4) {kA kB kC kD : Fin 5}
    (hidx : x4Idx i = (kA, kB, kC, kD)) (hCD : (x4Idx j).2.2.1 = kD)
    (a d : ℂ) (hne : a ≠ 0 ∨ d ≠ 0) :
    (if putPair (x4Idx j).1 kD a d kD = 0 then
      normSphere2 (hopfRaw (putPair (x4Idx j).1 kD a d kA)
        (putPair (x4Idx j).1 kD a d kB) (putPair (x4Idx j).1 kD a d kC))
    else arcSphere2 (‖putPair (x4Idx j).1 kD a d kB‖ /
      (‖putPair (x4Idx j).1 kD a d kA‖ + ‖putPair (x4Idx j).1 kD a d kB‖ +
        ‖putPair (x4Idx j).1 kD a d kD‖))).1.2.im = 0 := by
  have hAB : (x4Idx j).1 = kA ∨ (x4Idx j).1 = kB := by
    fin_cases i <;> fin_cases j <;> simp only [x4Idx] at hidx hCD ⊢ <;>
      rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ <;> simp_all
  have hkd_ne : kD ≠ (x4Idx j).1 := by
    fin_cases j <;> simp only [x4Idx] at hCD ⊢ <;> rw [← hCD] <;>
      exact Fin.ne_of_val_ne (by norm_num)
  have hvd : putPair (x4Idx j).1 kD a d kD = d := by simp [putPair, hkd_ne]
  rw [hvd]
  by_cases hd0 : d = 0
  · rw [if_pos hd0, hd0]
    have ha : a ≠ 0 := hne.resolve_right (not_not.mpr hd0)
    have hdist : kA ≠ kB ∧ kC ≠ kA ∧ kC ≠ kB ∧ kC ≠ kD ∧ kB ≠ kD ∧ kA ≠ kD := by
      fin_cases i <;> simp only [x4Idx] at hidx <;>
        rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Fin.ne_of_val_ne (by norm_num)
    have h1 : kC ≠ (x4Idx j).1 := by
      rcases hAB with h | h <;> rw [h]
      · exact hdist.2.1
      · exact hdist.2.2.1
    have hkC : putPair (x4Idx j).1 kD a 0 kC = 0 := by simp [putPair, h1, hdist.2.2.2.1]
    rw [hkC]
    rcases hAB with hA | hB
    · rw [hA]
      have hpA : putPair kA kD a 0 kA = a := by simp [putPair]
      have hpB : putPair kA kD a 0 kB = 0 := by simp [putPair, hdist.1.symm, hdist.2.2.2.2.1]
      rw [hpA, hpB]
      have hraw : hopfRaw a 0 0 = (‖a‖ ^ 2, 0) := by simp [hopfRaw, norm_truncSub]
      rw [hraw, normSphere2_of_pos (by dsimp; rw [norm_zero]; positivity)]
      simp
    · rw [hB]
      have hpA : putPair kB kD a 0 kA = 0 := by simp [putPair, hdist.1, hdist.2.2.2.2.2]
      have hpB : putPair kB kD a 0 kB = a := by simp [putPair]
      rw [hpA, hpB]
      have hraw : hopfRaw 0 a 0 = (-(‖a‖ ^ 2), 0) := by simp [hopfRaw, truncSub]
      rw [hraw, normSphere2_of_pos (by dsimp; rw [neg_sq, norm_zero]; positivity)]
      simp
  · rw [if_neg hd0]
    exact Complex.ofReal_im _

lemma X4_rank_two :
    (4 : Cardinal) ≤ @singularCohomologyRank X4 (analyticSubspaceTopology X4) 2 := by
  let : TopologicalSpace X4 := analyticSubspaceTopology X4
  choose ιf hιc hι1 hι2 using sphere2_embed_X4
  let ι : Fin 4 → C(Sphere2, X4) := fun i => ⟨ιf i, hιc i⟩
  choose pr hpr hpreq using sphere2_proj_X4
  let prC : Fin 4 → C(X4, Sphere2) := fun i => ⟨pr i, hpr i⟩
  refine natCast_le_rank_two_of_sphere2 ι prC ?_ ?_
  · intro i; ext q
    rcases hidx : x4Idx i with ⟨kA, kB, kC, kD⟩
    have hdist : kA ≠ kC ∧ kB ≠ kA ∧ kB ≠ kC ∧ kD ≠ kA ∧ kD ≠ kC := by
      fin_cases i <;> simp only [x4Idx] at hidx <;>
        rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ <;>
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Fin.ne_of_val_ne (by norm_num)
    have hcalc : ∀ (a c : ℂ), (hne : a ≠ 0 ∨ c ≠ 0) →
        (h : putPair kA kC a c ≠ 0) → (ι i q).1 = Projectivization.mk ℂ (putPair kA kC a c) h →
        (pr i (ι i q)).1 =
          ((‖a‖ ^ 2 - ‖c‖ ^ 2) / (‖a‖ ^ 2 + ‖c‖ ^ 2),
           (2 * a * starRingEnd ℂ c) / ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ)) := by
      intro a c hne h hmk
      have hx : Projectivization.mk ℂ (putPair kA kC a c) h ∈ X4 := hmk ▸ (ι i q).2
      have heq : ι i q = (⟨Projectivization.mk ℂ (putPair kA kC a c) h, hx⟩ : X4) := Subtype.ext hmk
      rw [heq, hpreq i _ h hx, hidx]
      simp only [putPair, hdist.2.2.2.1, hdist.2.2.2.2, hdist.2.1, hdist.2.2.1, hdist.1.symm,
        ↓reduceIte]
      exact hopf_normSphere2_eq a c hne
    by_cases h1 : q.1.1 < 1
    · have hc0 : 0 < 1 - q.1.1 := by linarith
      have hcne : ((1 - q.1.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
      have hnz : putPair kA kC q.1.2 ((1 - q.1.1 : ℝ) : ℂ) ≠ 0 := fun h0 =>
        hcne (by simpa [putPair, hdist.1.symm] using congrFun h0 kC)
      have hmk : (ι i q).1 =
        Projectivization.mk ℂ (putPair kA kC q.1.2 ((1 - q.1.1 : ℝ) : ℂ)) hnz := by
        simpa [ι, hidx] using hι1 i q h1 (by simpa [hidx] using hnz)
      apply Subtype.ext
      change (pr i (ι i q)).1 = q.1
      rw [hcalc _ _ (Or.inr hcne) hnz hmk]
      have hnw : ‖q.1.2‖ ^ 2 = 1 - q.1.1 ^ 2 := by linarith [q.2]
      have hnc : ‖((1 - q.1.1 : ℝ) : ℂ)‖ = 1 - q.1.1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]
      have hden : ‖q.1.2‖ ^ 2 + (1 - q.1.1) ^ 2 = 2 * (1 - q.1.1) := by rw [hnw]; ring
      have hnum : ‖q.1.2‖ ^ 2 - (1 - q.1.1) ^ 2 = q.1.1 * (2 * (1 - q.1.1)) := by rw [hnw]; ring
      apply Prod.ext
      · rw [hnc, hden, hnum, mul_div_cancel_right₀ _ (by positivity)]
      · rw [hnc, hden, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
        have hd : (2 : ℂ) * ((1 - q.1.1 : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hcne
        rw [show 2 * q.1.2 * ((1 - q.1.1 : ℝ) : ℂ) = q.1.2 * (2 * ((1 - q.1.1 : ℝ) : ℂ)) by ring,
          mul_div_cancel_right₀ _ hd]
    · have h2 : -1 < q.1.1 := by linarith
      have ha0 : 0 < 1 + q.1.1 := by linarith
      have hane : ((1 + q.1.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
      have hnz : putPair kA kC ((1 + q.1.1 : ℝ) : ℂ) (starRingEnd ℂ q.1.2) ≠ 0 := fun h0 =>
        hane (by simpa [putPair] using congrFun h0 kA)
      have hmk : (ι i q).1 = Projectivization.mk ℂ _ hnz := by
        simpa [ι, hidx] using hι2 i q h2 (by simpa [hidx] using hnz)
      apply Subtype.ext
      change (pr i (ι i q)).1 = q.1
      rw [hcalc _ _ (Or.inl hane) hnz hmk]
      have hnw : ‖q.1.2‖ ^ 2 = 1 - q.1.1 ^ 2 := by linarith [q.2]
      have hna : ‖((1 + q.1.1 : ℝ) : ℂ)‖ = 1 + q.1.1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
      have hden : (1 + q.1.1) ^ 2 + ‖q.1.2‖ ^ 2 = 2 * (1 + q.1.1) := by rw [hnw]; ring
      have hnum : (1 + q.1.1) ^ 2 - ‖q.1.2‖ ^ 2 = q.1.1 * (2 * (1 + q.1.1)) := by rw [hnw]; ring
      apply Prod.ext
      · rw [hna, Complex.norm_conj, hden, hnum, mul_div_cancel_right₀ _ (by positivity)]
      · rw [hna, Complex.norm_conj, RingHomCompTriple.comp_apply, RingHom.id_apply, hden,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        have hd : (2 : ℂ) * ((1 + q.1.1 : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hane
        rw [mul_div_cancel_left₀ _ hd]
  · intro i j hij
    -- Either sibling (`(x4Idx j).2.2.1 = (x4Idx i).2.2.1`, constant `(-1, 0)`) or passive
    -- (`(x4Idx j).2.2.1 = (x4Idx i).2.2.2`, factors through `arcSphere2`)
    have hcases :
        ((x4Idx j).1 = (x4Idx i).2.1 ∧ (x4Idx j).2.2.1 = (x4Idx i).2.2.1) ∨
        ((x4Idx j).2.2.1 = (x4Idx i).2.2.2) := by
      fin_cases i <;> fin_cases j <;> simp_all [x4Idx]
    have hval_of : ∀ (q : Sphere2), ∃ (a c : ℂ), (a ≠ 0 ∨ c ≠ 0) ∧
        ∃ h : putPair (x4Idx j).1 (x4Idx j).2.2.1 a c ≠ 0,
          (ι j q).1 = Projectivization.mk ℂ _ h := by
      intro q
      have hkAC : (x4Idx j).1 ≠ (x4Idx j).2.2.1 := by
        fin_cases j <;> exact Fin.ne_of_val_ne (by dsimp [x4Idx]; norm_num)
      by_cases h1 : q.1.1 < 1
      · have hcne : ((1 - q.1.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hnz : putPair (x4Idx j).1 (x4Idx j).2.2.1 q.1.2 ((1 - q.1.1 : ℝ) : ℂ) ≠ 0 :=
          fun h0 => hcne (by simpa [putPair, hkAC.symm] using congrFun h0 (x4Idx j).2.2.1)
        exact ⟨_, _, Or.inr hcne, hnz, hι1 j q h1 hnz⟩
      · have h2 : -1 < q.1.1 := by linarith
        have hane : ((1 + q.1.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hnz : putPair (x4Idx j).1 (x4Idx j).2.2.1 ((1 + q.1.1 : ℝ) : ℂ)
            (starRingEnd ℂ q.1.2) ≠ 0 :=
          fun h0 => hane (by simpa [putPair] using congrFun h0 (x4Idx j).1)
        exact ⟨_, _, Or.inl hane, hnz, hι2 j q h2 hnz⟩
    rcases hcases with ⟨hBA, hCC⟩ | hCD
    · let south : Sphere2 := ⟨(-1, 0), by simp⟩
      refine ⟨south, ?_⟩
      have heq : (prC i).comp (ι j) = ContinuousMap.const Sphere2 south := by
        ext q
        obtain ⟨b, c, hne, hnz, hmk⟩ := hval_of q
        have hx : Projectivization.mk ℂ _ hnz ∈ X4 := hmk ▸ (ι j q).2
        have hιeq : ι j q = (⟨Projectivization.mk ℂ _ hnz, hx⟩ : X4) := Subtype.ext hmk
        apply Subtype.ext; change (pr i (ι j q)).1 = (-1, 0)
        rw [hιeq, hpreq i _ hnz hx]
        rcases hidx : x4Idx i with ⟨kA, kB, kC, kD⟩
        simp only [hidx] at hBA hCC ⊢
        have hdist : kA ≠ kB ∧ kA ≠ kC ∧ kD ≠ kB ∧ kD ≠ kC ∧ kB ≠ kC := by
          fin_cases i <;> simp only [x4Idx] at hidx <;>
            rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ <;>
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Fin.ne_of_val_ne (by norm_num)
        simp only [putPair, hBA, hCC, hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1,
          hdist.2.2.2.2.symm, ↓reduceIte]
        have hraw : hopfRaw 0 b c = (-(‖c‖ ^ 2 + ‖b‖ ^ 2), 0) := by
          apply Prod.ext
          · simp [hopfRaw, truncSub]; ring
          · simp [hopfRaw, truncSub]
        have hpos : 0 < ‖c‖ ^ 2 + ‖b‖ ^ 2 := by
          rcases hne with hb | hc
          · linarith [sq_pos_of_pos (norm_pos_iff.mpr hb), sq_nonneg ‖c‖]
          · linarith [sq_nonneg ‖b‖, sq_pos_of_pos (norm_pos_iff.mpr hc)]
        have hpos2 : 0 < (-(‖c‖ ^ 2 + ‖b‖ ^ 2)) ^ 2 + ‖(0 : ℂ)‖ ^ 2 := by
          rw [neg_sq, norm_zero, zero_pow two_ne_zero, add_zero]; exact sq_pos_of_pos hpos
        rw [hraw, normSphere2_of_pos hpos2]
        apply Prod.ext
        · dsimp only
          rw [neg_sq, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos.le,
            neg_div, div_self hpos.ne']
        · simp
      rw [heq]
    · refine sphere2_homotopic_const_of_im_zero ((prC i).comp (ι j)) fun q => ?_
      obtain ⟨a, d, hne, hnz, hmk⟩ := hval_of q
      have hx : Projectivization.mk ℂ _ hnz ∈ X4 := hmk ▸ (ι j q).2
      have hιeq : ι j q = (⟨Projectivization.mk ℂ _ hnz, hx⟩ : X4) := Subtype.ext hmk
      change (pr i (ι j q)).1.2.im = 0
      rw [hιeq, hpreq i _ hnz hx]
      rcases hidx : x4Idx i with ⟨kA, kB, kC, kD⟩
      simp only [hidx] at hCD ⊢
      rw [hCD]
      exact x4_proj_passive_im_zero i j hidx hCD a d hne

theorem not_totalCohomologyRankEqCells : ¬ TotalCohomologyRankEqCells := by
  intro h
  have heq := h 4 X4 isSingularNoncompact_X4 X4Paving
  have hcells : (X4Paving.totalCells : Cardinal) = 4 := by
    have hc4 : X4Paving.totalCells = 4 := rfl
    rw [hc4]; norm_num
  let b : ℕ → Cardinal := fun k => @singularCohomologyRank X4 (analyticSubspaceTopology X4) k
  have hsum_le : b 0 + b 1 + b 2 ≤ Cardinal.sum b := by
    let f : ((b 0).out ⊕ (b 1).out) ⊕ (b 2).out → Σ k : ℕ, (b k).out := fun x =>
      match x with
      | Sum.inl (Sum.inl a) => ⟨0, a⟩
      | Sum.inl (Sum.inr a) => ⟨1, a⟩
      | Sum.inr a => ⟨2, a⟩
    have hf : Function.Injective f := by
      rintro ((a | a) | a) ((c | c) | c) h <;> simp [f] at h <;> simp [h]
    have hmk := Cardinal.mk_le_of_injective hf
    simpa [Cardinal.add_def, Cardinal.mk_sigma, Cardinal.mk_out] using hmk
  have h6 : (6 : Cardinal) ≤ b 0 + b 1 + b 2 := by
    have h6eq : (6 : Cardinal) = 1 + 1 + 4 := by norm_num
    rw [h6eq]
    exact add_le_add (add_le_add X4_rank_zero X4_rank_one) X4_rank_two
  have hle : (6 : Cardinal) ≤ 4 := by
    calc (6 : Cardinal) ≤ b 0 + b 1 + b 2 := h6
      _ ≤ Cardinal.sum b := hsum_le
      _ = (X4Paving.totalCells : Cardinal) := heq
      _ = 4 := hcells
  exact (by norm_num : ¬ ((6 : Cardinal) ≤ 4)) hle

/-! ### Section 4: Surfaces `Z_A, Z_B ⊆ ℙ¹¹(ℂ)` refuting `CohomologyRanksDetermined` -/

def dP7Eqs (w p : Fin 4 → ℂ) : Prop :=
  p 1 ^ 2 = p 0 * w 0 ∧
  p 2 ^ 2 = p 0 * w 3 ∧
  p 3 ^ 2 = w 0 * w 3 ∧
  p 0 * p 3 = p 1 * p 2 ∧
  p 1 * p 3 = p 0 * w 1 ∧
  p 2 * p 3 = p 0 * w 2 ∧
  w 0 * p 3 = p 1 * w 1 ∧
  w 3 * p 3 = p 2 * w 2 ∧
  w 0 * w 2 = w 1 * p 3 ∧
  w 1 * w 3 = w 2 * p 3 ∧
  p 1 * w 2 = p 3 ^ 2 ∧
  p 2 * w 1 = p 3 ^ 2 ∧
  p 1 * w 3 = p 2 * p 3 ∧
  p 2 * w 0 = p 1 * p 3

noncomputable def dP7Polys (wIdx pIdx : Fin 4 → Fin 12) : Fin 14 → MvPolynomial (Fin 12) ℂ :=
  let w (r : Fin 4) : MvPolynomial (Fin 12) ℂ := MvPolynomial.X (wIdx r)
  let p (r : Fin 4) : MvPolynomial (Fin 12) ℂ := MvPolynomial.X (pIdx r)
  ![p 1 * p 1 - p 0 * w 0,
    p 2 * p 2 - p 0 * w 3,
    p 3 * p 3 - w 0 * w 3,
    p 0 * p 3 - p 1 * p 2,
    p 1 * p 3 - p 0 * w 1,
    p 2 * p 3 - p 0 * w 2,
    w 0 * p 3 - p 1 * w 1,
    w 3 * p 3 - p 2 * w 2,
    w 0 * w 2 - w 1 * p 3,
    w 1 * w 3 - w 2 * p 3,
    p 1 * w 2 - p 3 * p 3,
    p 2 * w 1 - p 3 * p 3,
    p 1 * w 3 - p 2 * p 3,
    p 2 * w 0 - p 1 * p 3]

lemma dP7Polys_homog (wIdx pIdx : Fin 4 → Fin 12) (r : Fin 14) :
    (dP7Polys wIdx pIdx r).IsHomogeneous 2 := by
  have hsub (a b c d : Fin 12) :
      (MvPolynomial.X a * MvPolynomial.X b -
        MvPolynomial.X c * MvPolynomial.X d : MvPolynomial (Fin 12) ℂ).IsHomogeneous 2 := by
    rw [sub_eq_add_neg]
    exact ((isHomogeneous_X ℂ a).mul (isHomogeneous_X ℂ b)).add
      ((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).neg
  fin_cases r <;> exact hsub _ _ _ _

lemma eval_dP7Polys_iff (wIdx pIdx : Fin 4 → Fin 12) (v : Fin 12 → ℂ) :
    (∀ r : Fin 14, eval v (dP7Polys wIdx pIdx r) = 0) ↔
      dP7Eqs (fun i => v (wIdx i)) (fun i => v (pIdx i)) := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, dP7Polys, dP7Eqs,
    Matrix.cons_val_zero, Matrix.cons_val_succ, map_sub, map_mul, eval_X, sub_eq_zero, sq]

def wIdx12 : Fin 4 → Fin 12 := ![0, 1, 2, 3]
def pIdx12 : Fin 4 → Fin 12 := ![4, 5, 6, 7]
def qIdx12 : Fin 4 → Fin 12 := ![8, 9, 10, 11]

def ZCompSet (b : Bool) : Set (ProjSpace 11) :=
  let aIdx := if b then pIdx12 else qIdx12
  let zIdx := if b then qIdx12 else pIdx12
  HomogZeroLocus (Set.range (dP7Polys wIdx12 aIdx) ∪ Set.range (fun i => MvPolynomial.X (zIdx i)))

lemma isProjZariskiClosed_ZCompSet (b : Bool) : IsProjZariskiClosed (ZCompSet b) := by
  refine ⟨_, ?_, rfl⟩
  rintro f (⟨r, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨2, dP7Polys_homog _ _ r⟩
  · exact ⟨1, isHomogeneous_X ℂ _⟩

lemma mem_ZCompSet_mk (b : Bool) (v : Fin 12 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ ZCompSet b ↔
      dP7Eqs (fun i => v (wIdx12 i)) (fun i => v ((if b then pIdx12 else qIdx12) i)) ∧
      ∀ i : Fin 4, v ((if b then qIdx12 else pIdx12) i) = 0 := by
  have hhom : ∀ f ∈ (Set.range (dP7Polys wIdx12 (if b then pIdx12 else qIdx12)) ∪
      Set.range (fun i : Fin 4 => MvPolynomial.X ((if b then qIdx12 else pIdx12) i))),
      ∃ d, f.IsHomogeneous d := by
    rintro f (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨2, dP7Polys_homog _ _ r⟩
    · exact ⟨1, isHomogeneous_X ℂ _⟩
  refine (mem_homogZeroLocus_mk hhom v hv).trans ?_
  constructor
  · intro h
    refine ⟨(eval_dP7Polys_iff _ _ v).mp fun r => h _ (Or.inl ⟨r, rfl⟩),
      fun i => by simpa using h _ (Or.inr ⟨i, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ f (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact (eval_dP7Polys_iff _ _ v).mpr h1 r
    · simpa using h2 i

def ZBar : Set (ProjSpace 11) := ZCompSet true ∪ ZCompSet false

lemma isProjZariskiClosed_ZBar : IsProjZariskiClosed ZBar :=
  isProjZariskiClosed_union (isProjZariskiClosed_ZCompSet true)
    (isProjZariskiClosed_ZCompSet false)

lemma dP7_p0_zero {w p : Fin 4 → ℂ} (h : dP7Eqs w p) (hp0 : p 0 = 0) :
    (∀ i : Fin 4, p i = 0) ∧ w 0 * w 3 = 0 ∧ w 0 * w 2 = 0 ∧ w 1 * w 3 = 0 := by
  rcases h with ⟨h1, h2, h3, _, _, _, _, _, h9, h10, h11, _, _, _⟩
  have hp1 : p 1 = 0 := eq_zero_of_pow_eq_zero (by rw [h1, hp0, zero_mul])
  have hp2 : p 2 = 0 := eq_zero_of_pow_eq_zero (by rw [h2, hp0, zero_mul])
  have hp3 : p 3 = 0 := eq_zero_of_pow_eq_zero (by rw [← h11, hp1, zero_mul])
  refine ⟨fun i => by fin_cases i <;> assumption, ?_, ?_, ?_⟩
  · rwa [hp3, zero_pow two_ne_zero, eq_comm] at h3
  · rwa [hp3, mul_zero] at h9
  · rwa [hp3, mul_zero] at h10

lemma dP7_boundary {w : Fin 4 → ℂ}
    (h03 : w 0 * w 3 = 0) (h02 : w 0 * w 2 = 0) (h13 : w 1 * w 3 = 0) :
    dP7Eqs w 0 := by
  simp [dP7Eqs, h03, h02, h13]

lemma mem_ZCompSet_iff_zero_other (b : Bool) {v : Fin 12 → ℂ} (hv : v ≠ 0)
    (hZ : Projectivization.mk ℂ v hv ∈ ZBar) :
    Projectivization.mk ℂ v hv ∈ ZCompSet b ↔ v (if b then 8 else 4) = 0 := by
  constructor
  · intro h
    have hz := ((mem_ZCompSet_mk b v hv).mp h).2 0
    cases b <;> exact hz
  · intro h0
    cases b
    · rcases hZ with h1 | h2
      · rcases (mem_ZCompSet_mk true v hv).mp h1 with ⟨hd, hq⟩
        rcases dP7_p0_zero hd h0 with ⟨hp, h03, h02, h13⟩
        rw [mem_ZCompSet_mk]
        refine ⟨?_, hp⟩
        have hbd := dP7_boundary (w := fun i => v (wIdx12 i)) h03 h02 h13
        have hqeq : (fun i => v (qIdx12 i)) = 0 := funext hq
        simpa only [Bool.false_eq_true, ↓reduceIte, hqeq] using hbd
      · exact h2
    · rcases hZ with h1 | h2
      · exact h1
      · rcases (mem_ZCompSet_mk false v hv).mp h2 with ⟨hd, hp⟩
        rcases dP7_p0_zero hd h0 with ⟨hq, h03, h02, h13⟩
        rw [mem_ZCompSet_mk]
        refine ⟨?_, hq⟩
        have hbd := dP7_boundary (w := fun i => v (wIdx12 i)) h03 h02 h13
        have hpeq : (fun i => v (pIdx12 i)) = 0 := funext hp
        simpa only [↓reduceIte, hpeq] using hbd

/-! ### The 5 monomial `ℂ²` charts of `Bl_{p₁, p₂} ℙ²` -/

noncomputable def dP7Chart8 (m : Fin 5) : Fin 8 → MvPolynomial (Fin 2) ℂ :=
  let a : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  let b : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  match m with
  | 0 => ![a ^ 2, a ^ 2 * b, a * b ^ 2, b ^ 2, 1, a, b, a * b]
  | 1 => ![1, b, a * b ^ 2, a ^ 2 * b ^ 2, a ^ 2, a, a ^ 2 * b, a * b]
  | 2 => ![a, 1, b, a * b ^ 2, a ^ 3 * b ^ 2, a ^ 2 * b, a ^ 2 * b ^ 2, a * b]
  | 3 => ![a ^ 2 * b, a, 1, b, a ^ 2 * b ^ 3, a ^ 2 * b ^ 2, a * b ^ 2, a * b]
  | 4 => ![a ^ 2 * b ^ 2, a * b ^ 2, b, 1, a ^ 2, a ^ 2 * b, a, a * b]

def pack12 {α : Type*} (z : α) (b : Bool) (u : Fin 8 → α) : Fin 12 → α := fun k =>
  if h : k.val < 4 then u ⟨k.val, by omega⟩
  else if h2 : k.val < 8 then if b then u ⟨k.val, h2⟩ else z
  else if b then z else u ⟨k.val - 4, by omega⟩

noncomputable def dP7Chart12 (b : Bool) (m : Fin 5) : Fin 12 → MvPolynomial (Fin 2) ℂ :=
  pack12 0 b (dP7Chart8 m)

def chartCoords (b : Bool) (m : Fin 5) : Fin 12 × Fin 12 × Fin 12 :=
  let p0 : Fin 12 := if b then 4 else 8
  let p1 : Fin 12 := if b then 5 else 9
  let p2 : Fin 12 := if b then 6 else 10
  match m with
  | 0 => (p0, p1, p2)
  | 1 => (0, p1, 1)
  | 2 => (1, 0, 2)
  | 3 => (2, 1, 3)
  | 4 => (3, p2, 2)

lemma dP7Chart12_coords (b : Bool) (m : Fin 5) :
    dP7Chart12 b m (chartCoords b m).1 = 1 ∧
    dP7Chart12 b m (chartCoords b m).2.1 = MvPolynomial.X 0 ∧
    dP7Chart12 b m (chartCoords b m).2.2 = MvPolynomial.X 1 := by
  cases b <;> fin_cases m <;> exact ⟨rfl, rfl, rfl⟩

lemma dP7Chart12_nz (b : Bool) (m : Fin 5) (x : Fin 2 → ℂ) :
    (fun k => eval x (dP7Chart12 b m k)) ≠ 0 := fun h =>
  one_ne_zero (by
    have hc : eval x (dP7Chart12 b m (chartCoords b m).1) = 0 := congrFun h (chartCoords b m).1
    rwa [(dP7Chart12_coords b m).1, map_one] at hc)

lemma dP7Chart8_eqs (m : Fin 5) (x : Fin 2 → ℂ) :
    dP7Eqs (fun i : Fin 4 => eval x (dP7Chart8 m ⟨i.val, by omega⟩))
      (fun i : Fin 4 => eval x (dP7Chart8 m ⟨i.val + 4, by omega⟩)) := by
  fin_cases m <;>
    (dsimp [dP7Eqs, dP7Chart8];
     simp only [map_mul, map_pow, map_one, eval_X];
     refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)

lemma dP7Chart12_mem (b : Bool) (m : Fin 5) (x : Fin 2 → ℂ) :
    Projectivization.mk ℂ (fun k => eval x (dP7Chart12 b m k)) (dP7Chart12_nz b m x) ∈
      ZCompSet b := by
  rw [mem_ZCompSet_mk]
  refine ⟨?_, fun i => by cases b <;> fin_cases i <;> simp [dP7Chart12, pack12, pIdx12, qIdx12]⟩
  convert dP7Chart8_eqs m x using 1
  · ext i; fin_cases i <;> rfl
  · ext i; cases b <;> fin_cases i <;> rfl

lemma dP7Chart8_recover (m : Fin 5) {w p : Fin 4 → ℂ} (hd : dP7Eqs w p) :
    let u : Fin 8 → ℂ := fun j =>
      if h : j.val < 4 then w ⟨j.val, h⟩ else p ⟨j.val - 4, by omega⟩
    let (k, a0, a1) : Fin 8 × Fin 8 × Fin 8 :=
      match m with
      | 0 => (4, 5, 6)
      | 1 => (0, 5, 1)
      | 2 => (1, 0, 2)
      | 3 => (2, 1, 3)
      | 4 => (3, 6, 2)
    u k ≠ 0 → u = u k • (fun j => eval ![u a0 / u k, u a1 / u k] (dP7Chart8 m j)) := by
  rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  intro u; fin_cases m <;> (intro hk; ext j)
  · change p 0 ≠ 0 at hk
    have hw0 : w 0 = p 1 ^ 2 / p 0 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h1.symm)
    have hw3 : w 3 = p 2 ^ 2 / p 0 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h2.symm)
    have hp3 : p 3 = p 1 * p 2 / p 0 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h4)
    have hw1 : w 1 = p 1 ^ 2 * p 2 / p 0 ^ 2 := by
      have : w 1 = p 1 * p 3 / p 0 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h5.symm)
      rw [this, hp3]; field_simp
    have hw2 : w 2 = p 1 * p 2 ^ 2 / p 0 ^ 2 := by
      have : w 2 = p 2 * p 3 / p 0 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h6.symm)
      rw [this, hp3]; field_simp
    fin_cases j <;> (dsimp [u, dP7Chart8]; simp)
    all_goals (try simp only [hw0, hw1, hw2, hw3, hp3]); field_simp
  · change w 0 ≠ 0 at hk
    have hp0 : p 0 = p 1 ^ 2 / w 0 := (eq_div_iff hk).mpr h1.symm
    have hp3 : p 3 = p 1 * w 1 / w 0 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h7)
    have hw2 : w 2 = p 1 * w 1 ^ 2 / w 0 ^ 2 := by
      have : w 2 = w 1 * p 3 / w 0 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h9)
      rw [this, hp3]; field_simp
    have hw3 : w 3 = p 1 ^ 2 * w 1 ^ 2 / w 0 ^ 3 := by
      have : w 3 = p 3 ^ 2 / w 0 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h3.symm)
      rw [this, hp3]; field_simp
    have hp2 : p 2 = p 1 ^ 2 * w 1 / w 0 ^ 2 := by
      have : p 2 = p 1 * p 3 / w 0 := (eq_div_iff hk).mpr h14
      rw [this, hp3]; field_simp
    fin_cases j <;> (dsimp [u, dP7Chart8]; simp)
    all_goals (try simp only [hp0, hp3, hw2, hw3, hp2]); field_simp
  · change w 1 ≠ 0 at hk
    have hp3 : p 3 = w 0 * w 2 / w 1 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h9.symm)
    have hw3 : w 3 = w 0 * w 2 ^ 2 / w 1 ^ 2 := by
      have : w 3 = w 2 * p 3 / w 1 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h10)
      rw [this, hp3]; field_simp
    have hp1 : p 1 = w 0 ^ 2 * w 2 / w 1 ^ 2 := by
      have : p 1 = w 0 * p 3 / w 1 := (eq_div_iff hk).mpr h7.symm
      rw [this, hp3]; field_simp
    have hp2 : p 2 = w 0 ^ 2 * w 2 ^ 2 / w 1 ^ 3 := by
      have : p 2 = p 3 ^ 2 / w 1 := (eq_div_iff hk).mpr h12
      rw [this, hp3]; field_simp
    have hp0 : p 0 = w 0 ^ 3 * w 2 ^ 2 / w 1 ^ 4 := by
      have : p 0 = p 1 * p 3 / w 1 := (eq_div_iff hk).mpr h5.symm
      rw [this, hp1, hp3]; field_simp
    fin_cases j <;> (dsimp [u, dP7Chart8]; simp)
    all_goals (try simp only [hp3, hw3, hp1, hp2, hp0]); field_simp
  · change w 2 ≠ 0 at hk
    have hp3 : p 3 = w 1 * w 3 / w 2 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h10.symm)
    have hw0 : w 0 = w 1 ^ 2 * w 3 / w 2 ^ 2 := by
      have : w 0 = w 1 * p 3 / w 2 := (eq_div_iff hk).mpr h9
      rw [this, hp3]; field_simp
    have hp2 : p 2 = w 1 * w 3 ^ 2 / w 2 ^ 2 := by
      have : p 2 = w 3 * p 3 / w 2 := (eq_div_iff hk).mpr h8.symm
      rw [this, hp3]; field_simp
    have hp1 : p 1 = w 1 ^ 2 * w 3 ^ 2 / w 2 ^ 3 := by
      have : p 1 = p 3 ^ 2 / w 2 := (eq_div_iff hk).mpr h11
      rw [this, hp3]; field_simp
    have hp0 : p 0 = w 1 ^ 2 * w 3 ^ 3 / w 2 ^ 4 := by
      have : p 0 = p 2 * p 3 / w 2 := (eq_div_iff hk).mpr h6.symm
      rw [this, hp2, hp3]; field_simp
    fin_cases j <;> (dsimp [u, dP7Chart8]; simp)
    all_goals (try simp only [hp3, hw0, hp2, hp1, hp0]); field_simp
  · change w 3 ≠ 0 at hk
    have hp0 : p 0 = p 2 ^ 2 / w 3 := (eq_div_iff hk).mpr h2.symm
    have hp3 : p 3 = p 2 * w 2 / w 3 := (eq_div_iff hk).mpr (by rw [mul_comm]; exact h8)
    have hw1 : w 1 = p 2 * w 2 ^ 2 / w 3 ^ 2 := by
      have : w 1 = w 2 * p 3 / w 3 := (eq_div_iff hk).mpr h10
      rw [this, hp3]; field_simp
    have hw0 : w 0 = p 2 ^ 2 * w 2 ^ 2 / w 3 ^ 3 := by
      have : w 0 = p 3 ^ 2 / w 3 := (eq_div_iff hk).mpr h3.symm
      rw [this, hp3]; field_simp
    have hp1 : p 1 = p 2 ^ 2 * w 2 / w 3 ^ 2 := by
      have : p 1 = p 2 * p 3 / w 3 := (eq_div_iff hk).mpr h13
      rw [this, hp3]; field_simp
    fin_cases j <;> (dsimp [u, dP7Chart8]; simp)
    all_goals (try simp only [hp0, hp3, hw1, hw0, hp1]); field_simp

lemma dP7Chart12_recover (b : Bool) (m : Fin 5) {v : Fin 12 → ℂ} (hv : v ≠ 0)
    (hmem : Projectivization.mk ℂ v hv ∈ ZCompSet b)
    (hvk : v (chartCoords b m).1 ≠ 0) :
    let c := chartCoords b m
    v = v c.1 • (fun j => eval ![v c.2.1 / v c.1, v c.2.2 / v c.1] (dP7Chart12 b m j)) := by
  rcases (mem_ZCompSet_mk b v hv).mp hmem with ⟨hd, hz⟩
  have h8 := dP7Chart8_recover m hd (by cases b <;> fin_cases m <;> exact hvk)
  have h8j : ∀ r : Fin 8, _ := fun r => congrFun h8 r
  ext j
  cases b <;> fin_cases m <;> fin_cases j <;>
    first
    | exact h8j 0 | exact h8j 1 | exact h8j 2 | exact h8j 3
    | exact h8j 4 | exact h8j 5 | exact h8j 6 | exact h8j 7
    | simpa [dP7Chart12, pack12, pIdx12, qIdx12] using hz 0
    | simpa [dP7Chart12, pack12, pIdx12, qIdx12] using hz 1
    | simpa [dP7Chart12, pack12, pIdx12, qIdx12] using hz 2
    | simpa [dP7Chart12, pack12, pIdx12, qIdx12] using hz 3

lemma dP7Chart12_cover (b : Bool) {v : Fin 12 → ℂ} (hv : v ≠ 0)
    (hmem : Projectivization.mk ℂ v hv ∈ ZCompSet b) :
    ∃ m : Fin 5, v (chartCoords b m).1 ≠ 0 := by
  by_contra hall; push Not at hall
  rcases (mem_ZCompSet_mk b v hv).mp hmem with ⟨hd, hz⟩
  have hp0 : v ((if b then pIdx12 else qIdx12) 0) = 0 := by
    cases b <;> exact hall 0
  obtain ⟨hp, _, _, _⟩ := dP7_p0_zero hd hp0
  apply hv; ext j
  have hw0 : v 0 = 0 := hall 1
  have hw1 : v 1 = 0 := hall 2
  have hw2 : v 2 = 0 := hall 3
  have hw3 : v 3 = 0 := hall 4
  cases b <;> fin_cases j <;>
    first | exact hw0 | exact hw1 | exact hw2 | exact hw3
          | exact hp 0 | exact hp 1 | exact hp 2 | exact hp 3
          | exact hz 0 | exact hz 1 | exact hz 2 | exact hz 3

/-! ### Varieties `Z_A = ZBar \ {stdPt 1}` and `Z_B = ZBar \ {stdPt 0}` and their pavings -/

def ZVar (d : Fin 12) : Set (ProjSpace 11) := ZBar \ {stdPt d}

abbrev ZA : Set (ProjSpace 11) := ZVar 1
abbrev ZB : Set (ProjSpace 11) := ZVar 0

lemma stdPt_mem_ZCompSet (b : Bool) (k : Fin 12)
    (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = (if b then 4 else 8)) :
    stdPt k ∈ ZCompSet b := by
  rw [stdPt, mem_ZCompSet_mk]
  cases b <;> rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    (simp [dP7Eqs, wIdx12, pIdx12, qIdx12, Pi.single_apply]; try (intro i; fin_cases i <;> simp))

lemma stdPt_mem_ZVar (d k : Fin 12) (hkd : k ≠ d)
    (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 8) :
    stdPt k ∈ ZVar d := by
  refine ⟨?_, ?_⟩
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (stdPt_mem_ZCompSet true 0 (Or.inl rfl))
    · exact Or.inl (stdPt_mem_ZCompSet true 1 (Or.inr (Or.inl rfl)))
    · exact Or.inl (stdPt_mem_ZCompSet true 2 (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (stdPt_mem_ZCompSet true 3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (stdPt_mem_ZCompSet true 4 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inr (stdPt_mem_ZCompSet false 8 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · rw [Set.mem_singleton_iff, stdPt, mk_eq_stdPt_iff]; push Not
    exact ⟨k, hkd, by simp⟩

lemma isSingularNoncompact_ZVar (d : Fin 12) (hd : d = 0 ∨ d = 1) :
    IsSingularNoncompactVariety (ZVar d) := by
  refine ⟨⟨ZBar, {stdPt d}, isProjZariskiClosed_ZBar, isProjZariskiClosed_singleton_stdPt d,
    rfl⟩, ?_, ?_⟩
  · refine not_isAnalyticCompact_of_unbounded d ?_ ?_
    · intro v hv hvZ
      have hne : ¬ ∀ j ≠ d, v j = 0 := by
        rw [← mk_eq_stdPt_iff d v hv]; exact hvZ.2
      push Not at hne; rcases hne with ⟨j, hjd, hvj⟩
      exact lt_of_lt_of_le (norm_pos_iff.mpr hvj)
        (Finset.single_le_sum (fun r _ => norm_nonneg (v r))
          (Finset.mem_erase.mpr ⟨hjd, Finset.mem_univ j⟩))
    · intro n
      let other : Fin 12 := if d = 0 then 1 else 0
      have hod : other ≠ d :=
        by rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by dsimp [other]; norm_num)
      let v : Fin 12 → ℂ := fun j => if j = d then (n : ℂ) else if j = other then 1 else 0
      have hv : v ≠ 0 := fun h =>
        one_ne_zero (by simpa [v, hod] using congrFun h other : (1 : ℂ) = 0)
      refine ⟨v, hv, ?_, by simp [v], ?_⟩
      · refine ⟨Or.inl ?_, ?_⟩
        · rw [mem_ZCompSet_mk]
          rcases hd with rfl | rfl <;>
            (simp [v, other, dP7Eqs, wIdx12, pIdx12, qIdx12]; intro i; fin_cases i <;> rfl)
        · rw [Set.mem_singleton_iff, mk_eq_stdPt_iff]; push Not
          exact ⟨other, hod, by simp [v, hod]⟩
      · rw [Finset.sum_eq_single other]
        · simp [v, hod]
        · intro j hj hjo
          have hjd : j ≠ d := (Finset.mem_erase.mp hj).1
          simp [v, hjd, hjo]
        · intro hno; exact (hno (Finset.mem_erase.mpr ⟨hod, Finset.mem_univ _⟩)).elim
  · -- Singular at `[0 : 0 : 1 : 1 : 0 : …]` in affine chart `i = 2`
    let x₀ : Fin 11 → ℂ := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    let γ₁ : ℂ → Fin 11 → ℂ := fun t => ![t ^ 2, t, 1, t ^ 2, t ^ 2, t, t, 0, 0, 0, 0]
    let γ₂ : ℂ → Fin 11 → ℂ := fun t => ![t ^ 2, t, 1, 0, 0, 0, 0, t ^ 2, t ^ 2, t, t]
    let w₁ : Fin 11 → ℂ := ![0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0]
    let w₂ : Fin 11 → ℂ := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]
    have hd_sq : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ))
    let u₁ : Fin 11 → ℂ := ![1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]
    let u₂ : Fin 11 → ℂ := ![1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]
    have hd1 : HasDerivAt γ₁ w₁ 0 := by
      have h := ((hasDerivAt_const (0 : ℂ) x₀).add
        ((hasDerivAt_id (0 : ℂ)).smul_const w₁)).add (hd_sq.smul_const u₁)
      simp only [zero_add, one_smul, zero_smul, add_zero] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      ext c; fin_cases c <;> simp [γ₁, x₀, w₁, u₁]
    have hd2 : HasDerivAt γ₂ w₂ 0 := by
      have h := ((hasDerivAt_const (0 : ℂ) x₀).add
        ((hasDerivAt_id (0 : ℂ)).smul_const w₂)).add (hd_sq.smul_const u₂)
      simp only [zero_add, one_smul, zero_smul, add_zero] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      ext c; fin_cases c <;> simp [γ₂, x₀, w₂, u₂]
    have h2d : (2 : Fin 12) ≠ d := by
      rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
    have hγ1_mem : ∀ t : ℂ, γ₁ t ∈ affineChartSlice (ZVar d) 2 := fun t h => by
      refine ⟨Or.inl ?_, ?_⟩
      · rw [mem_ZCompSet_mk]; refine ⟨?_, fun r => by fin_cases r <;> rfl⟩
        dsimp only [dP7Eqs, wIdx12, pIdx12]
        have hev : ∀ k : Fin 12, affineChartVec (2 : Fin 12) (γ₁ t) k =
            ![t ^ 2, t, 1, 1, t ^ 2, t ^ 2, t, t, 0, 0, 0, 0] k := fun k => by
          fin_cases k <;> exact rfl
        simp only [hev]; dsimp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
      · rw [Set.mem_singleton_iff, mk_eq_stdPt_iff]; push Not
        exact ⟨2, h2d, by simp [affineChartVec]⟩
    have hγ2_mem : ∀ t : ℂ, γ₂ t ∈ affineChartSlice (ZVar d) 2 := fun t h => by
      refine ⟨Or.inr ?_, ?_⟩
      · rw [mem_ZCompSet_mk]; refine ⟨?_, fun r => by fin_cases r <;> rfl⟩
        dsimp only [dP7Eqs, wIdx12, qIdx12]
        have hev : ∀ k : Fin 12, affineChartVec (2 : Fin 12) (γ₂ t) k =
            ![t ^ 2, t, 1, 1, 0, 0, 0, 0, t ^ 2, t ^ 2, t, t] k := fun k => by
          fin_cases k <;> exact rfl
        simp only [hev]; dsimp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
      · rw [Set.mem_singleton_iff, mk_eq_stdPt_iff]; push Not
        exact ⟨2, h2d, by simp [affineChartVec]⟩
    have hγ10 : γ₁ 0 = x₀ := by ext c; fin_cases c <;> simp [γ₁, x₀]
    have hγ20 : γ₂ 0 = x₀ := by ext c; fin_cases c <;> simp [γ₂, x₀]
    refine not_isNonsingular_of_two_curves 2 x₀ w₁ w₂ γ₁ γ₂ 5 9
      (hγ10 ▸ hγ1_mem 0) hγ10 hγ20 hd1 hd2
      (Filter.Eventually.of_forall hγ1_mem) (Filter.Eventually.of_forall hγ2_mem)
      (by simp [w₁, w₂]) (by simp [w₁, w₂]) ?_
    intro y hy
    have hnz : affineChartVec (2 : Fin 12) y ≠ 0 := fun h =>
      one_ne_zero (by simpa [affineChartVec] using congrFun h 2 : (1 : ℂ) = 0)
    rcases (hy hnz).1 with h1 | h2
    · have hz := ((mem_ZCompSet_mk true _ hnz).mp h1).2 2
      have h10 : y 9 = 0 := hz
      simp [h10]
    · have hz := ((mem_ZCompSet_mk false _ hnz).mp h2).2 2
      have h6 : y 5 = 0 := hz
      simp [h6]

def ZFilt (d : Fin 12) : Fin 6 → Set (ProjSpace 11)
  | 0 => ∅
  | 1 => ZVar d ∩ (coordZero 2 ∩ coordZero 3 ∩ coordZero 4 ∩ coordZero 8)
  | 2 => ZVar d ∩ (coordZero 3 ∩ coordZero 4 ∩ coordZero 8)
  | 3 => ZVar d ∩ (coordZero 4 ∩ coordZero 8)
  | 4 => ZVar d ∩ coordZero 8
  | 5 => ZVar d

lemma ZFilt_closed (d : Fin 12) (i : Fin 6) : IsZariskiClosedIn (ZVar d) (ZFilt d i) := by
  fin_cases i
  · exact ⟨Set.empty_subset _, ∅, isProjZariskiClosed_empty 11, by simp [ZFilt]⟩
  · exact ⟨Set.inter_subset_left, _,
      isProjZariskiClosed_inter (isProjZariskiClosed_inter
        (isProjZariskiClosed_inter (isProjZariskiClosed_coord (N :=
          11) 2) (isProjZariskiClosed_coord (N := 11) 3))
        (isProjZariskiClosed_coord (N := 11) 4)) (isProjZariskiClosed_coord (N := 11) 8), rfl⟩
  · exact ⟨Set.inter_subset_left, _,
      isProjZariskiClosed_inter (isProjZariskiClosed_inter (isProjZariskiClosed_coord (N := 11) 3)
        (isProjZariskiClosed_coord (N := 11) 4)) (isProjZariskiClosed_coord (N := 11) 8), rfl⟩
  · exact ⟨Set.inter_subset_left, _,
      isProjZariskiClosed_inter (isProjZariskiClosed_coord (N :=
        11) 4) (isProjZariskiClosed_coord (N := 11) 8), rfl⟩
  · exact ⟨Set.inter_subset_left, _, isProjZariskiClosed_coord (N := 11) 8, rfl⟩
  · exact ⟨Set.Subset.rfl, Set.univ, isProjZariskiClosed_univ 11, by simp [ZFilt]⟩

lemma ZFilt_mono (d : Fin 12) : ∀ ⦃i j : Fin 6⦄, i ≤ j → ZFilt d i ⊆ ZFilt d j := by
  intro i j hij p hp; fin_cases i <;> fin_cases j <;> simp_all [ZFilt]

def ZCell (d : Fin 12) (i : Fin 5) : Set (ProjSpace 11) := ZFilt d i.succ \ ZFilt d i.castSucc

lemma boundary_of_p0_q0 {v : Fin 12 → ℂ} (hv : v ≠ 0) (hZ : Projectivization.mk ℂ v hv ∈ ZBar)
    (hv4 : v 4 = 0) (hv8 : v 8 = 0) :
    (∀ j : Fin 12, 4 ≤ j.val → v j = 0) ∧
      v 0 * v 3 = 0 ∧ v 0 * v 2 = 0 ∧ v 1 * v 3 = 0 := by
  rcases hZ with h1 | h2
  · rcases (mem_ZCompSet_mk true v hv).mp h1 with ⟨hd, hq⟩
    rcases dP7_p0_zero hd hv4 with ⟨hp, h03, h02, h13⟩
    refine ⟨fun j hj => ?_, h03, h02, h13⟩
    dsimp only [↓reduceIte, Bool.false_eq_true, pIdx12, qIdx12] at hp hq
    have hp0 : v 4 = 0 := hp 0; have hp1 : v 5 = 0 := hp 1
    have hp2 : v 6 = 0 := hp 2; have hp3 : v 7 = 0 := hp 3
    have hq0 : v 8 = 0 := hq 0; have hq1 : v 9 = 0 := hq 1
    have hq2 : v 10 = 0 := hq 2; have hq3 : v 11 = 0 := hq 3
    fin_cases j
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
  · rcases (mem_ZCompSet_mk false v hv).mp h2 with ⟨hd, hp⟩
    rcases dP7_p0_zero hd hv8 with ⟨hq, h03, h02, h13⟩
    refine ⟨fun j hj => ?_, h03, h02, h13⟩
    dsimp only [↓reduceIte, Bool.false_eq_true, pIdx12, qIdx12] at hp hq
    have hp0 : v 4 = 0 := hp 0; have hp1 : v 5 = 0 := hp 1
    have hp2 : v 6 = 0 := hp 2; have hp3 : v 7 = 0 := hp 3
    have hq0 : v 8 = 0 := hq 0; have hq1 : v 9 = 0 := hq 1
    have hq2 : v 10 = 0 := hq 2; have hq3 : v 11 = 0 := hq 3
    fin_cases j
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3

noncomputable def linePoly12 (kOne kVar : Fin 12) : Fin 12 → MvPolynomial (Fin 1) ℂ :=
  fun k => if k = kOne then 1 else if k = kVar then MvPolynomial.X 0 else 0

lemma ZCell_affine (d : Fin 12) (hd : d = 0 ∨ d = 1) (i : Fin 5) :
    IsIsoToAffineSpace (ZCell d i) (![1, 1, 1, 2, 2] i) := by
  have hqp : IsQuasiProjVariety (ZCell d i) :=
    isQuasiProjVariety_stratum_single (isSingularNoncompact_ZVar d hd).1 (ZFilt_closed d) i
  have hline : ∀ (kOne kVar : Fin 12), kOne ≠ kVar → kOne ≠ d →
      (∀ x : Fin 1 → ℂ, ∀ h : (fun k => eval x (linePoly12 kOne kVar k)) ≠ 0,
        Projectivization.mk ℂ _ h ∈ ZCell d i) →
      (∀ (v : Fin 12 → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv ∈ ZCell d i →
        v kOne ≠ 0 ∧ ∀ j, j ≠ kOne → j ≠ kVar → v j = 0) →
      IsIsoToAffineSpace (ZCell d i) 1 := by
    intro kOne kVar hne hkd hmem hrec
    refine isIsoToAffineSpace_of_global hqp (linePoly12 kOne kVar) kOne ![kVar]
      (by simp [linePoly12]) (fun j => by fin_cases j; simp [linePoly12, hne.symm]) hmem ?_
    intro p hp; induction p using Projectivization.ind with | h v hv =>
    obtain ⟨hvk, hrest⟩ := hrec v hv hp
    refine ⟨![v kVar / v kOne], fun h => ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
      ⟨Units.mk0 (v kOne) hvk, ?_⟩).symm⟩
    rw [Units.smul_def]; symm; ext j
    by_cases h1 : j = kOne
    · subst h1; simp [linePoly12]
    · by_cases h2 : j = kVar
      · subst h2; simp [linePoly12, h1, mul_div_cancel₀ _ hvk]
      · simp [linePoly12, h1, h2, hrest j h1 h2]
  have hline_ZVar : ∀ (kOne kVar : Fin 12), kOne ≠ d →
      (kOne.val < 4 ∧ kVar.val < 4) →
      (kOne.val + kVar.val = 1 ∨ (kOne = 2 ∧ kVar = 1) ∨ (kOne = 3 ∧ kVar = 2)) →
      ∀ (x : Fin 1 → ℂ) (h : (fun k => eval x (linePoly12 kOne kVar k)) ≠ 0),
        Projectivization.mk ℂ _ h ∈ ZVar d := by
    intro kOne kVar hkd _ hcase x h
    refine ⟨Or.inl ?_, ?_⟩
    · rw [mem_ZCompSet_mk]
      rcases hcase with h01 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h01' : (kOne = 0 ∧ kVar = 1) ∨ (kOne = 1 ∧ kVar = 0) := by
          rcases Nat.eq_or_lt_of_le (Nat.zero_le kOne.val) with h0 | hpos
          · left; exact ⟨Fin.ext h0.symm, Fin.ext (by omega)⟩
          · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        rcases h01' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp [linePoly12, dP7Eqs, wIdx12, pIdx12, qIdx12]; intro r; fin_cases r <;> simp)
      · simp [linePoly12, dP7Eqs, wIdx12, pIdx12, qIdx12]; intro r; fin_cases r <;> simp
      · simp [linePoly12, dP7Eqs, wIdx12, pIdx12, qIdx12]; intro r; fin_cases r <;> simp
    · rw [Set.mem_singleton_iff, mk_eq_stdPt_iff]; push Not
      exact ⟨kOne, hkd, by simp [linePoly12]⟩
  fin_cases i
  · change IsIsoToAffineSpace (ZCell d 0) 1
    let kOne : Fin 12 := if d = 0 then 1 else 0
    have hne : kOne ≠ d :=
      by rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by dsimp [kOne]; norm_num)
    refine hline kOne d hne hne ?_ ?_
    · intro x h
      have hZ : Projectivization.mk ℂ _ h ∈ ZVar d :=
        hline_ZVar kOne d hne (by rcases hd with rfl | rfl <;> simp [kOne])
          (Or.inl (by rcases hd with rfl | rfl <;> rfl)) x h
      refine ⟨⟨hZ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, Set.notMem_empty _⟩ <;>
        (rw [mem_coordZero_mk]; rcases hd with rfl | rfl <;> simp [linePoly12, kOne])
    · intro v hv hp
      rcases hp.1 with ⟨⟨_, hnotd⟩, ⟨⟨hv2, hv3⟩, hv4⟩, hv8⟩
      rw [mem_coordZero_mk] at hv2 hv3 hv4 hv8
      obtain ⟨hge4, _, _, _⟩ := boundary_of_p0_q0 hv hp.1.1.1 hv4 hv8
      have hrest : ∀ j : Fin 12, j ≠ kOne → j ≠ d → v j = 0 := fun j hj1 hjd => by
        by_cases hj4 : 4 ≤ j.val
        · exact hge4 j hj4
        · have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
          rcases hjv with h | h | h | h
          · have rfl : j = 0 := Fin.ext h
            rcases hd with rfl | rfl
            · exact (hjd rfl).elim
            · exact (hj1 rfl).elim
          · have rfl : j = 1 := Fin.ext h
            rcases hd with rfl | rfl
            · exact (hj1 rfl).elim
            · exact (hjd rfl).elim
          · rwa [show j = 2 from Fin.ext h]
          · rwa [show j = 3 from Fin.ext h]
      refine ⟨fun hk0 => hnotd ((mk_eq_stdPt_iff d v hv).mpr fun j hjd => ?_), hrest⟩
      by_cases hj1 : j = kOne
      · rwa [hj1]
      · exact hrest j hj1 hjd
  · change IsIsoToAffineSpace (ZCell d 1) 1
    have h2d : (2 : Fin 12) ≠ d := by
      rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
    refine hline 2 1 (Fin.ne_of_val_ne (by norm_num)) h2d ?_ ?_
    · intro x h
      have hZ := hline_ZVar 2 1 h2d (by norm_num) (Or.inr (Or.inl ⟨rfl, rfl⟩)) x h
      refine ⟨⟨hZ, ⟨?_, ?_⟩, ?_⟩, fun h1 => ?_⟩
      · rw [mem_coordZero_mk]; simp [linePoly12]
      · rw [mem_coordZero_mk]; simp [linePoly12]
      · rw [mem_coordZero_mk]; simp [linePoly12]
      · have := (mem_coordZero_mk 2 _ h).mp h1.2.1.1.1; simp [linePoly12] at this
    · intro v hv ⟨⟨hZ, ⟨hv3, hv4⟩, hv8⟩, hnot1⟩
      rw [mem_coordZero_mk] at hv3 hv4 hv8
      have hv2 : v 2 ≠ 0 := fun h0 => hnot1
        ⟨hZ, ⟨⟨(mem_coordZero_mk 2 v hv).mpr h0, (mem_coordZero_mk 3 v hv).mpr hv3⟩,
          (mem_coordZero_mk 4 v hv).mpr hv4⟩, (mem_coordZero_mk 8 v hv).mpr hv8⟩
      obtain ⟨hge4, _, h02, _⟩ := boundary_of_p0_q0 hv hZ.1 hv4 hv8
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h02).resolve_right hv2
      refine ⟨hv2, fun j hj2 hj1 => ?_⟩
      by_cases hj4 : 4 ≤ j.val
      · exact hge4 j hj4
      · have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
        rcases hjv with h | h | h | h
        · rwa [show j = 0 from Fin.ext h]
        · exact (hj1 (Fin.ext h)).elim
        · exact (hj2 (Fin.ext h)).elim
        · rwa [show j = 3 from Fin.ext h]
  · change IsIsoToAffineSpace (ZCell d 2) 1
    have h3d : (3 : Fin 12) ≠ d := by
      rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
    refine hline 3 2 (Fin.ne_of_val_ne (by norm_num)) h3d ?_ ?_
    · intro x h
      have hZ := hline_ZVar 3 2 h3d (by norm_num) (Or.inr (Or.inr ⟨rfl, rfl⟩)) x h
      refine ⟨⟨hZ, ?_, ?_⟩, fun h2 => ?_⟩
      · rw [mem_coordZero_mk]; simp [linePoly12]
      · rw [mem_coordZero_mk]; simp [linePoly12]
      · have := (mem_coordZero_mk 3 _ h).mp h2.2.1.1; simp [linePoly12] at this
    · intro v hv ⟨⟨hZ, hv4, hv8⟩, hnot2⟩
      rw [mem_coordZero_mk] at hv4 hv8
      have hv3 : v 3 ≠ 0 := fun h0 => hnot2
        ⟨hZ, ⟨(mem_coordZero_mk 3 v hv).mpr h0, (mem_coordZero_mk 4 v hv).mpr hv4⟩,
          (mem_coordZero_mk 8 v hv).mpr hv8⟩
      obtain ⟨hge4, h03, _, h13⟩ := boundary_of_p0_q0 hv hZ.1 hv4 hv8
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h03).resolve_right hv3
      have hv1 : v 1 = 0 := (mul_eq_zero.mp h13).resolve_right hv3
      refine ⟨hv3, fun j hj3 hj2 => ?_⟩
      by_cases hj4 : 4 ≤ j.val
      · exact hge4 j hj4
      · have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
        rcases hjv with h | h | h | h
        · rwa [show j = 0 from Fin.ext h]
        · rwa [show j = 1 from Fin.ext h]
        · exact (hj2 (Fin.ext h)).elim
        · exact (hj3 (Fin.ext h)).elim
  · change IsIsoToAffineSpace (ZCell d 3) 2
    refine isIsoToAffineSpace_of_global hqp (dP7Chart12 true 0) 4 ![5, 6]
      (dP7Chart12_coords true 0).1 (fun j => by fin_cases j <;> rfl) ?_ ?_
    · intro x h
      have h4d : (4 : Fin 12) ≠ d := by
        rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
      have hZ : Projectivization.mk ℂ _ h ∈ ZVar d :=
        ⟨Or.inl (dP7Chart12_mem true 0 x), fun heq => by
          have := (mk_eq_stdPt_iff d _ h).mp heq 4 h4d
          have h1 : dP7Chart12 true 0 4 = 1 := (dP7Chart12_coords true 0).1
          change eval x (dP7Chart12 true 0 4) = 0 at this; rw [h1, map_one] at this
          exact one_ne_zero this⟩
      refine ⟨⟨hZ, (mem_coordZero_mk 8 _ h).mpr rfl⟩, fun h3 => ?_⟩
      have := (mem_coordZero_mk 4 _ h).mp h3.2.1
      have h1 : dP7Chart12 true 0 4 = 1 := (dP7Chart12_coords true 0).1
      change eval x (dP7Chart12 true 0 4) = 0 at this; rw [h1, map_one] at this
      exact one_ne_zero this
    · intro p hp; induction p using Projectivization.ind with | h v hv =>
      rcases hp with ⟨⟨hZ, hv8⟩, hnot3⟩
      rw [mem_coordZero_mk] at hv8
      have hv4 : v 4 ≠ 0 := fun h0 => hnot3
        ⟨hZ, (mem_coordZero_mk 4 v hv).mpr h0, (mem_coordZero_mk 8 v hv).mpr hv8⟩
      have hV1 : Projectivization.mk ℂ v hv ∈ ZCompSet true :=
        (mem_ZCompSet_iff_zero_other true hv hZ.1).mpr hv8
      have hrec := dP7Chart12_recover true 0 hv hV1 hv4
      refine ⟨![v 5 / v 4, v 6 / v 4], fun h => ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
        ⟨Units.mk0 (v 4) hv4, ?_⟩).symm⟩
      rw [Units.smul_def]; exact hrec.symm
  · change IsIsoToAffineSpace (ZCell d 4) 2
    refine isIsoToAffineSpace_of_global hqp (dP7Chart12 false 0) 8 ![9, 10]
      (dP7Chart12_coords false 0).1 (fun j => by fin_cases j <;> rfl) ?_ ?_
    · intro x h
      have h8d : (8 : Fin 12) ≠ d := by
        rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
      have hZ : Projectivization.mk ℂ _ h ∈ ZVar d :=
        ⟨Or.inr (dP7Chart12_mem false 0 x), fun heq => by
          have := (mk_eq_stdPt_iff d _ h).mp heq 8 h8d
          have h1 : dP7Chart12 false 0 8 = 1 := (dP7Chart12_coords false 0).1
          change eval x (dP7Chart12 false 0 8) = 0 at this; rw [h1, map_one] at this
          exact one_ne_zero this⟩
      refine ⟨hZ, fun h4 => ?_⟩
      have := (mem_coordZero_mk 8 _ h).mp h4.2
      have h1 : dP7Chart12 false 0 8 = 1 := (dP7Chart12_coords false 0).1
      change eval x (dP7Chart12 false 0 8) = 0 at this; rw [h1, map_one] at this
      exact one_ne_zero this
    · intro p hp; induction p using Projectivization.ind with | h v hv =>
      rcases hp with ⟨hZ, hnot4⟩
      have hv8 : v 8 ≠ 0 := fun h0 => hnot4 ⟨hZ, (mem_coordZero_mk 8 v hv).mpr h0⟩
      have hV2 : Projectivization.mk ℂ v hv ∈ ZCompSet false :=
        hZ.1.resolve_left fun hV1 => hv8 (((mem_ZCompSet_mk true v hv).mp hV1).2 0)
      have hrec := dP7Chart12_recover false 0 hv hV2 hv8
      refine ⟨![v 9 / v 8, v 10 / v 8], fun h => ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
        ⟨Units.mk0 (v 8) hv8, ?_⟩).symm⟩
      rw [Units.smul_def]; exact hrec.symm

def ZComp (d : Fin 12) (b : Bool) : Set (ZVar d) :=
  {x | x.1 ∈ coordZero (if b then 8 else 4)}

lemma mem_ZComp_iff (d : Fin 12) (b : Bool) (x : ZVar d) :
    x ∈ ZComp d b ↔ x.1 ∈ ZCompSet b := by
  rcases x with ⟨p, hp⟩
  induction p using Projectivization.ind with | h v hv =>
  change Projectivization.mk ℂ v hv ∈ coordZero (if b then 8 else 4) ↔ _
  rw [mem_coordZero_mk, mem_ZCompSet_iff_zero_other b hv hp.1]

lemma ZComp_irred (d : Fin 12) (hd : d = 0 ∨ d = 1) (b : Bool) :
    @IsIrreducible (ZVar d) (zariskiTopology (ZVar d)) (ZComp d b) := by
  refine isZariskiIrreducible_of_dense_poly (ZComp d b) (dP7Chart12 b 0) (dP7Chart12_nz b 0)
    ?_ ?_
  · intro x
    have hV := dP7Chart12_mem b 0 x
    have hZ : Projectivization.mk ℂ _ (dP7Chart12_nz b 0 x) ∈ ZVar d := by
      refine ⟨by cases b; exact Or.inr hV; exact Or.inl hV, fun heq => ?_⟩
      let k0 : Fin 12 := if b then 4 else 8
      have hkd : k0 ≠ d := by
        cases b <;> rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by dsimp [k0]; norm_num)
      have := (mk_eq_stdPt_iff d _ (dP7Chart12_nz b 0 x)).mp heq k0 hkd
      have h1 : eval x (dP7Chart12 b 0 k0) = 1 := by
        cases b <;> simp [dP7Chart12, dP7Chart8, pack12, k0]
      exact one_ne_zero (h1.symm.trans this)
    exact ⟨hZ, (mem_ZComp_iff d b ⟨_, hZ⟩).mpr hV⟩
  · rintro F ⟨S, hS, rfl⟩ hall ⟨p, hp⟩ hpU
    have hV : p ∈ ZCompSet b := (mem_ZComp_iff d b ⟨p, hp⟩).mp hpU
    induction p using Projectivization.ind with | h v hv =>
    rw [mem_homogZeroLocus_mk hS]
    -- Every point of `dP7Chart12 b m x` with `p₀ ≠ 0` lies in the zero locus of `S`
    have hcl : IsClosed {w : Fin 12 → ℂ | ∀ f ∈ S, eval w f = 0} :=
      by simpa only [Set.ofPred_forall] using isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_eq (mvPoly_continuous_eval f) continuous_const
    have hp0_mem : ∀ w : Fin 12 → ℂ, (hw : w ≠ 0) →
        Projectivization.mk ℂ w hw ∈ ZCompSet b → w (chartCoords b 0).1 ≠ 0 →
        w ∈ {u : Fin 12 → ℂ | ∀ f ∈ S, eval u f = 0} := by
      intro w hw hwV hwk f hf
      obtain ⟨deg, hdeg⟩ := hS f hf
      have hrec := dP7Chart12_recover b 0 hw hwV hwk
      set y : Fin 2 → ℂ := ![w (chartCoords b 0).2.1 / w (chartCoords b 0).1,
        w (chartCoords b 0).2.2 / w (chartCoords b 0).1]
      rw [hrec, isHomogeneous_eval_smul hdeg,
        (mem_homogZeroLocus_mk hS _ (dP7Chart12_nz b 0 y)).mp (hall y) f hf, mul_zero]
    -- In fact EVERY `dP7Chart12 b m x` lies in the zero locus of `S` (approximate `x` by nonzero)
    have hchart_mem : ∀ (m : Fin 5) (x : Fin 2 → ℂ),
        (fun k => eval x (dP7Chart12 b m k)) ∈ {u : Fin 12 → ℂ | ∀ f ∈ S, eval u f = 0} := by
      intro m x
      let xn (n : ℕ) : Fin 2 → ℂ := fun r =>
        if x r = 0 then ((n + 1 : ℂ)⁻¹) else x r
      have hxn_ne (n : ℕ) (r : Fin 2) : xn n r ≠ 0 := by
        dsimp only [xn]; split_ifs with h
        · exact inv_ne_zero (Nat.cast_add_one_ne_zero n)
        · exact h
      have hgm (n : ℕ) : (fun k => eval (xn n) (dP7Chart12 b m k)) ∈
          {u : Fin 12 → ℂ | ∀ f ∈ S, eval u f = 0} := by
        refine hp0_mem _ (dP7Chart12_nz b m (xn n)) (dP7Chart12_mem b m (xn n)) ?_
        have h0 := hxn_ne n 0
        have h1 := hxn_ne n 1
        cases b <;> fin_cases m <;>
          simp [dP7Chart12, pack12, dP7Chart8, chartCoords, h0, h1]
      have hxn_lim : Filter.Tendsto xn Filter.atTop (nhds x) := by
        rw [tendsto_pi_nhds]; intro r
        dsimp only [xn]; split_ifs with hr
        · simpa [hr] using tendsto_inv_nat_succ_C
        · exact tendsto_const_nhds
      have hlim : Filter.Tendsto (fun n => fun k => eval (xn n) (dP7Chart12 b m k))
          Filter.atTop (nhds (fun k => eval x (dP7Chart12 b m k))) := by
        rw [tendsto_pi_nhds]; intro k
        exact ((mvPoly_continuous_eval (dP7Chart12 b m k)).tendsto x).comp hxn_lim
      exact hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hgm)
    obtain ⟨m, hvm⟩ := dP7Chart12_cover b hv hV
    have hrec := dP7Chart12_recover b m hv hV hvm
    intro f hf
    obtain ⟨deg, hdeg⟩ := hS f hf
    rw [hrec, isHomogeneous_eval_smul hdeg, hchart_mem m _ f hf, mul_zero]

lemma ZVar_irreducibleComponents (d : Fin 12) (hd : d = 0 ∨ d = 1) :
    @irreducibleComponents (ZVar d) (zariskiTopology (ZVar d)) =
      {ZComp d true, ZComp d false} := by
  refine irreducibleComponents_pair (ZComp d true) (ZComp d false) ?_
    ((isZariskiClosed_iff _ _).mpr ⟨coordZero 8, isProjZariskiClosed_coord (N := 11) 8, rfl⟩)
    ((isZariskiClosed_iff _ _).mpr ⟨coordZero 4, isProjZariskiClosed_coord (N := 11) 4, rfl⟩)
    (ZComp_irred d hd true) (ZComp_irred d hd false) ?_ ?_
  · ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, mem_ZComp_iff]
    exact x.2.1
  · intro h
    have h4d : (4 : Fin 12) ≠ d := by
      rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
    have h4Z : stdPt 4 ∈ ZVar d :=
      stdPt_mem_ZVar d 4 h4d (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have h1 : (⟨stdPt 4, h4Z⟩ : ZVar d) ∈ ZComp d true := by
      change stdPt 4 ∈ coordZero 8; rw [stdPt, mem_coordZero_mk]; simp
    have h2 : stdPt 4 ∈ coordZero 4 := h h1
    rw [stdPt, mem_coordZero_mk] at h2; simp at h2
  · intro h
    have h8d : (8 : Fin 12) ≠ d := by
      rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
    have h8Z : stdPt 8 ∈ ZVar d :=
      stdPt_mem_ZVar d 8 h8d (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have h1 : (⟨stdPt 8, h8Z⟩ : ZVar d) ∈ ZComp d false := by
      change stdPt 8 ∈ coordZero 4; rw [stdPt, mem_coordZero_mk]; simp
    have h2 : stdPt 8 ∈ coordZero 8 := h h1
    rw [stdPt, mem_coordZero_mk] at h2; simp at h2

lemma ZCell_sub_ZComp_iff (d : Fin 12) (hd : d = 0 ∨ d = 1) (i : Fin 5) (c : Fin 2) :
    ZCell d i ⊆ Subtype.val '' (![ZComp d true, ZComp d false] c) ↔
      (i.val < 3 ∨ (i = 3 ∧ c = 0) ∨ (i = 4 ∧ c = 1)) := by
  have hdisj_or_sub :
      (i.val < 3 ∨ (i = 3 ∧ c = 0) ∨ (i = 4 ∧ c = 1)) ∧
        ZCell d i ⊆ Subtype.val '' (![ZComp d true, ZComp d false] c) ∨
      ¬ (i.val < 3 ∨ (i = 3 ∧ c = 0) ∨ (i = 4 ∧ c = 1)) ∧
        (ZCell d i).Nonempty ∧
        Disjoint (Subtype.val '' (![ZComp d true, ZComp d false] c)) (ZCell d i) := by
    fin_cases i <;> fin_cases c
    · left; refine ⟨by simp, fun q hq => ⟨⟨q, hq.1.1⟩, hq.1.2.2, rfl⟩⟩
    · left; refine ⟨by simp, fun q hq => ⟨⟨q, hq.1.1⟩, hq.1.2.1.2, rfl⟩⟩
    · left; refine ⟨by simp, fun q hq => ⟨⟨q, hq.1.1⟩, hq.1.2.2, rfl⟩⟩
    · left; refine ⟨by simp, fun q hq => ⟨⟨q, hq.1.1⟩, hq.1.2.1.2, rfl⟩⟩
    · left; refine ⟨by simp, fun q hq => ⟨⟨q, hq.1.1⟩, hq.1.2.2, rfl⟩⟩
    · left; refine ⟨by simp, fun q hq => ⟨⟨q, hq.1.1⟩, hq.1.2.1, rfl⟩⟩
    · left; refine ⟨by simp, fun q hq => ⟨⟨q, hq.1.1⟩, hq.1.2, rfl⟩⟩
    · right; refine ⟨by simp, ?_, ?_⟩
      · have h4d : (4 : Fin 12) ≠ d := by
          rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
        refine ⟨stdPt 4, ⟨stdPt_mem_ZVar d 4 h4d (by simp), ?_⟩, fun h3 => ?_⟩
        · rw [stdPt, mem_coordZero_mk]; simp
        · have := h3.2.1; rw [stdPt, mem_coordZero_mk] at this; simp at this
      · rw [Set.disjoint_left]; rintro _ ⟨⟨q, hqZ⟩, hq4, rfl⟩ hqC
        exact hqC.2 ⟨hqZ, hq4, hqC.1.2⟩
    · right; refine ⟨by simp, ?_, ?_⟩
      · have h8d : (8 : Fin 12) ≠ d := by
          rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
        refine ⟨stdPt 8, stdPt_mem_ZVar d 8 h8d (by simp), fun h4 => ?_⟩
        have := h4.2; rw [stdPt, mem_coordZero_mk] at this; simp at this
      · rw [Set.disjoint_left]; rintro _ ⟨⟨q, hqZ⟩, hq8, rfl⟩ hqC
        exact hqC.2 ⟨hqZ, hq8⟩
    · left; refine ⟨by simp, fun q hq => ?_⟩
      induction q using Projectivization.ind with | h v hv =>
      have hv8 : v 8 ≠ 0 := fun h0 => hq.2 ⟨hq.1, (mem_coordZero_mk 8 v hv).mpr h0⟩
      have hV2 : Projectivization.mk ℂ v hv ∈ ZCompSet false :=
        hq.1.1.resolve_left fun hV1 => hv8 (((mem_ZCompSet_mk true v hv).mp hV1).2 0)
      exact ⟨⟨_, hq.1⟩, (mem_ZComp_iff d false ⟨_, hq.1⟩).mpr hV2, rfl⟩
  rcases hdisj_or_sub with ⟨hp, hs⟩ | ⟨hnp, ⟨q, hq⟩, hdisj⟩
  · exact ⟨fun _ => hp, fun _ => hs⟩
  · exact ⟨fun hs => (Set.disjoint_left.mp hdisj (hs hq) hq).elim, fun hp => (hnp hp).elim⟩

noncomputable def ZPaving (d : Fin 12) (hd : d = 0 ∨ d = 1) :
    CompatibleAffinePaving (ZVar d) where
  steps := 5
  filt := ZFilt d
  filt_zero := rfl
  filt_last := rfl
  filt_mono := ZFilt_mono d
  filt_closed := ZFilt_closed d
  numCells := fun _ => 1
  cellDim := fun i _ => ![1, 1, 1, 2, 2] i
  cell := fun i _ => ZCell d i
  stratum_eq := fun i => by ext p; simp [ZCell]
  cell_pairwise_disjoint := fun _ j₁ j₂ h => (h (Subsingleton.elim j₁ j₂)).elim
  cell_closed_in_stratum := fun i _ =>
    ⟨Set.Subset.rfl, Set.univ, isProjZariskiClosed_univ 11, by simp [ZCell]⟩
  cell_affine := fun i _ => ZCell_affine d hd i
  numComps := 2
  comp := ![ZComp d true, ZComp d false]
  comp_injective := by
    intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      have h4d : (4 : Fin 12) ≠ d := by
        rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
      have h4Z := stdPt_mem_ZVar d 4 h4d (by simp)
      have h1 : (⟨stdPt 4, h4Z⟩ : ZVar d) ∈ ZComp d true := by
        change stdPt 4 ∈ coordZero 8; rw [stdPt, mem_coordZero_mk]; simp
      have h2 : (⟨stdPt 4, h4Z⟩ : ZVar d) ∉ ZComp d false := by
        change stdPt 4 ∉ coordZero 4; rw [stdPt, mem_coordZero_mk]; simp
      have hne' : ZComp d true ≠ ZComp d false := fun he => h2 (he ▸ h1)
      exact (hne' (by first | exact hab | exact hab.symm)).elim
  comp_range := by
    rw [ZVar_irreducibleComponents d hd]
    ext S; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp [← hi], ?_⟩
    rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  comp_compatible := by
    intro c i _ ⟨p, hpU, hpC⟩
    by_contra hnsub
    have hcond : ¬ (i.val < 3 ∨ (i = 3 ∧ c = 0) ∨ (i = 4 ∧ c = 1)) :=
      fun hc => hnsub ((ZCell_sub_ZComp_iff d hd i c).mpr hc)
    fin_cases i <;> fin_cases c <;> simp at hcond
    · rcases hpU with ⟨⟨q, hqZ⟩, hq4, rfl⟩
      exact hpC.2 ⟨hqZ, hq4, hpC.1.2⟩
    · rcases hpU with ⟨⟨q, hqZ⟩, hq8, rfl⟩
      exact hpC.2 ⟨hqZ, hq8⟩

lemma dP7Chart8_eval_zero (m : Fin 5) (r : Fin 8)
    (hr : r ≠ match m with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3) :
    eval (0 : Fin 2 → ℂ) (dP7Chart8 m r) = 0 := by
  fin_cases m <;> fin_cases r <;> first | exact (hr rfl).elim | simp [dP7Chart8]

lemma dP7Chart12_eval_zero (b : Bool) (m : Fin 5) (j : Fin 12)
    (hj : j ≠ (chartCoords b m).1) :
    eval (0 : Fin 2 → ℂ) (dP7Chart12 b m j) = 0 := by
  dsimp only [dP7Chart12, pack12]
  split_ifs with h4 h8 hb hb
  · refine dP7Chart8_eval_zero m ⟨j.val, by omega⟩ fun heq => hj ?_
    have hv := congrArg Fin.val heq
    cases b <;> fin_cases m <;> exact Fin.ext (by simp [chartCoords] at hv ⊢; omega)
  · refine dP7Chart8_eval_zero m ⟨j.val, h8⟩ fun heq => hj ?_
    have hv := congrArg Fin.val heq
    subst hb; fin_cases m <;> exact Fin.ext (by simp [chartCoords] at hv ⊢; omega)
  · exact map_zero _
  · exact map_zero _
  · refine dP7Chart8_eval_zero m ⟨j.val - 4, by omega⟩ fun heq => hj ?_
    have hv := congrArg Fin.val heq
    cases b
    · fin_cases m <;> exact Fin.ext (by simp [chartCoords] at hv ⊢; omega)
    · exact (hb rfl).elim

lemma ZVar_line23_irred (d : Fin 12) (h2d : (2 : Fin 12) ≠ d) :
    @IsIrreducible (ZVar d) (zariskiTopology (ZVar d))
      {x | x.1 ∈ coordZero 0 ∩ coordZero 1 ∩ coordZero 4 ∩ coordZero 8} := by
  let LX : Set (ZVar d) := {x | x.1 ∈ coordZero 0 ∩ coordZero 1 ∩ coordZero 4 ∩ coordZero 8}
  let PL := linePoly12 2 3
  have hPnz : ∀ x : Fin 1 → ℂ, (fun k => eval x (PL k)) ≠ 0 := fun x h =>
    one_ne_zero (by simpa [PL, linePoly12] using congrFun h 2 : (1 : ℂ) = 0)
  refine isZariskiIrreducible_of_dense_poly LX PL hPnz ?_ ?_
  · intro x
    have hZ : Projectivization.mk ℂ _ (hPnz x) ∈ ZVar d := by
      refine ⟨Or.inl ?_, ?_⟩
      · rw [mem_ZCompSet_mk]
        refine ⟨by simp [PL, linePoly12, dP7Eqs, wIdx12, pIdx12],
          fun r => by fin_cases r <;> simp [PL, linePoly12, qIdx12]⟩
      · rw [Set.mem_singleton_iff, mk_eq_stdPt_iff]; push Not
        exact ⟨2, h2d, by simp [PL, linePoly12]⟩
    refine ⟨hZ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
      (rw [mem_coordZero_mk]; simp [PL, linePoly12])
  · rintro F ⟨S, hS, rfl⟩ hall ⟨p, hp⟩ ⟨⟨⟨hv0', hv1'⟩, hv4'⟩, hv8'⟩
    induction p using Projectivization.ind with | h v hv =>
    rw [mem_coordZero_mk] at hv0' hv1' hv4' hv8'
    obtain ⟨hge4, _, _, _⟩ := boundary_of_p0_q0 hv hp.1 hv4' hv8'
    have hcl : IsClosed {w : Fin 12 → ℂ | ∀ f ∈ S, eval w f = 0} :=
      by simpa only [Set.ofPred_forall] using isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_eq (mvPoly_continuous_eval f) continuous_const
    rw [mem_homogZeroLocus_mk hS]
    have hmemP : ∀ (t : ℂ) (ht : t ≠ 0) (c : ℂ),
        (fun k : Fin 12 => if k = 2 then t else if k = 3 then c else 0) ∈
          {w : Fin 12 → ℂ | ∀ f ∈ S, eval w f = 0} := by
      intro t ht c f hf
      obtain ⟨deg, hdeg⟩ := hS f hf
      have hsc : (fun k : Fin 12 => if k = 2 then t else if k = 3 then c else 0) =
          t • (fun k => eval ![c / t] (PL k)) := by
        ext k; fin_cases k <;> simp [PL, linePoly12, mul_div_cancel₀ _ ht]
      rw [hsc, isHomogeneous_eval_smul hdeg,
        (mem_homogZeroLocus_mk hS _ (hPnz ![c / t])).mp (hall ![c / t]) f hf, mul_zero]
    have hv_eq : v = fun k : Fin 12 => if k = 2 then v 2 else if k = 3 then v 3 else 0 := by
      ext k; by_cases hk4 : 4 ≤ k.val
      · have hk2 : k ≠ 2 := fun h => by subst h; change 4 ≤ 2 at hk4; omega
        have hk3 : k ≠ 3 := fun h => by subst h; change 4 ≤ 3 at hk4; omega
        simp [hk2, hk3, hge4 k hk4]
      · fin_cases k <;> simp_all
    by_cases hv2 : v 2 ≠ 0
    · rw [hv_eq]; exact hmemP (v 2) hv2 (v 3)
    · push Not at hv2
      let γ (n : ℕ) : Fin 12 → ℂ := fun k =>
        if k = 2 then ((n + 1 : ℂ)⁻¹) else if k = 3 then v 3 else 0
      have hlim : Filter.Tendsto γ Filter.atTop (nhds v) := by
        rw [tendsto_pi_nhds]; intro k
        conv_rhs => rw [hv_eq]
        dsimp only [γ]; split_ifs with hk2
        · simpa [hv2] using tendsto_inv_nat_succ_C
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      exact hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
        hmemP _ (inv_ne_zero (Nat.cast_add_one_ne_zero n)) (v 3))

lemma ZComp_krullDim (d : Fin 12) (hd : d = 0 ∨ d = 1) (b : Bool) :
    @topologicalKrullDim (ZComp d b)
      (@instTopologicalSpaceSubtype (ZVar d) (ZComp d b) (zariskiTopology (ZVar d))) = 2 := by
  let U := ZComp d b
  have h2d : (2 : Fin 12) ≠ d := by
    rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
  have h3d : (3 : Fin 12) ≠ d := by
    rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
  have h2Z : stdPt 2 ∈ ZVar d := stdPt_mem_ZVar d 2 h2d (by simp)
  have h3Z : stdPt 3 ∈ ZVar d := stdPt_mem_ZVar d 3 h3d (by simp)
  have h2U : (⟨stdPt 2, h2Z⟩ : ZVar d) ∈ U := by
    change stdPt 2 ∈ coordZero _; rw [stdPt, mem_coordZero_mk]; cases b <;> simp
  have h3U : (⟨stdPt 3, h3Z⟩ : ZVar d) ∈ U := by
    change stdPt 3 ∈ coordZero _; rw [stdPt, mem_coordZero_mk]; cases b <;> simp
  let kR : Fin 12 := if b then 4 else 8
  have hkRd : kR ≠ d := by
    cases b <;> rcases hd with rfl | rfl <;> exact Fin.ne_of_val_ne (by dsimp [kR]; norm_num)
  have hrZ : stdPt kR ∈ ZVar d := stdPt_mem_ZVar d kR hkRd (by cases b <;> simp [kR])
  have hrU : (⟨stdPt kR, hrZ⟩ : ZVar d) ∈ U := by
    change stdPt kR ∈ coordZero _; rw [stdPt, mem_coordZero_mk]; cases b <;> simp [kR]
  let FL : Set (ProjSpace 11) := coordZero 0 ∩ coordZero 1 ∩ coordZero 4 ∩ coordZero 8
  have hFL : IsProjZariskiClosed FL :=
    isProjZariskiClosed_inter (isProjZariskiClosed_inter
      (isProjZariskiClosed_inter (isProjZariskiClosed_coord (N :=
        11) 0) (isProjZariskiClosed_coord (N := 11) 1))
      (isProjZariskiClosed_coord (N := 11) 4)) (isProjZariskiClosed_coord (N := 11) 8)
  let LX : Set (ZVar d) := {x | x.1 ∈ FL}
  let L : Set U := {u | u.1.1 ∈ FL}
  have hLX_closed : @IsClosed (ZVar d) (zariskiTopology (ZVar d)) LX :=
    (isZariskiClosed_iff _ _).mpr ⟨FL, hFL, rfl⟩
  have hL_closed : @IsClosed U
      (@instTopologicalSpaceSubtype (ZVar d) U (zariskiTopology (ZVar d))) L := by
    let : TopologicalSpace (ZVar d) := zariskiTopology (ZVar d)
    exact hLX_closed.preimage continuous_subtype_val
  have hLX_irred : @IsIrreducible (ZVar d) (zariskiTopology (ZVar d)) LX :=
    ZVar_line23_irred d h2d
  have hL_irred : @IsIrreducible U
      (@instTopologicalSpaceSubtype (ZVar d) U (zariskiTopology (ZVar d))) L := by
    let : TopologicalSpace (ZVar d) := zariskiTopology (ZVar d)
    refine ⟨⟨⟨⟨stdPt 2, h2Z⟩, h2U⟩, by
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
          (change stdPt _ ∈ coordZero _; rw [stdPt, mem_coordZero_mk]; simp)⟩,
      isPreirreducible_iff_isClosed_union_isClosed.mpr fun A B hA hB hAB => ?_⟩
    rw [isClosed_induced_iff] at hA hB
    rcases hA with ⟨A', hA', rfl⟩; rcases hB with ⟨B', hB', rfl⟩
    have hsub : LX ⊆ A' ∪ B' := fun x hx => by
      have hxU : x ∈ U := by cases b; exact hx.1.2; exact hx.2
      exact hAB (show (⟨x, hxU⟩ : U) ∈ L from hx)
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp hLX_irred.2 A' B' hA' hB' hsub).imp
      (fun h u hu => h hu) (fun h u hu => h hu)
  have hp0L : (⟨⟨stdPt 2, h2Z⟩, h2U⟩ : U) ∈ L := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
      (change stdPt _ ∈ coordZero _; rw [stdPt, mem_coordZero_mk]; simp)
  have hqL : (⟨⟨stdPt 3, h3Z⟩, h3U⟩ : U) ∈ L := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
      (change stdPt _ ∈ coordZero _; rw [stdPt, mem_coordZero_mk]; simp)
  have hqp : (⟨⟨stdPt 3, h3Z⟩, h3U⟩ : U) ≠ ⟨⟨stdPt 2, h2Z⟩, h2U⟩ := fun h => by
    have h1 : stdPt (3 : Fin 12) = stdPt 2 := congrArg (fun u : U => u.1.1) h
    rw [stdPt, mk_eq_stdPt_iff] at h1
    exact one_ne_zero (by simpa using h1 3 (Fin.ne_of_val_ne (by norm_num)) : (1 : ℂ) = 0)
  have hr_notL : (⟨⟨stdPt kR, hrZ⟩, hrU⟩ : U) ∉ L := fun h => by
    cases b
    · have : stdPt kR ∈ coordZero 8 := h.2; rw [stdPt, mem_coordZero_mk] at this; simp [kR] at this
    · have : stdPt kR ∈ coordZero 4 := h.1.2
      rw [stdPt, mem_coordZero_mk] at this; simp [kR] at this
  refine krullDim_eq_two_of_charts U (ZComp_irred d hd b) ⟨⟨stdPt 2, h2Z⟩, h2U⟩ L
    hL_closed hL_irred hp0L ⟨⟨⟨stdPt 3, h3Z⟩, h3U⟩, hqL, hqp⟩
    ⟨⟨⟨stdPt kR, hrZ⟩, hrU⟩, hr_notL⟩ ?_
  intro u
  have huV : u.1.1 ∈ ZCompSet b := (mem_ZComp_iff d b u.1).mp u.2
  let vu := u.1.1.rep
  have hvu : vu ≠ 0 := u.1.1.rep_nonzero
  have hmku : Projectivization.mk ℂ vu hvu = u.1.1 := u.1.1.mk_rep
  obtain ⟨m, hvm⟩ := dP7Chart12_cover b hvu (hmku.symm ▸ huV)
  rcases hcc : chartCoords b m with ⟨k, a0, a1⟩
  have hco := dP7Chart12_coords b m
  rw [hcc] at hco hvm
  refine ⟨k, a0, a1, dP7Chart12 b m, hco.1, hco.2.1, hco.2.2, ?_, ?_, ?_⟩
  · intro v hv hmk
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (hmk.trans hmku.symm)
    rw [Units.smul_def] at hc
    rw [← hc]; exact mul_ne_zero c.ne_zero hvm
  · intro w v hv hmk hvk h
    have hwV : Projectivization.mk ℂ v hv ∈ ZCompSet b :=
      hmk.symm ▸ (mem_ZComp_iff d b w.1).mp w.2
    have hrec := dP7Chart12_recover b m hv hwV (by rwa [hcc])
    simp only [hcc] at hrec
    rw [← hmk, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v k)⁻¹ (inv_ne_zero hvk), ?_⟩
    rw [Units.smul_def]; ext j
    have hj := congrFun hrec j
    simp only [Pi.smul_apply, Units.val_mk0, smul_eq_mul] at hj ⊢
    rw [hj, inv_mul_cancel_left₀ hvk]
  · by_cases hkd : k = d
    · -- `G = {0}ᶜ`
      let I0 : Ideal (MvPolynomial (Fin 2) ℂ) :=
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))
      refine ⟨(MvPolynomial.zeroLocus ℂ I0)ᶜ,
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨I0, rfl⟩, fun x => ?_⟩
      have hx_open : x ∈ (MvPolynomial.zeroLocus ℂ I0)ᶜ ↔ x ≠ 0 := by
        rw [Set.mem_compl_iff]; refine not_congr ⟨fun h => ?_, fun h p hp => ?_⟩
        · ext r; fin_cases r
          · simpa using h (MvPolynomial.X 0) (Ideal.subset_span (by simp))
          · simpa using h (MvPolynomial.X 1) (Ideal.subset_span (by simp))
        · subst h; rcases Ideal.mem_span_pair.mp hp with ⟨p₀, p₁, rfl⟩; simp
      rw [hx_open]
      have hstd_iff : ∀ h : (fun j => eval x (dP7Chart12 b m j)) ≠ 0,
          Projectivization.mk ℂ _ h = stdPt d ↔ x = 0 := by
        intro h; rw [mk_eq_stdPt_iff, ← hkd]
        have ha0k : a0 ≠ k ∧ a1 ≠ k := by
          cases b <;> fin_cases m <;> simp only [chartCoords] at hcc <;>
            rcases hcc with ⟨rfl, rfl, rfl⟩ <;>
            exact ⟨Fin.ne_of_val_ne (by norm_num), Fin.ne_of_val_ne (by norm_num)⟩
        refine ⟨fun hall => ?_, fun hx0 j hjk => ?_⟩
        · ext r; fin_cases r
          · simpa [hco.2.1] using hall a0 ha0k.1
          · simpa [hco.2.2] using hall a1 ha0k.2
        · subst hx0; exact dP7Chart12_eval_zero b m j (by rwa [hcc])
      constructor
      · intro hne h
        have hV := dP7Chart12_mem b m x
        have hZ : Projectivization.mk ℂ _ h ∈ ZVar d :=
          ⟨by cases b; exact Or.inr hV; exact Or.inl hV,
           fun hs => hne ((hstd_iff h).mp hs)⟩
        exact ⟨hZ, (mem_ZComp_iff d b ⟨_, hZ⟩).mpr hV⟩
      · intro hall hx0
        obtain ⟨hZ, _⟩ := hall (dP7Chart12_nz b m x)
        exact hZ.2 ((hstd_iff _).mpr hx0)
    · refine ⟨Set.univ, @isOpen_univ _ affine2Zariski, fun x => ?_⟩
      simp only [Set.mem_univ, true_iff]; intro h
      have hV := dP7Chart12_mem b m x
      have hZ : Projectivization.mk ℂ _ h ∈ ZVar d :=
        ⟨by cases b; exact Or.inr hV; exact Or.inl hV, fun hs => by
          have := (mk_eq_stdPt_iff d _ h).mp hs k hkd
          simp [hco.1] at this⟩
      exact ⟨hZ, (mem_ZComp_iff d b ⟨_, hZ⟩).mpr hV⟩

noncomputable abbrev PA : CompatibleAffinePaving ZA := ZPaving 1 (Or.inr rfl)
noncomputable abbrev PB : CompatibleAffinePaving ZB := ZPaving 0 (Or.inl rfl)

lemma samePavingData_PA_PB : SamePavingData PA PB := by
  refine ⟨rfl, fun _ => Equiv.refl _, Equiv.refl _, ?_, fun _ _ => rfl, ?_⟩
  · intro c; fin_cases c
    · exact (ZComp_krullDim 1 (Or.inr rfl) true).trans
        (ZComp_krullDim 0 (Or.inl rfl) true).symm
    · exact (ZComp_krullDim 1 (Or.inr rfl) false).trans
        (ZComp_krullDim 0 (Or.inl rfl) false).symm
  · intro i _ c
    fin_cases c
    · exact (ZCell_sub_ZComp_iff 1 (Or.inr rfl) i 0).trans
        (ZCell_sub_ZComp_iff 0 (Or.inl rfl) i 0).symm
    · exact (ZCell_sub_ZComp_iff 1 (Or.inr rfl) i 1).trans
        (ZCell_sub_ZComp_iff 0 (Or.inl rfl) i 1).symm

/-! ### `1 ≤ b₁(Z_A)` via a continuous circle map -/

lemma ZA_rank_one :
    (1 : Cardinal) ≤ @singularCohomologyRank ZA (analyticSubspaceTopology ZA) 1 := by
  let : TopologicalSpace (ProjSpace 11) := projAnalyticTopology 11
  let : TopologicalSpace ZA := analyticSubspaceTopology ZA
  let SubV := {w : Fin 12 → ℂ // w ≠ 0}
  let E : Finset (Fin 12) := Finset.univ.erase 1
  let den (v : SubV) : ℝ := ∑ j ∈ E, ‖v.1 j‖
  have hden_pos : ∀ v : SubV, Projectivization.mk ℂ v.1 v.2 ∈ ZA → 0 < den v := by
    intro v hvZ
    have hne : ¬ ∀ j ≠ (1 : Fin 12), v.1 j = 0 := by
      rw [← mk_eq_stdPt_iff 1 v.1 v.2]; exact hvZ.2
    push Not at hne; rcases hne with ⟨j, hj1, hvj⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hvj)
      (Finset.single_le_sum (fun r _ => norm_nonneg (v.1 r))
        (Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩))
  let θ (v : SubV) : ℝ := ‖v.1 0‖ / den v
  have hθ_cont : ContinuousOn θ {v : SubV | Projectivization.mk ℂ v.1 v.2 ∈ ZA} :=
    ((continuous_apply 0).comp continuous_subtype_val).norm.continuousOn.div
      (continuous_finsetSum E fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).norm).continuousOn
      fun v hv => (hden_pos v hv).ne'
  classical
  let g (v : SubV) : Circle :=
    if v.1 8 = 0 then Circle.exp (Real.pi * θ v) else Circle.exp (Real.pi * (2 - θ v))
  have hsc : ∀ (c : ℂˣ) (v : SubV),
      g ⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ = g v := by
    intro c v
    have hθs : θ ⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ = θ v := by
      simp only [θ, den, Pi.smul_apply, norm_smul, ← Finset.mul_sum,
        mul_div_mul_left _ _ (norm_ne_zero_iff.mpr c.ne_zero)]
    simp only [g, Pi.smul_apply, smul_eq_mul, mul_eq_zero_iff_left c.ne_zero, hθs]
  have hg_cont : ContinuousOn g {v : SubV | Projectivization.mk ℂ v.1 v.2 ∈ ZA} := by
    refine continuousOn_of_closed_cover (A := {v : SubV | v.1 8 = 0})
      (B := {v : SubV | v.1 4 = 0})
      (fA := fun v => Circle.exp (Real.pi * θ v))
      (fB := fun v => Circle.exp (Real.pi * (2 - θ v)))
      (fun v hv => by
        rcases hv.1 with h1 | h2
        · exact Or.inl (((mem_ZCompSet_mk true v.1 v.2).mp h1).2 0)
        · exact Or.inr (((mem_ZCompSet_mk false v.1 v.2).mp h2).2 0))
      (isClosed_eq ((continuous_apply 8).comp continuous_subtype_val) continuous_const)
      (isClosed_eq ((continuous_apply 4).comp continuous_subtype_val) continuous_const)
      (Circle.exp.continuous.comp_continuousOn
        (continuousOn_const.mul (hθ_cont.mono Set.inter_subset_left)))
      (Circle.exp.continuous.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.sub (hθ_cont.mono Set.inter_subset_left))))
      (fun v ⟨_, hv8⟩ => if_pos hv8) ?_
    rintro v ⟨hvZ, hv4⟩
    dsimp only [g]; split_ifs with hv8
    · obtain ⟨hge4, h03, h02, _⟩ := boundary_of_p0_q0 v.2 hvZ.1 hv4 hv8
      by_cases hv0 : v.1 0 = 0
      · have hθ0 : θ v = 0 := by simp [θ, hv0]
        rw [hθ0]; exact (circle_exp_eq_iff _ _).mpr ⟨-1, by push_cast; ring⟩
      · have hv2 : v.1 2 = 0 := (mul_eq_zero.mp h02).resolve_left hv0
        have hv3 : v.1 3 = 0 := (mul_eq_zero.mp h03).resolve_left hv0
        have hden0 : den v = ‖v.1 0‖ := by
          refine Finset.sum_eq_single 0 (fun j hj hj0 => ?_) (fun hno => (hno (by simp [E])).elim)
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          by_cases hj4 : 4 ≤ j.val
          · simp [hge4 j hj4]
          · fin_cases j <;> simp_all
        have hθ1 : θ v = 1 := by simp [θ, hden0, div_self (norm_ne_zero_iff.mpr hv0)]
        rw [hθ1]; congr 1; ring
    · rfl
  obtain ⟨f, hf, hfeq⟩ := proj_lift_continuous g hsc hg_cont
  let arc8 (t : ℝ) : Fin 8 → ℝ :=
    ![t ^ 2, t, 1 - t, (1 - t) ^ 2, t ^ 2 * (1 - t) ^ 2, t ^ 2 * (1 - t),
      t * (1 - t) ^ 2, t * (1 - t)]
  let arcVec (b : Bool) (t : ℝ) : Fin 12 → ℂ :=
    pack12 0 b (fun j => (arc8 t j : ℂ))
  have harc_nz (b : Bool) (t : ℝ) : arcVec b t ≠ 0 := fun h => by
    have h1 : t = 0 := by simpa [arcVec, pack12, arc8] using congrFun h 1
    have h2 : 1 - t = 0 := Complex.ofReal_eq_zero.mp
      (by simpa [arcVec, pack12, arc8] using congrFun h 2)
    linarith
  have harc_mem (b : Bool) (t : ℝ) :
      Projectivization.mk ℂ (arcVec b t) (harc_nz b t) ∈ ZA := by
    have hV : Projectivization.mk ℂ (arcVec b t) (harc_nz b t) ∈ ZCompSet b := by
      rw [mem_ZCompSet_mk]
      refine ⟨?_, fun i => by cases b <;> fin_cases i <;> rfl⟩
      have hw : (fun i => arcVec b t (wIdx12 i)) =
          ![((t ^ 2 : ℝ) : ℂ), t, ((1 - t : ℝ) : ℂ), (((1 - t) ^ 2 : ℝ) : ℂ)] := by
        ext i; fin_cases i <;> simp [arcVec, pack12, arc8, wIdx12]
      have hp : (fun i => arcVec b t ((if b then pIdx12 else qIdx12) i)) =
          ![((t ^ 2 * (1 - t) ^ 2 : ℝ) : ℂ), ((t ^ 2 * (1 - t) : ℝ) : ℂ),
            ((t * (1 - t) ^ 2 : ℝ) : ℂ), ((t * (1 - t) : ℝ) : ℂ)] := by
        ext i; cases b <;> fin_cases i <;> simp [arcVec, pack12, arc8, pIdx12, qIdx12]
      rw [hw, hp]; dsimp only [dP7Eqs]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    refine ⟨by cases b; exact Or.inr hV; exact Or.inl hV, fun hs => ?_⟩
    have h0 := (mk_eq_stdPt_iff 1 _ (harc_nz b t)).mp hs 0 (Fin.ne_of_val_ne (by norm_num))
    have h2 := (mk_eq_stdPt_iff 1 _ (harc_nz b t)).mp hs 2 (Fin.ne_of_val_ne (by norm_num))
    have ht0 : t ^ 2 = 0 := by simpa [arcVec, pack12, arc8] using h0
    have ht1 : 1 - t = 0 := Complex.ofReal_eq_zero.mp (by simpa [arcVec, pack12, arc8] using h2)
    nlinarith
  have harc_cont (b : Bool) : Continuous (arcVec b) := by
    have h8 : ∀ j : Fin 8, Continuous (fun t : ℝ => (arc8 t j : ℂ)) := fun j =>
      Complex.continuous_ofReal.comp (by
        fin_cases j <;> dsimp only [arc8, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> fun_prop)
    refine continuous_pi fun k => ?_
    dsimp only [arcVec, pack12]; split_ifs <;> first | exact h8 _ | exact continuous_const
  let D (t : ℝ) : ℝ :=
    t ^ 2 + (1 - t) + (1 - t) ^ 2 + t ^ 2 * (1 - t) ^ 2 + t ^ 2 * (1 - t) +
      t * (1 - t) ^ 2 + t * (1 - t)
  have hD_pos (s : unitInterval) : 0 < D s.1 := by
    have h0 := s.2.1; have h1 : 0 ≤ 1 - s.1 := sub_nonneg.mpr s.2.2
    have hsq : 0 < s.1 ^ 2 + (1 - s.1) ^ 2 := by nlinarith
    have hp1 : 0 ≤ s.1 ^ 2 * (1 - s.1) ^ 2 := by positivity
    have hp2 : 0 ≤ s.1 ^ 2 * (1 - s.1) := by positivity
    have hp3 : 0 ≤ s.1 * (1 - s.1) ^ 2 := by positivity
    have hp4 : 0 ≤ s.1 * (1 - s.1) := by positivity
    dsimp only [D]; linarith
  have hden_arc (b : Bool) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      den ⟨arcVec b t, harc_nz b t⟩ = D t := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hnn : ∀ j : Fin 8, ‖(arc8 t j : ℂ)‖ = arc8 t j := fun j => by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      fin_cases j <;> (dsimp [arc8]; positivity)
    have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin 12))
      (fun j => ‖arcVec b t j‖) (Finset.mem_univ 1)
    change ‖arcVec b t 1‖ + den ⟨arcVec b t, harc_nz b t⟩ = _ at hsum
    have htot : (∑ j : Fin 12, ‖arcVec b t j‖) = t + D t := by
      have ha : ∀ j : Fin 8, ‖(arc8 t j : ℂ)‖ = arc8 t j := hnn
      have h8 : (∑ j : Fin 8, arc8 t j) = t + D t := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, arc8, D]; dsimp; ring
      rw [← h8]
      cases b <;>
        (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, arcVec, pack12];
         dsimp; simp only [ha, norm_zero]; ring)
    have h1n : ‖arcVec b t 1‖ = t := hnn 1
    linarith
  have hq : Continuous (fun v : SubV => Projectivization.mk ℂ v.1 v.2) := continuous_coinduced_rng
  let γ₁ : C(unitInterval, ZA) :=
    ⟨fun s => ⟨Projectivization.mk ℂ (arcVec true s.1) (harc_nz true s.1), harc_mem true s.1⟩,
     (hq.comp (((harc_cont true).comp continuous_subtype_val).subtype_mk fun s => harc_nz true
       s.1)).subtype_mk fun s => harc_mem true s.1⟩
  let γ₂ : C(unitInterval, ZA) :=
    ⟨fun s => ⟨Projectivization.mk ℂ (arcVec false (1 - s.1)) (harc_nz false (1 - s.1)),
       harc_mem false (1 - s.1)⟩,
     (hq.comp (((harc_cont false).comp
       (continuous_const.sub continuous_subtype_val)).subtype_mk fun s => harc_nz false (1 -
         s.1))).subtype_mk fun s => harc_mem false (1 - s.1)⟩
  have hD_cont : Continuous D := by dsimp only [D]; fun_prop
  let g₁ : C(unitInterval, ℝ) :=
    ⟨fun s => s.1 ^ 2 / D s.1,
     (continuous_subtype_val.pow 2).div (hD_cont.comp continuous_subtype_val)
       fun s => (hD_pos s).ne'⟩
  let g₂ : C(unitInterval, ℝ) :=
    ⟨fun s => 2 - (1 - s.1) ^ 2 / D (1 - s.1),
     continuous_const.sub <| ((continuous_const.sub continuous_subtype_val).pow 2).div
       (hD_cont.comp (continuous_const.sub continuous_subtype_val))
       fun s => (hD_pos (unitInterval.symm s)).ne'⟩
  refine one_le_rank_one_of_circle ⟨f, hf⟩ γ₁ γ₂ g₁ g₂ ?_ ?_
    (by simp [g₁, D]) (by simp [g₁, D]) (by simp [g₂, D]; norm_num) (by simp [g₂, D]) ?_ ?_
  · apply Subtype.ext; dsimp only [γ₁, γ₂, ContinuousMap.coe_mk]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨1, by ext k; fin_cases k <;> simp [arcVec, pack12, arc8]⟩
  · apply Subtype.ext; dsimp only [γ₁, γ₂, ContinuousMap.coe_mk]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨1, by ext k; fin_cases k <;> simp [arcVec, pack12, arc8]⟩
  · intro s
    change f ⟨Projectivization.mk ℂ (arcVec true s.1) _, _⟩ = _
    rw [hfeq]
    have h8z : arcVec true s.1 8 = 0 := rfl
    have h0n : ‖arcVec true s.1 0‖ = s.1 ^ 2 := by
      change ‖((s.1 ^ 2 : ℝ) : ℂ)‖ = s.1 ^ 2
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    simp only [g, h8z, ↓reduceIte, θ, h0n, hden_arc true s.1 s.2.1 s.2.2, g₁,
      ContinuousMap.coe_mk]
  · intro s
    change f ⟨Projectivization.mk ℂ (arcVec false (1 - s.1)) _, _⟩ = _
    rw [hfeq]
    set t : ℝ := 1 - s.1
    have ht0 : 0 ≤ t := sub_nonneg.mpr s.2.2
    have ht1 : t ≤ 1 := by linarith [s.2.1]
    have h0n : ‖arcVec false t 0‖ = t ^ 2 := by
      change ‖((t ^ 2 : ℝ) : ℂ)‖ = t ^ 2
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hθt : θ ⟨arcVec false t, harc_nz false t⟩ = t ^ 2 / D t := by
      dsimp only [θ]; rw [h0n, hden_arc false t ht0 ht1]
    dsimp only [g]; split_ifs with h8
    · have h0 : t ^ 2 * (1 - t) ^ 2 = 0 := Complex.ofReal_eq_zero.mp h8
      rcases mul_eq_zero.mp h0 with ha | hb
      · have ht : t = 0 := eq_zero_of_pow_eq_zero ha
        rw [hθt]; simp only [g₂, ContinuousMap.coe_mk, show 1 - s.1 = t from rfl, ht, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
        exact (circle_exp_eq_iff _ _).mpr ⟨-1, by push_cast; ring⟩
      · have ht : t = 1 := by linarith [eq_zero_of_pow_eq_zero hb]
        have hs0 : s.1 = 0 := by linarith [show 1 - s.1 = t from rfl]
        rw [hθt]; simp only [g₂, ContinuousMap.coe_mk, ht, hs0, sub_zero, one_pow, D,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_self,
          div_one]
        congr 1; ring
    · simp only [hθt, g₂, ContinuousMap.coe_mk, show 1 - s.1 = t from rfl]

/-! ### `b₁(Z_B) = 0` via a 5-set contractible open cover -/

def goodWt (wt : Fin 8 → ℕ) : Prop :=
  2 * wt 5 = wt 4 + wt 0 ∧
  2 * wt 6 = wt 4 + wt 3 ∧
  2 * wt 7 = wt 0 + wt 3 ∧
  wt 4 + wt 7 = wt 5 + wt 6 ∧
  wt 5 + wt 7 = wt 4 + wt 1 ∧
  wt 6 + wt 7 = wt 4 + wt 2 ∧
  wt 0 + wt 7 = wt 5 + wt 1 ∧
  wt 3 + wt 7 = wt 6 + wt 2 ∧
  wt 0 + wt 2 = wt 1 + wt 7 ∧
  wt 1 + wt 3 = wt 2 + wt 7 ∧
  wt 5 + wt 2 = 2 * wt 7 ∧
  wt 6 + wt 1 = 2 * wt 7 ∧
  wt 5 + wt 3 = wt 6 + wt 7 ∧
  wt 6 + wt 0 = wt 5 + wt 7

def wt12 (wt : Fin 8 → ℕ) : Fin 12 → ℕ := fun k =>
  if h : k.val < 8 then wt ⟨k.val, h⟩ else wt ⟨k.val - 4, by omega⟩

noncomputable def wtScale (wt : Fin 8 → ℕ) (s : ℝ) (v : Fin 12 → ℂ) : Fin 12 → ℂ :=
  fun k => ((s ^ wt12 wt k : ℝ) : ℂ) * v k

lemma wtScale_dP7 {wt : Fin 8 → ℕ} (hwt : goodWt wt) (s : ℝ) {w p : Fin 4 → ℂ}
    (hd : dP7Eqs w p) :
    dP7Eqs (fun i => ((s ^ wt ⟨i.val, by omega⟩ : ℝ) : ℂ) * w i)
      (fun i => ((s ^ wt ⟨i.val + 4, by omega⟩ : ℝ) : ℂ) * p i) := by
  rcases hwt with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩
  rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  have hmul (a b c d : ℕ) (he : a + b = c + d) (x y z u : ℂ) (hxy : x * y = z * u) :
      ((s ^ a : ℝ) : ℂ) * x * (((s ^ b : ℝ) : ℂ) * y) =
      ((s ^ c : ℝ) : ℂ) * z * (((s ^ d : ℝ) : ℂ) * u) := by
    have hp : ((s ^ a : ℝ) : ℂ) * ((s ^ b : ℝ) : ℂ) =
        ((s ^ c : ℝ) : ℂ) * ((s ^ d : ℝ) : ℂ) := by
      push_cast; rw [← pow_add, ← pow_add, he]
    calc ((s ^ a : ℝ) : ℂ) * x * (((s ^ b : ℝ) : ℂ) * y)
        = (((s ^ a : ℝ) : ℂ) * ((s ^ b : ℝ) : ℂ)) * (x * y) := by ring
      _ = (((s ^ c : ℝ) : ℂ) * ((s ^ d : ℝ) : ℂ)) * (z * u) := by rw [hp, hxy]
      _ = ((s ^ c : ℝ) : ℂ) * z * (((s ^ d : ℝ) : ℂ) * u) := by ring
  dsimp only [dP7Eqs]
  simp only [sq] at h1 h2 h3 h11 h12 ⊢
  exact ⟨hmul _ _ _ _ (by change wt 5 + wt 5 = wt 4 + wt 0; omega) _ _ _ _ h1,
    hmul _ _ _ _ (by change wt 6 + wt 6 = wt 4 + wt 3; omega) _ _ _ _ h2,
    hmul _ _ _ _ (by change wt 7 + wt 7 = wt 0 + wt 3; omega) _ _ _ _ h3,
    hmul _ _ _ _ e4 _ _ _ _ h4,
    hmul _ _ _ _ e5 _ _ _ _ h5, hmul _ _ _ _ e6 _ _ _ _ h6,
    hmul _ _ _ _ e7 _ _ _ _ h7, hmul _ _ _ _ e8 _ _ _ _ h8,
    hmul _ _ _ _ e9 _ _ _ _ h9, hmul _ _ _ _ e10 _ _ _ _ h10,
    hmul _ _ _ _ (by change wt 5 + wt 2 = wt 7 + wt 7; omega) _ _ _ _ h11,
    hmul _ _ _ _ (by change wt 6 + wt 1 = wt 7 + wt 7; omega) _ _ _ _ h12,
    hmul _ _ _ _ e13 _ _ _ _ h13, hmul _ _ _ _ e14 _ _ _ _ h14⟩

lemma wtScale_mem_ZBar {wt : Fin 8 → ℕ} (hwt : goodWt wt) (s : ℝ) {v : Fin 12 → ℂ}
    (hv : v ≠ 0) (hZ : Projectivization.mk ℂ v hv ∈ ZBar)
    (hws : wtScale wt s v ≠ 0) :
    Projectivization.mk ℂ (wtScale wt s v) hws ∈ ZBar := by
  rcases hZ with h1 | h2
  · left
    rcases (mem_ZCompSet_mk true v hv).mp h1 with ⟨hd, hq⟩
    rw [mem_ZCompSet_mk]
    refine ⟨?_, fun i => by dsimp only [wtScale]; rw [hq i, mul_zero]⟩
    convert wtScale_dP7 hwt s hd using 1
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
  · right
    rcases (mem_ZCompSet_mk false v hv).mp h2 with ⟨hd, hp⟩
    rw [mem_ZCompSet_mk]
    refine ⟨?_, fun i => by dsimp only [wtScale]; rw [hp i, mul_zero]⟩
    convert wtScale_dP7 hwt s hd using 1
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl

def ZBOpen (k : Fin 12) : Set ZB := {x | x.1 ∉ coordZero k}

lemma isOpen_ZBOpen (k : Fin 12) :
    @IsOpen ZB (analyticSubspaceTopology ZB) (ZBOpen k) := by
  let : TopologicalSpace (ProjSpace 11) := projAnalyticTopology 11
  let : TopologicalSpace ZB := analyticSubspaceTopology ZB
  have h1 := isAnalyticOpen_coord_ne k
  convert h1.preimage (continuous_subtype_val : Continuous (Subtype.val : ZB →
    ProjSpace 11)) using 1
  ext ⟨p, hp⟩; induction p using Projectivization.ind with | h v hv =>
  simp only [ZBOpen, Set.mem_ofPred_eq, mem_coordZero_mk, Set.mem_preimage]
  refine ⟨fun h w hw hmk => ?_, fun h => h v hv rfl⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  rw [Units.smul_def] at hc
  intro hwk; apply h; have hck := congrFun hc k
  simp only [Pi.smul_apply, smul_eq_mul] at hck
  exact (mul_eq_zero.mp (hck.trans hwk)).resolve_left c.ne_zero

lemma wtScale_homotopy {wt : Fin 8 → ℕ} (hwt : goodWt wt) (k : Fin 12) (hk0 : k ≠ 0)
    (hwtk : wt12 wt k = 0) :
    let : TopologicalSpace ZB := analyticSubspaceTopology ZB
    ∃ H : C(unitInterval × ZBOpen k, ZBOpen k),
      (∀ (s : unitInterval) (v : Fin 12 → ℂ) (hv : v ≠ 0)
        (hZ : Projectivization.mk ℂ v hv ∈ ZB) (hO : (⟨_, hZ⟩ : ZB) ∈ ZBOpen k)
        (hws : wtScale wt s.1 v ≠ 0),
          (H (s, ⟨⟨_, hZ⟩, hO⟩)).1.1 = Projectivization.mk ℂ (wtScale wt s.1 v) hws) ∧
      (∀ x, H (1, x) = x) := by
  let : TopologicalSpace (ProjSpace 11) := projAnalyticTopology 11
  let : TopologicalSpace ZB := analyticSubspaceTopology ZB
  have hws_k (s : ℝ) (v : Fin 12 → ℂ) : wtScale wt s v k = v k := by
    simp [wtScale, hwtk]
  have hws_nz (s : ℝ) {v : Fin 12 → ℂ} (hvk : v k ≠ 0) : wtScale wt s v ≠ 0 := fun h =>
    hvk (by simpa [hws_k] using congrFun h k)
  have hws_ZB (s : ℝ) {v : Fin 12 → ℂ} (hv : v ≠ 0) (hZ : Projectivization.mk ℂ v hv ∈ ZB)
      (hvk : v k ≠ 0) :
      Projectivization.mk ℂ (wtScale wt s v) (hws_nz s hvk) ∈ ZB :=
    ⟨wtScale_mem_ZBar hwt s hv hZ.1 _, fun hs =>
      hvk (by simpa [hws_k] using (mk_eq_stdPt_iff 0 _ _).mp hs k hk0)⟩
  have hws_O (s : ℝ) {v : Fin 12 → ℂ} (hv : v ≠ 0) (hZ : Projectivization.mk ℂ v hv ∈ ZB)
      (hvk : v k ≠ 0) :
      (⟨Projectivization.mk ℂ (wtScale wt s v) (hws_nz s hvk), hws_ZB s hv hZ hvk⟩ : ZB) ∈
        ZBOpen k := by
    change Projectivization.mk ℂ _ _ ∉ coordZero k
    rw [mem_coordZero_mk, hws_k]; exact hvk
  -- Lift via `proj_lift_continuous` for fixed `s`, or jointly via affine-chart normalization `v /
  -- v k`!
  let normV (x : ZBOpen k) : Fin 12 → ℂ := fun j => x.1.1.rep j / x.1.1.rep k
  have hnorm_eq : ∀ (v : Fin 12 → ℂ) (hv : v ≠ 0) (hZ : Projectivization.mk ℂ v hv ∈ ZB)
      (hO : (⟨_, hZ⟩ : ZB) ∈ ZBOpen k) (j : Fin 12),
      normV ⟨⟨Projectivization.mk ℂ v hv, hZ⟩, hO⟩ j = v j / v k := by
    intro v hv hZ hO j
    have hmk := (Projectivization.mk ℂ v hv).mk_rep
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
    rw [Units.smul_def] at hc
    dsimp only [normV]; rw [← hc]
    exact mul_div_mul_left (v j) (v k) c.ne_zero
  have hnorm_cont : Continuous normV := by
    refine continuous_pi fun j => ?_
    let SubV := {w : Fin 12 → ℂ // w ≠ 0}
    let g (v : SubV) : ℂ := v.1 j / v.1 k
    have hsc : ∀ (c : ℂˣ) (v : SubV),
        g ⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ = g v := fun c v =>
      mul_div_mul_left _ _ c.ne_zero
    let Ok : Set (ProjSpace 11) := {p | p ∈ ZB ∧ p ∉ coordZero k}
    have hgc : ContinuousOn g {v : SubV | Projectivization.mk ℂ v.1 v.2 ∈ Ok} :=
      ((continuous_apply j).comp continuous_subtype_val).continuousOn.div
        ((continuous_apply k).comp continuous_subtype_val).continuousOn
        fun v hv => by have h := hv.2; rwa [mem_coordZero_mk] at h
    obtain ⟨fj, hfj, hfjeq⟩ := proj_lift_continuous g hsc hgc
    let toOk : ZBOpen k → Ok := fun x => ⟨x.1.1, x.1.2, x.2⟩
    have htoOk : Continuous toOk :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine (hfj.comp htoOk).congr fun ⟨⟨p, hZ⟩, hO⟩ => ?_
    let v := p.rep; have hv := p.rep_nonzero; have hmk : Projectivization.mk ℂ v hv = p := p.mk_rep
    have h1 := hfjeq v hv ⟨hmk.symm ▸ hZ, hmk.symm ▸ hO⟩
    have h2 : normV ⟨⟨p, hZ⟩, hO⟩ j = v j / v k := rfl
    rw [h2]; refine Eq.trans ?_ h1; exact congrArg fj (Subtype.ext hmk.symm)
  have hq : Continuous (fun v : {w : Fin 12 → ℂ // w ≠ 0} => Projectivization.mk ℂ v.1 v.2) :=
    continuous_coinduced_rng
  have hnk1 (x : ZBOpen k) : normV x k ≠ 0 := by
    rcases x with ⟨⟨p, hZ⟩, hO⟩
    induction p using Projectivization.ind with | h v hv =>
    have hvk : v k ≠ 0 := by change _ ∉ coordZero k at hO; rwa [mem_coordZero_mk] at hO
    rw [hnorm_eq v hv hZ hO k, div_self hvk]; exact one_ne_zero
  have hnk_mk (x : ZBOpen k) :
      Projectivization.mk ℂ (normV x) (fun h => hnk1 x (congrFun h k)) = x.1.1 := by
    rcases x with ⟨⟨p, hZ⟩, hO⟩
    induction p using Projectivization.ind with | h v hv =>
    have hvk : v k ≠ 0 := by change _ ∉ coordZero k at hO; rwa [mem_coordZero_mk] at hO
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v k)⁻¹ (inv_ne_zero hvk), ?_⟩
    rw [Units.smul_def]; ext j
    rw [hnorm_eq v hv hZ hO j, Pi.smul_apply, Units.val_mk0, smul_eq_mul, div_eq_inv_mul]
  let raw (p : unitInterval × ZBOpen k) : Fin 12 → ℂ := wtScale wt p.1.1 (normV p.2)
  have hraw_cont : Continuous raw :=
    continuous_pi fun j =>
      (Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp continuous_fst).pow (wt12 wt j))).mul
        ((continuous_apply j).comp (hnorm_cont.comp continuous_snd))
  let H : C(unitInterval × ZBOpen k, ZBOpen k) :=
    ⟨fun p =>
      have hnz : normV p.2 ≠ 0 := fun h => hnk1 p.2 (congrFun h k)
      have hZ' : Projectivization.mk ℂ (normV p.2) hnz ∈ ZB := (hnk_mk p.2).symm ▸ p.2.1.2
      ⟨⟨Projectivization.mk ℂ (raw p) (hws_nz p.1.1 (hnk1 p.2)),
        hws_ZB p.1.1 hnz hZ' (hnk1 p.2)⟩, hws_O p.1.1 hnz hZ' (hnk1 p.2)⟩,
     ((hq.comp (hraw_cont.subtype_mk fun p => hws_nz p.1.1 (hnk1 p.2))).subtype_mk
       fun p => hws_ZB p.1.1 (fun h => hnk1 p.2 (congrFun h k))
         ((hnk_mk p.2).symm ▸ p.2.1.2) (hnk1 p.2)).subtype_mk
       fun p => hws_O p.1.1 (fun h => hnk1 p.2 (congrFun h k))
         ((hnk_mk p.2).symm ▸ p.2.1.2) (hnk1 p.2)⟩
  refine ⟨H, ?_, ?_⟩
  · intro s v hv hZ hO hws
    have hvk : v k ≠ 0 := by change _ ∉ coordZero k at hO; rwa [mem_coordZero_mk] at hO
    change Projectivization.mk ℂ (wtScale wt s.1 (normV ⟨⟨_, hZ⟩, hO⟩)) _ = _
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v k)⁻¹ (inv_ne_zero hvk), ?_⟩
    rw [Units.smul_def]; ext j
    simp only [wtScale, hnorm_eq v hv hZ hO j, Pi.smul_apply, Units.val_mk0, smul_eq_mul]
    ring
  · intro x; apply Subtype.ext; apply Subtype.ext
    change Projectivization.mk ℂ (wtScale wt 1 (normV x)) _ = x.1.1
    have h1 : wtScale wt 1 (normV x) = normV x := by ext j; simp [wtScale]
    simpa [h1] using hnk_mk x

lemma h1Trivial_ZBOpen (k : Fin 12)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 8) :
    @H1Trivial (ZBOpen k)
      (@instTopologicalSpaceSubtype ZB (ZBOpen k) (analyticSubspaceTopology ZB)) := by
  let : TopologicalSpace ZB := analyticSubspaceTopology ZB
  let wt : Fin 8 → ℕ :=
    if k = 1 then ![1, 0, 1, 3, 5, 3, 4, 2]
    else if k = 2 then ![3, 1, 0, 1, 5, 4, 3, 2]
    else if k = 3 then ![4, 3, 1, 0, 2, 3, 1, 2]
    else ![2, 3, 3, 2, 0, 1, 1, 2]
  have hgood : goodWt wt := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp [goodWt, wt]
  have hk0 : k ≠ 0 := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact Fin.ne_of_val_ne (by norm_num)
  have hwtk : wt12 wt k = 0 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨H, hHeq, hH1⟩ := wtScale_homotopy hgood k hk0 hwtk
  have hkZ : stdPt k ∈ ZB :=
    stdPt_mem_ZVar 0 k hk0 (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hkO : (⟨stdPt k, hkZ⟩ : ZB) ∈ ZBOpen k := by
    change stdPt k ∉ coordZero k; rw [stdPt, mem_coordZero_mk]; simp
  refine h1Trivial_of_contractible ⟨⟨stdPt k, hkZ⟩, hkO⟩ H ?_ hH1
  rintro ⟨⟨p, hZ⟩, hO⟩
  induction p using Projectivization.ind with | h v hv =>
  have hvk : v k ≠ 0 := by change _ ∉ coordZero k at hO; rwa [mem_coordZero_mk] at hO
  have hws0 : wtScale wt 0 v ≠ 0 := fun h => hvk (by simpa [wtScale, hwtk] using congrFun h k)
  apply Subtype.ext; apply Subtype.ext
  rw [hHeq 0 v hv hZ hO hws0, mk_eq_stdPt_iff]
  intro j hjk
  by_cases hpos : 0 < wt12 wt j
  · simp [wtScale, zero_pow hpos.ne']
  · have hz : wt12 wt j = 0 := Nat.eq_zero_of_not_pos hpos
    -- Only possible extra zero is `j = 8` when `k = 4` or `j = 4` when `k = 8`, where `v j = 0`!
    have h48 : (k = 4 ∧ j = 8) ∨ (k = 8 ∧ j = 4) := by
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
        (first
          | exact (hjk rfl).elim
          | exact Or.inl ⟨rfl, rfl⟩
          | exact Or.inr ⟨rfl, rfl⟩
          | exact absurd hz (by dsimp [wt12, wt]; norm_num))
    rcases h48 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hV1 : Projectivization.mk ℂ v hv ∈ ZCompSet true :=
        hZ.1.resolve_right fun hV2 => hvk (((mem_ZCompSet_mk false v hv).mp hV2).2 0)
      have hv8 : v 8 = 0 := ((mem_ZCompSet_mk true v hv).mp hV1).2 0
      simp [wtScale, hv8]
    · have hV2 : Projectivization.mk ℂ v hv ∈ ZCompSet false :=
        hZ.1.resolve_left fun hV1 => hvk (((mem_ZCompSet_mk true v hv).mp hV1).2 0)
      have hv4 : v 4 = 0 := ((mem_ZCompSet_mk false v hv).mp hV2).2 0
      simp [wtScale, hv4]

lemma cstar_joined (z : ℂ) (hz : z ≠ 0) :
    ∃ γ : C(unitInterval, ℂ), γ 0 = 1 ∧ γ 1 = z ∧ ∀ s, γ s ≠ 0 := by
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let θ := Complex.arg z
  let γ : C(unitInterval, ℂ) :=
    ⟨fun s => (((1 - s.1) + s.1 * r : ℝ) : ℂ) * (Circle.exp (s.1 * θ) : ℂ),
     (Complex.continuous_ofReal.comp
       ((continuous_const.sub continuous_subtype_val).add
         (continuous_subtype_val.mul continuous_const))).mul
       (continuous_subtype_val.comp
         (Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const)))⟩
  refine ⟨γ, by simp [γ], ?_, fun s => ?_⟩
  · simp only [γ, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_add, one_mul,
      Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z
  · have hpos : 0 < (1 - s.1) + s.1 * r := by
      by_cases hs1 : s.1 = 1
      · simp [hs1, hr]
      · have : 0 < 1 - s.1 := sub_pos.mpr (lt_of_le_of_ne s.2.2 hs1)
        linarith [mul_nonneg s.2.1 hr.le]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (Circle.coe_ne_zero _)

lemma isPathConnected_ZBOpen_inter (k₁ k₂ : Fin 12)
    (hcase : (k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 3) ∨ (k₁ = 4 ∧ k₂ = 3) ∨ (k₁ = 8 ∧ k₂ = 3)) :
    @IsPathConnected ZB (analyticSubspaceTopology ZB) (ZBOpen k₁ ∩ ZBOpen k₂) := by
  let : TopologicalSpace (ProjSpace 11) := projAnalyticTopology 11
  let : TopologicalSpace ZB := analyticSubspaceTopology ZB
  let wt : Fin 8 → ℕ :=
    if k₁ = 1 then ![1, 0, 0, 1, 3, 2, 2, 1]
    else if k₁ = 2 then ![2, 1, 0, 0, 2, 2, 1, 1]
    else ![2, 2, 1, 0, 0, 1, 0, 1]
  have hgood : goodWt wt := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [goodWt, wt]
  have hk10 : k₁ ≠ 0 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact Fin.ne_of_val_ne (by norm_num)
  have hwt1 : wt12 wt k₁ = 0 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hwt2 : wt12 wt k₂ = 0 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨H, hHeq, hH1⟩ := wtScale_homotopy hgood k₁ hk10 hwt1
  -- Parameterization `emb : ℂ \ {0} → ZBOpen k₁ ∩ ZBOpen k₂`
  let embV (z : ℂ) : Fin 12 → ℂ :=
    if k₁ = 1 then ![0, 1, z, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    else if k₁ = 2 then ![0, 0, 1, z, 0, 0, 0, 0, 0, 0, 0, 0]
    else if k₁ = 4 then ![0, 0, 0, z ^ 2, 1, 0, z, 0, 0, 0, 0, 0]
    else ![0, 0, 0, z ^ 2, 0, 0, 0, 0, 1, 0, z, 0]
  have hemb_nz (z : ℂ) : embV z ≠ 0 := fun h => by
    have : embV z k₁ = 1 := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    exact one_ne_zero (this.symm.trans (congrFun h k₁))
  have hemb_ZB (z : ℂ) : Projectivization.mk ℂ (embV z) (hemb_nz z) ∈ ZB := by
    refine ⟨?_, fun hs => ?_⟩
    · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [mem_ZCompSet_mk]
        exact ⟨by simp [embV, dP7Eqs, wIdx12, pIdx12], fun r => by fin_cases r <;> rfl⟩
      · left; rw [mem_ZCompSet_mk]
        exact ⟨by simp [embV, dP7Eqs, wIdx12, pIdx12], fun r => by fin_cases r <;> rfl⟩
      · left; rw [mem_ZCompSet_mk]
        exact ⟨by simp [embV, dP7Eqs, wIdx12, pIdx12], fun r => by fin_cases r <;> rfl⟩
      · right; rw [mem_ZCompSet_mk]
        exact ⟨by simp [embV, dP7Eqs, wIdx12, qIdx12], fun r => by fin_cases r <;> rfl⟩
    · have := (mk_eq_stdPt_iff 0 _ (hemb_nz z)).mp hs k₁ hk10
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [embV] at this
  have hemb_in (z : ℂ) (hz : z ≠ 0) :
      (⟨Projectivization.mk ℂ (embV z) (hemb_nz z), hemb_ZB z⟩ : ZB) ∈
        ZBOpen k₁ ∩ ZBOpen k₂ := by
    refine ⟨?_, ?_⟩ <;> change Projectivization.mk ℂ _ _ ∉ coordZero _ <;>
      rw [mem_coordZero_mk] <;>
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [embV, hz]
  have hemb_cont : Continuous embV := by
    refine continuous_pi fun j => ?_
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases j <;>
        (dsimp [embV]
         first | exact continuous_const | exact continuous_id | exact continuous_pow 2)
  have hq : Continuous (fun v : {w : Fin 12 → ℂ // w ≠ 0} => Projectivization.mk ℂ v.1 v.2) :=
    continuous_coinduced_rng
  let base : ZB := ⟨Projectivization.mk ℂ (embV 1) (hemb_nz 1), hemb_ZB 1⟩
  refine ⟨base, hemb_in 1 one_ne_zero, ?_⟩
  rintro x ⟨hx1, hx2⟩
  -- First join `base` to `(H (0, ⟨x, hx1⟩)).1`, then along `s ↦ (H (s, ⟨x, hx1⟩)).1` to `x`!
  have hH_in : ∀ s : unitInterval, (H (s, ⟨x, hx1⟩)).1 ∈ ZBOpen k₁ ∩ ZBOpen k₂ := by
    intro s; refine ⟨(H (s, ⟨x, hx1⟩)).2, ?_⟩
    rcases x with ⟨p, hZ⟩; induction p using Projectivization.ind with | h v hv =>
    have hv1 : v k₁ ≠ 0 := by change _ ∉ coordZero k₁ at hx1; rwa [mem_coordZero_mk] at hx1
    have hv2 : v k₂ ≠ 0 := by change _ ∉ coordZero k₂ at hx2; rwa [mem_coordZero_mk] at hx2
    have hws : wtScale wt s.1 v ≠ 0 := fun h => hv1 (by simpa [wtScale, hwt1] using congrFun h k₁)
    change (H (s, ⟨⟨_, hZ⟩, hx1⟩)).1.1 ∉ coordZero k₂
    rw [hHeq s v hv hZ hx1 hws, mem_coordZero_mk]
    simpa [wtScale, hwt2] using hv2
  have hH0_emb : ∃ z : ℂ, z ≠ 0 ∧
      (H (0, ⟨x, hx1⟩)).1 = ⟨Projectivization.mk ℂ (embV z) (hemb_nz z), hemb_ZB z⟩ := by
    rcases x with ⟨p, hZ⟩; induction p using Projectivization.ind with | h v hv =>
    have hv1 : v k₁ ≠ 0 := by change _ ∉ coordZero k₁ at hx1; rwa [mem_coordZero_mk] at hx1
    have hv2 : v k₂ ≠ 0 := by change _ ∉ coordZero k₂ at hx2; rwa [mem_coordZero_mk] at hx2
    have hws : wtScale wt 0 v ≠ 0 := fun h => hv1 (by simpa [wtScale, hwt1] using congrFun h k₁)
    let kZ : Fin 12 := if k₁ = 1 then 2 else if k₁ = 2 then 3 else if k₁ = 4 then 6 else 10
    let z : ℂ := v kZ / v k₁
    have hz : z ≠ 0 := by
      refine div_ne_zero ?_ hv1
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv2
      · exact hv2
      · have hV1 := hZ.1.resolve_right fun hV2 => hv1 (((mem_ZCompSet_mk false v hv).mp hV2).2 0)
        have hsq : v 6 ^ 2 = v 4 * v 3 := ((mem_ZCompSet_mk true v hv).mp hV1).1.2.1
        intro h0; change v 6 = 0 at h0; rw [h0, zero_pow two_ne_zero] at hsq
        exact mul_ne_zero hv1 hv2 hsq.symm
      · have hV2 := hZ.1.resolve_left fun hV1 => hv1 (((mem_ZCompSet_mk true v hv).mp hV1).2 0)
        have hsq : v 10 ^ 2 = v 8 * v 3 := ((mem_ZCompSet_mk false v hv).mp hV2).1.2.1
        intro h0; change v 10 = 0 at h0; rw [h0, zero_pow two_ne_zero] at hsq
        exact mul_ne_zero hv1 hv2 hsq.symm
    refine ⟨z, hz, Subtype.ext ?_⟩
    rw [hHeq 0 v hv hZ hx1 hws, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v k₁) hv1, ?_⟩
    rw [Units.smul_def]; ext j
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases j <;> simp [embV, wtScale, wt12, wt, z, kZ, mul_div_cancel₀ _ hv1]
    · fin_cases j <;> simp [embV, wtScale, wt12, wt, z, kZ, mul_div_cancel₀ _ hv1]
    · have hV1 := hZ.1.resolve_right fun hV2 => hv1 (((mem_ZCompSet_mk false v hv).mp hV2).2 0)
      rcases (mem_ZCompSet_mk true v hv).mp hV1 with ⟨hd, hq⟩
      have hsq : v 6 ^ 2 = v 4 * v 3 := hd.2.1
      have hv3 : v 4 * (v 6 / v 4) ^ 2 = v 3 := by
        field_simp; exact hsq
      have hv8 : v 8 = 0 := hq 0
      have hv10 : v 10 = 0 := hq 2
      fin_cases j <;>
        simp [embV, wtScale, wt12, wt, z, kZ, mul_div_cancel₀ _ hv1, hv3, hv8, hv10]
    · have hV2 := hZ.1.resolve_left fun hV1 => hv1 (((mem_ZCompSet_mk true v hv).mp hV1).2 0)
      rcases (mem_ZCompSet_mk false v hv).mp hV2 with ⟨hd, hp⟩
      have hsq : v 10 ^ 2 = v 8 * v 3 := hd.2.1
      have hv3 : v 8 * (v 10 / v 8) ^ 2 = v 3 := by
        field_simp; exact hsq
      have hv4 : v 4 = 0 := hp 0
      have hv6 : v 6 = 0 := hp 2
      fin_cases j <;>
        simp [embV, wtScale, wt12, wt, z, kZ, mul_div_cancel₀ _ hv1, hv3, hv4, hv6]
  obtain ⟨z, hz, hH0z⟩ := hH0_emb
  obtain ⟨γc, hγc0, hγc1, hγcnz⟩ := cstar_joined z hz
  have hj1 : JoinedIn (ZBOpen k₁ ∩ ZBOpen k₂) base (H (0, ⟨x, hx1⟩)).1 :=
    ⟨{ toFun := fun s => ⟨Projectivization.mk ℂ (embV (γc s)) (hemb_nz (γc s)), hemb_ZB (γc s)⟩
       continuous_toFun :=
         (hq.comp ((hemb_cont.comp γc.continuous).subtype_mk fun s => hemb_nz (γc s))).subtype_mk
           fun s => hemb_ZB (γc s)
       source' := by simp [base, hγc0]
       target' := by rw [hH0z]; simp [hγc1] },
     fun s => hemb_in (γc s) (hγcnz s)⟩
  have hj2 : JoinedIn (ZBOpen k₁ ∩ ZBOpen k₂) (H (0, ⟨x, hx1⟩)).1 x :=
    ⟨{ toFun := fun s => (H (s, ⟨x, hx1⟩)).1
       continuous_toFun := continuous_subtype_val.comp
         (H.continuous.comp (continuous_id.prodMk continuous_const))
       source' := rfl
       target' := congrArg Subtype.val (hH1 ⟨x, hx1⟩) },
     hH_in⟩
  exact hj1.trans hj2

lemma ZB_rank_one :
    @singularCohomologyRank ZB (analyticSubspaceTopology ZB) 1 = 0 := by
  let : TopologicalSpace ZB := analyticSubspaceTopology ZB
  let O1 := ZBOpen 1; let O2 := ZBOpen 2; let O3 := ZBOpen 3
  let O4 := ZBOpen 4; let O5 := ZBOpen 8
  have ho1 := isOpen_ZBOpen 1; have ho2 := isOpen_ZBOpen 2; have ho3 := isOpen_ZBOpen 3
  have ho4 := isOpen_ZBOpen 4; have ho5 := isOpen_ZBOpen 8
  have h12 : H1Trivial ↥(O1 ∪ O2) :=
    h1Trivial_of_open_union ho1 ho2 (isPathConnected_ZBOpen_inter 1 2 (Or.inl ⟨rfl, rfl⟩))
      (h1Trivial_ZBOpen 1 (by simp)) (h1Trivial_ZBOpen 2 (by simp))
  have hint_3 : (O1 ∪ O2) ∩ O3 = O2 ∩ O3 := by
    ext ⟨p, hZ⟩; induction p using Projectivization.ind with | h v hv =>
    simp only [Set.mem_inter_iff, Set.mem_union, O1, O2, O3, ZBOpen, Set.mem_ofPred_eq,
      mem_coordZero_mk]
    refine ⟨?_, fun ⟨h2, h3⟩ => ⟨Or.inr h2, h3⟩⟩
    rintro ⟨h1 | h2, h3⟩
    · refine ⟨fun h20 => ?_, h3⟩
      have h13 : v 1 * v 3 = 0 := by
        rcases hZ.1 with hV1 | hV2
        · have he := ((mem_ZCompSet_mk true v hv).mp hV1).1.2.2.2.2.2.2.2.2.2.1
          change v 1 * v 3 = v 2 * v 7 at he; rw [he, h20, zero_mul]
        · have he := ((mem_ZCompSet_mk false v hv).mp hV2).1.2.2.2.2.2.2.2.2.2.1
          change v 1 * v 3 = v 2 * v 11 at he; rw [he, h20, zero_mul]
      exact mul_ne_zero h1 h3 h13
    · exact ⟨h2, h3⟩
  have h123 : H1Trivial ↥((O1 ∪ O2) ∪ O3) :=
    h1Trivial_of_open_union (ho1.union ho2) ho3
      (by rw [hint_3]; exact isPathConnected_ZBOpen_inter 2 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      h12 (h1Trivial_ZBOpen 3 (by simp))
  have hint_45 : ∀ (b : Bool),
      ((O1 ∪ O2) ∪ O3) ∩ ZBOpen (if b then 4 else 8) =
        ZBOpen (if b then 4 else 8) ∩ O3 := by
    intro b; ext ⟨p, hZ⟩; induction p using Projectivization.ind with | h v hv =>
    simp only [Set.mem_inter_iff, Set.mem_union, O1, O2, O3, ZBOpen, Set.mem_ofPred_eq,
      mem_coordZero_mk]
    refine ⟨?_, fun ⟨hk, h3⟩ => ⟨Or.inr h3, hk⟩⟩
    rintro ⟨(h1 | h2) | h3, hk⟩
    · refine ⟨hk, fun h30 => ?_⟩
      cases b
      · have hV : Projectivization.mk ℂ v hv ∈ ZCompSet false :=
          hZ.1.resolve_left fun hV1 => hk (((mem_ZCompSet_mk true v hv).mp hV1).2 0)
        rcases (mem_ZCompSet_mk false v hv).mp hV with ⟨hd, _⟩
        have h8 : v 8 ≠ 0 := hk
        have hq2 : v 10 = 0 := eq_zero_of_pow_eq_zero
          ((show v 10 ^ 2 = v 8 * v 3 from hd.2.1).trans (by rw [h30, mul_zero]))
        have hq3 : v 11 = 0 := (mul_eq_zero.mp
          ((show v 8 * v 11 = v 9 * v 10 from hd.2.2.2.1).trans (by rw [hq2,
            mul_zero]))).resolve_left h8
        have hw1 : v 1 = 0 := (mul_eq_zero.mp
          ((show v 8 * v 1 = v 9 * v 11 from hd.2.2.2.2.1.symm).trans (by rw [hq3,
            mul_zero]))).resolve_left h8
        exact h1 hw1
      · have hV : Projectivization.mk ℂ v hv ∈ ZCompSet true :=
          hZ.1.resolve_right fun hV2 => hk (((mem_ZCompSet_mk false v hv).mp hV2).2 0)
        rcases (mem_ZCompSet_mk true v hv).mp hV with ⟨hd, _⟩
        have h4 : v 4 ≠ 0 := hk
        have hp2 : v 6 = 0 := eq_zero_of_pow_eq_zero
          ((show v 6 ^ 2 = v 4 * v 3 from hd.2.1).trans (by rw [h30, mul_zero]))
        have hp3 : v 7 = 0 := (mul_eq_zero.mp
          ((show v 4 * v 7 = v 5 * v 6 from hd.2.2.2.1).trans (by rw [hp2,
            mul_zero]))).resolve_left h4
        have hw1 : v 1 = 0 := (mul_eq_zero.mp
          ((show v 4 * v 1 = v 5 * v 7 from hd.2.2.2.2.1.symm).trans (by rw [hp3,
            mul_zero]))).resolve_left h4
        exact h1 hw1
    · refine ⟨hk, fun h30 => ?_⟩
      cases b
      · have hV : Projectivization.mk ℂ v hv ∈ ZCompSet false :=
          hZ.1.resolve_left fun hV1 => hk (((mem_ZCompSet_mk true v hv).mp hV1).2 0)
        rcases (mem_ZCompSet_mk false v hv).mp hV with ⟨hd, _⟩
        have h8 : v 8 ≠ 0 := hk
        have hq2 : v 10 = 0 := eq_zero_of_pow_eq_zero
          ((show v 10 ^ 2 = v 8 * v 3 from hd.2.1).trans (by rw [h30, mul_zero]))
        have hw2 : v 2 = 0 := (mul_eq_zero.mp
          ((show v 8 * v 2 = v 10 * v 11 from hd.2.2.2.2.2.1.symm).trans (by rw [hq2,
            zero_mul]))).resolve_left h8
        exact h2 hw2
      · have hV : Projectivization.mk ℂ v hv ∈ ZCompSet true :=
          hZ.1.resolve_right fun hV2 => hk (((mem_ZCompSet_mk false v hv).mp hV2).2 0)
        rcases (mem_ZCompSet_mk true v hv).mp hV with ⟨hd, _⟩
        have h4 : v 4 ≠ 0 := hk
        have hp2 : v 6 = 0 := eq_zero_of_pow_eq_zero
          ((show v 6 ^ 2 = v 4 * v 3 from hd.2.1).trans (by rw [h30, mul_zero]))
        have hw2 : v 2 = 0 := (mul_eq_zero.mp
          ((show v 4 * v 2 = v 6 * v 7 from hd.2.2.2.2.2.1.symm).trans (by rw [hp2,
            zero_mul]))).resolve_left h4
        exact h2 hw2
    · exact ⟨hk, h3⟩
  have h1234 : H1Trivial ↥(((O1 ∪ O2) ∪ O3) ∪ O4) :=
    h1Trivial_of_open_union ((ho1.union ho2).union ho3) ho4
      (by
        have he : ((O1 ∪ O2) ∪ O3) ∩ O4 = O4 ∩ O3 := hint_45 true
        rw [he]; exact isPathConnected_ZBOpen_inter 4 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      h123 (h1Trivial_ZBOpen 4 (by simp))
  have hint_5 : (((O1 ∪ O2) ∪ O3) ∪ O4) ∩ O5 = O5 ∩ O3 := by
    have h45 : O4 ∩ O5 = ∅ := by
      ext ⟨p, hZ⟩; induction p using Projectivization.ind with | h v hv =>
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, O4, O5,
        ZBOpen, Set.mem_ofPred_eq, mem_coordZero_mk, not_not]
      intro hv4
      have hV1 := hZ.1.resolve_right fun hV2 => hv4 (((mem_ZCompSet_mk false v hv).mp hV2).2 0)
      exact ((mem_ZCompSet_mk true v hv).mp hV1).2 0
    rw [Set.union_inter_distrib_right, h45, Set.union_empty]
    exact hint_45 false
  have h12345 : H1Trivial ↥((((O1 ∪ O2) ∪ O3) ∪ O4) ∪ O5) :=
    h1Trivial_of_open_union (((ho1.union ho2).union ho3).union ho4) ho5
      (by rw [hint_5]; exact isPathConnected_ZBOpen_inter 8 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      h1234 (h1Trivial_ZBOpen 8 (by simp))
  have hcov : ((((O1 ∪ O2) ∪ O3) ∪ O4) ∪ O5) = Set.univ := by
    ext ⟨p, hZ⟩; induction p using Projectivization.ind with | h v hv =>
    simp only [Set.mem_union, Set.mem_univ, iff_true, O1, O2, O3, O4, O5, ZBOpen,
      Set.mem_ofPred_eq, mem_coordZero_mk]
    by_contra hall; push Not at hall
    rcases hall with ⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv8⟩
    obtain ⟨hge4, _, _, _⟩ := boundary_of_p0_q0 hv hZ.1 hv4 hv8
    refine hZ.2 ((mk_eq_stdPt_iff 0 v hv).mpr fun j hj0 => ?_)
    by_cases hj4 : 4 ≤ j.val
    · exact hge4 j hj4
    · have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
      rcases hjv with h | h | h | h
      · exact (hj0 (Fin.ext h)).elim
      · rwa [show j = 1 from Fin.ext h]
      · rwa [show j = 2 from Fin.ext h]
      · rwa [show j = 3 from Fin.ext h]
  have htriv : H1Trivial ZB := by
    let e : C(ZB, ↥((((O1 ∪ O2) ∪ O3) ∪ O4) ∪ O5)) :=
      ⟨fun x => ⟨x, hcov.symm ▸ Set.mem_univ x⟩, continuous_id.subtype_mk _⟩
    let einv : C(↥((((O1 ∪ O2) ∪ O3) ∪ O4) ∪ O5), ZB) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    intro z hz
    obtain ⟨w, hw⟩ := h12345 (fMap e 1 z) (by rw [fBoundary_fMap, hz, map_zero])
    refine ⟨fMap einv 2 w, ?_⟩
    have hid : ∀ u : FChain ZB 1, fMap einv 1 (fMap e 1 u) = u := fun u => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | single σ a => rw [fMap_single, fMap_single]; rfl
    rw [fBoundary_fMap, hw, hid z]
  exact rank_one_eq_zero_of_h1Trivial htriv

theorem not_cohomologyRanksDetermined : ¬ CohomologyRanksDetermined := by
  intro h
  have heq := h 11 11 ZA ZB (isSingularNoncompact_ZVar 1 (Or.inr rfl))
    (isSingularNoncompact_ZVar 0 (Or.inl rfl)) PA PB samePavingData_PA_PB 1
  have h1 : (1 : Cardinal) ≤ 0 := by
    calc (1 : Cardinal) ≤ @singularCohomologyRank ZA (analyticSubspaceTopology ZA) 1 := ZA_rank_one
      _ = @singularCohomologyRank ZB (analyticSubspaceTopology ZB) 1 := heq
      _ = 0 := ZB_rank_one
  exact (by norm_num : ¬ ((1 : Cardinal) ≤ 0)) h1

end MO312420

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312420.main) :=
  fun h => h.elim MO312420.not_cohomologyRanksDetermined MO312420.not_totalCohomologyRankEqCells
