import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1_H1_R1

/-!
# Proof of `EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H1.R1.H1`

Establishes that for every rational elliptic curve `E`, both `E(ℚ) / 5 E(ℚ)` and `Ш(E)[5]` are
finite, by showing that the `5`-Selmer group `Sel_5(E)` is finite (via explicit `5`-division
polynomials, Hilbert 90 over `K = ℚ(E[5], ζ_5)`, local unramifiedness outside `{2, 3, 5, Δ}`
using the spectral norm and Lutz--Nagell, and Dirichlet units + class group finiteness of `K(S, 5)`),
together with an injection `E(ℚ) / 5 E(ℚ) ↪ Sel_5(E)` and a surjection `Sel_5(E) ↠ Ш(E)[5]`.
-/

-- Credit: @GusEllerm

open EllipticCurveRank WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
open scoped Topology Classical

namespace OMA.P_DensityRankZero_R1_H1_R1_H1

/- ### Part 1: Concrete 1-cocycle description of `continuousCohomology 1 X` -/

section HomologyToolkit

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Explicit `LeftHomologyData` for a short complex in `TopModuleCat ℤ`. -/
private noncomputable def topModuleLeftHomologyData (S : ShortComplex (TopModuleCat ℤ)) :
    S.LeftHomologyData :=
  let hi := TopModuleCat.isLimitKer S.g
  let f' : S.X₁ ⟶ TopModuleCat.ker S.g := hi.lift (Limits.KernelFork.ofι S.f S.zero)
  { K := TopModuleCat.ker S.g
    H := TopModuleCat.coker f'
    i := TopModuleCat.kerι S.g
    π := TopModuleCat.cokerπ f'
    wi := TopModuleCat.kerι_comp S.g
    hi := hi
    wπ := TopModuleCat.comp_cokerπ f'
    hπ := TopModuleCat.isColimitCoker f' }

private lemma d1_eval {k : Type*} [Ring k] [TopologicalSpace k] {X : TopRep k G}
    (f : X.resolutionX 1) (g₀ g₁ : G) :
    ((TopRep.d X 1).hom f g₀) g₁ = f g₁ - f g₀ := by
  rw [TopRep.hom_d_succ, ContIntertwiningMap.sub_apply]
  change ((X.resolutionX 1).ρ.coind₁ι f g₀) g₁ -
      ((ContRepresentation.coind₁Map (X.d 0).hom f) g₀) g₁ = _
  rw [ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun]
  change f g₁ - ((X.d 0).hom (f g₀) g₁) = _
  simp [TopRep.d_zero, ContRepresentation.coind₁ι_toFun]

private lemma d01_eval {k : Type*} [Ring k] [TopologicalSpace k] {X : TopRep k G}
    (h : (TopRep.homogeneousCochains X).X 0) (g₀ g₁ : G) :
    ((((TopRep.homogeneousCochains X).d 0 1).hom h).1 g₀) g₁ = h.1 g₁ - h.1 g₀ := by
  have hd : (((TopRep.homogeneousCochains X).d 0 1).hom h).1 = (TopRep.d X 1).hom h.1 :=
    TopRep.homogeneousCochains.d_apply X 0 h
  rw [hd]
  exact d1_eval h.1 g₀ g₁

private lemma d12_eval {k : Type*} [Ring k] [TopologicalSpace k] {X : TopRep k G}
    (z : (TopRep.homogeneousCochains X).X 1) (g₀ g₁ g₂ : G) :
    (((((TopRep.homogeneousCochains X).d 1 2).hom z).1 g₀) g₁) g₂ =
      z.1 g₁ g₂ - z.1 g₀ g₂ + z.1 g₀ g₁ := by
  have hd : (((TopRep.homogeneousCochains X).d 1 2).hom z).1 = (TopRep.d X 2).hom z.1 :=
    TopRep.homogeneousCochains.d_apply X 1 z
  rw [hd]
  change (((TopRep.d X 2).hom z.1 g₀) g₁) g₂ = z.1 g₁ g₂ - z.1 g₀ g₂ + z.1 g₀ g₁
  rw [TopRep.hom_d_succ, ContIntertwiningMap.sub_apply]
  change (((X.resolutionX 2).ρ.coind₁ι z.1 g₀) g₁) g₂ -
      (((ContRepresentation.coind₁Map (X.d 1).hom z.1) g₀) g₁) g₂ = _
  rw [ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun]
  change z.1 g₁ g₂ - (((X.d 1).hom (z.1 g₀)) g₁) g₂ = _
  rw [d1_eval]
  abel

/-- Abstract `mkSC` on any short complex in `TopModuleCat ℤ`. -/
private noncomputable def mkSC (S : ShortComplex (TopModuleCat ℤ))
    (z : S.X₂) (hz : S.g.hom z = 0) : S.homology :=
  let D := topModuleLeftHomologyData S
  have hz' : z ∈ S.g.hom.ker := LinearMap.mem_ker.mpr hz
  (D.homologyIso.inv).hom (D.π.hom (⟨z, hz'⟩ : TopModuleCat.ker S.g))

private lemma mkSC_add (S : ShortComplex (TopModuleCat ℤ))
    (z₁ z₂ : S.X₂) (hz₁ : S.g.hom z₁ = 0) (hz₂ : S.g.hom z₂ = 0) :
    mkSC S (z₁ + z₂) (by rw [map_add, hz₁, hz₂, add_zero]) = mkSC S z₁ hz₁ + mkSC S z₂ hz₂ := by
  simp only [mkSC, ← map_add]
  rfl

private lemma mkSC_eq_zero_iff (S : ShortComplex (TopModuleCat ℤ))
    (z : S.X₂) (hz : S.g.hom z = 0) :
    mkSC S z hz = 0 ↔ ∃ h : S.X₁, S.f.hom h = z := by
  let D := topModuleLeftHomologyData S
  have hinv_inj : Function.Injective (D.homologyIso.inv).hom := by
    intro a b hab
    have := congrArg (D.homologyIso.hom).hom hab
    simpa only [← ConcreteCategory.comp_apply, Iso.inv_hom_id, TopModuleCat.hom_id,
      ContinuousLinearMap.id_apply] using this
  have hz' : z ∈ S.g.hom.ker := LinearMap.mem_ker.mpr hz
  change (D.homologyIso.inv).hom (D.π.hom (⟨z, hz'⟩ : TopModuleCat.ker S.g)) = 0 ↔ _
  rw [← map_zero (D.homologyIso.inv).hom, hinv_inj.eq_iff]
  change (TopModuleCat.cokerπ
      ((TopModuleCat.isLimitKer S.g).lift (Limits.KernelFork.ofι S.f S.zero))).hom
      (⟨z, hz'⟩ : TopModuleCat.ker S.g) = 0 ↔ _
  rw [TopModuleCat.hom_cokerπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hf'_val : ∀ h : S.X₁,
      ((D.hi.lift (Limits.KernelFork.ofι S.f S.zero)).hom h).1 = S.f.hom h := by
    intro h
    have hfac := D.hi.fac (Limits.KernelFork.ofι S.f S.zero) Limits.WalkingParallelPair.zero
    exact congrArg (fun m => m.hom h) hfac
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, (hf'_val h).symm.trans (congrArg Subtype.val hh)⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, Subtype.ext ((hf'_val h).trans hh)⟩

private lemma exists_mkSC (S : ShortComplex (TopModuleCat ℤ)) (c : S.homology) :
    ∃ (z : S.X₂) (hz : S.g.hom z = 0), mkSC S z hz = c := by
  let D := topModuleLeftHomologyData S
  obtain ⟨⟨z, hz⟩, hq⟩ := TopModuleCat.cokerπ_surjective
    ((TopModuleCat.isLimitKer S.g).lift (Limits.KernelFork.ofι S.f S.zero))
    ((D.homologyIso.hom).hom c)
  have hz0 : S.g.hom z = 0 := LinearMap.mem_ker.mp hz
  refine ⟨z, hz0, ?_⟩
  change (D.homologyIso.inv).hom
    ((TopModuleCat.cokerπ
      ((TopModuleCat.isLimitKer S.g).lift (Limits.KernelFork.ofι S.f S.zero))).hom ⟨z, hz⟩) = c
  rw [hq]
  change (D.homologyIso.hom ≫ D.homologyIso.inv).hom c = c
  rw [Iso.hom_inv_id]
  rfl

private lemma map_mkSC {S₁ S₂ : ShortComplex (TopModuleCat ℤ)} (ψ : S₁ ⟶ S₂)
    (z : S₁.X₂) (hz : S₁.g.hom z = 0) :
    (ShortComplex.homologyMap ψ).hom (mkSC S₁ z hz) =
      mkSC S₂ (ψ.τ₂.hom z) (by
        have h1 := congrArg (fun m => m.hom z) ψ.comm₂₃
        simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h1
        rw [h1, hz, map_zero]) := by
  let D₁ := topModuleLeftHomologyData S₁
  let D₂ := topModuleLeftHomologyData S₂
  let φK : D₁.K ⟶ D₂.K := D₁.cyclesIso.inv ≫ ShortComplex.cyclesMap ψ ≫ D₂.cyclesIso.hom
  have hz₁ : z ∈ S₁.g.hom.ker := LinearMap.mem_ker.mpr hz
  have hz₂ : ψ.τ₂.hom z ∈ S₂.g.hom.ker := by
    rw [LinearMap.mem_ker]
    have h1 := congrArg (fun m => m.hom z) ψ.comm₂₃
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h1
    change S₂.g.hom (ψ.τ₂.hom z) = 0
    rw [h1, hz, map_zero]
  have hφK_i : (φK ≫ D₂.i : D₁.K ⟶ S₂.X₂) = D₁.i ≫ ψ.τ₂ := by
    dsimp only [φK]
    rw [Category.assoc, Category.assoc, D₂.cyclesIso_hom_comp_i, ShortComplex.cyclesMap_i,
      ← Category.assoc, D₁.cyclesIso_inv_comp_iCycles]
  have hφK_val : (φK.hom (⟨z, hz₁⟩ : TopModuleCat.ker S₁.g)).1 = ψ.τ₂.hom z :=
    congrArg (fun m => m.hom (⟨z, hz₁⟩ : TopModuleCat.ker S₁.g)) hφK_i
  have hφK_eq : φK.hom (⟨z, hz₁⟩ : TopModuleCat.ker S₁.g) =
      (⟨ψ.τ₂.hom z, hz₂⟩ : TopModuleCat.ker S₂.g) := Subtype.ext hφK_val
  have hcomm : (D₁.π ≫ D₁.homologyIso.inv ≫ ShortComplex.homologyMap ψ : D₁.K ⟶ S₂.homology) =
      φK ≫ D₂.π ≫ D₂.homologyIso.inv := by
    dsimp only [φK]
    rw [← Category.assoc, D₁.π_comp_homologyIso_inv, Category.assoc,
      ShortComplex.homologyπ_naturality, D₂.π_comp_homologyIso_inv, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc]
  have h2 : (ShortComplex.homologyMap ψ).hom
        ((D₁.homologyIso.inv).hom (D₁.π.hom (⟨z, hz₁⟩ : TopModuleCat.ker S₁.g))) =
      (D₂.homologyIso.inv).hom (D₂.π.hom (φK.hom (⟨z, hz₁⟩ : TopModuleCat.ker S₁.g))) :=
    congrArg (fun m => m.hom (⟨z, hz₁⟩ : TopModuleCat.ker S₁.g)) hcomm
  change (ShortComplex.homologyMap ψ).hom
      ((D₁.homologyIso.inv).hom (D₁.π.hom (⟨z, hz₁⟩ : TopModuleCat.ker S₁.g))) =
    (D₂.homologyIso.inv).hom (D₂.π.hom (⟨ψ.τ₂.hom z, hz₂⟩ : TopModuleCat.ker S₂.g))
  rw [h2, hφK_eq]

private lemma sc1_prev : (ComplexShape.up ℕ).prev 1 = 0 := by simp
private lemma sc1_next : (ComplexShape.up ℕ).next 1 = 2 := by simp

private lemma complex_d12_map {C₁ C₂ : CochainComplex (TopModuleCat ℤ) ℕ} (F : C₁ ⟶ C₂)
    (z : C₁.X 1) (hz : (C₁.d 1 2).hom z = 0) :
    (C₂.d 1 2).hom ((F.f 1).hom z) = 0 := by
  have h1 : (C₂.d 1 2).hom ((F.f 1).hom z) = (F.f 2).hom ((C₁.d 1 2).hom z) :=
    congrArg (fun m => m.hom z) (F.comm 1 2)
  rw [h1, hz, map_zero]

private lemma map_mkSC_complex {C₁ C₂ : CochainComplex (TopModuleCat ℤ) ℕ} (F : C₁ ⟶ C₂)
    (z : C₁.X 1) (hz : (C₁.d 1 2).hom z = 0) :
    (HomologicalComplex.homologyMap F 1).hom
        ((C₁.homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv.hom (mkSC (C₁.sc' 0 1 2) z hz)) =
      (C₂.homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv.hom
        (mkSC (C₂.sc' 0 1 2) ((F.f 1).hom z) (complex_d12_map F z hz)) := by
  let ψ : C₁.sc' 0 1 2 ⟶ C₂.sc' 0 1 2 :=
    (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map F
  have hnat : ((C₁.homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv ≫
        HomologicalComplex.homologyMap F 1 : (C₁.sc' 0 1 2).homology ⟶ C₂.homology 1) =
      ShortComplex.homologyMap ψ ≫ (C₂.homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv := by
    have hsc : ((C₁.isoSc' 0 1 2 sc1_prev sc1_next).inv ≫
          (HomologicalComplex.shortComplexFunctor _ _ 1).map F :
          C₁.sc' 0 1 2 ⟶ C₂.sc 1) =
        ψ ≫ (C₂.isoSc' 0 1 2 sc1_prev sc1_next).inv :=
      ((HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2
        sc1_prev sc1_next).inv.naturality F).symm
    have h1 := congrArg (ShortComplex.homologyFunctor (TopModuleCat ℤ)).map hsc
    rw [Functor.map_comp, Functor.map_comp] at h1
    exact h1
  have h1 : (HomologicalComplex.homologyMap F 1).hom
        ((C₁.homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv.hom (mkSC (C₁.sc' 0 1 2) z hz)) =
      (C₂.homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv.hom
        ((ShortComplex.homologyMap ψ).hom (mkSC (C₁.sc' 0 1 2) z hz)) :=
    congrArg (fun m => m.hom (mkSC (C₁.sc' 0 1 2) z hz)) hnat
  rw [h1, map_mkSC ψ z hz]
  rfl

/-- Construct a class in `continuousCohomology 1 X` from a homogeneous 1-cocycle. -/
private noncomputable def mkH1 (X : TopRep ℤ G)
    (z : (TopRep.homogeneousCochains X).X 1)
    (hz : ((TopRep.homogeneousCochains X).d 1 2).hom z = 0) :
    continuousCohomology 1 X :=
  (((TopRep.homogeneousCochains X).homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv).hom
    (mkSC ((TopRep.homogeneousCochains X).sc' 0 1 2) z hz)

private lemma mkH1_add (X : TopRep ℤ G)
    (z₁ z₂ : (TopRep.homogeneousCochains X).X 1)
    (hz₁ : ((TopRep.homogeneousCochains X).d 1 2).hom z₁ = 0)
    (hz₂ : ((TopRep.homogeneousCochains X).d 1 2).hom z₂ = 0) :
    mkH1 X (z₁ + z₂) (by rw [map_add, hz₁, hz₂, add_zero]) = mkH1 X z₁ hz₁ + mkH1 X z₂ hz₂ := by
  let e := (TopRep.homogeneousCochains X).homologyIsoSc' 0 1 2 sc1_prev sc1_next
  change e.inv.hom (mkSC ((TopRep.homogeneousCochains X).sc' 0 1 2) (z₁ + z₂) _) =
    e.inv.hom (mkSC ((TopRep.homogeneousCochains X).sc' 0 1 2) z₁ hz₁) +
      e.inv.hom (mkSC ((TopRep.homogeneousCochains X).sc' 0 1 2) z₂ hz₂)
  exact (congrArg e.inv.hom
    (mkSC_add ((TopRep.homogeneousCochains X).sc' 0 1 2) z₁ z₂ hz₁ hz₂)).trans (map_add _ _ _)

private lemma mkH1_eq_zero_iff (X : TopRep ℤ G)
    (z : (TopRep.homogeneousCochains X).X 1)
    (hz : ((TopRep.homogeneousCochains X).d 1 2).hom z = 0) :
    mkH1 X z hz = 0 ↔
      ∃ h : (TopRep.homogeneousCochains X).X 0,
        ((TopRep.homogeneousCochains X).d 0 1).hom h = z := by
  let e := (TopRep.homogeneousCochains X).homologyIsoSc' 0 1 2 sc1_prev sc1_next
  have hinv_inj : Function.Injective e.inv.hom := by
    intro a b hab
    have := congrArg e.hom.hom hab
    simpa only [← ConcreteCategory.comp_apply, Iso.inv_hom_id, TopModuleCat.hom_id,
      ContinuousLinearMap.id_apply] using this
  change e.inv.hom (mkSC ((TopRep.homogeneousCochains X).sc' 0 1 2) z hz) = 0 ↔ _
  rw [← map_zero e.inv.hom, hinv_inj.eq_iff]
  exact mkSC_eq_zero_iff ((TopRep.homogeneousCochains X).sc' 0 1 2) z hz

private lemma exists_mkH1 (X : TopRep ℤ G) (c : continuousCohomology 1 X) :
    ∃ (z : (TopRep.homogeneousCochains X).X 1)
      (hz : ((TopRep.homogeneousCochains X).d 1 2).hom z = 0),
      mkH1 X z hz = c := by
  let e := (TopRep.homogeneousCochains X).homologyIsoSc' 0 1 2 sc1_prev sc1_next
  obtain ⟨z, hz, hq⟩ := exists_mkSC ((TopRep.homogeneousCochains X).sc' 0 1 2) (e.hom.hom c)
  refine ⟨z, hz, ?_⟩
  change e.inv.hom (mkSC ((TopRep.homogeneousCochains X).sc' 0 1 2) z hz) = c
  rw [hq]
  change (e.hom ≫ e.inv).hom c = c
  rw [Iso.hom_inv_id]
  rfl

private lemma cochainsMap_eval.{v} {G' H' : Type v}
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    {X : TopRep ℤ G'} {Y : TopRep ℤ H'}
    (φ : H' →ₜ* G') (f : TopRep.res φ X ⟶ Y)
    (z : (TopRep.homogeneousCochains X).X 1) (h₀ h₁ : H') :
    ((((ContinuousCohomology.cochainsMap φ f).f 1).hom z).1 h₀) h₁ =
      f.hom ((z.1 (φ h₀)) (φ h₁)) := rfl

private lemma cochainsMap_d12.{v} {G' H' : Type v}
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    {X : TopRep ℤ G'} {Y : TopRep ℤ H'}
    (φ : H' →ₜ* G') (f : TopRep.res φ X ⟶ Y)
    (z : (TopRep.homogeneousCochains X).X 1)
    (hz : ((TopRep.homogeneousCochains X).d 1 2).hom z = 0) :
    ((TopRep.homogeneousCochains Y).d 1 2).hom (((ContinuousCohomology.cochainsMap φ f).f 1).hom z) =
      0 := by
  apply Subtype.ext
  ext h₀ h₁ h₂
  change (((((TopRep.homogeneousCochains Y).d 1 2).hom
      (((ContinuousCohomology.cochainsMap φ f).f 1).hom z)).1 h₀) h₁) h₂ = 0
  rw [d12_eval, cochainsMap_eval, cochainsMap_eval, cochainsMap_eval, ← map_sub, ← map_add]
  have h0 : z.1 (φ h₁) (φ h₂) - z.1 (φ h₀) (φ h₂) + z.1 (φ h₀) (φ h₁) = 0 := by
    rw [← d12_eval, hz]
    rfl
  rw [h0, map_zero]

private lemma mkSC_congr {S : ShortComplex (TopModuleCat ℤ)} {z₁ z₂ : S.X₂}
    (h : z₁ = z₂) (hz₁ : S.g.hom z₁ = 0) (hz₂ : S.g.hom z₂ = 0) :
    mkSC S z₁ hz₁ = mkSC S z₂ hz₂ := by
  subst h
  rfl

private lemma map_mkH1 {G' H' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    {X : TopRep ℤ G'} {Y : TopRep ℤ H'}
    (φ : H' →ₜ* G') (f : TopRep.res φ X ⟶ Y)
    (z : (TopRep.homogeneousCochains X).X 1)
    (hz : ((TopRep.homogeneousCochains X).d 1 2).hom z = 0)
    (w : (TopRep.homogeneousCochains Y).X 1)
    (hw : ((TopRep.homogeneousCochains Y).d 1 2).hom w = 0)
    (heq : ∀ h₀ h₁, (w.1 h₀) h₁ = f.hom ((z.1 (φ h₀)) (φ h₁))) :
    (ContinuousCohomology.map φ f 1).hom (mkH1 X z hz) = mkH1 Y w hw := by
  have hw_eq : ((ContinuousCohomology.cochainsMap φ f).f 1).hom z = w := by
    apply Subtype.ext
    ext h₀ h₁
    exact (heq h₀ h₁).symm
  have h1 := map_mkSC_complex (C₁ := TopRep.homogeneousCochains X)
    (C₂ := TopRep.homogeneousCochains Y) (ContinuousCohomology.cochainsMap φ f) z hz
  change (HomologicalComplex.homologyMap (ContinuousCohomology.cochainsMap φ f) 1).hom
      (((TopRep.homogeneousCochains X).homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv.hom
        (mkSC ((TopRep.homogeneousCochains X).sc' 0 1 2) z hz)) =
    ((TopRep.homogeneousCochains Y).homologyIsoSc' 0 1 2 sc1_prev sc1_next).inv.hom
      (mkSC ((TopRep.homogeneousCochains Y).sc' 0 1 2) w hw)
  rw [h1]
  exact congrArg _ (mkSC_congr (S := (TopRep.homogeneousCochains Y).sc' 0 1 2) hw_eq _ hw)

end HomologyToolkit

/- ### Part 2: Explicit 5-division polynomials, surjectivity of `[5]`, and finiteness of `E[5]` -/

section FiveDivision

private abbrev K := AlgebraicClosure ℚ
private abbrev Gℚ := Field.absoluteGaloisGroup ℚ

private noncomputable abbrev baseChangeK (W : Affine ℚ) : Affine K :=
  @WeierstrassCurve.Affine.baseChange ℚ _ W K _ (AlgebraicClosure.instAlgebra ℚ)

private noncomputable abbrev shortW (a b : K) : Affine K :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

private lemma toWeierstrass_baseChangeK (E : RatEllipticCurve) :
    baseChangeK E.toWeierstrass = shortW (E.A : K) (E.B : K) := by
  ext <;> simp [baseChangeK, RatEllipticCurve.toWeierstrass, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]

private lemma toWeierstrass_disc_ne_zero (E : RatEllipticCurve) :
    4 * (E.A : K) ^ 3 + 27 * (E.B : K) ^ 2 ≠ 0 := by
  have h : (4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) ≠ 0 := E.Δ_ne_zero
  exact_mod_cast h

private lemma short_weierstrass_eq (a b x y : K) :
    (shortW a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp [shortW, WeierstrassCurve.Affine.equation_iff]

private lemma short_weierstrass_nonsingular (a b : K) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (x y : K) (heq : y ^ 2 = x ^ 3 + a * x + b) :
    (shortW a b).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨(short_weierstrass_eq a b x y).mpr heq, ?_⟩
  simp only [zero_mul, sub_zero]
  by_contra h
  push Not at h
  obtain ⟨hx, hy⟩ := h
  have hy0 : y = 0 := by
    have h2y : (2 : K) * y = 0 := by linear_combination hy
    exact (mul_eq_zero.mp h2y).resolve_left (by norm_num)
  have hf0 : x ^ 3 + a * x + b = 0 := by rw [← heq, hy0]; ring
  have hdf0 : 3 * x ^ 2 + a = 0 := by linear_combination -hx
  have hbez : 4 * a ^ 3 + 27 * b ^ 2 =
      (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a) +
      (-18 * a * x + 27 * b) * (x ^ 3 + a * x + b) := by ring
  rw [hdf0, hf0] at hbez
  exact hΔ (by linear_combination hbez)

/-- Short-Weierstrass division polynomials `psi3`, `psi4t`, `psi5`, `phi5`. -/
private def psi3 {F : Type*} [CommRing F] (a b x : F) : F :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

private def psi4t {F : Type*} [CommRing F] (a b x : F) : F :=
  2 * (x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
    4 * a * b * x - 8 * b ^ 2 - a ^ 3)

private def psi5 {F : Type*} [CommRing F] (a b x : F) : F :=
  16 * (x ^ 3 + a * x + b) ^ 2 * psi4t a b x - (psi3 a b x) ^ 3

private def phi5 {F : Type*} [CommRing F] (a b x : F) : F :=
  x * (psi5 a b x) ^ 2 - 4 * (x ^ 3 + a * x + b) * psi3 a b x *
    (psi5 a b x - (psi4t a b x) ^ 2) * psi4t a b x

private lemma short_weierstrass_neg_ns (a b x y : K)
    (hns : (shortW a b).Nonsingular x y) :
    (shortW a b).Nonsingular x (-y) := by
  have h := ((shortW a b).nonsingular_neg x y).mpr hns
  simpa [shortW, WeierstrassCurve.Affine.negY] using h

private lemma short_weierstrass_neg (a b x y : K)
    (hns : (shortW a b).Nonsingular x y) :
    -(Affine.Point.some (W' := shortW a b) x y hns) =
      Affine.Point.some x (-y) (short_weierstrass_neg_ns a b x y hns) := by
  change Affine.Point.neg _ = _
  simp [Affine.Point.neg, shortW, WeierstrassCurve.Affine.negY]

private lemma short_weierstrass_add_ne (a b x₁ y₁ x₂ y₂ : K)
    (h1 : (shortW a b).Nonsingular x₁ y₁)
    (h2 : (shortW a b).Nonsingular x₂ y₂)
    (hne : x₁ ≠ x₂) :
    let W := shortW a b
    let s := (y₂ - y₁) / (x₂ - x₁)
    let x₃ := s ^ 2 - x₁ - x₂
    let y₃ := s * (x₁ - x₃) - y₁
    ∃ h3 : W.Nonsingular x₃ y₃,
      Affine.Point.some x₁ y₁ h1 + Affine.Point.some x₂ y₂ h2 =
        Affine.Point.some x₃ y₃ h3 := by
  intro W s x₃ y₃
  have hs : W.slope x₁ x₂ y₁ y₂ = s := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
    dsimp only [s]
    have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [h12, h21]
    ring
  have hx₃ : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = x₃ := by
    rw [hs]; simp [W, WeierstrassCurve.Affine.addX, x₃]
  have hy₃ : W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) = y₃ := by
    rw [hs]
    simp only [W, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, x₃, y₃,
      zero_mul, add_zero, sub_zero]
    ring
  have hadd := Affine.Point.add_of_X_ne (h₁ := h1) (h₂ := h2) hne
  refine ⟨hx₃ ▸ hy₃ ▸ WeierstrassCurve.Affine.nonsingular_add h1 h2 (fun h => hne h.1), ?_⟩
  rw [hadd]
  congr 1

private lemma short_weierstrass_double (a b x y : K)
    (h1 : (shortW a b).Nonsingular x y)
    (hy : y ≠ 0) :
    let W := shortW a b
    let s := (3 * x ^ 2 + a) / (2 * y)
    let x₂ := s ^ 2 - 2 * x
    let y₂ := s * (x - x₂) - y
    ∃ h2 : W.Nonsingular x₂ y₂,
      Affine.Point.some x y h1 + Affine.Point.some x y h1 =
        Affine.Point.some x₂ y₂ h2 := by
  intro W s x₂ y₂
  have hne : y ≠ W.negY x y := by
    simp only [W, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    intro h
    have : (2 : K) * y = 0 := by linear_combination h
    exact hy ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have hs : W.slope x x y y = s := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    simp only [W, s, WeierstrassCurve.Affine.negY, zero_mul, sub_zero, sub_neg_eq_add]
    have h2y : (2 : K) * y ≠ 0 := mul_ne_zero (by norm_num) hy
    have hyy : y + y ≠ 0 := by rw [← two_mul]; exact h2y
    field_simp [h2y, hyy]
    ring
  have hx₂ : W.addX x x (W.slope x x y y) = x₂ := by
    rw [hs]; simp only [W, WeierstrassCurve.Affine.addX, x₂, zero_mul, add_zero, sub_zero]; ring
  have hy₂ : W.addY x x y (W.slope x x y y) = y₂ := by
    rw [hs]
    simp only [W, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, x₂, y₂,
      zero_mul, add_zero, sub_zero]
    ring
  have hadd := Affine.Point.add_of_Y_ne (h₁ := h1) (h₂ := h1) hne
  refine ⟨hx₂ ▸ hy₂ ▸ WeierstrassCurve.Affine.nonsingular_add h1 h1 (fun h => hne h.2), ?_⟩
  rw [hadd]
  congr 1

private lemma short_weierstrass_double_coords (a b x y : K)
    (heq : y ^ 2 = x ^ 3 + a * x + b) (hy : y ≠ 0) :
    let s := (3 * x ^ 2 + a) / (2 * y)
    let x₂ := s ^ 2 - 2 * x
    let y₂ := s * (x - x₂) - y
    x₂ - x = -psi3 a b x / (4 * y ^ 2) ∧
    y₂ = psi4t a b x / (16 * y ^ 3) := by
  intro s x₂ y₂
  have hy4 : y ^ 4 = (x ^ 3 + a * x + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]
  constructor
  · dsimp only [x₂, s, psi3]
    field_simp [hy]
    rw [heq]; ring
  · dsimp only [y₂, x₂, s, psi4t]
    field_simp [hy]
    rw [hy4, heq]; ring

private lemma short_weierstrass_two_smul_zero_iff (a b x y : K)
    (h1 : (shortW a b).Nonsingular x y) :
    (2 : ℕ) • Affine.Point.some (W' := shortW a b) x y h1 = 0 ↔ y = 0 := by
  rw [two_nsmul]
  constructor
  · intro h
    by_contra hy
    obtain ⟨h2, hadd⟩ := short_weierstrass_double a b x y h1 hy
    rw [hadd] at h
    cases h
  · intro hy
    subst hy
    have hneg : (0 : K) = (shortW a b).negY x 0 := by
      simp [WeierstrassCurve.Affine.negY]
    exact Affine.Point.add_of_Y_eq (h₁ := h1) (h₂ := h1) rfl hneg

private lemma short_weierstrass_five_props (a b x y : K)
    (h1 : (shortW a b).Nonsingular x y) :
    let W := shortW a b
    let P : W.Point := Affine.Point.some x y h1
    ((5 : ℕ) • P = 0 ↔ psi5 a b x = 0) ∧
    (psi5 a b x ≠ 0 → ∃ y₅ h5, (5 : ℕ) • P =
      Affine.Point.some (phi5 a b x / (psi5 a b x) ^ 2) y₅ h5) := by
  intro W P
  have heq : y ^ 2 = x ^ 3 + a * x + b := (short_weierstrass_eq a b x y).mp h1.1
  have hy4 : y ^ 4 = (x ^ 3 + a * x + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]
  by_cases hy : y = 0
  · -- Case 1: 2 • P = 0, so 5 • P = P ≠ 0
    have h2P : (2 : ℕ) • P = 0 := (short_weierstrass_two_smul_zero_iff a b x y h1).mpr hy
    have h5P : (5 : ℕ) • P = P := by
      have h5eq : (5 : ℕ) • P = (2 : ℕ) • ((2 : ℕ) • P) + P := by
        rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, add_nsmul, mul_nsmul', one_nsmul]
      rw [h5eq, h2P, nsmul_zero, zero_add]
    have hPne : P ≠ 0 := fun h => by change Affine.Point.some _ _ _ = Affine.Point.zero at h; cases h
    have hf0 : x ^ 3 + a * x + b = 0 := by rw [← heq, hy]; ring
    have hdx_ne : 3 * x ^ 2 + a ≠ 0 := by
      have hns := ((shortW a b).nonsingular_iff x y).mp h1
      have hns2 := hns.2
      simp only [hy, zero_mul, sub_zero, neg_zero, ne_eq, not_true_eq_false, or_false] at hns2
      intro h0; exact hns2 (by linear_combination -h0)
    have hpsi3_ne : psi3 a b x ≠ 0 := by
      intro h0
      have hsq : -(3 * x ^ 2 + a) ^ 2 = psi3 a b x - 12 * x * (x ^ 3 + a * x + b) := by
        dsimp only [psi3]; ring
      rw [h0, hf0] at hsq
      have : (3 * x ^ 2 + a) ^ 2 = 0 := by linear_combination -hsq
      exact hdx_ne (sq_eq_zero_iff.mp this)
    have hpsi5_ne : psi5 a b x ≠ 0 := by
      dsimp only [psi5]
      rw [hf0]
      simp [pow_eq_zero_iff, hpsi3_ne]
    refine ⟨⟨fun h => (hPne (h5P ▸ h)).elim, fun h => (hpsi5_ne h).elim⟩, fun _ => ?_⟩
    have hphi : phi5 a b x / (psi5 a b x) ^ 2 = x := by
      dsimp only [phi5]
      rw [hf0]
      field_simp [hpsi5_ne]
      ring
    exact ⟨y, hphi.symm ▸ h1, by rw [h5P]; simp [P, hphi]⟩
  · -- Case 2: y ≠ 0, so 2 • P = some x₂ y₂
    obtain ⟨h2, h2eq⟩ := short_weierstrass_double a b x y h1 hy
    set s₂ := (3 * x ^ 2 + a) / (2 * y)
    set x₂ := s₂ ^ 2 - 2 * x
    set y₂ := s₂ * (x - x₂) - y
    have h2P : (2 : ℕ) • P = Affine.Point.some x₂ y₂ h2 := by rw [two_nsmul]; exact h2eq
    obtain ⟨hx₂_sub, hy₂_eq⟩ := short_weierstrass_double_coords a b x y heq hy
    change x₂ - x = -psi3 a b x / (4 * y ^ 2) at hx₂_sub
    change y₂ = psi4t a b x / (16 * y ^ 3) at hy₂_eq
    by_cases hp3 : psi3 a b x = 0
    · -- Case 2a: psi3 = 0, so 3 • P = 0 and 5 • P = -P
      have hx₂_eq : x₂ = x := by
        have : x₂ - x = 0 := by rw [hx₂_sub, hp3]; simp
        exact sub_eq_zero.mp this
      have hy₂_sq : y₂ ^ 2 = y ^ 2 := by
        have h2e := (short_weierstrass_eq a b x₂ y₂).mp h2.1
        rw [hx₂_eq, ← heq] at h2e
        exact h2e
      have hy₂_neg : y₂ = -y := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy₂_sq with hpos | hneg
        · exfalso
          have hP2 : (2 : ℕ) • P = P := by
            rw [h2P]; simp [P, hx₂_eq, hpos]
          have hP0 : P = 0 := by
            have := congrArg (· - P) hP2
            rw [two_nsmul, add_sub_cancel_right, sub_self] at this
            exact this
          exact (fun h : P = 0 => by change Affine.Point.some x y h1 = Affine.Point.zero at h; cases h) hP0
        · exact hneg
      have h3P : (3 : ℕ) • P = 0 := by
        rw [show (3 : ℕ) • P = (2 : ℕ) • P + P by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul], h2P]
        have hneg : y₂ = W.negY x y := by
          simp [W, WeierstrassCurve.Affine.negY, hy₂_neg]
        exact Affine.Point.add_of_Y_eq (h₁ := h2) (h₂ := h1) hx₂_eq hneg
      have h5P : (5 : ℕ) • P = -P := by
        have h5 : (5 : ℕ) • P = (3 : ℕ) • P + (2 : ℕ) • P := by rw [show (5 : ℕ) = 3 + 2 from rfl, add_nsmul]
        rw [h5, h3P, zero_add]
        have h2neg : (2 : ℕ) • P + P = 0 := by
          rw [show (2 : ℕ) • P + P = (3 : ℕ) • P by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]]
          exact h3P
        exact eq_neg_of_add_eq_zero_left h2neg
      have hpsi4t_ne : psi4t a b x ≠ 0 := by
        intro h0
        have hy₂0 : y₂ = 0 := by rw [hy₂_eq, h0, zero_div]
        exact hy (by linear_combination hy₂_neg - hy₂0)
      have hpsi5_ne : psi5 a b x ≠ 0 := by
        dsimp only [psi5]
        rw [hp3, ← heq]
        have h16 : (16 : K) ≠ 0 := by norm_num
        simp [h16, hy, hpsi4t_ne]
      have hneg_ne : -P ≠ 0 := by
        rw [short_weierstrass_neg]
        exact fun h => by cases h
      refine ⟨⟨fun h => (hneg_ne (h5P ▸ h)).elim, fun h => (hpsi5_ne h).elim⟩, fun _ => ?_⟩
      have hphi : phi5 a b x / (psi5 a b x) ^ 2 = x := by
        dsimp only [phi5]
        rw [hp3]
        field_simp [hpsi5_ne]
        ring
      refine ⟨-y, hphi.symm ▸ short_weierstrass_neg_ns a b x y h1, ?_⟩
      rw [h5P, short_weierstrass_neg]
      simp [hphi]
    · -- Case 2b: y ≠ 0 and psi3 ≠ 0, so x₂ ≠ x and 3 • P = 2 • P + P = some x₃ y₃
      have hx₂_ne : x₂ ≠ x := by
        intro h
        have h0 : -psi3 a b x / (4 * y ^ 2) = 0 := by rw [← hx₂_sub, h, sub_self]
        have hden : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
        exact hp3 (neg_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hden))
      obtain ⟨h3, h3eq⟩ := short_weierstrass_add_ne a b x₂ y₂ x y h2 h1 hx₂_ne
      set s₃ := (y - y₂) / (x - x₂)
      set x₃ := s₃ ^ 2 - x₂ - x
      set y₃ := s₃ * (x₂ - x₃) - y₂
      have h3P : (3 : ℕ) • P = Affine.Point.some x₃ y₃ h3 := by
        rw [show (3 : ℕ) • P = (2 : ℕ) • P + P by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul], h2P]
        exact h3eq
      have hx₂_val : x₂ = x - psi3 a b x / (4 * y ^ 2) := by linear_combination hx₂_sub
      have h2y_ne : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
      have h16y_ne : (16 : K) * y ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
      have hs₃_eq : s₃ = (16 * y ^ 4 - psi4t a b x) / (4 * y * psi3 a b x) := by
        have hxsub : x - x₂ = psi3 a b x / (4 * y ^ 2) := by linear_combination -hx₂_sub
        dsimp only [s₃]
        rw [hxsub, hy₂_eq]
        field_simp [hy, hp3]
        ring
      have hrel : (16 * y ^ 4 + psi4t a b x) ^ 2 + 4 * (psi3 a b x) ^ 3 -
          48 * y ^ 2 * x * (psi3 a b x) ^ 2 = 0 := by
        have h2 : y ^ 2 = x ^ 3 + a * x + b := heq
        have h4 : y ^ 4 = (x ^ 3 + a * x + b) ^ 2 := hy4
        have h8 : y ^ 8 = (x ^ 3 + a * x + b) ^ 4 := by rw [show y ^ 8 = (y ^ 4) ^ 2 by ring, h4]; ring
        dsimp only [psi3, psi4t]
        rw [show (16 * y ^ 4 + 2 * (x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
            4 * a * b * x - 8 * b ^ 2 - a ^ 3)) ^ 2 =
            256 * y ^ 8 + 64 * y ^ 4 * (x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
            4 * a * b * x - 8 * b ^ 2 - a ^ 3) +
            4 * (x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
            4 * a * b * x - 8 * b ^ 2 - a ^ 3) ^ 2 by ring, h8, h4, h2]
        ring
      have hx₃_eq : x₃ = x - 4 * y ^ 2 * psi4t a b x / (psi3 a b x) ^ 2 := by
        dsimp only [x₃]
        rw [hs₃_eq, hx₂_val]
        field_simp [hy, hp3]
        linear_combination hrel
      have hpsi5_y : psi5 a b x = 16 * y ^ 4 * psi4t a b x - (psi3 a b x) ^ 3 := by
        dsimp only [psi5]; rw [← heq]; ring
      have hx₃_sub_x₂ : x₃ - x₂ = -psi5 a b x / (4 * y ^ 2 * (psi3 a b x) ^ 2) := by
        rw [hx₃_eq, hx₂_val, hpsi5_y]
        field_simp [hy, hp3]
        ring
      have hy₃_eq : y₃ = y * (psi5 a b x - (psi4t a b x) ^ 2) / (psi3 a b x) ^ 3 := by
        have hstep : y₃ = s₃ * (x - x₃) - y := by
          dsimp only [y₃]
          have : s₃ * (x - x₂) = y - y₂ := div_mul_cancel₀ _ (sub_ne_zero.mpr hx₂_ne.symm)
          linear_combination -this
        rw [hstep, hs₃_eq, hx₃_eq, hpsi5_y]
        field_simp [hy, hp3]
        ring
      have hy₃_plus_y₂ : y₃ + y₂ =
          y * psi5 a b x * (16 * y ^ 4 - psi4t a b x) / (16 * y ^ 4 * (psi3 a b x) ^ 3) := by
        rw [hy₃_eq, hy₂_eq, hpsi5_y]
        field_simp [hy, hp3]
        ring
      have h5P_eq : (5 : ℕ) • P = (3 : ℕ) • P + (2 : ℕ) • P := by rw [show (5 : ℕ) = 3 + 2 from rfl, add_nsmul]
      by_cases hp5 : psi5 a b x = 0
      · -- Case 2b(i): psi5 = 0 => 5 • P = 0
        have hx₃₂ : x₃ = x₂ := by
          have : x₃ - x₂ = 0 := by rw [hx₃_sub_x₂, hp5]; simp
          exact sub_eq_zero.mp this
        have hy₃₂ : y₃ = W.negY x₂ y₂ := by
          simp only [W, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
          have : y₃ + y₂ = 0 := by rw [hy₃_plus_y₂, hp5]; simp
          exact eq_neg_of_add_eq_zero_left this
        have h5z : (5 : ℕ) • P = 0 := by
          rw [h5P_eq, h3P, h2P]
          exact Affine.Point.add_of_Y_eq (h₁ := h3) (h₂ := h2) hx₃₂ hy₃₂
        exact ⟨⟨fun _ => hp5, fun _ => h5z⟩, fun h => (h hp5).elim⟩
      · -- Case 2b(ii): psi5 ≠ 0 => x(5 • P) = phi5 / psi5^2
        have hx₃₂_ne : x₃ ≠ x₂ := by
          intro h
          have h0 : -psi5 a b x / (4 * y ^ 2 * (psi3 a b x) ^ 2) = 0 := by
            rw [← hx₃_sub_x₂, h, sub_self]
          have hden : (4 : K) * y ^ 2 * (psi3 a b x) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)) (pow_ne_zero 2 hp3)
          exact hp5 (neg_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hden))
        obtain ⟨h5, h5add⟩ := short_weierstrass_add_ne a b x₃ y₃ x₂ y₂ h3 h2 hx₃₂_ne
        have h5ne : (5 : ℕ) • P ≠ 0 := by
          rw [h5P_eq, h3P, h2P, h5add]
          exact fun h => by cases h
        refine ⟨⟨fun h => (h5ne h).elim, fun h => (hp5 h).elim⟩, fun _ => ?_⟩
        set s₅ := (y₂ - y₃) / (x₂ - x₃)
        set x₅ := s₅ ^ 2 - x₃ - x₂
        set y₅ := s₅ * (x₃ - x₅) - y₃
        have hx₅_eq : x₅ = phi5 a b x / (psi5 a b x) ^ 2 := by
          have hs₅_eq : s₅ = (16 * y ^ 4 * (psi5 a b x - (psi4t a b x) ^ 2) -
              psi4t a b x * (psi3 a b x) ^ 3) / (-4 * y * psi3 a b x * psi5 a b x) := by
            dsimp only [s₅]
            rw [show x₂ - x₃ = psi5 a b x / (4 * y ^ 2 * (psi3 a b x) ^ 2) by
                  linear_combination -hx₃_sub_x₂, hy₃_eq, hy₂_eq]
            field_simp [hy, hp3, hp5]
            ring
          have hphi5_y : phi5 a b x = x * (psi5 a b x) ^ 2 -
              4 * y ^ 2 * psi3 a b x * (psi5 a b x - (psi4t a b x) ^ 2) * psi4t a b x := by
            dsimp only [phi5]; rw [← heq]
          dsimp only [x₅]
          rw [hs₅_eq, hx₃_eq, hx₂_val, hphi5_y]
          field_simp [hy, hp3, hp5]
          rw [hpsi5_y]
          linear_combination (16 * y ^ 4 * psi4t a b x - (psi3 a b x) ^ 3) ^ 2 * hrel
        refine ⟨y₅, hx₅_eq ▸ h5, ?_⟩
        rw [h5P_eq, h3P, h2P, h5add]
        congr 1

private lemma phi5_ne_zero_of_psi5_eq_zero (a b x : K) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (h5 : psi5 a b x = 0) : phi5 a b x ≠ 0 := by
  intro hphi
  obtain ⟨y, hy⟩ : ∃ y : K, y ^ 2 = x ^ 3 + a * x + b := by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + a * x + b) : Polynomial K).degree ≠ 0 := by
      have : (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + a * x + b) : Polynomial K).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at this; simp at this), this]
      decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨y, ?_⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hy
    exact hy
  let W := shortW a b
  have hns : W.Nonsingular x y := short_weierstrass_nonsingular a b hΔ x y hy
  let P : W.Point := Affine.Point.some x y hns
  have h5P : (5 : ℕ) • P = 0 := (short_weierstrass_five_props a b x y hns).1.mpr h5
  have hPne : P ≠ 0 := fun h => by change Affine.Point.some _ _ _ = Affine.Point.zero at h; cases h
  have hprod : 4 * (x ^ 3 + a * x + b) * psi3 a b x * (psi4t a b x) ^ 3 = 0 := by
    dsimp only [phi5] at hphi
    rw [h5] at hphi
    linear_combination hphi
  have h2_contra : y = 0 → False := fun hy0 => by
    have h2P : (2 : ℕ) • P = 0 := (short_weierstrass_two_smul_zero_iff a b x y hns).mpr hy0
    have hP0 : P = 0 := by
      have : (5 : ℕ) • P = (2 : ℕ) • ((2 : ℕ) • P) + P := by rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, add_nsmul, mul_nsmul', one_nsmul]
      rw [h5P, h2P, nsmul_zero, zero_add] at this
      exact this.symm
    exact hPne hP0
  rcases mul_eq_zero.mp hprod with h12 | hp4
  · rcases mul_eq_zero.mp h12 with h4f | hp3
    · have hf0 : x ^ 3 + a * x + b = 0 := (mul_eq_zero.mp h4f).resolve_left (by norm_num)
      exact h2_contra (sq_eq_zero_iff.mp (hy.trans hf0))
    · by_cases hy0 : y = 0
      · exact h2_contra hy0
      · obtain ⟨h2, h2eq⟩ := short_weierstrass_double a b x y hns hy0
        obtain ⟨hx₂_sub, _⟩ := short_weierstrass_double_coords a b x y hy hy0
        set x₂ := ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x
        set y₂ := ((3 * x ^ 2 + a) / (2 * y)) * (x - x₂) - y
        have hx₂ : x₂ = x := by
          have : x₂ - x = 0 := by rw [hx₂_sub, hp3]; simp
          exact sub_eq_zero.mp this
        have h2P : (2 : ℕ) • P = Affine.Point.some x₂ y₂ h2 := by rw [two_nsmul]; exact h2eq
        have h2eq_sq : y₂ ^ 2 = y ^ 2 := by
          have := (short_weierstrass_eq a b x₂ y₂).mp h2.1
          rw [hx₂, ← hy] at this; exact this
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2eq_sq with hpos | hneg
        · have : (2 : ℕ) • P = P := by rw [h2P]; simp [P, hx₂, hpos]
          have hP0 : P = 0 := by
            have h' := congrArg (· - P) this
            rw [two_nsmul, add_sub_cancel_right, sub_self] at h'
            exact h'
          exact hPne hP0
        · have h3P : (3 : ℕ) • P = 0 := by
            rw [show (3 : ℕ) • P = (2 : ℕ) • P + P by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul], h2P]
            exact Affine.Point.add_of_Y_eq (h₁ := h2) (h₂ := hns) hx₂
              (by simp [WeierstrassCurve.Affine.negY, hneg])
          have hP0 : P = 0 := by
            have : (2 : ℕ) • ((3 : ℕ) • P) = (5 : ℕ) • P + P := by rw [← mul_nsmul', show 2 * 3 = 5 + 1 from rfl, add_nsmul, one_nsmul]
            rw [h3P, h5P, nsmul_zero, zero_add] at this
            exact this.symm
          exact hPne hP0
  · have hp40 : psi4t a b x = 0 := (pow_eq_zero_iff (by norm_num)).mp hp4
    by_cases hy0 : y = 0
    · exact h2_contra hy0
    · obtain ⟨h2, h2eq⟩ := short_weierstrass_double a b x y hns hy0
      obtain ⟨_, hy₂_eq⟩ := short_weierstrass_double_coords a b x y hy hy0
      have hy₂0 : ((3 * x ^ 2 + a) / (2 * y)) *
          (x - (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x)) - y = 0 := by
        rw [hy₂_eq, hp40, zero_div]
      have h4P : (4 : ℕ) • P = 0 := by
        have h2P : (2 : ℕ) • P = Affine.Point.some _ _ h2 := by rw [two_nsmul]; exact h2eq
        rw [show (4 : ℕ) • P = (2 : ℕ) • ((2 : ℕ) • P) by rw [← mul_nsmul'], h2P]
        exact (short_weierstrass_two_smul_zero_iff a b _ _ h2).mpr hy₂0
      have hP0 : P = 0 := by
        have : (5 : ℕ) • P = (4 : ℕ) • P + P := by rw [show (5 : ℕ) = 4 + 1 from rfl, add_nsmul, one_nsmul]
        rw [h5P, h4P, zero_add] at this
        exact this.symm
      exact hPne hP0

private noncomputable def fPoly (a b : K) : Polynomial K :=
  Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b

private noncomputable def psi3Poly (a b : K) : Polynomial K :=
  Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C (6 * a) * Polynomial.X ^ 2 +
    Polynomial.C (12 * b) * Polynomial.X - Polynomial.C (a ^ 2)

private noncomputable def psi4tPoly (a b : K) : Polynomial K :=
  Polynomial.C 2 * (Polynomial.X ^ 6 + Polynomial.C (5 * a) * Polynomial.X ^ 4 +
    Polynomial.C (20 * b) * Polynomial.X ^ 3 - Polynomial.C (5 * a ^ 2) * Polynomial.X ^ 2 -
    Polynomial.C (4 * a * b) * Polynomial.X - Polynomial.C (8 * b ^ 2) - Polynomial.C (a ^ 3))

private noncomputable def psi5Poly (a b : K) : Polynomial K :=
  Polynomial.C 16 * (fPoly a b) ^ 2 * psi4tPoly a b - (psi3Poly a b) ^ 3

private noncomputable def phi5Poly (a b : K) : Polynomial K :=
  Polynomial.X * (psi5Poly a b) ^ 2 -
    Polynomial.C 4 * fPoly a b * psi3Poly a b *
      (psi5Poly a b - (psi4tPoly a b) ^ 2) * psi4tPoly a b

private lemma eval_psi5Poly (a b x : K) :
    (psi5Poly a b).eval x = psi5 a b x := by
  simp [psi5Poly, fPoly, psi3Poly, psi4tPoly, psi5, psi3, psi4t]

private lemma eval_phi5Poly (a b x : K) :
    (phi5Poly a b).eval x = phi5 a b x := by
  simp [phi5Poly, psi5Poly, fPoly, psi3Poly, psi4tPoly, phi5, psi5, psi3, psi4t]

private lemma natDegree_fPoly (a b : K) : (fPoly a b).natDegree = 3 ∧ (fPoly a b).leadingCoeff = 1 := by
  have hd : (fPoly a b).natDegree = 3 := by dsimp [fPoly]; compute_degree!
  refine ⟨hd, ?_⟩
  rw [Polynomial.leadingCoeff, hd]
  dsimp [fPoly]
  simp [Polynomial.coeff_X_pow]

private lemma natDegree_psi3Poly (a b : K) :
    (psi3Poly a b).natDegree = 4 ∧ (psi3Poly a b).leadingCoeff = 3 := by
  have hd : (psi3Poly a b).natDegree = 4 := by
    dsimp [psi3Poly]; compute_degree!
  refine ⟨hd, ?_⟩
  rw [Polynomial.leadingCoeff, hd]
  dsimp [psi3Poly]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma natDegree_psi4tPoly (a b : K) :
    (psi4tPoly a b).natDegree = 6 ∧ (psi4tPoly a b).leadingCoeff = 2 := by
  have hd : (psi4tPoly a b).natDegree = 6 := by
    dsimp [psi4tPoly]; compute_degree!
  refine ⟨hd, ?_⟩
  rw [Polynomial.leadingCoeff, hd]
  dsimp [psi4tPoly]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma natDegree_psi5Poly (a b : K) :
    (psi5Poly a b).natDegree = 12 ∧ (psi5Poly a b).leadingCoeff = 5 := by
  have ⟨hf_d, hf_l⟩ := natDegree_fPoly a b
  have ⟨h3_d, h3_l⟩ := natDegree_psi3Poly a b
  have ⟨h4_d, h4_l⟩ := natDegree_psi4tPoly a b
  set p1 := Polynomial.C (16 : K) * (fPoly a b) ^ 2 * psi4tPoly a b
  set p2 := (psi3Poly a b) ^ 3
  have hp1_d : p1.natDegree = 12 := by
    have h1 : (Polynomial.C (16 : K) * (fPoly a b) ^ 2).natDegree = 6 := by
      rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_pow, hf_d]
    have h1ne : Polynomial.C (16 : K) * (fPoly a b) ^ 2 ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have h4ne : psi4tPoly a b ≠ 0 := by intro h0; rw [h0] at h4_d; simp at h4_d
    dsimp only [p1]
    rw [Polynomial.natDegree_mul h1ne h4ne, h1, h4_d]
  have hp1_l : p1.coeff 12 = 32 := by
    rw [← hp1_d, ← Polynomial.leadingCoeff]
    dsimp only [p1]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_pow, hf_l, h4_l]
    norm_num
  have hp2_d : p2.natDegree = 12 := by
    dsimp only [p2]; rw [Polynomial.natDegree_pow, h3_d]
  have hp2_l : p2.coeff 12 = 27 := by
    rw [← hp2_d, ← Polynomial.leadingCoeff]
    dsimp only [p2]
    rw [Polynomial.leadingCoeff_pow, h3_l]
    norm_num
  have hcoeff12 : (psi5Poly a b).coeff 12 = 5 := by
    change (p1 - p2).coeff 12 = 5
    rw [Polynomial.coeff_sub, hp1_l, hp2_l]; norm_num
  have hle : (psi5Poly a b).natDegree ≤ 12 := by
    change (p1 - p2).natDegree ≤ 12
    exact (Polynomial.natDegree_sub_le p1 p2).trans (by rw [hp1_d, hp2_d]; simp)
  have hge : 12 ≤ (psi5Poly a b).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff12]; norm_num)
  have hd : (psi5Poly a b).natDegree = 12 := le_antisymm hle hge
  exact ⟨hd, by rw [Polynomial.leadingCoeff, hd, hcoeff12]⟩

private lemma natDegree_phi5Poly (a b : K) :
    (phi5Poly a b).natDegree = 25 ∧ (phi5Poly a b).leadingCoeff = 1 := by
  have ⟨hf_d, hf_l⟩ := natDegree_fPoly a b
  have ⟨h3_d, h3_l⟩ := natDegree_psi3Poly a b
  have ⟨h4_d, h4_l⟩ := natDegree_psi4tPoly a b
  have ⟨h5_d, h5_l⟩ := natDegree_psi5Poly a b
  set q := psi5Poly a b - (psi4tPoly a b) ^ 2
  have h4sq_d : ((psi4tPoly a b) ^ 2).natDegree = 12 := by rw [Polynomial.natDegree_pow, h4_d]
  have h4sq_c : ((psi4tPoly a b) ^ 2).coeff 12 = 4 := by
    rw [← h4sq_d, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow, h4_l]; norm_num
  have h5_c : (psi5Poly a b).coeff 12 = 5 := by rw [← h5_d, ← Polynomial.leadingCoeff, h5_l]
  have hq_c : q.coeff 12 = 1 := by dsimp only [q]; rw [Polynomial.coeff_sub, h5_c, h4sq_c]; norm_num
  have hq_le : q.natDegree ≤ 12 :=
    (Polynomial.natDegree_sub_le _ _).trans (by rw [h5_d, h4sq_d]; simp)
  have hq_d : q.natDegree = 12 :=
    le_antisymm hq_le (Polynomial.le_natDegree_of_ne_zero (by rw [hq_c]; norm_num))
  have hq_l : q.leadingCoeff = 1 := by rw [Polynomial.leadingCoeff, hq_d, hq_c]
  set r1 := Polynomial.X * (psi5Poly a b) ^ 2
  set r2 := Polynomial.C (4 : K) * fPoly a b * psi3Poly a b * q * psi4tPoly a b
  have h5ne : psi5Poly a b ≠ 0 := by intro h0; rw [h0] at h5_d; simp at h5_d
  have hr1_d : r1.natDegree = 25 := by
    dsimp only [r1]
    rw [Polynomial.natDegree_X_mul (pow_ne_zero 2 h5ne), Polynomial.natDegree_pow, h5_d]
  have hr1_c : r1.coeff 25 = 25 := by
    rw [← hr1_d, ← Polynomial.leadingCoeff]
    dsimp only [r1]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
      Polynomial.leadingCoeff_pow, h5_l]
    norm_num
  have hfne : fPoly a b ≠ 0 := by intro h0; rw [h0] at hf_d; simp at hf_d
  have h3ne : psi3Poly a b ≠ 0 := by intro h0; rw [h0] at h3_d; simp at h3_d
  have hqne : q ≠ 0 := by intro h0; rw [h0] at hq_d; simp at hq_d
  have h4ne : psi4tPoly a b ≠ 0 := by intro h0; rw [h0] at h4_d; simp at h4_d
  have hr2_d : r2.natDegree = 25 := by
    dsimp only [r2]
    have hA : (Polynomial.C (4 : K) * fPoly a b).natDegree = 3 := by
      rw [Polynomial.natDegree_C_mul (by norm_num), hf_d]
    have hAne : Polynomial.C (4 : K) * fPoly a b ≠ 0 := by intro h; rw [h] at hA; simp at hA
    have hB : (Polynomial.C (4 : K) * fPoly a b * psi3Poly a b).natDegree = 7 := by
      rw [Polynomial.natDegree_mul hAne h3ne, hA, h3_d]
    have hBne : Polynomial.C (4 : K) * fPoly a b * psi3Poly a b ≠ 0 := by
      intro h; rw [h] at hB; simp at hB
    have hC : (Polynomial.C (4 : K) * fPoly a b * psi3Poly a b * q).natDegree = 19 := by
      rw [Polynomial.natDegree_mul hBne hqne, hB, hq_d]
    have hCne : Polynomial.C (4 : K) * fPoly a b * psi3Poly a b * q ≠ 0 := by
      intro h; rw [h] at hC; simp at hC
    rw [Polynomial.natDegree_mul hCne h4ne, hC, h4_d]
  have hr2_c : r2.coeff 25 = 24 := by
    rw [← hr2_d, ← Polynomial.leadingCoeff]
    dsimp only [r2]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hf_l, h3_l, hq_l, h4_l]
    norm_num
  have hcoeff25 : (phi5Poly a b).coeff 25 = 1 := by
    change (r1 - r2).coeff 25 = 1
    rw [Polynomial.coeff_sub, hr1_c, hr2_c]; norm_num
  have hle : (phi5Poly a b).natDegree ≤ 25 := by
    change (r1 - r2).natDegree ≤ 25
    exact (Polynomial.natDegree_sub_le r1 r2).trans (by rw [hr1_d, hr2_d]; simp)
  have hd : (phi5Poly a b).natDegree = 25 :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff25]; norm_num))
  exact ⟨hd, by rw [Polynomial.leadingCoeff, hd, hcoeff25]⟩

private lemma five_smul_surjective (E : RatEllipticCurve) :
    ∀ P : (baseChangeK E.toWeierstrass).Point,
      ∃ Q : (baseChangeK E.toWeierstrass).Point, (5 : ℕ) • Q = P := by
  rw [toWeierstrass_baseChangeK]
  set a : K := (E.A : K)
  set b : K := (E.B : K)
  have hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := toWeierstrass_disc_ne_zero E
  let W := shortW a b
  intro P
  cases P with
  | zero => exact ⟨Affine.Point.zero, by change (5 : ℕ) • (0 : W.Point) = 0; exact nsmul_zero 5⟩
  | some xP yP hP =>
    let H : Polynomial K := phi5Poly a b - Polynomial.C xP * (psi5Poly a b) ^ 2
    have hH_d : H.natDegree = 25 := by
      have ⟨hphi_d, _⟩ := natDegree_phi5Poly a b
      have ⟨hpsi_d, _⟩ := natDegree_psi5Poly a b
      have hsub_le : (Polynomial.C xP * (psi5Poly a b) ^ 2).natDegree ≤ 24 := by
        calc (Polynomial.C xP * (psi5Poly a b) ^ 2).natDegree
            ≤ (Polynomial.C xP).natDegree + ((psi5Poly a b) ^ 2).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + ((psi5Poly a b) ^ 2).natDegree := by rw [Polynomial.natDegree_C]
          _ ≤ 2 * (psi5Poly a b).natDegree := by rw [zero_add]; exact Polynomial.natDegree_pow_le
          _ = 24 := by rw [hpsi_d]
      dsimp only [H]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega : _ < (phi5Poly a b).natDegree),
        hphi_d]
    have hH_deg : H.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hH_d; simp at hH_d), hH_d]
      decide
    obtain ⟨xQ, hxQ⟩ := IsAlgClosed.exists_root H hH_deg
    have hxQ_eq : phi5 a b xQ = xP * (psi5 a b xQ) ^ 2 := by
      simp only [Polynomial.IsRoot, H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, eval_phi5Poly, eval_psi5Poly, sub_eq_zero] at hxQ
      exact hxQ
    have hpsi5_ne : psi5 a b xQ ≠ 0 := by
      intro h0
      have hphi0 : phi5 a b xQ = 0 := by rw [hxQ_eq, h0]; ring
      exact phi5_ne_zero_of_psi5_eq_zero a b xQ hΔ h0 hphi0
    have hdiv : phi5 a b xQ / (psi5 a b xQ) ^ 2 = xP := by
      rw [hxQ_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hpsi5_ne)]
    obtain ⟨yQ, hyQ⟩ : ∃ yQ : K, yQ ^ 2 = xQ ^ 3 + a * xQ + b := by
      have hdeg : (Polynomial.X ^ 2 - Polynomial.C (xQ ^ 3 + a * xQ + b) : Polynomial K).degree ≠ 0 := by
        have : (Polynomial.X ^ 2 - Polynomial.C (xQ ^ 3 + a * xQ + b) : Polynomial K).natDegree = 2 := by
          compute_degree!
        rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at this; simp at this), this]
        decide
      obtain ⟨yQ, hyQ⟩ := IsAlgClosed.exists_root _ hdeg
      refine ⟨yQ, ?_⟩
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hyQ
      exact hyQ
    have hQns : W.Nonsingular xQ yQ := short_weierstrass_nonsingular a b hΔ xQ yQ hyQ
    let Q : W.Point := Affine.Point.some xQ yQ hQns
    obtain ⟨y₅, h5, h5Q⟩ := (short_weierstrass_five_props a b xQ yQ hQns).2 hpsi5_ne
    have h5' : W.Nonsingular xP y₅ := hdiv ▸ h5
    have h5Q' : (5 : ℕ) • Q = Affine.Point.some xP y₅ h5' := h5Q.trans (by simp [hdiv])
    have hy₅_sq : y₅ ^ 2 = yP ^ 2 := by
      have h1e := (short_weierstrass_eq a b xP y₅).mp h5'.1
      have h2e := (short_weierstrass_eq a b xP yP).mp hP.1
      rw [h1e, h2e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy₅_sq with hpos | hneg
    · refine ⟨Q, ?_⟩
      rw [h5Q']; simp [hpos]
    · refine ⟨-Q, ?_⟩
      rw [show (5 : ℕ) • (-Q) = -((5 : ℕ) • Q) by rw [← Nat.cast_smul_eq_nsmul ℤ, smul_neg, Nat.cast_smul_eq_nsmul], h5Q', short_weierstrass_neg]
      simp [show -y₅ = yP by linear_combination -hneg]

private lemma finite_five_torsion (E : RatEllipticCurve) :
    Finite { P : (baseChangeK E.toWeierstrass).Point // (5 : ℕ) • P = 0 } := by
  rw [toWeierstrass_baseChangeK]
  set a : K := (E.A : K)
  set b : K := (E.B : K)
  let W := shortW a b
  have hne : psi5Poly a b ≠ 0 := by
    intro h0; have := (natDegree_psi5Poly a b).1; rw [h0] at this; simp at this
  let Sx : Finset K := (psi5Poly a b).roots.toFinset
  let pickY : K → K := fun x =>
    if h : ∃ z : K, z ^ 2 = x ^ 3 + a * x + b then Classical.choose h else 0
  let f : { P : W.Point // (5 : ℕ) • P = 0 } → Option (Sx × Bool) := fun ⟨P, hP⟩ =>
    match P with
    | .zero => none
    | .some x y hns =>
      let hx : x ∈ Sx := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, eval_psi5Poly]
        exact (short_weierstrass_five_props a b x y hns).1.mp hP
      some (⟨x, hx⟩, decide (y = pickY x))
  refine Finite.of_injective f ?_
  rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hfeq
  apply Subtype.ext
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some _ _ _ => simp [f] at hfeq
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero => simp [f] at hfeq
    | some x₂ y₂ h₂ =>
      simp only [f, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hfeq
      obtain ⟨hx, hb⟩ := hfeq
      subst hx
      have hex : ∃ z : K, z ^ 2 = x₁ ^ 3 + a * x₁ + b :=
        ⟨y₁, (short_weierstrass_eq a b x₁ y₁).mp h₁.1⟩
      have hy0_sq : (pickY x₁) ^ 2 = x₁ ^ 3 + a * x₁ + b := by
        simp only [pickY, dif_pos hex]
        exact Classical.choose_spec hex
      have hy₁_sq : y₁ ^ 2 = (pickY x₁) ^ 2 := by
        rw [(short_weierstrass_eq a b x₁ y₁).mp h₁.1, hy0_sq]
      have hy₂_sq : y₂ ^ 2 = (pickY x₁) ^ 2 := by
        rw [(short_weierstrass_eq a b x₁ y₂).mp h₂.1, hy0_sq]
      have hy_eq : y₁ = y₂ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy₁_sq with h1p | h1n <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy₂_sq with h2p | h2n
        · exact h1p.trans h2p.symm
        · by_cases hy0z : pickY x₁ = 0
          · rw [h1p, h2n, hy0z, neg_zero]
          · exfalso
            have hne' : -pickY x₁ ≠ pickY x₁ := fun hh => hy0z (by
              have : (2 : K) * pickY x₁ = 0 := by linear_combination -hh
              exact (mul_eq_zero.mp this).resolve_left (by norm_num))
            simp [h1p, h2n, hne'] at hb
        · by_cases hy0z : pickY x₁ = 0
          · rw [h1n, h2p, hy0z, neg_zero]
          · exfalso
            have hne' : -pickY x₁ ≠ pickY x₁ := fun hh => hy0z (by
              have : (2 : K) * pickY x₁ = 0 := by linear_combination -hh
              exact (mul_eq_zero.mp this).resolve_left (by norm_num))
            simp [h1n, h2p, hne'] at hb
        · exact h1n.trans h2n.symm
      subst hy_eq
      rfl

private lemma continuous_galois_point_action (W : Affine ℚ) (Q : (W.baseChange K).Point) :
    let _ : TopologicalSpace (W.baseChange K).Point := ⊥
    Continuous (fun σ : Gℚ => Affine.Point.map (W' := W) σ.toAlgHom Q) := by
  let _ : TopologicalSpace (W.baseChange K).Point := ⊥
  have _ : DiscreteTopology (W.baseChange K).Point := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro P
  rw [isOpen_iff_mem_nhds]
  intro σ hσ
  cases Q with
  | zero =>
    have hpre : (fun τ : Gℚ => Affine.Point.map (W' := W) τ.toAlgHom Affine.Point.zero) ⁻¹' {P} =
        Set.univ := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      simpa [Affine.Point.map] using hσ
    rw [hpre]
    exact Filter.univ_mem
  | some x y hQ =>
    let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({x, y} : Set K)
    have hF_fin : FiniteDimensional ℚ F := by
      apply IntermediateField.finiteDimensional_adjoin
      intro z _
      exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
    let U : Subgroup Gℚ := F.fixingSubgroup
    have hU_open : IsOpen (U : Set Gℚ) :=
      IntermediateField.fixingSubgroup_isOpen F
    have hcoset_open : IsOpen ((fun τ : Gℚ => σ * τ) '' (U : Set Gℚ)) :=
      (Homeomorph.mulLeft σ).isOpenMap _ hU_open
    have hmem : σ ∈ (fun τ : Gℚ => σ * τ) '' (U : Set Gℚ) :=
      ⟨1, U.one_mem, mul_one σ⟩
    refine Filter.mem_of_superset (hcoset_open.mem_nhds hmem) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hx : τ.toAlgHom x = x := hτ ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have hy : τ.toAlgHom y = y := hτ ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have hτQ : Affine.Point.map (W' := W) τ.toAlgHom (Affine.Point.some x y hQ) =
        Affine.Point.some x y hQ := by
      simp [Affine.Point.map, hx, hy]
    change Affine.Point.map (W' := W) (σ * τ).toAlgHom (Affine.Point.some x y hQ) = P
    rw [Field.absoluteGaloisGroup.mul_toAlgHom, ← Affine.Point.map_map, hτQ]
    exact hσ

private lemma exists_rat_point_of_galois_fixed (W : Affine ℚ) (Q : (W.baseChange K).Point)
    (hfix : ∀ σ : Gℚ, Affine.Point.map (W' := W) σ.toAlgHom Q = Q) :
    ∃ R : W.Point, Affine.Point.map (W' := W) (Algebra.ofId ℚ K) R = Q := by
  cases Q with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hQ =>
    have hfx : ∀ σ : Gℚ, σ.toAlgHom x = x := by
      intro σ
      have h1 := hfix σ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at h1
      exact h1.1
    have hfy : ∀ σ : Gℚ, σ.toAlgHom y = y := by
      intro σ
      have h1 := hfix σ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at h1
      exact h1.2
    obtain ⟨x₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hfx
    obtain ⟨y₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hfy
    have hns : W.Nonsingular x₀ y₀ :=
      (W.baseChange_nonsingular (Algebra.ofId ℚ K).injective x₀ y₀).mp hQ
    exact ⟨Affine.Point.some x₀ y₀ hns, rfl⟩


end FiveDivision


/- ### Part 3: 5-Selmer group, Kummer injection `E(ℚ)/5E(ℚ) ↪ Sel_5(E)`, and surjection `Sel_5(E) ↠ Ш(E)[5]` -/

section KummerAndSha5

private noncomputable abbrev idG : Gℚ →ₜ* Gℚ := ContinuousMonoidHom.id Gℚ

private noncomputable abbrev torsionSub (W : Affine ℚ) (m : ℕ) :
    AddSubgroup W.galoisRepresentation.V :=
  (nsmulAddMonoidHom m).ker

private noncomputable abbrev torsionRep (W : Affine ℚ) (m : ℕ) : TopRep ℤ Gℚ :=
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let ρ := W.galoisRepresentation.ρ
  TopRep.of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ σ P.1,
      (by change m • ρ σ P.1 = 0; rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) :
      torsionSub W m →+ torsionSub W m).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ (σ * τ) P.1 = ρ σ (ρ τ P.1); simp))

private noncomputable abbrev torsionIncl (W : Affine ℚ) (m : ℕ) :
    TopRep.res idG (torsionRep W m) ⟶ W.galoisRepresentation :=
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  ConcreteCategory.ofHom (C := TopRep ℤ _)
    ⟨⟨(torsionSub W m).subtype.toIntLinearMap, continuous_of_discreteTopology⟩,
      fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩


private lemma rho_mul (W : Affine ℚ) (g h : Gℚ) (Q : W.galoisRepresentation.V) :
    W.galoisRepresentation.ρ g (W.galoisRepresentation.ρ h Q) =
      W.galoisRepresentation.ρ (g * h) Q := by
  have h1 := congrArg (fun f => f Q) (W.galoisRepresentation.ρ.toMonoidHom.map_mul g h)
  exact h1.symm

private lemma rho_one (W : Affine ℚ) (Q : W.galoisRepresentation.V) :
    W.galoisRepresentation.ρ 1 Q = Q := by
  have h1 := congrArg (fun f => f Q) W.galoisRepresentation.ρ.toMonoidHom.map_one
  exact h1

private lemma continuous_rho_apply (W : Affine ℚ) (Q : W.galoisRepresentation.V) :
    Continuous (fun g : Gℚ => W.galoisRepresentation.ρ g Q) :=
  continuous_galois_point_action W Q

/-- Canonical additive injection `W(ℚ) →+ W(ℚ̄)` into `W.galoisRepresentation.V`. -/
private noncomputable def ratToGeom (W : Affine ℚ) : W.Point →+ W.galoisRepresentation.V :=
  (Affine.Point.map (W' := W) (Algebra.ofId ℚ K)).comp
    (Affine.Point.map (W' := W) (AlgEquiv.refl (R := ℚ) (A₁ := ℚ)).toAlgHom)

private lemma ratToGeom_injective (W : Affine ℚ) : Function.Injective (ratToGeom W) := by
  intro P₁ P₂ h
  have h1 := Affine.Point.map_injective (W' := W) (Algebra.ofId ℚ K) h
  exact Affine.Point.map_injective (W' := W)
    (AlgEquiv.refl (R := ℚ) (A₁ := ℚ)).toAlgHom h1

private lemma ratToGeom_apply (W : Affine ℚ) (P : W.Point) :
    ratToGeom W P = Affine.Point.map (W' := W) (Algebra.ofId ℚ K) P := by
  cases P <;> rfl

/-- Build a 0-cochain in `W.galoisRepresentation` from a geometric point `Q`. -/
private noncomputable def cochain0Full (W : Affine ℚ) (Q : W.galoisRepresentation.V) :
    (TopRep.homogeneousCochains W.galoisRepresentation).X 0 :=
  ⟨⟨fun g => W.galoisRepresentation.ρ g Q, continuous_rho_apply W Q⟩, by
    rw [ContRepresentation.mem_invariants]
    intro g
    ext x
    change W.galoisRepresentation.ρ g (W.galoisRepresentation.ρ (g⁻¹ * x) Q) =
      W.galoisRepresentation.ρ x Q
    rw [rho_mul, mul_inv_cancel_left]⟩

/-- Build a 0-cochain in `torsionRep W m` from an `m`-torsion point `T`. -/
private noncomputable def cochain0Tors (W : Affine ℚ) (m : ℕ) (T : torsionSub W m) :
    (TopRep.homogeneousCochains (torsionRep W m)).X 0 :=
  ⟨⟨fun g => (torsionRep W m).ρ g T, by
    exact Continuous.subtype_mk (continuous_rho_apply W T.1) _⟩, by
    rw [ContRepresentation.mem_invariants]
    intro g
    ext x
    change W.galoisRepresentation.ρ g (W.galoisRepresentation.ρ (g⁻¹ * x) T.1) =
      W.galoisRepresentation.ρ x T.1
    rw [rho_mul, mul_inv_cancel_left]⟩

/-- Build a homogeneous 1-cochain in `torsionRep W m` from `Q` with `m • Q` fixed by `Gℚ`. -/
private noncomputable def kummerCochain (W : Affine ℚ) (m : ℕ) (Q : W.galoisRepresentation.V)
    (hQ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q) = m • Q) :
    (TopRep.homogeneousCochains (torsionRep W m)).X 1 := by
  have hmem : ∀ g₀ g₁ : Gℚ,
      W.galoisRepresentation.ρ g₁ Q - W.galoisRepresentation.ρ g₀ Q ∈ torsionSub W m := by
    intro g₀ g₁
    change m • (W.galoisRepresentation.ρ g₁ Q - W.galoisRepresentation.ρ g₀ Q) = 0
    rw [smul_sub, ← map_nsmul, ← map_nsmul, hQ g₁, hQ g₀, sub_self]
  let _ : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let F : C(Gℚ × Gℚ, (torsionRep W m).V) :=
    ⟨fun p => ⟨W.galoisRepresentation.ρ p.2 Q - W.galoisRepresentation.ρ p.1 Q, hmem p.1 p.2⟩,
      Continuous.subtype_mk
        (((continuous_rho_apply W Q).comp continuous_snd).sub
          ((continuous_rho_apply W Q).comp continuous_fst)) _⟩
  refine ⟨ContinuousMap.curry F, ?_⟩
  rw [ContRepresentation.mem_invariants]
  intro g
  ext g₀ g₁
  change (W.galoisRepresentation.ρ g
      (W.galoisRepresentation.ρ (g⁻¹ * g₁) Q - W.galoisRepresentation.ρ (g⁻¹ * g₀) Q)) =
    W.galoisRepresentation.ρ g₁ Q - W.galoisRepresentation.ρ g₀ Q
  rw [map_sub, rho_mul, rho_mul, mul_inv_cancel_left, mul_inv_cancel_left]

private lemma kummerCochain_eval (W : Affine ℚ) (m : ℕ) (Q : W.galoisRepresentation.V)
    (hQ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q) = m • Q) (g₀ g₁ : Gℚ) :
    (((kummerCochain W m Q hQ).1 g₀) g₁).1 =
      W.galoisRepresentation.ρ g₁ Q - W.galoisRepresentation.ρ g₀ Q := rfl

private lemma kummerCochain_d12 (W : Affine ℚ) (m : ℕ) (Q : W.galoisRepresentation.V)
    (hQ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q) = m • Q) :
    ((TopRep.homogeneousCochains (torsionRep W m)).d 1 2).hom (kummerCochain W m Q hQ) = 0 := by
  apply Subtype.ext
  ext g₀ g₁ g₂
  change ((((((TopRep.homogeneousCochains (torsionRep W m)).d 1 2).hom
      (kummerCochain W m Q hQ)).1 g₀) g₁) g₂).1 = 0
  rw [d12_eval]
  change ((((kummerCochain W m Q hQ).1 g₁) g₂).1 - (((kummerCochain W m Q hQ).1 g₀) g₂).1) +
      (((kummerCochain W m Q hQ).1 g₀) g₁).1 = 0
  rw [kummerCochain_eval, kummerCochain_eval, kummerCochain_eval]
  abel

private noncomputable def kummerClass (W : Affine ℚ) (m : ℕ) (Q : W.galoisRepresentation.V)
    (hQ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q) = m • Q) :
    continuousCohomology 1 (torsionRep W m) :=
  mkH1 (torsionRep W m) (kummerCochain W m Q hQ) (kummerCochain_d12 W m Q hQ)

private lemma kummerClass_eq_of_same_smul (W : Affine ℚ) (m : ℕ)
    (Q₁ Q₂ : W.galoisRepresentation.V)
    (hQ₁ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q₁) = m • Q₁)
    (hQ₂ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q₂) = m • Q₂)
    (hsame : m • Q₁ = m • Q₂) :
    kummerClass W m Q₁ hQ₁ = kummerClass W m Q₂ hQ₂ := by
  rw [← sub_eq_zero]
  have hT : Q₁ - Q₂ ∈ torsionSub W m := by
    change m • (Q₁ - Q₂) = 0
    rw [smul_sub, hsame, sub_self]
  have hQdiff : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • (Q₁ - Q₂)) = m • (Q₁ - Q₂) := by
    intro g; rw [smul_sub, hsame, sub_self, map_zero]
  have hadd : kummerCochain W m (Q₁ - Q₂) hQdiff + kummerCochain W m Q₂ hQ₂ =
      kummerCochain W m Q₁ hQ₁ := by
    apply Subtype.ext; ext g₀ g₁
    change (((kummerCochain W m (Q₁ - Q₂) hQdiff).1 g₀) g₁).1 +
        (((kummerCochain W m Q₂ hQ₂).1 g₀) g₁).1 =
      (((kummerCochain W m Q₁ hQ₁).1 g₀) g₁).1
    rw [kummerCochain_eval, kummerCochain_eval, kummerCochain_eval]
    simp only [map_sub]; abel
  have hsub : kummerClass W m Q₁ hQ₁ - kummerClass W m Q₂ hQ₂ =
      kummerClass W m (Q₁ - Q₂) hQdiff := by
    rw [sub_eq_iff_eq_add]
    unfold kummerClass
    rw [← mkH1_add]
    congr 1
    exact hadd.symm
  rw [hsub]
  unfold kummerClass
  rw [mkH1_eq_zero_iff]
  refine ⟨cochain0Tors W m ⟨Q₁ - Q₂, hT⟩, ?_⟩
  apply Subtype.ext; ext g₀ g₁
  change (((((TopRep.homogeneousCochains (torsionRep W m)).d 0 1).hom
      (cochain0Tors W m ⟨Q₁ - Q₂, hT⟩)).1 g₀) g₁).1 =
    (((kummerCochain W m (Q₁ - Q₂) hQdiff).1 g₀) g₁).1
  rw [d01_eval, kummerCochain_eval]
  rfl

private lemma kummerClass_incl_eq_zero (W : Affine ℚ) (m : ℕ) (Q : W.galoisRepresentation.V)
    (hQ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q) = m • Q) :
    (ContinuousCohomology.map idG (torsionIncl W m) 1).hom (kummerClass W m Q hQ) = 0 := by
  let w := ((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom (cochain0Full W Q)
  have hw : ((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom w = 0 := by
    apply Subtype.ext; ext g₀ g₁ g₂
    change (((((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom w).1 g₀) g₁) g₂ = 0
    rw [d12_eval]
    change (((((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom
        (cochain0Full W Q)).1 g₁) g₂) -
        (((((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom
        (cochain0Full W Q)).1 g₀) g₂) +
        (((((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom
        (cochain0Full W Q)).1 g₀) g₁) = 0
    rw [d01_eval, d01_eval, d01_eval]
    abel
  rw [kummerClass, map_mkH1 idG (torsionIncl W m) (kummerCochain W m Q hQ)
      (kummerCochain_d12 W m Q hQ) w hw]
  · exact (mkH1_eq_zero_iff W.galoisRepresentation w hw).mpr ⟨cochain0Full W Q, rfl⟩
  · intro g₀ g₁
    change ((((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom
        (cochain0Full W Q)).1 g₀) g₁ = (((kummerCochain W m Q hQ).1 g₀) g₁).1
    rw [d01_eval, kummerCochain_eval]
    rfl


private lemma galois_fix_rat_point (W : Affine ℚ) (P : W.Point) (g : Gℚ) :
    W.galoisRepresentation.ρ g (ratToGeom W P) = ratToGeom W P := by
  rw [ratToGeom_apply]
  cases P with
  | zero => rfl
  | some x y hP =>
    change Affine.Point.some (g.toAlgHom (algebraMap ℚ K x)) (g.toAlgHom (algebraMap ℚ K y)) _ =
      Affine.Point.some (algebraMap ℚ K x) (algebraMap ℚ K y) _
    congr 1
    · exact g.toAlgHom.commutes x
    · exact g.toAlgHom.commutes y

/-- The Kummer homomorphism `W(ℚ) →+ divSel2(W)` for `W = E^d`. -/

private noncomputable abbrev sel5Of (W : Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (torsionRep W 5)) :=
  (ContinuousCohomology.tateShafarevich
    (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) ↦
      v.adicCompletion ℚ) W.galoisRepresentation 1).comap
    (ContinuousCohomology.map idG (torsionIncl W 5) 1).hom.toAddMonoidHom

private lemma kummerClass_add (W : Affine ℚ) (m : ℕ)
    (Q₁ Q₂ : W.galoisRepresentation.V)
    (hQ₁ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q₁) = m • Q₁)
    (hQ₂ : ∀ g : Gℚ, W.galoisRepresentation.ρ g (m • Q₂) = m • Q₂) :
    kummerClass W m (Q₁ + Q₂) (fun g => by
      rw [smul_add, map_add, hQ₁ g, hQ₂ g]) =
      kummerClass W m Q₁ hQ₁ + kummerClass W m Q₂ hQ₂ := by
  dsimp only [kummerClass]
  rw [← mkH1_add]
  dsimp only [mkH1]
  congr 1
  apply mkSC_congr
  apply Subtype.ext; ext g₀ g₁
  change (((kummerCochain W m (Q₁ + Q₂) _).1 g₀) g₁).1 =
    (((kummerCochain W m Q₁ hQ₁).1 g₀) g₁).1 + (((kummerCochain W m Q₂ hQ₂).1 g₀) g₁).1
  rw [kummerCochain_eval, kummerCochain_eval, kummerCochain_eval, map_add, map_add]
  abel

private noncomputable def kummerHom5 (E : RatEllipticCurve) :
    E.toWeierstrass.Point →+ sel5Of E.toWeierstrass := by
  let W := E.toWeierstrass
  have h5_surj : ∀ P : W.galoisRepresentation.V, ∃ Q : W.galoisRepresentation.V, (5 : ℕ) • Q = P :=
    five_smul_surjective E
  let pickQ : W.Point → W.galoisRepresentation.V :=
    fun P => Classical.choose (h5_surj (ratToGeom W P))
  have hpickQ : ∀ P : W.Point, (5 : ℕ) • pickQ P = ratToGeom W P :=
    fun P => Classical.choose_spec (h5_surj (ratToGeom W P))
  have hQ_fix : ∀ (P : W.Point) (Q : W.galoisRepresentation.V),
      (5 : ℕ) • Q = ratToGeom W P →
      ∀ g : Gℚ, W.galoisRepresentation.ρ g ((5 : ℕ) • Q) = (5 : ℕ) • Q := by
    intro P Q hQ g
    rw [hQ]
    exact galois_fix_rat_point W P g
  refine
    { toFun := fun P =>
        ⟨kummerClass W 5 (pickQ P) (hQ_fix P (pickQ P) (hpickQ P)), by
          change (ContinuousCohomology.map idG (torsionIncl W 5) 1).hom
            (kummerClass W 5 (pickQ P) (hQ_fix P (pickQ P) (hpickQ P))) ∈
            ContinuousCohomology.tateShafarevich
              (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) ↦
                v.adicCompletion ℚ) W.galoisRepresentation 1
          rw [kummerClass_incl_eq_zero]
          exact zero_mem _⟩
      map_zero' := by
        apply Subtype.ext
        change kummerClass W 5 (pickQ 0) _ = 0
        have h0 : (5 : ℕ) • (0 : W.galoisRepresentation.V) = (5 : ℕ) • pickQ 0 := by
          rw [hpickQ 0, map_zero, nsmul_zero]
        have h0fix : ∀ g : Gℚ,
            W.galoisRepresentation.ρ g ((5 : ℕ) • (0 : W.galoisRepresentation.V)) =
              (5 : ℕ) • (0 : W.galoisRepresentation.V) := fun g => by simp
        rw [← kummerClass_eq_of_same_smul W 5 0 (pickQ 0) h0fix _ h0]
        dsimp only [kummerClass]
        rw [mkH1_eq_zero_iff]
        refine ⟨0, ?_⟩
        apply Subtype.ext; ext g₀ g₁
        change (((((TopRep.homogeneousCochains (torsionRep W 5)).d 0 1).hom 0).1 g₀) g₁).1 =
          (((kummerCochain W 5 0 h0fix).1 g₀) g₁).1
        rw [map_zero, kummerCochain_eval, map_zero, map_zero, sub_self]
        rfl
      map_add' := fun P₁ P₂ => by
        apply Subtype.ext
        change kummerClass W 5 (pickQ (P₁ + P₂)) _ =
          kummerClass W 5 (pickQ P₁) _ + kummerClass W 5 (pickQ P₂) _
        have hsum : (5 : ℕ) • pickQ (P₁ + P₂) = (5 : ℕ) • (pickQ P₁ + pickQ P₂) := by
          rw [smul_add, hpickQ (P₁ + P₂), hpickQ P₁, hpickQ P₂, map_add]
        have hsum_fix : ∀ g : Gℚ,
            W.galoisRepresentation.ρ g ((5 : ℕ) • (pickQ P₁ + pickQ P₂)) =
              (5 : ℕ) • (pickQ P₁ + pickQ P₂) := fun g => by
          rw [smul_add, map_add, hQ_fix P₁ (pickQ P₁) (hpickQ P₁) g,
            hQ_fix P₂ (pickQ P₂) (hpickQ P₂) g]
        rw [kummerClass_eq_of_same_smul W 5 (pickQ (P₁ + P₂)) (pickQ P₁ + pickQ P₂) _ hsum_fix hsum]
        exact kummerClass_add W 5 (pickQ P₁) (pickQ P₂) _ _ }

private lemma kummerHom5_val (E : RatEllipticCurve) (P : E.toWeierstrass.Point)
    (Q : E.toWeierstrass.galoisRepresentation.V)
    (hQ : (5 : ℕ) • Q = ratToGeom E.toWeierstrass P)
    (hQfix : ∀ g : Gℚ, E.toWeierstrass.galoisRepresentation.ρ g ((5 : ℕ) • Q) = (5 : ℕ) • Q) :
    (kummerHom5 E P).1 = kummerClass E.toWeierstrass 5 Q hQfix := by
  let W := E.toWeierstrass
  have hQ₀ : (5 : ℕ) • Classical.choose (five_smul_surjective E (ratToGeom W P)) = ratToGeom W P :=
    Classical.choose_spec (five_smul_surjective E (ratToGeom W P))
  exact kummerClass_eq_of_same_smul W 5 _ Q _ hQfix (hQ₀.trans hQ.symm)

private lemma kummerHom5_ker (E : RatEllipticCurve) :
    (kummerHom5 E).ker = (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 5).range := by
  let W := E.toWeierstrass
  ext P
  constructor
  · intro hP
    obtain ⟨Q, hQ⟩ : ∃ Q : W.galoisRepresentation.V, (5 : ℕ) • Q = ratToGeom W P :=
      five_smul_surjective E (ratToGeom W P)
    have hQfix : ∀ g : Gℚ, W.galoisRepresentation.ρ g ((5 : ℕ) • Q) = (5 : ℕ) • Q := by
      intro g; rw [hQ]; exact galois_fix_rat_point W P g
    have hkc : kummerClass W 5 Q hQfix = 0 := by
      rw [← kummerHom5_val E P Q hQ hQfix]
      exact congrArg Subtype.val hP
    unfold kummerClass at hkc
    rw [mkH1_eq_zero_iff] at hkc
    obtain ⟨h, hh⟩ := hkc
    let T : torsionSub W 5 := h.1 1
    have hfix : ∀ g : Gℚ, Affine.Point.map (W' := W) g.toAlgHom (Q - T.1) = Q - T.1 := by
      intro g
      have hinv := DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp h.2 g) g
      have hg_val : (h.1 g).1 = W.galoisRepresentation.ρ g T.1 := by
        have h1 : (h.1 g).1 = ((torsionRep W 5).ρ g (h.1 (g⁻¹ * g))).1 :=
          congrArg Subtype.val hinv.symm
        rw [inv_mul_cancel] at h1
        exact h1
      have hdiff : W.galoisRepresentation.ρ g T.1 - T.1 =
          W.galoisRepresentation.ρ g Q - Q := by
        have h0 := congrArg (fun u => ((u.1 1) g).1) hh
        change (((((TopRep.homogeneousCochains (torsionRep W 5)).d 0 1).hom h).1 1) g).1 =
          (((kummerCochain W 5 Q hQfix).1 1) g).1 at h0
        rw [d01_eval, kummerCochain_eval, rho_one] at h0
        change (h.1 g).1 - (h.1 1).1 = W.galoisRepresentation.ρ g Q - Q at h0
        rw [← hg_val]
        exact h0
      change W.galoisRepresentation.ρ g (Q - T.1) = Q - T.1
      rw [map_sub, ← sub_eq_zero]
      calc (W.galoisRepresentation.ρ g Q - W.galoisRepresentation.ρ g T.1) - (Q - T.1)
          = (W.galoisRepresentation.ρ g Q - Q) - (W.galoisRepresentation.ρ g T.1 - T.1) := by abel
        _ = 0 := sub_eq_zero.mpr hdiff.symm
    obtain ⟨R, hR⟩ := exists_rat_point_of_galois_fixed W (Q - T.1) hfix
    refine ⟨R, ?_⟩
    apply ratToGeom_injective W
    change ratToGeom W ((5 : ℕ) • R) = ratToGeom W P
    rw [map_nsmul, ratToGeom_apply, hR, smul_sub, hQ, show (5 : ℕ) • T.1 = 0 from T.2, sub_zero]
  · rintro ⟨R, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change (kummerHom5 E ((5 : ℕ) • R)).1 = 0
    have hQ : (5 : ℕ) • ratToGeom W R = ratToGeom W ((5 : ℕ) • R) :=
      (map_nsmul (ratToGeom W) 5 R).symm
    have hQfix : ∀ g : Gℚ,
        W.galoisRepresentation.ρ g ((5 : ℕ) • ratToGeom W R) = (5 : ℕ) • ratToGeom W R := by
      intro g; rw [hQ]; exact galois_fix_rat_point W ((5 : ℕ) • R) g
    rw [kummerHom5_val E ((5 : ℕ) • R) (ratToGeom W R) hQ hQfix]
    unfold kummerClass
    rw [mkH1_eq_zero_iff]
    refine ⟨0, ?_⟩
    apply Subtype.ext; ext g₀ g₁
    change (((((TopRep.homogeneousCochains (torsionRep W 5)).d 0 1).hom 0).1 g₀) g₁).1 =
      (((kummerCochain W 5 (ratToGeom W R) hQfix).1 g₀) g₁).1
    rw [map_zero, kummerCochain_eval, galois_fix_rat_point, galois_fix_rat_point, sub_self]
    rfl

private lemma kummer_quot5_injective (E : RatEllipticCurve) :
    ∃ f : (E.toWeierstrass.Point ⧸ (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 5).range) →
      sel5Of E.toWeierstrass, Function.Injective f := by
  let φ := QuotientAddGroup.lift
    (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 5).range
    (kummerHom5 E) (fun x hx => by rw [← kummerHom5_ker E] at hx; exact hx)
  refine ⟨φ, ?_⟩
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [AddMonoidHom.mem_ker] at hq
  change kummerHom5 E P = 0 at hq
  rw [← AddMonoidHom.mem_ker, kummerHom5_ker E] at hq
  rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
  exact hq

private lemma mkH1_nsmul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep ℤ G) (m : ℕ) (z : (TopRep.homogeneousCochains X).X 1)
    (hz : ((TopRep.homogeneousCochains X).d 1 2).hom z = 0)
    (hmz : ((TopRep.homogeneousCochains X).d 1 2).hom (m • z) = 0) :
    m • mkH1 X z hz = mkH1 X (m • z) hmz := by
  induction m with
  | zero =>
    rw [zero_nsmul]
    symm
    rw [mkH1_eq_zero_iff]
    refine ⟨0, ?_⟩
    rw [map_zero, zero_nsmul]
  | succ k ih =>
    have hkz : ((TopRep.homogeneousCochains X).d 1 2).hom (k • z) = 0 := by
      rw [map_nsmul, hz, nsmul_zero]
    rw [succ_nsmul, ih hkz, ← mkH1_add]
    dsimp only [mkH1]
    congr 1
    apply mkSC_congr
    rw [succ_nsmul]

private lemma finite_sha5_of_finite_sel5 (E : RatEllipticCurve)
    (hfin : Finite (sel5Of E.toWeierstrass)) :
    Finite ↥(nsmulAddMonoidHom (α := ↥E.toWeierstrass.tateShafarevich) 5).ker := by
  let W := E.toWeierstrass
  let inclH1 : continuousCohomology 1 (torsionRep W 5) →+
      continuousCohomology 1 W.galoisRepresentation :=
    (ContinuousCohomology.map idG (torsionIncl W 5) 1).hom.toAddMonoidHom
  let S := { c : sel5Of W // inclH1 c.1 ∈ W.tateShafarevich }
  have hSfin : Finite S := @Subtype.finite _ hfin _
  have h5_zero : ∀ c : continuousCohomology 1 (torsionRep W 5), (5 : ℕ) • c = 0 := by
    intro c
    obtain ⟨z, hz, rfl⟩ := exists_mkH1 (torsionRep W 5) c
    have h5z : (5 : ℕ) • z = 0 := by
      apply Subtype.ext; ext g₀ g₁
      change ((5 : ℕ) • (z.1 g₀ g₁)).1 = 0
      exact (z.1 g₀ g₁).2
    rw [mkH1_nsmul (torsionRep W 5) 5 z hz (by rw [h5z, map_zero])]
    rw [mkH1_eq_zero_iff]
    exact ⟨0, by rw [map_zero, h5z]⟩
  let f : S → ↥(nsmulAddMonoidHom (α := ↥W.tateShafarevich) 5).ker := fun ⟨c, hc⟩ =>
    ⟨⟨inclH1 c.1, hc⟩, by
      apply Subtype.ext
      change (5 : ℕ) • inclH1 c.1 = 0
      rw [← map_nsmul, h5_zero c.1, map_zero]⟩
  refine @Finite.of_surjective S _ hSfin f ?_
  rintro ⟨⟨α, hα_sha⟩, h5α⟩
  have h5α' : (5 : ℕ) • α = 0 := congrArg Subtype.val h5α
  obtain ⟨z, hz, rfl⟩ := exists_mkH1 W.galoisRepresentation α
  have h5z_d : ((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom ((5 : ℕ) • z) = 0 := by
    rw [map_nsmul, hz, nsmul_zero]
  rw [mkH1_nsmul W.galoisRepresentation 5 z hz h5z_d, mkH1_eq_zero_iff] at h5α'
  obtain ⟨h, hh⟩ := h5α'
  let P : W.galoisRepresentation.V := h.1 1
  obtain ⟨Q, hQ⟩ : ∃ Q : W.galoisRepresentation.V, (5 : ℕ) • Q = P := five_smul_surjective E P
  have h_val : ∀ g : Gℚ, h.1 g = W.galoisRepresentation.ρ g P := by
    intro g
    have hinv := DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp h.2 g) g
    have h1 : h.1 g = W.galoisRepresentation.ρ g (h.1 (g⁻¹ * g)) := hinv.symm
    rw [inv_mul_cancel] at h1
    exact h1
  let z' : (TopRep.homogeneousCochains W.galoisRepresentation).X 1 :=
    z - ((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom (cochain0Full W Q)
  have hz'_tors : ∀ g₀ g₁ : Gℚ, (5 : ℕ) • (z'.1 g₀ g₁) = 0 := by
    intro g₀ g₁
    have hh_eval := congrArg (fun u => (u.1 g₀) g₁) hh
    change ((((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom h).1 g₀) g₁ =
      (5 : ℕ) • ((z.1 g₀) g₁) at hh_eval
    rw [d01_eval, h_val g₁, h_val g₀] at hh_eval
    change (5 : ℕ) • ((z.1 g₀) g₁ -
      ((((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom (cochain0Full W Q)).1 g₀) g₁) = 0
    rw [d01_eval]
    change (5 : ℕ) • ((z.1 g₀) g₁ -
      (W.galoisRepresentation.ρ g₁ Q - W.galoisRepresentation.ρ g₀ Q)) = 0
    rw [smul_sub, ← hh_eval, smul_sub, ← map_nsmul, ← map_nsmul, hQ, sub_self]
  let inc : C(torsionRep W 5, W.galoisRepresentation) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let z5_fun : C(Gℚ, C(Gℚ, torsionRep W 5)) :=
    ⟨fun g₀ => ⟨fun g₁ => ⟨z'.1 g₀ g₁, hz'_tors g₀ g₁⟩,
      Continuous.subtype_mk (z'.1 g₀).continuous _⟩,
      (inc.isInducing_postcomp Topology.IsInducing.subtypeVal).continuous_iff.mpr
        z'.1.continuous⟩
  let z5 : (TopRep.homogeneousCochains (torsionRep W 5)).X 1 :=
    ⟨z5_fun, (ContRepresentation.mem_invariants _).mpr fun g => by
      ext g₀ g₁
      exact DFunLike.ext_iff.mp (DFunLike.ext_iff.mp
        (ContRepresentation.mem_invariants _ |>.mp z'.2 g) g₀) g₁⟩
  have hz'_d : ((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom z' = 0 := by
    dsimp only [z']
    rw [map_sub, hz, zero_sub, neg_eq_zero]
    have hdd := (TopRep.homogeneousCochains W.galoisRepresentation).d_comp_d 0 1 2
    exact congrArg (fun f : (TopRep.homogeneousCochains W.galoisRepresentation).X 0 ⟶
      (TopRep.homogeneousCochains W.galoisRepresentation).X 2 => f.hom (cochain0Full W Q)) hdd
  have hz5_d : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z5 = 0 := by
    apply Subtype.ext; ext g₀ g₁ g₂
    have h0 := congrArg (fun u => ((u.1 g₀) g₁) g₂) hz'_d
    rw [d12_eval] at h0 ⊢
    exact h0
  let c : continuousCohomology 1 (torsionRep W 5) := mkH1 (torsionRep W 5) z5 hz5_d
  have hincl : inclH1 c = mkH1 W.galoisRepresentation z hz := by
    have h1 : inclH1 c = mkH1 W.galoisRepresentation z' hz'_d :=
      map_mkH1 idG (torsionIncl W 5) z5 hz5_d z' hz'_d (fun _ _ => rfl)
    rw [h1]
    have hdd : ((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom
        (((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom (cochain0Full W Q)) = 0 :=
      congrArg (fun f : (TopRep.homogeneousCochains W.galoisRepresentation).X 0 ⟶
        (TopRep.homogeneousCochains W.galoisRepresentation).X 2 => f.hom (cochain0Full W Q))
        ((TopRep.homogeneousCochains W.galoisRepresentation).d_comp_d 0 1 2)
    have hcob : mkH1 W.galoisRepresentation
        (((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom (cochain0Full W Q)) hdd = 0 := by
      rw [mkH1_eq_zero_iff]
      exact ⟨cochain0Full W Q, rfl⟩
    have hadd' : mkH1 W.galoisRepresentation
        (z' + ((TopRep.homogeneousCochains W.galoisRepresentation).d 0 1).hom (cochain0Full W Q))
        (by rw [map_add, hz'_d, hdd, add_zero]) = mkH1 W.galoisRepresentation z' hz'_d := by
      rw [mkH1_add _ _ _ hz'_d hdd, hcob, add_zero]
    rw [← hadd']
    dsimp only [mkH1]
    congr 1
    apply mkSC_congr
    dsimp only [z']
    exact sub_add_cancel _ _
  have hc_sel : c ∈ sel5Of W := by
    rw [AddSubgroup.mem_comap]
    show inclH1 c ∈ ContinuousCohomology.tateShafarevich
      (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) ↦
        v.adicCompletion ℚ) W.galoisRepresentation 1
    rw [hincl]
    exact (AddSubgroup.mem_inf.mp hα_sha).2
  refine ⟨⟨⟨c, hc_sel⟩, by rw [hincl]; exact hα_sha⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hincl

end KummerAndSha5

/- ### Part 4: The 5-torsion + ζ₅ splitting field and Hilbert 90 for μ₅ characters -/

section FiveTorsionFieldAndHilbert90

private lemma isGalois_algClosure (F : Type*) [Field F] [CharZero F] :
    IsGalois F (AlgebraicClosure F) := by
  have : Algebra.IsAlgebraic F (AlgebraicClosure F) := AlgebraicClosure.isAlgebraic F
  have : Normal F (AlgebraicClosure F) := { splits' := fun _ => IsAlgClosed.splits _ }
  exact {}

private noncomputable def cyclotomic5Poly : Polynomial K :=
  Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1

private lemma exists_prim_fifth_root : ∃ ζ : K, ζ ^ 5 = 1 ∧ ζ ≠ 1 := by
  have hd : cyclotomic5Poly.natDegree = 4 := by dsimp [cyclotomic5Poly]; compute_degree!
  have hdeg : cyclotomic5Poly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hd; simp at hd), hd]; decide
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root cyclotomic5Poly hdeg
  have hsum : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    simpa [Polynomial.IsRoot, cyclotomic5Poly] using hζ
  refine ⟨ζ, ?_, ?_⟩
  · have : ζ ^ 5 - 1 = (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by ring
    rw [hsum, mul_zero] at this
    exact sub_eq_zero.mp this
  · intro h1
    rw [h1] at hsum
    have h5 : (5 : K) = 0 := by linear_combination hsum
    exact (by norm_num : (5 : K) ≠ 0) h5

private lemma exists_five_torsion_field (E : RatEllipticCurve) :
    ∃ (L : IntermediateField ℚ K) (_ : FiniteDimensional ℚ L) (_ : Normal ℚ L) (ζ : L),
      (ζ : K) ^ 5 = 1 ∧ (ζ : K) ≠ 1 ∧
      ∀ (P : torsionSub E.toWeierstrass 5) (τ : L.fixingSubgroup),
        E.toWeierstrass.galoisRepresentation.ρ τ.1 P.1 = P.1 := by
  let W := E.toWeierstrass
  let instF : Fintype (torsionSub W 5) := @Fintype.ofFinite _ (finite_five_torsion E)
  obtain ⟨ζ₀, hζ5, hζne⟩ := exists_prim_fifth_root
  let coords : torsionSub W 5 → Finset K := fun ⟨P, _⟩ =>
    match P with
    | .zero => ∅
    | .some x y _ => {x, y}
  let S : Finset K := insert ζ₀ ((@Finset.univ _ instF).biUnion coords)
  let L₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S : Set K)
  have hL₀_fin : FiniteDimensional ℚ L₀ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ =>
      (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x |>.isIntegral)
  have hK_norm : Normal ℚ K := (isGalois_algClosure ℚ).to_normal
  let L : IntermediateField ℚ K := IntermediateField.normalClosure ℚ L₀ K
  have hL_fin : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ L₀ K
  have hL_norm : Normal ℚ L := normalClosure.normal ℚ L₀ K
  have hle : L₀ ≤ L := IntermediateField.le_normalClosure L₀
  have hζ_mem : ζ₀ ∈ L := hle (IntermediateField.subset_adjoin ℚ (S : Set K) (by simp [S]))
  refine ⟨L, hL_fin, hL_norm, ⟨ζ₀, hζ_mem⟩, hζ5, hζne, ?_⟩
  intro ⟨P, hP⟩ τ
  cases P with
  | zero => exact map_zero _
  | some x y hns =>
    have hx_mem : x ∈ L := hle (IntermediateField.subset_adjoin ℚ (S : Set K) (by
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨.some x y hns, hP⟩, @Finset.mem_univ _ instF _, ?_⟩)
      simp [coords]))
    have hy_mem : y ∈ L := hle (IntermediateField.subset_adjoin ℚ (S : Set K) (by
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨.some x y hns, hP⟩, @Finset.mem_univ _ instF _, ?_⟩)
      simp [coords]))
    have hx_fix : τ.1.toAlgHom x = x := τ.2 ⟨x, hx_mem⟩
    have hy_fix : τ.1.toAlgHom y = y := τ.2 ⟨y, hy_mem⟩
    change Affine.Point.some (τ.1.toAlgHom x) (τ.1.toAlgHom y) _ =
      Affine.Point.some x y hns
    congr 1

/-- Hilbert 90 for continuous `ZMod 5` characters on `L.fixingSubgroup` when `ζ₅ ∈ L`. -/
private lemma hilbert90_char5 (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (ζ : L) (hζ5 : (ζ : K) ^ 5 = 1) (_hζne : (ζ : K) ≠ 1)
    (φ : L.fixingSubgroup →* Multiplicative (ZMod 5)) (hφ_cont : Continuous φ) :
    ∃ (β : Lˣ) (γ : K), γ ^ 5 = (β.1 : K) ∧
      ∀ τ : L.fixingSubgroup,
        τ.1.toAlgHom γ = ((ζ : K) ^ (φ τ).toAdd.val) * γ := by
  have : IsGalois ℚ K := isGalois_algClosure ℚ
  have hζ_pow_eq : ∀ a b : ℕ, a % 5 = b % 5 → (ζ : K) ^ a = (ζ : K) ^ b := by
    intro a b hab
    have hmod : ∀ n : ℕ, (ζ : K) ^ n = (ζ : K) ^ (n % 5) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, hζ5, one_pow, one_mul]
    rw [hmod a, hmod b, hab]
  by_cases htriv : ∀ τ : L.fixingSubgroup, φ τ = 1
  · refine ⟨1, 1, by simp, fun τ => by simp [htriv τ]⟩
  · push Not at htriv
    obtain ⟨τ₁, hτ₁⟩ := htriv
    have ha_ne : (φ τ₁).toAdd ≠ 0 := fun h => hτ₁ (Multiplicative.toAdd.injective h)
    have hk_ex : ∃ k : ℕ, k • (φ τ₁).toAdd = 1 := by
      generalize (φ τ₁).toAdd = a at ha_ne
      fin_cases a
      · exact (ha_ne rfl).elim
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨4, by decide⟩
    obtain ⟨k, hk⟩ := hk_ex
    let τ₀ : L.fixingSubgroup := τ₁ ^ k
    have hτ₀_val : (φ τ₀).toAdd = 1 := by
      dsimp only [τ₀]
      rw [map_pow, toAdd_pow, hk]
    let V : Subgroup Gal(K/ℚ) := (φ.ker).map L.fixingSubgroup.subtype
    have hV_open : IsOpen (V : Set Gal(K/ℚ)) := by
      have hU_open : IsOpen (L.fixingSubgroup : Set Gal(K/ℚ)) :=
        IntermediateField.fixingSubgroup_isOpen L
      have hker_open : IsOpen (φ.ker : Set L.fixingSubgroup) := by
        have h1 : (φ.ker : Set L.fixingSubgroup) = φ ⁻¹' {1} := by ext x; simp
        rw [h1]
        exact (isOpen_discrete ({1} : Set (Multiplicative (ZMod 5)))).preimage hφ_cont
      exact hU_open.isOpenMap_subtype_val _ hker_open
    let Vc : ClosedSubgroup Gal(K/ℚ) := ⟨V, Subgroup.isClosed_of_isOpen V hV_open⟩
    have hfix_V : (IntermediateField.fixedField V).fixingSubgroup = V :=
      InfiniteGalois.fixingSubgroup_fixedField Vc
    let M : IntermediateField ℚ K := IntermediateField.fixedField V
    have hV_fix : ∀ (σ : Gal(K/ℚ)), σ ∈ V → ∀ x : M, σ.toAlgHom x.1 = x.1 :=
      fun σ hσ x => x.2 ⟨σ, hσ⟩
    let σj : Fin 5 → (M →ₐ[ℚ] K) := fun j =>
      ((τ₀ ^ j.val).1.toAlgHom).comp M.val
    have hσj_inj : Function.Injective σj := by
      intro i j hij
      by_contra hne
      have hdiff : ((τ₀ ^ i.val)⁻¹ * (τ₀ ^ j.val)).1 ∈ V := by
        rw [← hfix_V]
        intro ⟨x, hx⟩
        have h1 := AlgHom.congr_fun hij ⟨x, hx⟩
        change (τ₀ ^ i.val).1.toAlgHom x = (τ₀ ^ j.val).1.toAlgHom x at h1
        have h2 := congrArg ((τ₀ ^ i.val)⁻¹.1.toAlgHom) h1
        have hl : ((τ₀ ^ i.val)⁻¹.1 * (τ₀ ^ i.val).1).toAlgHom x = x := by
          rw [← Subgroup.coe_mul, inv_mul_cancel]; rfl
        have hr : ((τ₀ ^ i.val)⁻¹.1 * (τ₀ ^ j.val).1).toAlgHom x =
            (τ₀ ^ i.val)⁻¹.1.toAlgHom ((τ₀ ^ j.val).1.toAlgHom x) := rfl
        rw [← hr] at h2
        exact h2.symm.trans hl
      obtain ⟨u, hu_ker, hu_eq⟩ := hdiff
      have hu : u = (τ₀ ^ i.val)⁻¹ * (τ₀ ^ j.val) := Subtype.ext hu_eq
      rw [hu] at hu_ker
      have hφ0 : φ ((τ₀ ^ i.val)⁻¹ * (τ₀ ^ j.val)) = 1 := hu_ker
      have hφ_pow : ∀ n : ℕ, (φ (τ₀ ^ n)).toAdd = (n : ZMod 5) := fun n => by
        rw [map_pow, toAdd_pow, hτ₀_val, nsmul_eq_mul, mul_one]
      have hadd0 : (φ ((τ₀ ^ i.val)⁻¹ * (τ₀ ^ j.val))).toAdd = 0 := by rw [hφ0]; rfl
      rw [map_mul, toAdd_mul, map_inv, toAdd_inv, hφ_pow i.val, hφ_pow j.val,
        neg_add_eq_zero] at hadd0
      have hij_val : (i.val : ZMod 5) = (j.val : ZMod 5) := hadd0
      have : i.val = j.val := by
        have hi := congrArg ZMod.val hij_val
        rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hi
        exact hi
      exact hne (Fin.ext this)
    have hli : LinearIndependent K (fun j : Fin 5 => (σj j).toLinearMap) :=
      (linearIndependent_algHom_toLinearMap ℚ M K).comp σj hσj_inj
    let c : Fin 5 → K := fun j => (ζ : K) ^ ((5 - j.val) % 5)
    have hne_sum : ∑ j : Fin 5, c j • (σj j).toLinearMap ≠ 0 := by
      intro h0
      have hc0 := Fintype.linearIndependent_iff.mp hli c h0 ⟨0, by decide⟩
      simp [c] at hc0
    have hex_α : ∃ α : M, ∑ j : Fin 5, c j * (σj j α) ≠ 0 := by
      by_contra h
      push Not at h
      apply hne_sum
      ext α
      simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h α
    obtain ⟨α, hγ_ne⟩ := hex_α
    let γ : K := ∑ j : Fin 5, c j * (σj j α)
    have hζ_fix : ∀ τ : L.fixingSubgroup, τ.1.toAlgHom (ζ : K) = (ζ : K) :=
      fun τ => τ.2 ζ
    have hτ₀_γ : τ₀.1.toAlgHom γ = (ζ : K) * γ := by
      dsimp only [γ]
      rw [map_sum, Finset.mul_sum]
      let e : Fin 5 ≃ Fin 5 :=
        { toFun := fun j => ⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
          invFun := fun j => ⟨(j.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
          left_inv := fun j => by ext; dsimp; omega
          right_inv := fun j => by ext; dsimp; omega }
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, show τ₀.1.toAlgHom (c (e.symm j)) = c (e.symm j) by
        dsimp only [c]; rw [map_pow, hζ_fix τ₀]]
      have hpow_c : c (e.symm j) = (ζ : K) * c j := by
        dsimp only [c, e]
        rw [← pow_succ']
        have hj : j.val < 5 := j.isLt
        exact hζ_pow_eq _ _ (by change (5 - (j.val + 4) % 5) % 5 % 5 = ((5 - j.val) % 5 + 1) % 5; omega)
      have hact : τ₀.1.toAlgHom (σj (e.symm j) α) = σj j α := by
        have hmul_mem : ((τ₀ ^ j.val)⁻¹ * (τ₀ * τ₀ ^ (e.symm j).val)).1 ∈ V := by
          refine ⟨(τ₀ ^ j.val)⁻¹ * (τ₀ * τ₀ ^ (e.symm j).val), ?_, rfl⟩
          change φ ((τ₀ ^ j.val)⁻¹ * (τ₀ * τ₀ ^ (e.symm j).val)) = 1
          have hφ_pow : ∀ n : ℕ, (φ (τ₀ ^ n)).toAdd = (n : ZMod 5) := fun n => by
            rw [map_pow, toAdd_pow, hτ₀_val, nsmul_eq_mul, mul_one]
          apply Multiplicative.toAdd.injective
          rw [map_mul, toAdd_mul, map_inv, toAdd_inv, map_mul, toAdd_mul,
            hφ_pow j.val, hφ_pow (e.symm j).val, hτ₀_val, toAdd_one]
          have hmod : (((e.symm j).val : ℕ) : ZMod 5) = (j.val : ZMod 5) + 4 := by
            change (((j.val + 4) % 5 : ℕ) : ZMod 5) = (j.val : ZMod 5) + 4
            have hj : j.val < 5 := j.isLt
            interval_cases (j.val) <;> decide
          rw [hmod]
          have : (1 : ZMod 5) + ((j.val : ZMod 5) + 4) = (j.val : ZMod 5) := by
            have h5z : (5 : ZMod 5) = 0 := rfl
            linear_combination h5z
          rw [this, neg_add_cancel]
        have hfix_a := hV_fix _ hmul_mem α
        have h1 := congrArg (τ₀ ^ j.val).1.toAlgHom hfix_a
        have hl : ((τ₀ ^ j.val).1 * ((τ₀ ^ j.val)⁻¹ * (τ₀ * τ₀ ^ (e.symm j).val)).1) =
            τ₀.1 * (τ₀ ^ (e.symm j).val).1 := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
        have hl' : (τ₀ ^ j.val).1.toAlgHom (((τ₀ ^ j.val)⁻¹ * (τ₀ * τ₀ ^ (e.symm j).val)).1.toAlgHom α.1) =
            (τ₀.1 * (τ₀ ^ (e.symm j).val).1).toAlgHom α.1 := by
          change ((τ₀ ^ j.val).1 * ((τ₀ ^ j.val)⁻¹ * (τ₀ * τ₀ ^ (e.symm j).val)).1).toAlgHom α.1 = _
          rw [hl]
        rw [hl'] at h1
        exact h1
      rw [hact, hpow_c, mul_assoc]
    have hV_fix_γ : ∀ σ : L.fixingSubgroup, σ ∈ φ.ker → σ.1.toAlgHom γ = γ := by
      intro σ hσ
      dsimp only [γ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, show σ.1.toAlgHom (c j) = c j by dsimp only [c]; rw [map_pow, hζ_fix σ]]
      congr 1
      have hconj : ((τ₀ ^ j.val)⁻¹ * σ * (τ₀ ^ j.val)).1 ∈ V := by
        refine ⟨(τ₀ ^ j.val)⁻¹ * σ * (τ₀ ^ j.val), ?_, rfl⟩
        change φ ((τ₀ ^ j.val)⁻¹ * σ * (τ₀ ^ j.val)) = 1
        rw [map_mul, map_mul, map_inv, hσ, mul_one, inv_mul_cancel]
      have hc := hV_fix _ hconj α
      have hc' := congrArg (τ₀ ^ j.val).1.toAlgHom hc
      have hmul : (τ₀ ^ j.val).1 * ((τ₀ ^ j.val)⁻¹ * σ * (τ₀ ^ j.val)).1 =
          σ.1 * (τ₀ ^ j.val).1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
      change (σ.1 * (τ₀ ^ j.val).1).toAlgHom α.1 = (τ₀ ^ j.val).1.toAlgHom α.1
      rw [← hmul]
      exact hc'
    have hτ₀_pow_γ : ∀ n : ℕ, (τ₀ ^ n).1.toAlgHom γ = (ζ : K) ^ n * γ := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hact : (τ₀ ^ (m + 1)).1.toAlgHom γ = τ₀.1.toAlgHom ((τ₀ ^ m).1.toAlgHom γ) := by
          rw [pow_succ', Subgroup.coe_mul]; rfl
        rw [hact, ih, map_mul,
          show τ₀.1.toAlgHom ((ζ : K) ^ m) = (ζ : K) ^ m by rw [map_pow, hζ_fix τ₀],
          hτ₀_γ, pow_succ']
        ring
    have hτ_action : ∀ τ : L.fixingSubgroup,
        τ.1.toAlgHom γ = ((ζ : K) ^ (φ τ).toAdd.val) * γ := by
      intro τ
      let m := (φ τ).toAdd.val
      let σ := (τ₀ ^ m)⁻¹ * τ
      have hσ_ker : σ ∈ φ.ker := by
        change φ ((τ₀ ^ m)⁻¹ * τ) = 1
        apply Multiplicative.toAdd.injective
        rw [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, hτ₀_val,
          nsmul_eq_mul, mul_one, toAdd_one, ZMod.natCast_zmod_val, neg_add_cancel]
      have hdecomp : τ.1 = (τ₀ ^ m).1 * σ.1 := by
        dsimp only [σ]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
      have hact : τ.1.toAlgHom γ = (τ₀ ^ m).1.toAlgHom (σ.1.toAlgHom γ) := by
        rw [hdecomp]; rfl
      rw [hact, hV_fix_γ σ hσ_ker, hτ₀_pow_γ m]
    have hγ5_in_L : γ ^ 5 ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L]
      intro τ
      change τ.1.toAlgHom (γ ^ 5) = γ ^ 5
      rw [map_pow, hτ_action τ, mul_pow, ← pow_mul, mul_comm _ 5, pow_mul, hζ5, one_pow, one_mul]
    have hγ5_ne : (⟨γ ^ 5, hγ5_in_L⟩ : L) ≠ 0 := by
      intro h0
      exact hγ_ne ((pow_eq_zero_iff (by norm_num)).mp (congrArg Subtype.val h0))
    exact ⟨Units.mk0 ⟨γ ^ 5, hγ5_in_L⟩ hγ5_ne, γ, rfl, hτ_action⟩

end FiveTorsionFieldAndHilbert90

/- ### Part 5: Finiteness of `L(S, 5)` via Dirichlet's unit theorem and class group finiteness -/

section SelmerUnits5

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

private def pow5Subgroup (L : Type*) [Field L] : Subgroup Lˣ where
  carrier := { x : Lˣ | ∃ y : Lˣ, y ^ 5 = x }
  mul_mem' := by rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, mul_pow x y 5⟩
  one_mem' := ⟨1, one_pow 5⟩
  inv_mem' := by rintro a ⟨x, rfl⟩; exact ⟨x⁻¹, inv_pow x 5⟩

private lemma finite_units_mod_pow5 (L : Type*) [Field L] [NumberField L] :
    (Set.range (fun u : (𝓞 L)ˣ =>
      QuotientGroup.mk (s := pow5Subgroup L)
        (Units.map (algebraMap (𝓞 L) L).toMonoidHom u))).Finite := by
  let f : (Units.torsion L) × (Fin (Units.rank L) → Fin 5) → Lˣ ⧸ pow5Subgroup L := fun p =>
    QuotientGroup.mk (s := pow5Subgroup L)
      (Units.map (algebraMap (𝓞 L) L).toMonoidHom
        (p.1.1 * ∏ i : Fin (Units.rank L), Units.fundSystem L i ^ (p.2 i : ℕ)))
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨⟨ζ, exp⟩, hu, _⟩ := Units.exist_unique_eq_mul_prod L u
  let r : Fin (Units.rank L) → Fin 5 := fun i =>
    ⟨(exp i % 5).toNat, by
      have h1 : 0 ≤ exp i % 5 := Int.emod_nonneg (exp i) (by decide)
      have h2 : exp i % 5 < 5 := Int.emod_lt_of_pos (exp i) (by decide)
      omega⟩
  let w : (𝓞 L)ˣ := ∏ i : Fin (Units.rank L), Units.fundSystem L i ^ (exp i / 5)
  refine ⟨(ζ, r), ?_⟩
  dsimp only [f]
  have hu_eq : u = (ζ.1 * ∏ i : Fin (Units.rank L), Units.fundSystem L i ^ (r i : ℕ)) * w ^ 5 := by
    rw [hu, mul_assoc]
    congr 1
    dsimp only [w]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast (Units.fundSystem L i) (r i : ℕ), ← zpow_natCast (_ ^ _) 5, ← zpow_mul,
      ← zpow_add]
    congr 1
    have h1 : 0 ≤ exp i % 5 := Int.emod_nonneg (exp i) (by decide)
    have hcast : ((r i : ℕ) : ℤ) = exp i % 5 := Int.toNat_of_nonneg h1
    rw [hcast]
    have hdiv := Int.emod_add_mul_ediv (exp i) 5
    omega
  rw [hu_eq]
  have h5 : QuotientGroup.mk (s := pow5Subgroup L)
      (Units.map (algebraMap (𝓞 L) L).toMonoidHom (w ^ 5)) = 1 := by
    rw [map_pow, QuotientGroup.eq_one_iff]
    exact ⟨Units.map (algebraMap (𝓞 L) L).toMonoidHom w, rfl⟩
  rw [map_mul (Units.map (algebraMap (𝓞 L) L).toMonoidHom) _ (w ^ 5), QuotientGroup.mk_mul, h5]
  exact (mul_one (QuotientGroup.mk (s := pow5Subgroup L) _)).symm

private lemma log_valuation_eq_neg_count {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (x : Lˣ) :
    WithZero.log (v.valuation L x.1) =
      -(FractionalIdeal.count L v (FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1)) := by
  obtain ⟨n, d, hd_mem, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x.1
  have hd_ne : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
  have hn_ne : n ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hnd; exact x.ne_zero hnd.symm
  let d' : (𝓞 L)⁰ := ⟨d, hd_mem⟩
  have hx_mk : IsLocalization.mk' L n d' = x.1 := by
    rw [IsFractionRing.mk'_eq_div]; exact hnd
  have hval : v.valuation L x.1 =
      WithZero.exp (-((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {n} : Ideal (𝓞 L))).factors : ℤ)) /
      WithZero.exp (-((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {d} : Ideal (𝓞 L))).factors : ℤ)) := by
    rw [← hnd, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg v hn_ne,
      HeightOneSpectrum.intValuation_if_neg v hd_ne]
  have hlog : WithZero.log (v.valuation L x.1) =
      -((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {n} : Ideal (𝓞 L))).factors : ℤ) +
        ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {d} : Ideal (𝓞 L))).factors : ℤ) := by
    rw [hval, WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero,
      WithZero.log_exp, WithZero.log_exp]
    ring
  have hcnt : FractionalIdeal.count L v (FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1) =
      ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {n} : Ideal (𝓞 L))).factors : ℤ) -
        ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {d} : Ideal (𝓞 L))).factors : ℤ) := by
    rw [← hx_mk]
    have hsp : FractionalIdeal.spanSingleton (𝓞 L)⁰ (IsLocalization.mk' L n d') =
        FractionalIdeal.spanSingleton (𝓞 L)⁰ ((algebraMap (𝓞 L) L d)⁻¹) *
          (Ideal.span {n} : FractionalIdeal (𝓞 L)⁰ L) := by
      rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
      congr 1
      rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
    have hne : FractionalIdeal.spanSingleton (𝓞 L)⁰ (IsLocalization.mk' L n d') ≠ 0 := by
      rw [hx_mk, FractionalIdeal.spanSingleton_ne_zero_iff]
      exact x.ne_zero
    exact FractionalIdeal.count_well_defined L v hne hsp
  rw [hlog, hcnt]
  ring


/-- Finiteness of `L(S, 5)` (the `S`-unramified subgroup of `Lˣ / (Lˣ)⁵`). -/
private lemma finite_selmer_units5 (L : Type*) [Field L] [NumberField L]
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Finite {q : Lˣ ⧸ pow5Subgroup L //
      ∃ x : Lˣ, QuotientGroup.mk (s := pow5Subgroup L) x = q ∧
        ∀ v : HeightOneSpectrum (𝓞 L), v ∉ S → (5 : ℤ) ∣ WithZero.log (v.valuation L x.1)} := by
  let H_S : Set (Lˣ ⧸ pow5Subgroup L) := {q | ∃ x : Lˣ, QuotientGroup.mk (s := pow5Subgroup L) x = q ∧
    ∀ v : HeightOneSpectrum (𝓞 L), v ∉ S → (5 : ℤ) ∣ WithZero.log (v.valuation L x.1)}
  change H_S.Finite
  let H0 : Set (Lˣ ⧸ pow5Subgroup L) := {q | ∃ x : Lˣ, QuotientGroup.mk (s := pow5Subgroup L) x = q ∧
    ∀ v : HeightOneSpectrum (𝓞 L), (5 : ℤ) ∣ WithZero.log (v.valuation L x.1)}
  have hH0_fin : H0.Finite := by
    let Uimg : Set (Lˣ ⧸ pow5Subgroup L) := Set.range (fun u : (𝓞 L)ˣ =>
      QuotientGroup.mk (s := pow5Subgroup L) (Units.map (algebraMap (𝓞 L) L).toMonoidHom u))
    have hUimg_fin : Uimg.Finite := finite_units_mod_pow5 L
    have hroot : ∀ x : Lˣ, (∀ v : HeightOneSpectrum (𝓞 L), (5 : ℤ) ∣ WithZero.log (v.valuation L x.1)) →
        ∃ I : (FractionalIdeal (𝓞 L)⁰ L)ˣ,
          (I.1 : FractionalIdeal (𝓞 L)⁰ L) ^ 5 = FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1 := by
      intro x hx
      let e : HeightOneSpectrum (𝓞 L) → ℤ :=
        fun v => FractionalIdeal.count L v (FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1) / 5
      have he_supp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 L) =>
          (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ (e v)).Finite := by
        have h1 : {v : HeightOneSpectrum (𝓞 L) |
            FractionalIdeal.count L v (FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1) ≠ 0}.Finite :=
          Filter.eventually_cofinite.mp
            (FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1))
        refine h1.subset ?_
        intro v hv
        simp only [Function.mem_mulSupport, ne_eq] at hv
        simp only [Set.mem_ofPred_eq, ne_eq]
        intro hc0
        apply hv
        simp [e, hc0]
      let J : FractionalIdeal (𝓞 L)⁰ L :=
        ∏ᶠ v : HeightOneSpectrum (𝓞 L), (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ (e v)
      have hJ_pow5 : J ^ 5 = FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1 := by
        dsimp only [J]
        have hfin_pow : ∀ k : ℕ,
            (∏ᶠ v : HeightOneSpectrum (𝓞 L), (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ (e v)) ^ k =
              ∏ᶠ v : HeightOneSpectrum (𝓞 L), ((v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ (e v)) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ m ih =>
            have hm_supp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 L) =>
                ((v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ (e v)) ^ m).Finite := by
              refine he_supp.subset ?_
              intro v hv
              simp only [Function.mem_mulSupport, ne_eq] at hv ⊢
              intro h1; exact hv (by rw [h1, one_pow])
            rw [pow_succ, ih, ← finprod_mul_distrib hm_supp he_supp]
            exact finprod_congr fun v => (pow_succ _ m).symm
        rw [hfin_pow 5]
        have hcongr : ∀ v : HeightOneSpectrum (𝓞 L),
            ((v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ (e v)) ^ 5 =
              (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^
                (FractionalIdeal.count L v (FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1)) := by
          intro v
          rw [← zpow_natCast (_ ^ _) 5, ← zpow_mul]
          congr 1
          have hev := hx v
          rw [log_valuation_eq_neg_count] at hev
          rcases hev with ⟨k, hk⟩
          dsimp only [e]
          omega
        simp_rw [hcongr]
        have hnz : FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1 ≠ 0 := by
          rw [FractionalIdeal.spanSingleton_ne_zero_iff]; exact x.ne_zero
        exact FractionalIdeal.finprod_heightOneSpectrum_factorization' L hnz
      have hJ_ne : J ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hJ_pow5
        exact (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero) hJ_pow5.symm
      exact ⟨Units.mk0 J hJ_ne, hJ_pow5⟩
    let cls : H0 → ClassGroup (𝓞 L) := fun q =>
      ClassGroup.mk L (Classical.choose (hroot (Classical.choose q.2) (Classical.choose_spec q.2).2))
    have hfib : ∀ c : ClassGroup (𝓞 L), (cls ⁻¹' {c}).Finite := by
      intro c
      by_cases hne : (cls ⁻¹' {c}).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        let x₀ := Classical.choose q₀.2
        have hx₀_q : QuotientGroup.mk (s := pow5Subgroup L) x₀ = q₀.1 := (Classical.choose_spec q₀.2).1
        let I₀ := Classical.choose (hroot x₀ (Classical.choose_spec q₀.2).2)
        have hI₀_5 : I₀.1 ^ 5 = FractionalIdeal.spanSingleton (𝓞 L)⁰ x₀.1 :=
          Classical.choose_spec (hroot x₀ (Classical.choose_spec q₀.2).2)
        have hsub : Subtype.val '' (cls ⁻¹' {c}) ⊆ (fun u => q₀.1 * u) '' Uimg := by
          rintro _ ⟨q, hq, rfl⟩
          let x := Classical.choose q.2
          have hx_q : QuotientGroup.mk (s := pow5Subgroup L) x = q.1 := (Classical.choose_spec q.2).1
          let I := Classical.choose (hroot x (Classical.choose_spec q.2).2)
          have hI_5 : I.1 ^ 5 = FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1 :=
            Classical.choose_spec (hroot x (Classical.choose_spec q.2).2)
          have hcls_eq : ClassGroup.mk L (I * I₀⁻¹) = 1 := by
            rw [map_mul, map_inv]
            change cls q * (cls q₀)⁻¹ = 1
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hq hq₀
            rw [hq, hq₀, mul_inv_cancel]
          rw [ClassGroup.mk_eq_one_iff] at hcls_eq
          obtain ⟨y, hy⟩ := hcls_eq
          have hy_eq : I.1 * I₀.1⁻¹ = FractionalIdeal.spanSingleton (𝓞 L)⁰ y := by
            have h1 : (I * I₀⁻¹).1 = FractionalIdeal.spanSingleton (𝓞 L)⁰ y := by
              apply FractionalIdeal.coeToSubmodule_injective
              dsimp only
              rw [hy, FractionalIdeal.coe_spanSingleton]
            simpa only [Units.val_mul, Units.val_inv_eq_inv_val] using h1
          have hy_ne : y ≠ 0 := by
            intro h0
            rw [h0, FractionalIdeal.spanSingleton_zero] at hy_eq
            have h1 : (I * I₀⁻¹).1 = 0 := by
              simpa only [Units.val_mul, Units.val_inv_eq_inv_val] using hy_eq
            exact (I * I₀⁻¹).ne_zero h1
          let yU : Lˣ := Units.mk0 y hy_ne
          have hspan1 : FractionalIdeal.spanSingleton (𝓞 L)⁰ ((x * x₀⁻¹ * (yU ^ 5)⁻¹).1) = 1 := by
            have h1 : (I.1 * I₀.1⁻¹) ^ 5 = FractionalIdeal.spanSingleton (𝓞 L)⁰ (y ^ 5) := by
              rw [hy_eq, FractionalIdeal.spanSingleton_pow]
            have h2 : (I.1 * I₀.1⁻¹) ^ 5 =
                FractionalIdeal.spanSingleton (𝓞 L)⁰ (x.1 * x₀.1⁻¹) := by
              rw [mul_pow, inv_pow, hI_5, hI₀_5, FractionalIdeal.spanSingleton_inv,
                FractionalIdeal.spanSingleton_mul_spanSingleton]
            have h3 : FractionalIdeal.spanSingleton (𝓞 L)⁰ (x.1 * x₀.1⁻¹) =
                FractionalIdeal.spanSingleton (𝓞 L)⁰ (y ^ 5) := h2.symm.trans h1
            have h4 : FractionalIdeal.spanSingleton (𝓞 L)⁰ ((x * x₀⁻¹ * (yU ^ 5)⁻¹).1) =
                FractionalIdeal.spanSingleton (𝓞 L)⁰ (x.1 * x₀.1⁻¹) *
                (FractionalIdeal.spanSingleton (𝓞 L)⁰ (y ^ 5))⁻¹ := by
              rw [FractionalIdeal.spanSingleton_inv,
                FractionalIdeal.spanSingleton_mul_spanSingleton]
              congr 1
              simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
                yU, Units.val_mk0]
            rw [h4, h3, mul_inv_cancel₀]
            rw [FractionalIdeal.spanSingleton_ne_zero_iff]
            exact pow_ne_zero 5 hy_ne
          let z : Lˣ := x * x₀⁻¹ * (yU ^ 5)⁻¹
          have hz_int : ∃ a : 𝓞 L, algebraMap (𝓞 L) L a = z.1 := by
            have hmem : z.1 ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
              rw [← hspan1]
              exact FractionalIdeal.mem_spanSingleton_self _ _
            simpa [FractionalIdeal.mem_one_iff] using hmem
          have hz_inv_int : ∃ b : 𝓞 L, algebraMap (𝓞 L) L b = z⁻¹.1 := by
            have hspan_inv : FractionalIdeal.spanSingleton (𝓞 L)⁰ (z⁻¹.1) = 1 := by
              have : (FractionalIdeal.spanSingleton (𝓞 L)⁰ z.1)⁻¹ = 1 := by rw [hspan1, inv_one]
              rw [FractionalIdeal.spanSingleton_inv] at this
              simpa only [Units.val_inv_eq_inv_val] using this
            have hmem : z⁻¹.1 ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
              rw [← hspan_inv]
              exact FractionalIdeal.mem_spanSingleton_self _ _
            simpa [FractionalIdeal.mem_one_iff] using hmem
          obtain ⟨a, ha⟩ := hz_int
          obtain ⟨b, hb⟩ := hz_inv_int
          have hab : a * b = 1 := by
            apply IsFractionRing.injective (𝓞 L) L
            rw [map_mul, map_one, ha, hb]
            exact z.mul_inv
          let u : (𝓞 L)ˣ := ⟨a, b, hab, mul_comm a b ▸ hab⟩
          have hu_val : Units.map (algebraMap (𝓞 L) L).toMonoidHom u = z := by
            ext; exact ha
          refine ⟨QuotientGroup.mk (s := pow5Subgroup L)
              (Units.map (algebraMap (𝓞 L) L).toMonoidHom u), ⟨u, rfl⟩, ?_⟩
          dsimp only
          rw [hu_val, ← hx₀_q, ← hx_q, ← QuotientGroup.mk_mul]
          dsimp only [z]
          have hmul : x₀ * (x * x₀⁻¹ * (yU ^ 5)⁻¹) = x * (yU⁻¹) ^ 5 := by
            rw [← mul_assoc, ← mul_assoc, mul_comm x₀ x, mul_assoc x x₀ x₀⁻¹, mul_inv_cancel,
              mul_one, inv_pow]
          rw [hmul, QuotientGroup.mk_mul]
          have h5 : QuotientGroup.mk (s := pow5Subgroup L) ((yU⁻¹) ^ 5) = 1 := by
            rw [QuotientGroup.eq_one_iff]; exact ⟨yU⁻¹, rfl⟩
          rw [h5]
          exact mul_one (QuotientGroup.mk (s := pow5Subgroup L) x)
        have hfin_img : (Subtype.val '' (cls ⁻¹' {c})).Finite :=
          (hUimg_fin.image _).subset hsub
        exact hfin_img.of_finite_image (Subtype.val_injective.injOn)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        exact Set.finite_empty
    have : Finite H0 := by
      have : (Set.univ : Set H0) = ⋃ c : ClassGroup (𝓞 L), cls ⁻¹' {c} := by
        ext q; simp
      exact Set.finite_univ_iff.mp (this ▸ Set.finite_iUnion hfib)
    exact Set.finite_coe_iff.mp this
  let par : H_S → (S → ZMod 5) := fun q v =>
    ((WithZero.log (v.1.valuation L (Classical.choose q.2).1) : ℤ) : ZMod 5)
  have hfib_S : ∀ p : S → ZMod 5, (par ⁻¹' {p}).Finite := by
    intro p
    by_cases hne : (par ⁻¹' {p}).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      let x₀ := Classical.choose q₀.2
      have hx₀_q : QuotientGroup.mk (s := pow5Subgroup L) x₀ = q₀.1 := (Classical.choose_spec q₀.2).1
      have hx₀_S : ∀ v, v ∉ S → (5 : ℤ) ∣ WithZero.log (v.valuation L x₀.1) :=
        (Classical.choose_spec q₀.2).2
      have hsub : Subtype.val '' (par ⁻¹' {p}) ⊆ (fun r => q₀.1 * r) '' H0 := by
        rintro _ ⟨q, hq, rfl⟩
        let x := Classical.choose q.2
        have hx_q : QuotientGroup.mk (s := pow5Subgroup L) x = q.1 := (Classical.choose_spec q.2).1
        have hx_S : ∀ v, v ∉ S → (5 : ℤ) ∣ WithZero.log (v.valuation L x.1) :=
          (Classical.choose_spec q.2).2
        refine ⟨QuotientGroup.mk (s := pow5Subgroup L) (x * x₀⁻¹), ?_, ?_⟩
        · refine ⟨x * x₀⁻¹, rfl, fun v => ?_⟩
          have hlog : WithZero.log (v.valuation L (x * x₀⁻¹).1) =
              WithZero.log (v.valuation L x.1) - WithZero.log (v.valuation L x₀.1) := by
            rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
              WithZero.log_mul ((v.valuation L).ne_zero_iff.mpr x.ne_zero)
                (inv_ne_zero ((v.valuation L).ne_zero_iff.mpr x₀.ne_zero)),
              WithZero.log_inv]
            ring
          rw [hlog]
          by_cases hv : v ∈ S
          · have hp_eq : par q ⟨v, hv⟩ = par q₀ ⟨v, hv⟩ := by
              rw [Set.mem_preimage, Set.mem_singleton_iff] at hq hq₀
              rw [hq, hq₀]
            have hmod : ((WithZero.log (v.valuation L x.1) -
                WithZero.log (v.valuation L x₀.1) : ℤ) : ZMod 5) = 0 := by
              push_cast
              exact sub_eq_zero.mpr hp_eq
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
            exact hmod
          · exact dvd_sub (hx_S v hv) (hx₀_S v hv)
        · dsimp only
          rw [← hx₀_q, ← hx_q, ← QuotientGroup.mk_mul]
          congr 1
          rw [← mul_assoc, mul_comm x₀ x, mul_assoc, mul_inv_cancel, mul_one]
      have hfin_img : (Subtype.val '' (par ⁻¹' {p})).Finite :=
        (hH0_fin.image _).subset hsub
      exact hfin_img.of_finite_image (Subtype.val_injective.injOn)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have : Finite H_S := by
    have : (Set.univ : Set H_S) = ⋃ p : S → ZMod 5, par ⁻¹' {p} := by
      ext q; simp
    exact Set.finite_univ_iff.mp (this ▸ Set.finite_iUnion hfib_S)
  exact Set.finite_coe_iff.mp this

end SelmerUnits5

/- ### Part 6: Local unramifiedness outside `{2, 3, 5, Δ}` via spectral norm and Lutz--Nagell -/

section LocalUnramified5

open NumberField IsDedekindDomain
open scoped NumberField

private lemma cocycle1_mul (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z = 0)
    (g h : Gℚ) :
    (z.1 1) (g * h) = (z.1 1) g + (torsionRep W 5).ρ g ((z.1 1) h) := by
  have hd12 : (((((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z).1 1) g) (g * h) = 0 := by
    rw [hz]; rfl
  rw [d12_eval] at hd12
  have hinv := DFunLike.ext_iff.mp
    (DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp z.2 g) g) (g * h)
  have hgh : (z.1 g) (g * h) = (torsionRep W 5).ρ g ((z.1 1) h) := by
    have h1 : (z.1 g) (g * h) =
        (torsionRep W 5).ρ g ((z.1 (g⁻¹ * g)) (g⁻¹ * (g * h))) := hinv.symm
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using h1
  rw [hgh] at hd12
  calc (z.1 1) (g * h)
      = (z.1 1) (g * h) + (((torsionRep W 5).ρ g ((z.1 1) h) - (z.1 1) (g * h)) + (z.1 1) g) := by
        rw [hd12, add_zero]
    _ = (z.1 1) g + (torsionRep W 5).ρ g ((z.1 1) h) := by abel

private lemma cocycle1_one (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z = 0) :
    (z.1 1) 1 = 0 := by
  have h1 := cocycle1_mul W z hz 1 1
  rw [mul_one] at h1
  have hr1 : (torsionRep W 5).ρ 1 ((z.1 1) 1) = (z.1 1) 1 := Subtype.ext (rho_one W _)
  rw [hr1] at h1
  have h2 : (z.1 1) 1 + 0 = (z.1 1) 1 + (z.1 1) 1 := by rw [add_zero]; exact h1
  exact (add_left_cancel h2).symm

private lemma absoluteGaloisGroup_map_lift (F₁ F₂ : Type*) [Field F₁] [Field F₂] (f : F₁ →+* F₂) :
    ∃ ι : AlgebraicClosure F₁ →+* AlgebraicClosure F₂,
      (∀ x : F₁, ι (algebraMap F₁ (AlgebraicClosure F₁) x) =
        algebraMap F₂ (AlgebraicClosure F₂) (f x)) ∧
      (∀ (σ : Field.absoluteGaloisGroup F₂) (x : AlgebraicClosure F₁),
        ι ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) = σ.toAlgHom (ι x)) := by
  let : Algebra F₁ F₂ := f.toAlgebra
  let g : AlgebraicClosure F₁ →ₐ[F₁] AlgebraicClosure F₂ := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure F₁) (AlgebraicClosure F₂) := g.toAlgebra
  refine ⟨g.toRingHom, fun x => g.commutes x, fun σ x => ?_⟩
  exact (σ.restrictScalarsHom F₁).restrictNormal_commutes (AlgebraicClosure F₁) x

private lemma valued_adicCompletion_algebraMap (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Valued.v (algebraMap L (w.adicCompletion L) x) = w.valuation L x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x

private noncomputable def adicCompletionMap (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    (w.under (𝓞 ℚ)).adicCompletion ℚ →+* w.adicCompletion L :=
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let huc : UniformContinuous
      (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation L))) :=
    HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ L v w
  ((HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation L))) huc.continuous)).comp
    (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom

private lemma adicCompletionMap_continuous (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    Continuous (adicCompletionMap L w) :=
  continuous_induced_rng.mpr (UniformSpace.Completion.continuous_map.comp continuous_induced_dom)

private lemma adicCompletionMap_rat (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (q : ℚ) :
    adicCompletionMap L w (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ) q) =
      algebraMap ℚ (w.adicCompletion L) q := by
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have huc : UniformContinuous
      (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation L))) :=
    HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ L v w
  change (HeightOneSpectrum.adicCompletion.equiv L w).symm
      (UniformSpace.Completion.mapRingHom
        (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation L))) huc.continuous
        ((q : WithVal (v.valuation ℚ)) : UniformSpace.Completion (WithVal (v.valuation ℚ)))) =
    algebraMap ℚ (w.adicCompletion L) q
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

private lemma continuousSMul_of_ringHom {A B : Type*} [CommSemiring A] [CommSemiring B]
    [TopologicalSpace A] [TopologicalSpace B] [ContinuousMul B]
    (f : A →+* B) (hf : Continuous f) :
    @ContinuousSMul A B f.toAlgebra.toSMul _ _ :=
  @ContinuousSMul.mk A B f.toAlgebra.toSMul _ _
    (continuous_mul.comp ((hf.comp continuous_fst).prodMk continuous_snd))

private lemma isScalarTower_of_ringHom {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B]
    (f : A →+* B) (hf : ∀ r : R, f (algebraMap R A r) = algebraMap R B r) :
    @IsScalarTower R A B _ f.toAlgebra.toSMul _ :=
  @IsScalarTower.mk R A B _ f.toAlgebra.toSMul _ fun r a b => by
    show f (r • a) * b = r • (f a * b)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hf, mul_assoc]

private lemma exists_adicCompletion_embed_aux (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L))
    [Algebra ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L)]
    [ContinuousSMul ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L)]
    [IsScalarTower ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L)] :
    let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
    ∃ ψ : w.adicCompletion L →+* AlgebraicClosure (v.adicCompletion ℚ),
      (∀ q : ℚ, ψ (algebraMap ℚ (w.adicCompletion L) q) =
        algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
          (algebraMap ℚ (v.adicCompletion ℚ) q)) ∧
      (∀ x : v.adicCompletion ℚ, ψ (algebraMap (v.adicCompletion ℚ) (w.adicCompletion L) x) =
        algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) x) ∧
      (∀ t : AlgebraicClosure (v.adicCompletion ℚ),
        (∀ σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) → σ.toAlgHom t = t) →
        ∃ r : w.adicCompletion L, ψ r = t) := by
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let Qv := v.adicCompletion ℚ
  let Lw := w.adicCompletion L
  have : Module.Finite Qv Lw := inferInstance
  have : Algebra.IsAlgebraic Qv Lw := Algebra.IsAlgebraic.of_finite Qv Lw
  let ψ : Lw →ₐ[Qv] AlgebraicClosure Qv := IsAlgClosed.lift
  have : CharZero Qv := charZero_of_injective_algebraMap (algebraMap ℚ Qv).injective
  have hgal_Qv : IsGalois Qv (AlgebraicClosure Qv) := isGalois_algClosure Qv
  refine ⟨ψ.toRingHom, ?_, fun x => ψ.commutes x, ?_⟩
  · intro q
    let f1 : ℚ →+* AlgebraicClosure Qv :=
      ψ.toRingHom.comp (algebraMap ℚ Lw)
    let f2 : ℚ →+* AlgebraicClosure Qv :=
      (algebraMap Qv (AlgebraicClosure Qv)).comp
        (@algebraMap ℚ Qv _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v))
    exact RingHom.congr_fun (Subsingleton.elim f1 f2) q
  · intro t ht
    let Fw : IntermediateField Qv (AlgebraicClosure Qv) := AlgHom.fieldRange ψ
    have hmem : t ∈ Fw := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup Fw]
      intro ⟨σ, hσ⟩
      exact ht σ (fun x => hσ ⟨ψ x, ⟨x, rfl⟩⟩)
    exact hmem

private lemma exists_adicCompletion_embed (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
    ∃ ψ : w.adicCompletion L →+* AlgebraicClosure (v.adicCompletion ℚ),
      (∀ q : ℚ, ψ (algebraMap ℚ (w.adicCompletion L) q) =
        algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
          (algebraMap ℚ (v.adicCompletion ℚ) q)) ∧
      (∀ x : v.adicCompletion ℚ, ψ (adicCompletionMap L w x) =
        algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) x) ∧
      (∀ t : AlgebraicClosure (v.adicCompletion ℚ),
        (∀ σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) → σ.toAlgHom t = t) →
        ∃ r : w.adicCompletion L, ψ r = t) :=
  @exists_adicCompletion_embed_aux L _ _ w
    (adicCompletionMap L w).toAlgebra
    (continuousSMul_of_ringHom (adicCompletionMap L w) (adicCompletionMap_continuous L w))
    (isScalarTower_of_ringHom (adicCompletionMap L w) (adicCompletionMap_rat L w))

/-- Conjugate `ιv : K →+* AlgebraicClosure Qv` by `τ ∈ Gℚ` so `ιv ∘ τ|_L = ψ ∘ (L ↪ Lw)`,
for any finite intermediate field `L` of `K / ℚ`. -/
private lemma exists_galois_conj_of_embed_aux
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L))
    [Algebra ℚ (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))]
    (ψ : w.adicCompletion L →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (hψ_rat : ∀ q : ℚ, ψ (algebraMap ℚ (w.adicCompletion L) q) =
      algebraMap ℚ (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ)) q)
    (ιv_ring : AlgebraicClosure ℚ →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (hιv_rat : ∀ q : ℚ, ιv_ring (algebraMap ℚ (AlgebraicClosure ℚ) q) =
      algebraMap ℚ (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ)) q) :
    ∃ τ : Gℚ, ∀ x : L, ιv_ring (τ.toAlgHom x.1) = ψ (algebraMap L (w.adicCompletion L) x) := by
  let Qv := (w.under (𝓞 ℚ)).adicCompletion ℚ
  let Lw := w.adicCompletion L
  let ιv : K →ₐ[ℚ] AlgebraicClosure Qv :=
    { toRingHom := ιv_ring
      commutes' := hιv_rat }
  let f2 : L →ₐ[ℚ] AlgebraicClosure Qv :=
    { toRingHom := ψ.comp (algebraMap L Lw)
      commutes' := fun q => by
        change ψ (algebraMap L Lw (algebraMap ℚ L q)) = algebraMap ℚ (AlgebraicClosure Qv) q
        rw [← IsScalarTower.algebraMap_apply ℚ L Lw, hψ_rat q] }
  have hf2_in_img : ∀ x : L, ∃ r : K, ιv r = f2 x := by
    intro x
    let p : Polynomial ℚ := minpoly ℚ x.1
    have hp_int : IsIntegral ℚ x.1 := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x.1).isIntegral
    have hp_monic : p.Monic := minpoly.monic hp_int
    have hsplit : (p.map (algebraMap ℚ K)).Splits := IsAlgClosed.splits _
    have hprod : p.map (algebraMap ℚ K) =
        ((p.map (algebraMap ℚ K)).roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      hsplit.eq_prod_roots_of_monic (hp_monic.map (algebraMap ℚ K))
    have hev0 : Polynomial.eval₂ ιv.toRingHom (f2 x) (p.map (algebraMap ℚ K)) = 0 := by
      rw [Polynomial.eval₂_map]
      have hcomp : ιv.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ (AlgebraicClosure Qv) := by
        ext q; exact ιv.commutes q
      rw [hcomp]
      change Polynomial.aeval (f2 x) p = 0
      have hx0 : Polynomial.aeval x p = 0 := by
        apply L.val.injective
        change L.val (Polynomial.aeval x p) = L.val 0
        rw [map_zero, ← Polynomial.aeval_algHom_apply L.val x p]
        exact minpoly.aeval ℚ x.1
      rw [Polynomial.aeval_algHom_apply f2 x p, hx0, map_zero]
    rw [hprod, Polynomial.eval₂_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hev0
    obtain ⟨p_lin, hp_lin_mem, hp_lin_0⟩ := hev0
    rw [Multiset.mem_map] at hp_lin_mem
    obtain ⟨r, _, rfl⟩ := hp_lin_mem
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at hp_lin_0
    exact ⟨r, hp_lin_0.symm⟩
  let gL : L →ₐ[ℚ] K :=
    { toFun := fun x => Classical.choose (hf2_in_img x)
      map_one' := ιv.injective ((Classical.choose_spec (hf2_in_img 1)).trans (by simp))
      map_mul' := fun x y => ιv.injective (by
        show ιv (Classical.choose (hf2_in_img (x * y))) =
          ιv (Classical.choose (hf2_in_img x) * Classical.choose (hf2_in_img y))
        rw [Classical.choose_spec (hf2_in_img (x * y)), map_mul, map_mul,
          Classical.choose_spec (hf2_in_img x), Classical.choose_spec (hf2_in_img y)])
      map_zero' := ιv.injective ((Classical.choose_spec (hf2_in_img 0)).trans (by simp))
      map_add' := fun x y => ιv.injective (by
        show ιv (Classical.choose (hf2_in_img (x + y))) =
          ιv (Classical.choose (hf2_in_img x) + Classical.choose (hf2_in_img y))
        rw [Classical.choose_spec (hf2_in_img (x + y)), map_add, map_add,
          Classical.choose_spec (hf2_in_img x), Classical.choose_spec (hf2_in_img y)])
      commutes' := fun q => ιv.injective (by
        show ιv (Classical.choose (hf2_in_img (algebraMap ℚ L q))) = ιv (algebraMap ℚ K q)
        rw [Classical.choose_spec (hf2_in_img (algebraMap ℚ L q)), f2.commutes, ιv.commutes]) }
  have hgL_spec : ∀ x : L, ιv (gL x) = ψ (algebraMap L Lw x) :=
    fun x => Classical.choose_spec (hf2_in_img x)
  have hgalK : IsGalois ℚ K := isGalois_algClosure ℚ
  let τ : Gℚ := AlgEquiv.ofBijective (gL.liftNormal K) (AlgHom.normal_bijective ℚ K K _)
  refine ⟨τ, fun x => ?_⟩
  have h1 : τ.toAlgHom x.1 = gL x := gL.liftNormal_commutes K x
  change ιv (τ.toAlgHom x.1) = ψ (algebraMap L Lw x)
  rw [h1, hgL_spec x]

private lemma exists_galois_conj_of_embed
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L))
    (ψ : w.adicCompletion L →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (hψ_rat : ∀ q : ℚ, ψ (algebraMap ℚ (w.adicCompletion L) q) =
      algebraMap ((w.under (𝓞 ℚ)).adicCompletion ℚ)
        (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
        (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ) q))
    (ιv_ring : AlgebraicClosure ℚ →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (hιv_rat : ∀ q : ℚ, ιv_ring (algebraMap ℚ (AlgebraicClosure ℚ) q) =
      algebraMap ((w.under (𝓞 ℚ)).adicCompletion ℚ)
        (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
        (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ) q)) :
    ∃ τ : Gℚ, ∀ x : L, ιv_ring (τ.toAlgHom x.1) = ψ (algebraMap L (w.adicCompletion L) x) :=
  let Qv := (w.under (𝓞 ℚ)).adicCompletion ℚ
  let instAlg : Algebra ℚ (AlgebraicClosure Qv) :=
    ((algebraMap Qv (AlgebraicClosure Qv)).comp (algebraMap ℚ Qv)).toAlgebra
  @exists_galois_conj_of_embed_aux L _ _ w instAlg ψ hψ_rat ιv_ring hιv_rat

private noncomputable def res1Cochain {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (W : Affine ℚ) (φ : H →ₜ* Gℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1) :
    (TopRep.homogeneousCochains (TopRep.res φ.toMonoidHom W.galoisRepresentation)).X 1 :=
  let inc : C((torsionRep W 5).V, W.galoisRepresentation.V) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  ⟨⟨fun g₀ => inc.comp ((z.1 (φ g₀)).comp φ.toContinuousMap),
      (ContinuousMap.continuous_postcomp inc).comp
        ((ContinuousMap.continuous_precomp φ.toContinuousMap).comp
          (z.1.continuous.comp φ.continuous))⟩,
    (ContRepresentation.mem_invariants _).mpr fun g => by
      ext g₀ g₁
      change W.galoisRepresentation.ρ (φ g) (((z.1 (φ (g⁻¹ * g₀))) (φ (g⁻¹ * g₁))).1) =
        ((z.1 (φ g₀)) (φ g₁)).1
      rw [map_mul φ, map_inv φ, map_mul φ, map_inv φ]
      have hinv := DFunLike.ext_iff.mp
        (DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp z.2 (φ g)) (φ g₀)) (φ g₁)
      exact congrArg Subtype.val hinv⟩

private lemma res1Cochain_d12 {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (W : Affine ℚ) (φ : H →ₜ* Gℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z = 0) :
    ((TopRep.homogeneousCochains (TopRep.res φ.toMonoidHom W.galoisRepresentation)).d 1 2).hom
      (res1Cochain W φ z) = 0 := by
  apply Subtype.ext; ext g₀ g₁ g₂
  change (((((TopRep.homogeneousCochains (TopRep.res φ.toMonoidHom W.galoisRepresentation)).d 1 2).hom
    (res1Cochain W φ z)).1 g₀) g₁) g₂ = 0
  rw [d12_eval]
  have hd : (((((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z).1 (φ g₀)) (φ g₁))
      (φ g₂) = 0 := by
    rw [hz]; rfl
  rw [d12_eval] at hd
  change (((z.1 (φ g₁)) (φ g₂) - (z.1 (φ g₀)) (φ g₂)) + (z.1 (φ g₀)) (φ g₁)).1 = (0 : torsionSub W 5).1
  exact congrArg Subtype.val hd

private noncomputable def incl1Cochain (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1) :
    (TopRep.homogeneousCochains W.galoisRepresentation).X 1 :=
  let inc : C((torsionRep W 5).V, W.galoisRepresentation.V) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  ⟨⟨fun g₀ => inc.comp (z.1 g₀),
      (ContinuousMap.continuous_postcomp inc).comp z.1.continuous⟩,
    (ContRepresentation.mem_invariants _).mpr fun g => by
      ext g₀ g₁
      have hinv := DFunLike.ext_iff.mp
        (DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp z.2 g) g₀) g₁
      exact congrArg Subtype.val hinv⟩

private lemma incl1Cochain_d12 (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z = 0) :
    ((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom (incl1Cochain W z) = 0 := by
  apply Subtype.ext; ext g₀ g₁ g₂
  change (((((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom
    (incl1Cochain W z)).1 g₀) g₁) g₂ = 0
  rw [d12_eval]
  have hd : (((((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z).1 g₀) g₁) g₂ = 0 := by
    rw [hz]; rfl
  rw [d12_eval] at hd
  change (((z.1 g₁) g₂ - (z.1 g₀) g₂) + (z.1 g₀) g₁).1 = (0 : torsionSub W 5).1
  exact congrArg Subtype.val hd

private lemma sel5_local_mkH1_eq_zero (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z = 0)
    (hsel : mkH1 (torsionRep W 5) z hz ∈ sel5Of W)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let Qv := v.adicCompletion ℚ
    let φv : Field.absoluteGaloisGroup Qv →ₜ* Gℚ :=
      Field.absoluteGaloisGroup.map (algebraMap ℚ Qv)
    mkH1 (TopRep.res φv.toMonoidHom W.galoisRepresentation)
      (res1Cochain W φv z) (res1Cochain_d12 W φv z hz) = 0 := by
  intro Qv φv
  have hloc_zero : (ContinuousCohomology.map φv (𝟙 _) 1).hom
      ((ContinuousCohomology.map idG (torsionIncl W 5) 1).hom
        (mkH1 (torsionRep W 5) z hz)) = 0 :=
    AddSubgroup.mem_iInf.mp (AddSubgroup.mem_comap.mp hsel) v
  have h1 := map_mkH1 idG (torsionIncl W 5) z hz
    (incl1Cochain W z) (incl1Cochain_d12 W z hz) (fun _ _ => rfl)
  have h2 := map_mkH1 φv (𝟙 (TopRep.res φv.toMonoidHom W.galoisRepresentation))
    (incl1Cochain W z) (incl1Cochain_d12 W z hz)
    (res1Cochain W φv z) (res1Cochain_d12 W φv z hz) (fun _ _ => rfl)
  rw [← h2, ← h1]
  exact hloc_zero

private lemma sel5_local_coboundary (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z = 0)
    (hsel : mkH1 (torsionRep W 5) z hz ∈ sel5Of W)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let Qv := v.adicCompletion ℚ
    let φv : Field.absoluteGaloisGroup Qv →ₜ* Gℚ :=
      Field.absoluteGaloisGroup.map (algebraMap ℚ Qv)
    ∃ Qv_pt : W.galoisRepresentation.V,
      ∀ σ : Field.absoluteGaloisGroup Qv,
        ((z.1 1) (φv σ)).1 = W.galoisRepresentation.ρ (φv σ) Qv_pt - Qv_pt := by
  intro Qv φv
  have hzv_zero := sel5_local_mkH1_eq_zero W z hz hsel v
  rw [mkH1_eq_zero_iff] at hzv_zero
  obtain ⟨hv, hhv⟩ := hzv_zero
  refine ⟨hv.1 1, fun σ => ?_⟩
  have hinv := DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp hv.2 σ) σ
  have hσ_val : hv.1 σ = W.galoisRepresentation.ρ (φv σ) (hv.1 1) := by
    have h1 : hv.1 σ = (TopRep.res φv.toMonoidHom W.galoisRepresentation).ρ σ (hv.1 (σ⁻¹ * σ)) :=
      hinv.symm
    rw [inv_mul_cancel] at h1
    exact h1
  have h0 := congrArg (fun u => (u.1 1) σ) hhv
  change (((((TopRep.homogeneousCochains (TopRep.res φv.toMonoidHom W.galoisRepresentation)).d 0 1).hom hv).1
      1) σ) = ((res1Cochain W φv z).1 1) σ at h0
  rw [d01_eval] at h0
  change hv.1 σ - hv.1 1 = ((z.1 (φv 1)) (φv σ)).1 at h0
  rw [map_one φv, hσ_val] at h0
  exact h0.symm

/-- Basic properties of a multiplicative non-Archimedean norm on a field. -/
private structure MulNonarchNorm (F : Type*) [Field F] where
  val : F → ℝ
  map_zero : val 0 = 0
  map_one : val 1 = 1
  nonneg : ∀ x, 0 ≤ val x
  map_mul : ∀ x y, val (x * y) = val x * val y
  map_add_le : ∀ x y, val (x + y) ≤ max (val x) (val y)

namespace MulNonarchNorm

variable {F : Type*} [Field F] (ν : MulNonarchNorm F)

private lemma map_neg_one : ν.val (-1) = 1 := by
  have hsq : ν.val (-1) * ν.val (-1) = 1 := by
    rw [← ν.map_mul, neg_one_mul, neg_neg, ν.map_one]
  nlinarith [ν.nonneg (-1)]

private lemma map_neg (x : F) : ν.val (-x) = ν.val x := by
  rw [← neg_one_mul, ν.map_mul, ν.map_neg_one, one_mul]

private lemma map_sub_le (x y : F) : ν.val (x - y) ≤ max (ν.val x) (ν.val y) := by
  rw [sub_eq_add_neg, ← ν.map_neg y]
  exact ν.map_add_le x (-y)

private lemma map_pow (x : F) (n : ℕ) : ν.val (x ^ n) = ν.val x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ν.map_one]
  | succ k ih => rw [pow_succ, pow_succ, ν.map_mul, ih]

private lemma map_pos_of_ne_zero {x : F} (hx : x ≠ 0) : 0 < ν.val x := by
  have hmul : ν.val x * ν.val x⁻¹ = 1 := by
    rw [← ν.map_mul, mul_inv_cancel₀ hx, ν.map_one]
  have hne : ν.val x ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; norm_num at hmul
  exact lt_of_le_of_ne (ν.nonneg x) hne.symm

private lemma map_div {x y : F} (hy : y ≠ 0) : ν.val (x / y) = ν.val x / ν.val y := by
  have hy_pos : 0 < ν.val y := ν.map_pos_of_ne_zero hy
  rw [eq_div_iff hy_pos.ne', ← ν.map_mul, div_mul_cancel₀ _ hy]

private lemma map_add_eq_left {x y : F} (h : ν.val y < ν.val x) : ν.val (x + y) = ν.val x := by
  apply le_antisymm
  · exact (ν.map_add_le x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have h1 : ν.val x ≤ max (ν.val (x + y)) (ν.val (-y)) := by
      have hx : x = (x + y) + (-y) := by ring
      conv_lhs => rw [hx]
      exact ν.map_add_le (x + y) (-y)
    rw [ν.map_neg] at h1
    have h2 : max (ν.val (x + y)) (ν.val y) < ν.val x := max_lt hlt h
    linarith

private lemma map_sub_eq_left {x y : F} (h : ν.val y < ν.val x) : ν.val (x - y) = ν.val x := by
  rw [sub_eq_add_neg]
  exact ν.map_add_eq_left (by rwa [ν.map_neg])

private lemma map_natCast_le_one (n : ℕ) : ν.val (n : F) ≤ 1 := by
  induction n with
  | zero => simp [ν.map_zero]
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (ν.map_add_le _ _).trans (max_le ih (by rw [ν.map_one]))

private lemma map_intCast_le_one (n : ℤ) : ν.val (n : F) ≤ 1 := by
  cases n with
  | ofNat k => simpa using ν.map_natCast_le_one k
  | negSucc k =>
    rw [Int.cast_negSucc, ν.map_neg]
    exact ν.map_natCast_le_one (k + 1)

private lemma map_sum_le {ι : Type*} (s : Finset ι) (f : ι → F) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ν.val (f i) ≤ B) : ν.val (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simpa [ν.map_zero] using hB
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (ν.map_add_le _ _).trans (max_le (hf a (Finset.mem_cons_self a s))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))))

private lemma map_sum_lt {ι : Type*} (s : Finset ι) (f : ι → F) (B : ℝ) (hB : 0 < B)
    (hf : ∀ i ∈ s, ν.val (f i) < B) : ν.val (∑ i ∈ s, f i) < B := by
  induction s using Finset.cons_induction with
  | empty => simpa [ν.map_zero] using hB
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (ν.map_add_le _ _).trans_lt (max_lt (hf a (Finset.mem_cons_self a s))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))))

end MulNonarchNorm

/-- Lutz--Nagell integrality for `5`-torsion: if `psi5 a b x = 0` and `ν 5 = 1, ν a ≤ 1, ν b ≤ 1`,
then `ν x ≤ 1`. -/
private lemma lutz_nagell_five {F : Type*} [Field F] (ν : MulNonarchNorm F)
    (a b x : F) (hνa : ν.val a ≤ 1) (hνb : ν.val b ≤ 1) (hν5 : ν.val (5 : F) = 1)
    (hpsi : psi5 a b x = 0) : ν.val x ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set v := ν.val x
  have hv1 : 1 < v := hgt
  have hv0 : 0 < v := by linarith
  have hpow_mono : ∀ m n : ℕ, m ≤ n → v ^ m ≤ v ^ n := fun m n hmn =>
    pow_le_pow_right₀ hv1.le hmn
  have hpow_lt : ∀ m n : ℕ, m < n → v ^ m < v ^ n := fun m n hmn =>
    pow_lt_pow_right₀ hv1 hmn
  have hterm : ∀ (c : ℤ) (i j k : ℕ), ν.val ((c : F) * a ^ i * b ^ j * x ^ k) ≤ v ^ k := by
    intro c i j k
    rw [ν.map_mul, ν.map_mul, ν.map_mul, ν.map_pow, ν.map_pow, ν.map_pow]
    have hc : ν.val (c : F) ≤ 1 := ν.map_intCast_le_one c
    have hai : ν.val a ^ i ≤ 1 := pow_le_one₀ (ν.nonneg a) hνa
    have hbj : ν.val b ^ j ≤ 1 := pow_le_one₀ (ν.nonneg b) hνb
    have h1 : ν.val (c : F) * ν.val a ^ i ≤ 1 := by nlinarith [ν.nonneg (c : F), pow_nonneg (ν.nonneg a) i]
    have h2 : ν.val (c : F) * ν.val a ^ i * ν.val b ^ j ≤ 1 := by
      nlinarith [ν.nonneg (c : F), pow_nonneg (ν.nonneg a) i, pow_nonneg (ν.nonneg b) j]
    nlinarith [pow_nonneg hv0.le k]
  set f := x ^ 3 + a * x + b
  have hfr : ν.val (f - x ^ 3) ≤ v := by
    have heq : f - x ^ 3 = a * x + b := by dsimp only [f]; ring
    rw [heq]
    exact (ν.map_add_le _ _).trans (max_le
      (by rw [ν.map_mul]; nlinarith [ν.nonneg a]) (hνb.trans hv1.le))
  have hf_le : ν.val f ≤ v ^ 3 := by
    have heq : f = x ^ 3 + (f - x ^ 3) := by ring
    rw [heq]
    exact (ν.map_add_le _ _).trans (max_le (by rw [ν.map_pow])
      (hfr.trans (by simpa only [pow_one] using hpow_mono 1 3 (by omega))))
  have hf2_diff : ν.val (f ^ 2 - x ^ 6) ≤ v ^ 4 := by
    have heq : f ^ 2 - x ^ 6 = (f - x ^ 3) * (f + x ^ 3) := by ring
    rw [heq, ν.map_mul]
    have hsum : ν.val (f + x ^ 3) ≤ v ^ 3 :=
      (ν.map_add_le _ _).trans (max_le hf_le (by rw [ν.map_pow]))
    calc ν.val (f - x ^ 3) * ν.val (f + x ^ 3)
        ≤ v * v ^ 3 := mul_le_mul hfr hsum (ν.nonneg _) hv0.le
      _ = v ^ 4 := by ring
  have hp4_diff : ν.val (psi4t a b x - 2 * x ^ 6) ≤ v ^ 4 := by
    have heq : psi4t a b x - 2 * x ^ 6 =
        (((10 : ℤ) : F) * a ^ 1 * b ^ 0 * x ^ 4) +
        (((40 : ℤ) : F) * a ^ 0 * b ^ 1 * x ^ 3) +
        (((-10 : ℤ) : F) * a ^ 2 * b ^ 0 * x ^ 2) +
        (((-8 : ℤ) : F) * a ^ 1 * b ^ 1 * x ^ 1) +
        (((-16 : ℤ) : F) * a ^ 0 * b ^ 2 * x ^ 0) +
        (((-2 : ℤ) : F) * a ^ 3 * b ^ 0 * x ^ 0) := by
      dsimp only [psi4t]; push_cast; ring
    rw [heq]
    refine (ν.map_add_le _ _).trans (max_le ?_ ((hterm _ _ _ _).trans (hpow_mono 0 4 (by omega))))
    refine (ν.map_add_le _ _).trans (max_le ?_ ((hterm _ _ _ _).trans (hpow_mono 0 4 (by omega))))
    refine (ν.map_add_le _ _).trans (max_le ?_ ((hterm _ _ _ _).trans (hpow_mono 1 4 (by omega))))
    refine (ν.map_add_le _ _).trans (max_le ?_ ((hterm _ _ _ _).trans (hpow_mono 2 4 (by omega))))
    exact (ν.map_add_le _ _).trans (max_le (hterm _ _ _ _) ((hterm _ _ _ _).trans (hpow_mono 3 4 (by omega))))
  have hp4_le : ν.val (psi4t a b x) ≤ v ^ 6 := by
    have heq : psi4t a b x = (2 : F) * x ^ 6 + (psi4t a b x - 2 * x ^ 6) := by ring
    rw [heq]
    refine (ν.map_add_le _ _).trans (max_le ?_ (hp4_diff.trans (hpow_mono 4 6 (by omega))))
    rw [ν.map_mul, ν.map_pow]
    have h2 : ν.val (2 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 2
    nlinarith [pow_nonneg hv0.le 6]
  have hA_diff : ν.val (16 * f ^ 2 * psi4t a b x - 32 * x ^ 12) ≤ v ^ 10 := by
    have heq : 16 * f ^ 2 * psi4t a b x - 32 * x ^ 12 =
        (16 : F) * (f ^ 2 - x ^ 6) * psi4t a b x + (16 : F) * x ^ 6 * (psi4t a b x - 2 * x ^ 6) := by ring
    rw [heq]
    have h16 : ν.val (16 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 16
    refine (ν.map_add_le _ _).trans (max_le ?_ ?_)
    · rw [ν.map_mul, ν.map_mul]
      have h1 : ν.val (16 : F) * ν.val (f ^ 2 - x ^ 6) ≤ v ^ 4 := by
        nlinarith [ν.nonneg (16 : F), ν.nonneg (f ^ 2 - x ^ 6)]
      calc ν.val (16 : F) * ν.val (f ^ 2 - x ^ 6) * ν.val (psi4t a b x)
          ≤ v ^ 4 * v ^ 6 := mul_le_mul h1 hp4_le (ν.nonneg _) (pow_nonneg hv0.le 4)
        _ = v ^ 10 := by ring
    · rw [ν.map_mul, ν.map_mul, ν.map_pow]
      have h1 : ν.val (16 : F) * v ^ 6 ≤ v ^ 6 := by nlinarith [pow_nonneg hv0.le 6]
      calc ν.val (16 : F) * v ^ 6 * ν.val (psi4t a b x - 2 * x ^ 6)
          ≤ v ^ 6 * v ^ 4 := mul_le_mul h1 hp4_diff (ν.nonneg _) (pow_nonneg hv0.le 6)
        _ = v ^ 10 := by ring
  have hp3_diff : ν.val (psi3 a b x - 3 * x ^ 4) ≤ v ^ 2 := by
    have heq : psi3 a b x - 3 * x ^ 4 =
        (((6 : ℤ) : F) * a ^ 1 * b ^ 0 * x ^ 2) +
        (((12 : ℤ) : F) * a ^ 0 * b ^ 1 * x ^ 1) +
        (((-1 : ℤ) : F) * a ^ 2 * b ^ 0 * x ^ 0) := by
      dsimp only [psi3]; push_cast; ring
    rw [heq]
    refine (ν.map_add_le _ _).trans (max_le ?_ ((hterm _ _ _ _).trans (hpow_mono 0 2 (by omega))))
    exact (ν.map_add_le _ _).trans (max_le (hterm _ _ _ _) ((hterm _ _ _ _).trans (hpow_mono 1 2 (by omega))))
  have hp3_le : ν.val (psi3 a b x) ≤ v ^ 4 := by
    have heq : psi3 a b x = (3 : F) * x ^ 4 + (psi3 a b x - 3 * x ^ 4) := by ring
    rw [heq]
    refine (ν.map_add_le _ _).trans (max_le ?_ (hp3_diff.trans (hpow_mono 2 4 (by omega))))
    rw [ν.map_mul, ν.map_pow]
    have h3 : ν.val (3 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 3
    nlinarith [pow_nonneg hv0.le 4]
  have hB_diff : ν.val ((psi3 a b x) ^ 3 - 27 * x ^ 12) ≤ v ^ 10 := by
    have heq : (psi3 a b x) ^ 3 - 27 * x ^ 12 =
        (psi3 a b x - 3 * x ^ 4) * ((psi3 a b x) ^ 2 + (3 : F) * x ^ 4 * psi3 a b x + (9 : F) * x ^ 8) := by
      ring
    rw [heq, ν.map_mul]
    have hfac : ν.val ((psi3 a b x) ^ 2 + (3 : F) * x ^ 4 * psi3 a b x + (9 : F) * x ^ 8) ≤ v ^ 8 := by
      have h3 : ν.val (3 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 3
      have h9 : ν.val (9 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 9
      refine (ν.map_add_le _ _).trans (max_le ?_ ?_)
      · refine (ν.map_add_le _ _).trans (max_le ?_ ?_)
        · rw [ν.map_pow]
          calc ν.val (psi3 a b x) ^ 2 ≤ (v ^ 4) ^ 2 := pow_le_pow_left₀ (ν.nonneg _) hp3_le 2
            _ = v ^ 8 := by ring
        · rw [ν.map_mul, ν.map_mul, ν.map_pow]
          have h1 : ν.val (3 : F) * v ^ 4 ≤ v ^ 4 := by nlinarith [pow_nonneg hv0.le 4]
          calc ν.val (3 : F) * v ^ 4 * ν.val (psi3 a b x)
              ≤ v ^ 4 * v ^ 4 := mul_le_mul h1 hp3_le (ν.nonneg _) (pow_nonneg hv0.le 4)
            _ = v ^ 8 := by ring
      · rw [ν.map_mul, ν.map_pow]; nlinarith [pow_nonneg hv0.le 8]
    calc ν.val (psi3 a b x - 3 * x ^ 4) * _
        ≤ v ^ 2 * v ^ 8 := mul_le_mul hp3_diff hfac (ν.nonneg _) (pow_nonneg hv0.le 2)
      _ = v ^ 10 := by ring
  have hpsi_diff : ν.val (psi5 a b x - 5 * x ^ 12) ≤ v ^ 10 := by
    have heq : psi5 a b x - 5 * x ^ 12 =
        (16 * f ^ 2 * psi4t a b x - 32 * x ^ 12) - ((psi3 a b x) ^ 3 - 27 * x ^ 12) := by
      dsimp only [psi5, f]; ring
    rw [heq]
    exact (ν.map_sub_le _ _).trans (max_le hA_diff hB_diff)
  have hdom : ν.val (5 * x ^ 12) = v ^ 12 := by
    rw [ν.map_mul, hν5, one_mul, ν.map_pow]
  have hlt : ν.val (psi5 a b x - 5 * x ^ 12) < ν.val (5 * x ^ 12) :=
    hpsi_diff.trans_lt (hdom ▸ hpow_lt 10 12 (by omega))
  have hval : ν.val (psi5 a b x) = v ^ 12 := by
    have heq : psi5 a b x = 5 * x ^ 12 + (psi5 a b x - 5 * x ^ 12) := by ring
    rw [heq, ν.map_add_eq_left hlt, hdom]
  rw [hpsi, ν.map_zero] at hval
  have hpos : 0 < v ^ 12 := pow_pos hv0 12
  linarith

/-- Helper for `smooth_reduction_diff_norm_gt_one`: the large-norm distinct-x case (`1 < ν x₁ = ν x₂`,
`x₂ ≠ x₁`). -/
private lemma smooth_reduction_diff_large_ne {F : Type*} [Field F] (ν : MulNonarchNorm F)
    (a b x₁ y₁ x₂ y₂ x_T : F)
    (hν2 : ν.val (2 : F) = 1) (hν4 : ν.val (4 : F) = 1)
    (hνa : ν.val a ≤ 1) (hνb : ν.val b ≤ 1)
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (heq₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hx₁_gt : 1 < ν.val x₁) (hx₂_eq_norm : ν.val x₂ = ν.val x₁)
    (hy2_sq : ν.val y₂ ^ 2 = ν.val x₁ ^ 3) (hy_eq : ν.val y₂ = ν.val y₁)
    (hy2_pos : 0 < ν.val y₂)
    (hx21 : x₂ ≠ x₁) (hxT : x_T = ((y₂ + y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂) :
    1 < ν.val x_T := by
  set v := ν.val x₁
  have hv1 : 1 < v := hx₁_gt
  have hv0 : 0 < v := by linarith
  have hv2_lt_v4 : v ^ 2 < v ^ 4 := by
    have : 1 < v ^ 2 := by nlinarith
    nlinarith
  have hdx_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx21
  have hdx_le : ν.val (x₂ - x₁) ≤ v :=
    (ν.map_sub_le _ _).trans (max_le hx₂_eq_norm.le le_rfl)
  by_cases hdx_lt : ν.val (x₂ - x₁) < v
  · have h2y2_le : ν.val y₂ ≤ max (ν.val (y₂ + y₁)) (ν.val (y₂ - y₁)) := by
      have : 2 * y₂ = (y₂ + y₁) + (y₂ - y₁) := by ring
      have h1 := ν.map_add_le (y₂ + y₁) (y₂ - y₁)
      rw [← this, ν.map_mul, hν2, one_mul] at h1
      exact h1
    have hsum_le : ν.val (y₂ + y₁) ≤ ν.val y₂ :=
      (ν.map_add_le _ _).trans (max_le le_rfl hy_eq.symm.le)
    have hsub_le : ν.val (y₂ - y₁) ≤ ν.val y₂ :=
      (ν.map_sub_le _ _).trans (max_le le_rfl hy_eq.symm.le)
    by_cases hysum : ν.val (y₂ + y₁) = ν.val y₂
    · set lam := (y₂ + y₁) / (x₂ - x₁)
      have hdx_pos : 0 < ν.val (x₂ - x₁) := ν.map_pos_of_ne_zero hdx_ne
      have hlam2_gt : v < ν.val (lam ^ 2) := by
        dsimp only [lam]
        rw [ν.map_pow, ν.map_div hdx_ne, div_pow, hysum, hy2_sq, lt_div_iff₀ (pow_pos hdx_pos 2)]
        have : ν.val (x₂ - x₁) ^ 2 < v ^ 2 := by nlinarith
        nlinarith
      have hxsum_le : ν.val (x₁ + x₂) ≤ v :=
        (ν.map_add_le _ _).trans (max_le le_rfl hx₂_eq_norm.le)
      have hxT' : x_T = lam ^ 2 - (x₁ + x₂) := by rw [hxT]; ring
      rw [hxT', ν.map_sub_eq_left (hxsum_le.trans_lt hlam2_gt)]
      exact hv1.trans hlam2_gt
    · have hysub : ν.val (y₂ - y₁) = ν.val y₂ := by
        have hlt_sum : ν.val (y₂ + y₁) < ν.val y₂ := lt_of_le_of_ne hsum_le hysum
        rcases le_max_iff.mp h2y2_le with h1 | h2
        · linarith
        · exact le_antisymm hsub_le h2
      have hdy_ne : y₂ - y₁ ≠ 0 := fun h0 => by rw [h0, ν.map_zero] at hysub; linarith
      have hcurve : (y₂ + y₁) * (y₂ - y₁) = (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) := by
        linear_combination heq₂ - heq₁
      have hlam_alt : (y₂ + y₁) / (x₂ - x₁) = (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) / (y₂ - y₁) := by
        rw [div_eq_div_iff hdx_ne hdy_ne]; exact hcurve.trans (mul_comm _ _)
      set δ := x₂ - x₁
      have hδ_lt : ν.val δ < v := hdx_lt
      have hδ_nn : 0 ≤ ν.val δ := ν.nonneg δ
      have hquad_le : ν.val (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) ≤ v ^ 2 := by
        have h1 : ν.val (x₂ ^ 2) ≤ v ^ 2 := by rw [ν.map_pow, hx₂_eq_norm]
        have h2 : ν.val (x₁ * x₂) ≤ v ^ 2 := by rw [ν.map_mul, hx₂_eq_norm]; nlinarith
        have h3 : ν.val (x₁ ^ 2) ≤ v ^ 2 := by rw [ν.map_pow]
        have h4 : ν.val a ≤ v ^ 2 := by nlinarith
        exact (ν.map_add_le _ _).trans (max_le ((ν.map_add_le _ _).trans
          (max_le ((ν.map_add_le _ _).trans (max_le h1 h2)) h3)) h4)
      have hysum_sq_le : ν.val ((y₂ + y₁) ^ 2) ≤ ν.val δ ^ 2 * v := by
        have h1 : ν.val (y₂ + y₁) * ν.val (y₂ - y₁) =
            ν.val δ * ν.val (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) := by
          rw [← ν.map_mul, ← ν.map_mul, hcurve]
        have hsq : ν.val (y₂ + y₁) ^ 2 * v ^ 3 =
            ν.val δ ^ 2 * ν.val (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) ^ 2 := by
          rw [← hy2_sq, ← hysub]
          linear_combination (ν.val (y₂ + y₁) * ν.val (y₂ - y₁) +
            ν.val δ * ν.val (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a)) * h1
        have hq2 : ν.val (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) ^ 2 ≤ v ^ 4 := by
          calc ν.val (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) ^ 2
              ≤ (v ^ 2) ^ 2 := pow_le_pow_left₀ (ν.nonneg _) hquad_le 2
            _ = v ^ 4 := by ring
        have hle' : ν.val (y₂ + y₁) ^ 2 * v ^ 3 ≤ ν.val δ ^ 2 * v ^ 4 := by
          rw [hsq]
          exact mul_le_mul_of_nonneg_left hq2 (pow_nonneg hδ_nn 2)
        rw [ν.map_pow]
        nlinarith [pow_pos hv0 3]
      have hid : (y₂ - y₁) ^ 2 * x_T = x₁ ^ 4 +
          ((-2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2) +
           (2 * x₁ ^ 3 * δ - 3 * x₁ ^ 2 * δ ^ 2 - 4 * x₁ * δ ^ 3 - δ ^ 4 +
            -2 * a * x₁ * δ - 4 * b * δ) +
           (x₁ + x₂) * (y₂ + y₁) ^ 2) := by
        have hx2_sub : x₂ = x₁ + δ := by dsimp only [δ]; ring
        have hy_id : (y₂ - y₁) ^ 2 = 2 * (y₂ ^ 2 + y₁ ^ 2) - (y₂ + y₁) ^ 2 := by ring
        have hxT1 : (y₂ - y₁) ^ 2 * x_T =
            (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) ^ 2 - (x₁ + x₂) * (y₂ - y₁) ^ 2 := by
          rw [hxT, hlam_alt]
          field_simp [hdy_ne]
          ring
        rw [hxT1, hy_id, heq₁, heq₂, hx2_sub]
        ring
      have hrem_lt : ν.val ((-2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2) +
          (2 * x₁ ^ 3 * δ - 3 * x₁ ^ 2 * δ ^ 2 - 4 * x₁ * δ ^ 3 - δ ^ 4 +
           -2 * a * x₁ * δ - 4 * b * δ) +
          (x₁ + x₂) * (y₂ + y₁) ^ 2) < v ^ 4 := by
        have hp1 : ν.val (-2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2) < v ^ 4 := by
          have h1 : ν.val (-2 * a * x₁ ^ 2) ≤ v ^ 2 := by
            rw [ν.map_mul, ν.map_mul, ν.map_pow]
            have h2' : ν.val (-2 : F) ≤ 1 := by exact_mod_cast ν.map_intCast_le_one (-2)
            have h1' : ν.val (-2 : F) * ν.val a ≤ 1 := mul_le_one₀ h2' (ν.nonneg a) hνa
            calc ν.val (-2 : F) * ν.val a * v ^ 2
                ≤ 1 * v ^ 2 := mul_le_mul_of_nonneg_right h1' (pow_nonneg hv0.le 2)
              _ = v ^ 2 := one_mul _
          have h2 : ν.val (8 * b * x₁) ≤ v ^ 2 := by
            rw [ν.map_mul, ν.map_mul]
            have h8' : ν.val (8 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 8
            have h1' : ν.val (8 : F) * ν.val b ≤ 1 := mul_le_one₀ h8' (ν.nonneg b) hνb
            calc ν.val (8 : F) * ν.val b * v
                ≤ 1 * v := mul_le_mul_of_nonneg_right h1' hv0.le
              _ = v := one_mul _
              _ ≤ v ^ 2 := by nlinarith
          have h3 : ν.val (a ^ 2) ≤ v ^ 2 := by
            rw [ν.map_pow]
            exact (pow_le_one₀ (ν.nonneg a) hνa).trans (by nlinarith)
          exact ((ν.map_add_le _ _).trans (max_le ((ν.map_sub_le _ _).trans (max_le h1 h2)) h3)).trans_lt hv2_lt_v4
        have hp2 : ν.val (2 * x₁ ^ 3 * δ - 3 * x₁ ^ 2 * δ ^ 2 - 4 * x₁ * δ ^ 3 - δ ^ 4 +
            -2 * a * x₁ * δ - 4 * b * δ) < v ^ 4 := by
          have hδ_lt_v4 : ∀ (c : ℤ) (i j : ℕ), i + j ≤ 4 → 1 ≤ j →
              ν.val ((c : F) * x₁ ^ i * δ ^ j) < v ^ 4 := by
            intro c i j hij hj
            rw [ν.map_mul, ν.map_mul, ν.map_pow, ν.map_pow]
            have hc : ν.val (c : F) ≤ 1 := ν.map_intCast_le_one c
            have hδj : ν.val δ ^ j < v ^ j := pow_lt_pow_left₀ hδ_lt hδ_nn (by omega)
            have hprod : ν.val (c : F) * v ^ i * ν.val δ ^ j < v ^ i * v ^ j := by
              have h1 : ν.val (c : F) * v ^ i ≤ v ^ i := by
                calc ν.val (c : F) * v ^ i ≤ 1 * v ^ i :=
                      mul_le_mul_of_nonneg_right hc (pow_nonneg hv0.le i)
                  _ = v ^ i := one_mul _
              calc ν.val (c : F) * v ^ i * ν.val δ ^ j
                  ≤ v ^ i * ν.val δ ^ j := mul_le_mul_of_nonneg_right h1 (pow_nonneg hδ_nn j)
                _ < v ^ i * v ^ j := mul_lt_mul_of_pos_left hδj (pow_pos hv0 i)
            have hpow : v ^ i * v ^ j ≤ v ^ 4 := by
              rw [← pow_add]; exact pow_le_pow_right₀ hv1.le hij
            exact hprod.trans_le hpow
          have h1 : ν.val (2 * x₁ ^ 3 * δ) < v ^ 4 := by
            simpa using hδ_lt_v4 2 3 1 (by omega) (by omega)
          have h2 : ν.val (3 * x₁ ^ 2 * δ ^ 2) < v ^ 4 := by
            simpa using hδ_lt_v4 3 2 2 (by omega) (by omega)
          have h3 : ν.val (4 * x₁ * δ ^ 3) < v ^ 4 := by
            simpa using hδ_lt_v4 4 1 3 (by omega) (by omega)
          have h4 : ν.val (δ ^ 4) < v ^ 4 := by
            rw [ν.map_pow]; exact pow_lt_pow_left₀ hδ_lt hδ_nn (by omega)
          have h5 : ν.val (-2 * a * x₁ * δ) < v ^ 4 := by
            rw [ν.map_mul, ν.map_mul, ν.map_mul]
            have h2' : ν.val (-2 : F) ≤ 1 := by exact_mod_cast ν.map_intCast_le_one (-2)
            have ha' : ν.val (-2 : F) * ν.val a ≤ 1 := mul_le_one₀ h2' (ν.nonneg a) hνa
            have h1' : ν.val (-2 : F) * ν.val a * v ≤ v := by
              calc ν.val (-2 : F) * ν.val a * v ≤ 1 * v := mul_le_mul_of_nonneg_right ha' hv0.le
                _ = v := one_mul _
            calc ν.val (-2 : F) * ν.val a * v * ν.val δ
                ≤ v * ν.val δ := mul_le_mul_of_nonneg_right h1' hδ_nn
              _ < v * v := mul_lt_mul_of_pos_left hδ_lt hv0
              _ = v ^ 2 := by ring
              _ ≤ v ^ 4 := hv2_lt_v4.le
          have h7 : ν.val (4 * b * δ) < v ^ 4 := by
            rw [ν.map_mul, ν.map_mul, hν4, one_mul]
            calc ν.val b * ν.val δ ≤ 1 * ν.val δ := mul_le_mul_of_nonneg_right hνb hδ_nn
              _ = ν.val δ := one_mul _
              _ < v := hδ_lt
              _ ≤ v ^ 4 := by
                simpa only [pow_one] using pow_le_pow_right₀ hv1.le (show (1 : ℕ) ≤ 4 by omega)
          refine (ν.map_sub_le _ _).trans_lt (max_lt ?_ h7)
          refine (ν.map_add_le _ _).trans_lt (max_lt ?_ h5)
          refine (ν.map_sub_le _ _).trans_lt (max_lt ?_ h4)
          refine (ν.map_sub_le _ _).trans_lt (max_lt ?_ h3)
          exact (ν.map_sub_le _ _).trans_lt (max_lt h1 h2)
        have hp3 : ν.val ((x₁ + x₂) * (y₂ + y₁) ^ 2) < v ^ 4 := by
          rw [ν.map_mul]
          have hxsum : ν.val (x₁ + x₂) ≤ v :=
            (ν.map_add_le _ _).trans (max_le le_rfl hx₂_eq_norm.le)
          have hδ2 : ν.val δ ^ 2 < v ^ 2 := pow_lt_pow_left₀ hδ_lt hδ_nn (by omega)
          calc ν.val (x₁ + x₂) * ν.val ((y₂ + y₁) ^ 2)
              ≤ v * (ν.val δ ^ 2 * v) := mul_le_mul hxsum hysum_sq_le (ν.nonneg _) hv0.le
            _ < v * (v ^ 2 * v) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hδ2 hv0) hv0
            _ = v ^ 4 := by ring
        exact (ν.map_add_le _ _).trans_lt (max_lt ((ν.map_add_le _ _).trans_lt (max_lt hp1 hp2)) hp3)
      have hprod_val : ν.val ((y₂ - y₁) ^ 2 * x_T) = v ^ 4 := by
        rw [hid, ν.map_add_eq_left (by rw [ν.map_pow]; exact hrem_lt), ν.map_pow]
      rw [ν.map_mul, ν.map_pow, hysub, hy2_sq] at hprod_val
      have hxT_eq : ν.val x_T = v := by
        apply mul_left_cancel₀ (pow_pos hv0 3).ne'
        rw [hprod_val]; ring
      linarith
  · have hdx_eq : ν.val (x₂ - x₁) = v := le_antisymm hdx_le (not_lt.mp hdx_lt)
    set x_S := ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂
    have hvieta : (x₂ - x₁) ^ 2 * (x_T * x_S) =
        (x₁ * x₂) ^ 2 + (-2 * a * x₁ * x₂ + a ^ 2 - 4 * b * (x₁ + x₂)) := by
      rw [hxT]
      dsimp only [x_S]
      field_simp [hdx_ne]
      linear_combination
        ((y₂ ^ 2 + y₁ ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) +
          (x₁ * x₂ * (x₁ + x₂) + a * (x₁ + x₂) + 2 * b)) * (heq₁ + heq₂) -
        4 * (x₁ ^ 3 + a * x₁ + b) * heq₂ - 4 * y₂ ^ 2 * heq₁
    have hlow : ν.val (-2 * a * x₁ * x₂ + a ^ 2 - 4 * b * (x₁ + x₂)) < ν.val ((x₁ * x₂) ^ 2) := by
      rw [ν.map_pow, ν.map_mul, hx₂_eq_norm]
      have h1 : ν.val (-2 * a * x₁ * x₂) ≤ v ^ 2 := by
        rw [ν.map_mul, ν.map_mul, ν.map_mul, hx₂_eq_norm]
        have h2' : ν.val (-2 : F) ≤ 1 := by exact_mod_cast ν.map_intCast_le_one (-2)
        have h1' : ν.val (-2 : F) * ν.val a ≤ 1 := mul_le_one₀ h2' (ν.nonneg a) hνa
        calc ν.val (-2 : F) * ν.val a * v * v
            = (ν.val (-2 : F) * ν.val a) * v ^ 2 := by ring
          _ ≤ 1 * v ^ 2 := mul_le_mul_of_nonneg_right h1' (pow_nonneg hv0.le 2)
          _ = v ^ 2 := one_mul _
      have h2 : ν.val (a ^ 2) ≤ v ^ 2 := by
        rw [ν.map_pow]
        exact (pow_le_one₀ (ν.nonneg a) hνa).trans (by nlinarith)
      have h3 : ν.val (4 * b * (x₁ + x₂)) ≤ v ^ 2 := by
        rw [ν.map_mul, ν.map_mul, hν4, one_mul]
        have hxsum : ν.val (x₁ + x₂) ≤ v :=
          (ν.map_add_le _ _).trans (max_le le_rfl hx₂_eq_norm.le)
        calc ν.val b * ν.val (x₁ + x₂) ≤ 1 * v := mul_le_mul hνb hxsum (ν.nonneg _) zero_le_one
          _ = v := one_mul _
          _ ≤ v ^ 2 := by nlinarith
      have hle := (ν.map_sub_le _ _).trans (max_le ((ν.map_add_le _ _).trans (max_le h1 h2)) h3)
      have hlt : v ^ 2 < (v * v) ^ 2 := by
        have : (v * v) ^ 2 = v ^ 4 := by ring
        rw [this]; exact hv2_lt_v4
      exact hle.trans_lt hlt
    have hprod_val : ν.val ((x₂ - x₁) ^ 2 * (x_T * x_S)) = v ^ 4 := by
      rw [hvieta, ν.map_add_eq_left hlow, ν.map_pow, ν.map_mul, hx₂_eq_norm]; ring
    rw [ν.map_mul, ν.map_pow, hdx_eq, ν.map_mul] at hprod_val
    have hTS : ν.val x_T * ν.val x_S = v ^ 2 := by
      apply mul_left_cancel₀ (pow_pos hv0 2).ne'
      rw [hprod_val]; ring
    have hxS_le : ν.val x_S ≤ v := by
      dsimp only [x_S]
      have hsub_le : ν.val (y₂ - y₁) ≤ ν.val y₂ :=
        (ν.map_sub_le _ _).trans (max_le le_rfl hy_eq.symm.le)
      have hq_le : ν.val (((y₂ - y₁) / (x₂ - x₁)) ^ 2) ≤ v := by
        rw [ν.map_pow, ν.map_div hdx_ne, div_pow, hdx_eq, div_le_iff₀ (pow_pos hv0 2)]
        calc ν.val (y₂ - y₁) ^ 2 ≤ ν.val y₂ ^ 2 := pow_le_pow_left₀ (ν.nonneg _) hsub_le 2
          _ = v * v ^ 2 := by rw [hy2_sq]; ring
      have hxsum_le : ν.val (x₁ + x₂) ≤ v :=
        (ν.map_add_le _ _).trans (max_le le_rfl hx₂_eq_norm.le)
      have hxS' : ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ =
          ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - (x₁ + x₂) := by ring
      rw [hxS']
      exact (ν.map_sub_le _ _).trans (max_le hq_le hxsum_le)
    have hv_le_xT : v ≤ ν.val x_T := by
      by_contra hlt
      push Not at hlt
      have h1 : ν.val x_T * ν.val x_S < v * v :=
        calc ν.val x_T * ν.val x_S
            ≤ ν.val x_T * v := mul_le_mul_of_nonneg_left hxS_le (ν.nonneg x_T)
          _ < v * v := mul_lt_mul_of_pos_right hlt hv0
      have h2 : v * v = v ^ 2 := by ring
      linarith
    linarith

/-- Smooth-reduction difference norm bound: at a prime of good reduction (`ν 2 = ν 3 = ν Δ = 1`),
if two distinct points `Q₁, Q₂` either reduce to the same affine point or share the same large
`x`-norm (`ν x₁ = ν x₂ > 1`), then `T = Q₂ - Q₁` has `ν x_T > 1`. -/
private lemma smooth_reduction_diff_norm_gt_one {F : Type*} [Field F] (ν : MulNonarchNorm F)
    (a b x₁ y₁ x₂ y₂ x_T : F)
    (hν2 : ν.val (2 : F) = 1) (hν3 : ν.val (3 : F) = 1)
    (hνa : ν.val a ≤ 1) (hνb : ν.val b ≤ 1)
    (hνΔ : ν.val (4 * a ^ 3 + 27 * b ^ 2) = 1)
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (heq₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hdiff : (x₂ = x₁ ∧ y₂ = -y₁ ∧ y₂ ≠ 0 ∧ x_T = ((3 * x₂ ^ 2 + a) / (2 * y₂)) ^ 2 - 2 * x₂) ∨
      (x₂ ≠ x₁ ∧ x_T = ((y₂ + y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂))
    (hcond : (ν.val x₁ ≤ 1 ∧ ν.val (x₂ - x₁) < 1 ∧ ν.val (y₂ - y₁) < 1) ∨
      (1 < ν.val x₁ ∧ ν.val x₂ = ν.val x₁)) :
    1 < ν.val x_T := by
  have h2ne : (2 : F) ≠ 0 := fun h0 => by rw [h0, ν.map_zero] at hν2; norm_num at hν2
  have hν4 : ν.val (4 : F) = 1 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this, ν.map_mul, hν2, mul_one]
  -- Discriminant Bezout helper for smooth reduction
  have hbez_unit : ∀ x : F, ν.val x ≤ 1 → ν.val (x ^ 3 + a * x + b) < 1 →
      ν.val (3 * x ^ 2 + a) = 1 := by
    intro x hx hfx
    have hle1 : ν.val (3 * x ^ 2 + a) ≤ 1 := by
      refine (ν.map_add_le _ _).trans (max_le ?_ hνa)
      rw [ν.map_mul, hν3, one_mul, ν.map_pow]
      exact pow_le_one₀ (ν.nonneg x) hx
    have hcof1 : ν.val (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) ≤ 1 := by
      have h4 : ν.val (4 * a ^ 2) ≤ 1 := by
        rw [ν.map_mul, hν4, one_mul, ν.map_pow]; exact pow_le_one₀ (ν.nonneg a) hνa
      have h6 : ν.val (6 * a * x ^ 2) ≤ 1 := by
        rw [ν.map_mul, ν.map_mul, ν.map_pow]
        have h6' : ν.val (6 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 6
        have h1 : ν.val (6 : F) * ν.val a ≤ 1 := by nlinarith [ν.nonneg (6 : F), ν.nonneg a]
        have hx2 : ν.val x ^ 2 ≤ 1 := pow_le_one₀ (ν.nonneg x) hx
        nlinarith [ν.nonneg (6 : F), ν.nonneg a, pow_nonneg (ν.nonneg x) 2]
      have h9 : ν.val (9 * b * x) ≤ 1 := by
        rw [ν.map_mul, ν.map_mul]
        have h9' : ν.val (9 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 9
        have h1 : ν.val (9 : F) * ν.val b ≤ 1 := by nlinarith [ν.nonneg (9 : F), ν.nonneg b]
        nlinarith [ν.nonneg (9 : F), ν.nonneg b, ν.nonneg x]
      exact (ν.map_sub_le _ _).trans (max_le ((ν.map_add_le _ _).trans (max_le h4 h6)) h9)
    have hcof2 : ν.val (-18 * a * x + 27 * b) ≤ 1 := by
      have h18 : ν.val (-18 * a * x) ≤ 1 := by
        rw [ν.map_mul, ν.map_mul]
        have h18' : ν.val (-18 : F) ≤ 1 := by exact_mod_cast ν.map_intCast_le_one (-18)
        have h1 : ν.val (-18 : F) * ν.val a ≤ 1 := by nlinarith [ν.nonneg (-18 : F), ν.nonneg a]
        nlinarith [ν.nonneg (-18 : F), ν.nonneg a, ν.nonneg x]
      have h27 : ν.val (27 * b) ≤ 1 := by
        rw [ν.map_mul]
        have h27' : ν.val (27 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 27
        nlinarith [ν.nonneg (27 : F), ν.nonneg b]
      exact (ν.map_add_le _ _).trans (max_le h18 h27)
    have hbez : 4 * a ^ 3 + 27 * b ^ 2 =
        (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a) +
        (-18 * a * x + 27 * b) * (x ^ 3 + a * x + b) := by ring
    have h2lt : ν.val ((-18 * a * x + 27 * b) * (x ^ 3 + a * x + b)) < 1 := by
      rw [ν.map_mul]
      calc ν.val (-18 * a * x + 27 * b) * ν.val (x ^ 3 + a * x + b)
          ≤ 1 * ν.val (x ^ 3 + a * x + b) := mul_le_mul_of_nonneg_right hcof2 (ν.nonneg _)
        _ < 1 := by linarith
    have h1ge : 1 ≤ ν.val ((4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a)) := by
      by_contra hlt
      push Not at hlt
      have hΔle : ν.val (4 * a ^ 3 + 27 * b ^ 2) < 1 := by
        rw [hbez]
        exact (ν.map_add_le _ _).trans_lt (max_lt hlt h2lt)
      linarith
    rw [ν.map_mul] at h1ge
    have hge1 : 1 ≤ ν.val (3 * x ^ 2 + a) := by
      nlinarith [ν.nonneg (3 * x ^ 2 + a), ν.nonneg (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x)]
    exact le_antisymm hle1 hge1
  rcases hcond with ⟨hx₁_le, hdx_lt, hdy_lt⟩ | ⟨hx₁_gt, hx₂_eq_norm⟩
  · -- Case A: `ν x₁ ≤ 1`, `ν (x₂ - x₁) < 1`, `ν (y₂ - y₁) < 1`
    have hx₂_le : ν.val x₂ ≤ 1 := by
      have : x₂ = (x₂ - x₁) + x₁ := by ring
      rw [this]
      exact (ν.map_add_le _ _).trans (max_le hdx_lt.le hx₁_le)
    rcases hdiff with ⟨hx21, hy21, hy2ne, hxT⟩ | ⟨hx21, hxT⟩
    · -- Subcase A1: `x₂ = x₁`, `y₂ = -y₁`, `T = 2 Q₂`
      have h2y2_eq : 2 * y₂ = y₂ - y₁ := by rw [hy21]; ring
      have h2y2_lt : ν.val (2 * y₂) < 1 := h2y2_eq ▸ hdy_lt
      have h2y2_ne : 2 * y₂ ≠ 0 := mul_ne_zero h2ne hy2ne
      have h2y2_pos : 0 < ν.val (2 * y₂) := ν.map_pos_of_ne_zero h2y2_ne
      have hy2_lt : ν.val y₂ < 1 := by rw [ν.map_mul, hν2, one_mul] at h2y2_lt; exact h2y2_lt
      have hf2_lt : ν.val (x₂ ^ 3 + a * x₂ + b) < 1 := by
        rw [← heq₂, ν.map_pow]
        nlinarith [ν.nonneg y₂]
      have hnum1 : ν.val (3 * x₂ ^ 2 + a) = 1 := hbez_unit x₂ hx₂_le hf2_lt
      set lam := (3 * x₂ ^ 2 + a) / (2 * y₂)
      have hlam_gt : 1 < ν.val lam := by
        dsimp only [lam]
        rw [ν.map_div h2y2_ne, hnum1, one_lt_div h2y2_pos]
        exact h2y2_lt
      have hlam2_gt : 1 < ν.val (lam ^ 2) := by
        rw [ν.map_pow]; nlinarith
      have h2x2_le : ν.val (2 * x₂) ≤ 1 := by rw [ν.map_mul, hν2, one_mul]; exact hx₂_le
      rw [hxT, ν.map_sub_eq_left (h2x2_le.trans_lt hlam2_gt)]
      exact hlam2_gt
    · -- Subcase A2: `x₂ ≠ x₁`, `x_T = ((y₂ + y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂`
      set lam := (y₂ + y₁) / (x₂ - x₁)
      have hdx_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx21
      have hdx_pos : 0 < ν.val (x₂ - x₁) := ν.map_pos_of_ne_zero hdx_ne
      have hlam_gt : 1 < ν.val lam := by
        by_cases hsum : 1 ≤ ν.val (y₂ + y₁)
        · dsimp only [lam]
          rw [ν.map_div hdx_ne, one_lt_div hdx_pos]
          exact hdx_lt.trans_le hsum
        · push Not at hsum
          have h2y1_lt : ν.val (2 * y₁) < 1 := by
            have : 2 * y₁ = (y₂ + y₁) - (y₂ - y₁) := by ring
            rw [this]
            exact (ν.map_sub_le _ _).trans_lt (max_lt hsum hdy_lt)
          have hy1_lt : ν.val y₁ < 1 := by rw [ν.map_mul, hν2, one_mul] at h2y1_lt; exact h2y1_lt
          have hf1_lt : ν.val (x₁ ^ 3 + a * x₁ + b) < 1 := by
            rw [← heq₁, ν.map_pow]; nlinarith [ν.nonneg y₁]
          have h3x1 : ν.val (3 * x₁ ^ 2 + a) = 1 := hbez_unit x₁ hx₁_le hf1_lt
          have hquad_diff : ν.val ((x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) - (3 * x₁ ^ 2 + a)) < 1 := by
            have : (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) - (3 * x₁ ^ 2 + a) =
                (x₂ - x₁) * (x₂ + 2 * x₁) := by ring
            rw [this, ν.map_mul]
            have hfac : ν.val (x₂ + 2 * x₁) ≤ 1 := by
              refine (ν.map_add_le _ _).trans (max_le hx₂_le ?_)
              rw [ν.map_mul, hν2, one_mul]; exact hx₁_le
            calc ν.val (x₂ - x₁) * ν.val (x₂ + 2 * x₁)
                ≤ ν.val (x₂ - x₁) * 1 := mul_le_mul_of_nonneg_left hfac (ν.nonneg _)
              _ < 1 := by linarith
          have hquad1 : ν.val (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) = 1 := by
            have heq : x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a =
                (3 * x₁ ^ 2 + a) + ((x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) - (3 * x₁ ^ 2 + a)) := by ring
            rw [heq, ν.map_add_eq_left (hquad_diff.trans_eq h3x1.symm), h3x1]
          have hcurve : (y₂ + y₁) * (y₂ - y₁) = (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) := by
            linear_combination heq₂ - heq₁
          have hdy_ne : y₂ - y₁ ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hcurve
            have hq0 : x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a = 0 :=
              (mul_eq_zero.mp hcurve.symm).resolve_left hdx_ne
            rw [hq0, ν.map_zero] at hquad1
            norm_num at hquad1
          have hdy_pos : 0 < ν.val (y₂ - y₁) := ν.map_pos_of_ne_zero hdy_ne
          have hlam_alt : lam = (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + a) / (y₂ - y₁) := by
            dsimp only [lam]
            rw [div_eq_div_iff hdx_ne hdy_ne]
            exact hcurve.trans (mul_comm _ _)
          rw [hlam_alt, ν.map_div hdy_ne, hquad1, one_lt_div hdy_pos]
          exact hdy_lt
      have hlam2_gt : 1 < ν.val (lam ^ 2) := by rw [ν.map_pow]; nlinarith
      have hxsum_le : ν.val (x₁ + x₂) ≤ 1 := (ν.map_add_le _ _).trans (max_le hx₁_le hx₂_le)
      have hxT' : x_T = lam ^ 2 - (x₁ + x₂) := by rw [hxT]; ring
      rw [hxT', ν.map_sub_eq_left (hxsum_le.trans_lt hlam2_gt)]
      exact hlam2_gt
  · -- Case B: `1 < ν x₁`, `ν x₂ = ν x₁`
    set v := ν.val x₁
    have hv1 : 1 < v := hx₁_gt
    have hv0 : 0 < v := by linarith
    have hv1_sq : 1 < v ^ 2 := by nlinarith
    have hv_lt_v3 : v < v ^ 3 := by nlinarith
    have hv2_lt_v4 : v ^ 2 < v ^ 4 := by nlinarith
    have hy1_sq : ν.val y₁ ^ 2 = v ^ 3 := by
      have hlow : ν.val (a * x₁ + b) < ν.val (x₁ ^ 3) := by
        rw [ν.map_pow]
        have h1 : ν.val (a * x₁ + b) ≤ v := by
          refine (ν.map_add_le _ _).trans (max_le ?_ (hνb.trans hv1.le))
          rw [ν.map_mul]; nlinarith [ν.nonneg a]
        exact h1.trans_lt hv_lt_v3
      have heq' : y₁ ^ 2 = x₁ ^ 3 + (a * x₁ + b) := by linear_combination heq₁
      rw [← ν.map_pow, heq', ν.map_add_eq_left hlow, ν.map_pow]
    have hy2_sq : ν.val y₂ ^ 2 = v ^ 3 := by
      have hlow : ν.val (a * x₂ + b) < ν.val (x₂ ^ 3) := by
        rw [ν.map_pow, hx₂_eq_norm]
        have h1 : ν.val (a * x₂ + b) ≤ v := by
          refine (ν.map_add_le _ _).trans (max_le ?_ (hνb.trans hv1.le))
          rw [ν.map_mul, hx₂_eq_norm]; nlinarith [ν.nonneg a]
        exact h1.trans_lt hv_lt_v3
      have heq' : y₂ ^ 2 = x₂ ^ 3 + (a * x₂ + b) := by linear_combination heq₂
      rw [← ν.map_pow, heq', ν.map_add_eq_left hlow, ν.map_pow, hx₂_eq_norm]
    have hy_eq : ν.val y₂ = ν.val y₁ := by
      have : ν.val y₂ ^ 2 = ν.val y₁ ^ 2 := hy2_sq.trans hy1_sq.symm
      nlinarith [ν.nonneg y₁, ν.nonneg y₂]
    have hy2_pos : 0 < ν.val y₂ := by
      have : 0 < ν.val y₂ ^ 2 := by rw [hy2_sq]; exact pow_pos hv0 3
      nlinarith [ν.nonneg y₂]
    rcases hdiff with ⟨hx21, hy21, hy2ne, hxT⟩ | ⟨hx21, hxT⟩
    · -- Subcase B1: `x₂ = x₁`, `y₂ = -y₁`, `T = 2 Q₂`
      have hid : 4 * y₂ ^ 2 * x_T = x₂ ^ 4 + (-2 * a * x₂ ^ 2 - 8 * b * x₂ + a ^ 2) := by
        have h2y2_ne : 2 * y₂ ≠ 0 := mul_ne_zero h2ne hy2ne
        have h4 : 4 * y₂ ^ 2 = (2 * y₂) ^ 2 := by ring
        rw [hxT, h4, mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 h2y2_ne)]
        linear_combination -8 * x₂ * heq₂
      have hlow : ν.val (-2 * a * x₂ ^ 2 - 8 * b * x₂ + a ^ 2) < ν.val (x₂ ^ 4) := by
        rw [ν.map_pow, hx₂_eq_norm]
        have h1 : ν.val (-2 * a * x₂ ^ 2) ≤ v ^ 2 := by
          rw [ν.map_mul, ν.map_mul, ν.map_pow, hx₂_eq_norm]
          have h2' : ν.val (-2 : F) ≤ 1 := by exact_mod_cast ν.map_intCast_le_one (-2)
          have h1' : ν.val (-2 : F) * ν.val a ≤ 1 := by nlinarith [ν.nonneg (-2 : F), ν.nonneg a]
          nlinarith [pow_nonneg hv0.le 2]
        have h2 : ν.val (8 * b * x₂) ≤ v ^ 2 := by
          rw [ν.map_mul, ν.map_mul, hx₂_eq_norm]
          have h8' : ν.val (8 : F) ≤ 1 := by exact_mod_cast ν.map_natCast_le_one 8
          have h1' : ν.val (8 : F) * ν.val b ≤ 1 := by nlinarith [ν.nonneg (8 : F), ν.nonneg b]
          nlinarith
        have h3 : ν.val (a ^ 2) ≤ v ^ 2 := by
          rw [ν.map_pow]
          have ha2 : ν.val a ^ 2 ≤ 1 := pow_le_one₀ (ν.nonneg a) hνa
          nlinarith
        exact ((ν.map_add_le _ _).trans (max_le ((ν.map_sub_le _ _).trans (max_le h1 h2)) h3)).trans_lt hv2_lt_v4
      have hprod_val : ν.val (4 * y₂ ^ 2 * x_T) = v ^ 4 := by
        rw [hid, ν.map_add_eq_left hlow, ν.map_pow, hx₂_eq_norm]
      rw [ν.map_mul, ν.map_mul, hν4, one_mul, ν.map_pow, hy2_sq] at hprod_val
      have hxT_eq : ν.val x_T = v := by nlinarith [pow_pos hv0 3]
      linarith
    · exact smooth_reduction_diff_large_ne ν a b x₁ y₁ x₂ y₂ x_T hν2 hν4 hνa hνb heq₁ heq₂
        hx₁_gt hx₂_eq_norm hy2_sq hy_eq hy2_pos hx21 hxT

/-- Inertia pigeonhole via the spectral norm: if `M / w.adicCompletion L` is finite Galois and
contains a `5`-th root of `u ∈ Lˣ` with `5 ∤ v_w(u)`, then there is a nontrivial `σ ∈ Gal(M / L_w)`
acting trivially on the residue field of `(M, spectralNorm)`. -/
private lemma exists_inertia_elem (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L))
    (M : Type*) [Field M] [Algebra (w.adicCompletion L) M]
    [FiniteDimensional (w.adicCompletion L) M] [IsGalois (w.adicCompletion L) M]
    (u : Lˣ) (α : M)
    (hα5 : α ^ 5 = algebraMap (w.adicCompletion L) M (algebraMap L (w.adicCompletion L) u.1))
    (hndvd : ¬ ((5 : ℤ) ∣ WithZero.log (w.valuation L u.1))) :
    ∃ σ : M ≃ₐ[w.adicCompletion L] M, σ ≠ 1 ∧
      ∀ x : M, spectralNorm (w.adicCompletion L) M x ≤ 1 →
        spectralNorm (w.adicCompletion L) M (σ x - x) < 1 := by
  let : NontriviallyNormedField (w.adicCompletion L) :=
    { (inferInstance : NormedField (w.adicCompletion L)) with
      non_trivial := (Valued.toNontriviallyNormedField (w.adicCompletion L)
        (WithZero (Multiplicative ℤ))).non_trivial }
  have : IsUltrametricDist (w.adicCompletion L) := inferInstance
  have : CompleteSpace (w.adicCompletion L) := inferInstance
  have : Algebra.IsAlgebraic (w.adicCompletion L) M := Algebra.IsAlgebraic.of_finite _ _
  let νM : MulAlgebraNorm (w.adicCompletion L) M := spectralMulAlgNorm (w.adicCompletion L) M
  let K₀ := w.adicCompletion L
  have hν_def : ∀ x : M, νM x = spectralNorm K₀ M x := fun x => spectralMulAlgNorm_def x
  have hν_na : IsNonarchimedean (spectralNorm K₀ M) := isNonarchimedean_spectralNorm
  have hν_ext : ∀ c : K₀, spectralNorm K₀ M (algebraMap K₀ M c) = ‖c‖ := spectralNorm_extends
  have hν_mul : ∀ x y : M, spectralNorm K₀ M (x * y) =
      spectralNorm K₀ M x * spectralNorm K₀ M y := fun x y => by
    rw [← hν_def, ← hν_def, ← hν_def, map_mul]
  have hν_pow : ∀ (x : M) (n : ℕ), spectralNorm K₀ M (x ^ n) = spectralNorm K₀ M x ^ n := fun x n => by
    rw [← hν_def, ← hν_def, map_pow]
  have hν_zero : spectralNorm K₀ M 0 = 0 := spectralNorm_zero
  have hν_one : spectralNorm K₀ M 1 = 1 := spectralNorm_one
  have hν_neg : ∀ x : M, spectralNorm K₀ M (-x) = spectralNorm K₀ M x := fun x =>
    spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic x)
  have hν_smul : ∀ (c : K₀) (x : M), spectralNorm K₀ M (c • x) = ‖c‖ * spectralNorm K₀ M x := by
    intro c x
    rw [Algebra.smul_def, hν_mul, hν_ext]
  let νStr : MulNonarchNorm M :=
    { val := spectralNorm K₀ M
      map_zero := hν_zero
      map_one := hν_one
      nonneg := spectralNorm_nonneg
      map_mul := hν_mul
      map_add_le := hν_na }
  -- Norm values in `K₀` are powers of `q = absNorm w > 1`
  set q : ℝ := (Ideal.absNorm w.asIdeal : ℝ)
  have hq1 : 1 < q := by
    have h1 : (1 : ℕ) < Ideal.absNorm w.asIdeal := HeightOneSpectrum.one_lt_absNorm w
    dsimp only [q]
    exact_mod_cast h1
  have hq0 : 0 < q := by linarith
  have hnorm_K₀ : ∀ c : K₀, c ≠ 0 → ‖c‖ = q ^ (WithZero.log (Valued.v c)) := by
    intro c hc
    have hv_ne : Valued.v c ≠ 0 := by rwa [Valuation.ne_zero_iff]
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero w) hv_ne]
    simp only [NNReal.coe_zpow, NNReal.coe_natCast, q]
    congr 1
    apply WithZero.exp_injective
    rw [WithZero.exp_log hv_ne]
    exact WithZero.coe_unzero hv_ne
  have hα_norm5 : spectralNorm K₀ M α ^ 5 = q ^ (WithZero.log (w.valuation L u.1)) := by
    rw [← hν_pow, hα5, hν_ext]
    have hu0 : algebraMap L K₀ u.1 ≠ 0 :=
      (map_ne_zero_iff (algebraMap L K₀) (algebraMap L K₀).injective).mpr u.ne_zero
    rw [hnorm_K₀ _ hu0, valued_adicCompletion_algebraMap L w u.1]
  have hα_pos : 0 < spectralNorm K₀ M α := by
    have h1 : 0 < spectralNorm K₀ M α ^ 5 := by rw [hα_norm5]; exact zpow_pos hq0 _
    by_contra hle
    push Not at hle
    have h0 : spectralNorm K₀ M α = 0 := le_antisymm hle (spectralNorm_nonneg α)
    rw [h0, zero_pow (by norm_num)] at h1
    linarith
  -- Norm cosets of `α^j` (`j : Fin 5`) are pairwise disjoint
  have hcoset_disj : ∀ (b₁ b₂ : Fin 5) (c₁ c₂ : K₀), c₁ ≠ 0 → c₂ ≠ 0 →
      ‖c₁‖ * spectralNorm K₀ M α ^ b₁.val = ‖c₂‖ * spectralNorm K₀ M α ^ b₂.val → b₁ = b₂ := by
    intro b₁ b₂ c₁ c₂ hc₁ hc₂ heq
    have hpow5 := congrArg (fun r : ℝ => r ^ 5) heq
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b₁.val 5, mul_comm b₂.val 5,
      pow_mul, pow_mul, hα_norm5, hnorm_K₀ c₁ hc₁, hnorm_K₀ c₂ hc₂] at hpow5
    have h1 : q ^ (WithZero.log (Valued.v c₁) * 5 + WithZero.log (w.valuation L u.1) * b₁.val) =
        q ^ (WithZero.log (Valued.v c₂) * 5 + WithZero.log (w.valuation L u.1) * b₂.val) := by
      rw [zpow_add₀ hq0.ne', zpow_add₀ hq0.ne', zpow_mul, zpow_mul, zpow_mul, zpow_mul]
      simpa only [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast] using hpow5
    have hexp := zpow_right_injective₀ hq0 hq1.ne' h1
    have hdvd : (5 : ℤ) ∣ WithZero.log (w.valuation L u.1) * ((b₁.val : ℤ) - (b₂.val : ℤ)) :=
      ⟨WithZero.log (Valued.v c₂) - WithZero.log (Valued.v c₁), by linarith⟩
    have hprime5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases hprime5.dvd_or_dvd hdvd with h5k | h5b
    · exact absurd h5k hndvd
    · obtain ⟨t, ht⟩ := h5b
      have hb1 : (b₁.val : ℤ) < 5 := by exact_mod_cast b₁.isLt
      have hb2 : (b₂.val : ℤ) < 5 := by exact_mod_cast b₂.isLt
      have ht0 : t = 0 := by omega
      apply Fin.ext
      omega
  -- Valuation rings and residue fields of `K₀` and `M`
  let O_K : Subring K₀ :=
    { carrier := {x : K₀ | ‖x‖ ≤ 1}
      mul_mem' := fun hx hy => by
        change ‖_ * _‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
      one_mem' := by change ‖(1 : K₀)‖ ≤ 1; simp
      add_mem' := fun hx hy => by
        change ‖_ + _‖ ≤ 1
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
      zero_mem' := by change ‖(0 : K₀)‖ ≤ 1; simp
      neg_mem' := fun hx => by change ‖-_‖ ≤ 1; rwa [norm_neg] }
  let m_K : Ideal O_K :=
    { carrier := {x : O_K | ‖x.1‖ < 1}
      add_mem' := fun hx hy => by
        change ‖_ + _‖ < 1
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      zero_mem' := by change ‖(0 : K₀)‖ < 1; simp
      smul_mem' := fun c _ hx => by
        change ‖_‖ < 1 at hx
        change ‖c.1 * _‖ < 1
        rw [norm_mul]
        calc ‖c.1‖ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
          _ < 1 := by linarith }
  have hm_K_max : m_K.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => by change ‖(1 : K₀)‖ < 1 at h1; simp at h1, fun J x hle hx hxJ => ?_⟩
    have hx_eq : ‖x.1‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : x.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx_eq; norm_num at hx_eq
    have hxinv_mem : x.1⁻¹ ∈ O_K := by
      change ‖x.1⁻¹‖ ≤ 1; rw [norm_inv, hx_eq, inv_one]
    have h1 : (⟨x.1⁻¹, hxinv_mem⟩ : O_K) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← h1]
    exact J.mul_mem_left _ hxJ
  let O_M : Subring M :=
    { carrier := {x : M | spectralNorm K₀ M x ≤ 1}
      mul_mem' := fun hx hy => by
        change spectralNorm K₀ M (_ * _) ≤ 1
        rw [hν_mul]; exact mul_le_one₀ hx (spectralNorm_nonneg _) hy
      one_mem' := by change spectralNorm K₀ M 1 ≤ 1; rw [hν_one]
      add_mem' := fun hx hy => by
        change spectralNorm K₀ M (_ + _) ≤ 1
        exact (hν_na _ _).trans (max_le hx hy)
      zero_mem' := by change spectralNorm K₀ M 0 ≤ 1; rw [hν_zero]; norm_num
      neg_mem' := fun hx => by change spectralNorm K₀ M (-_) ≤ 1; rwa [hν_neg] }
  let m_M : Ideal O_M :=
    { carrier := {x : O_M | spectralNorm K₀ M x.1 < 1}
      add_mem' := fun hx hy => by
        change spectralNorm K₀ M (_ + _) < 1
        exact (hν_na _ _).trans_lt (max_lt hx hy)
      zero_mem' := by change spectralNorm K₀ M 0 < 1; rw [hν_zero]; norm_num
      smul_mem' := fun c _ hx => by
        change spectralNorm K₀ M _ < 1 at hx
        change spectralNorm K₀ M (c.1 * _) < 1
        rw [hν_mul]
        calc spectralNorm K₀ M c.1 * spectralNorm K₀ M _
            ≤ 1 * spectralNorm K₀ M _ := mul_le_mul_of_nonneg_right c.2 (spectralNorm_nonneg _)
          _ < 1 := by linarith }
  have hm_M_max : m_M.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => by change spectralNorm K₀ M 1 < 1 at h1; rw [hν_one] at h1; linarith,
      fun J x hle hx hxJ => ?_⟩
    have hx_eq : spectralNorm K₀ M x.1 = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : x.1 ≠ 0 := fun h0 => by rw [h0, hν_zero] at hx_eq; norm_num at hx_eq
    have hxinv_mem : x.1⁻¹ ∈ O_M := by
      change spectralNorm K₀ M x.1⁻¹ ≤ 1
      have hmul : spectralNorm K₀ M x.1 * spectralNorm K₀ M x.1⁻¹ = 1 := by
        rw [← hν_mul, mul_inv_cancel₀ hx0, hν_one]
      rw [hx_eq, one_mul] at hmul
      linarith
    have h1 : (⟨x.1⁻¹, hxinv_mem⟩ : O_M) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← h1]
    exact J.mul_mem_left _ hxJ
  let k_K := O_K ⧸ m_K
  let k_M := O_M ⧸ m_M
  let : Field k_K := Ideal.Quotient.field m_K
  let : Field k_M := Ideal.Quotient.field m_M
  let fO : O_K →+* O_M :=
    { toFun := fun c => ⟨algebraMap K₀ M c.1, by change spectralNorm K₀ M _ ≤ 1; rw [hν_ext]; exact c.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  let fk : k_K →+* k_M :=
    Ideal.Quotient.lift m_K ((Ideal.Quotient.mk m_M).comp fO) (fun c hc => by
      change Ideal.Quotient.mk m_M (fO c) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change spectralNorm K₀ M (algebraMap K₀ M c.1) < 1
      rw [hν_ext]; exact hc)
  let : Algebra k_K k_M := fk.toAlgebra
  -- Any `m` `k_K`-linearly independent elements of `k_M` give `5 * m ≤ finrank K₀ M`
  have hli_bound : ∀ (m : ℕ) (v : Fin m → k_M), LinearIndependent k_K v →
      5 * m ≤ Module.finrank K₀ M := by
    intro m v hv
    choose e he using fun i : Fin m => Ideal.Quotient.mk_surjective (I := m_M) (v i)
    let w_fam : Fin m × Fin 5 → M := fun p => (e p.1).1 * α ^ p.2.val
    have hw_li : LinearIndependent K₀ w_fam := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne
      push Not at hne
      obtain ⟨p₀, hp₀⟩ := hne
      let s : Fin 5 → M := fun j => ∑ i : Fin m, g (i, j) • (e i).1
      have hsum0 : ∑ j : Fin 5, s j * α ^ j.val = 0 := by
        have h1 : ∑ j : Fin 5, s j * α ^ j.val = ∑ p : Fin m × Fin 5, g p • w_fam p := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [s, w_fam]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_mul_assoc]
        rw [h1, hg]
      have hs_norm : ∀ j : Fin 5, (∃ i : Fin m, g (i, j) ≠ 0) →
          ∃ c : K₀, c ≠ 0 ∧ spectralNorm K₀ M (s j) = ‖c‖ := by
        intro j ⟨i₁, hi₁⟩
        have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₁, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m => ‖g (i, j)‖) hne_fin
        set c := g (i₀, j)
        have hc0 : c ≠ 0 := by
          intro h0
          have hle : ‖g (i₁, j)‖ ≤ 0 := by
            have := hi₀_max i₁ (Finset.mem_univ i₁)
            rwa [h0, norm_zero] at this
          exact hi₁ (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
        have hd_mem : ∀ i : Fin m, c⁻¹ * g (i, j) ∈ O_K := fun i => by
          change ‖c⁻¹ * g (i, j)‖ ≤ 1
          rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hc0), mul_one]
          exact hi₀_max i (Finset.mem_univ i)
        let d : Fin m → O_K := fun i => ⟨c⁻¹ * g (i, j), hd_mem i⟩
        let tO : O_M := ∑ i : Fin m, fO (d i) * e i
        have htO_val : tO.1 = c⁻¹ • s j := by
          dsimp only [tO, s]
          rw [AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change algebraMap K₀ M (c⁻¹ * g (i, j)) * (e i).1 = c⁻¹ • (g (i, j) • (e i).1)
          rw [smul_smul, Algebra.smul_def]
        have htO_not_m : tO ∉ m_M := by
          intro hm
          have hmk0 : Ideal.Quotient.mk m_M tO = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hm
          have hlin : ∑ i : Fin m, (Ideal.Quotient.mk m_K (d i)) • v i = 0 := by
            rw [← hmk0]
            dsimp only [tO]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, he i]
            rfl
          have hcoeff0 := Fintype.linearIndependent_iff.mp hv (fun i => Ideal.Quotient.mk m_K (d i)) hlin i₀
          have hd0 : d i₀ = 1 := Subtype.ext (inv_mul_cancel₀ hc0)
          rw [hd0, map_one] at hcoeff0
          exact one_ne_zero hcoeff0
        have htO_norm : spectralNorm K₀ M tO.1 = 1 := le_antisymm tO.2 (not_lt.mp htO_not_m)
        refine ⟨c, hc0, ?_⟩
        have hcs : s j = c • tO.1 := by rw [htO_val, smul_inv_smul₀ hc0]
        rw [hcs, hν_smul, htO_norm, mul_one]
      let J : Finset (Fin 5) := Finset.univ.filter (fun j : Fin 5 => ∃ i : Fin m, g (i, j) ≠ 0)
      have hJ_ne : J.Nonempty := ⟨p₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₀.1, hp₀⟩⟩
      obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image J (fun j => spectralNorm K₀ M (s j * α ^ j.val)) hJ_ne
      obtain ⟨c₀, hc₀, hsc₀⟩ := hs_norm j₀ (Finset.mem_filter.mp hj₀).2
      have hj₀_pos : 0 < spectralNorm K₀ M (s j₀ * α ^ j₀.val) := by
        rw [hν_mul, hsc₀, hν_pow]
        exact mul_pos (norm_pos_iff.mpr hc₀) (pow_pos hα_pos _)
      have hstrict : ∀ j ∈ J.erase j₀,
          spectralNorm K₀ M (s j * α ^ j.val) < spectralNorm K₀ M (s j₀ * α ^ j₀.val) := by
        intro j hj
        have hne_j : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hj_in : j ∈ J := (Finset.mem_erase.mp hj).2
        have hle := hj₀_max j hj_in
        refine lt_of_le_of_ne hle fun heq => hne_j ?_
        obtain ⟨c_j, hc_j, hsc_j⟩ := hs_norm j (Finset.mem_filter.mp hj_in).2
        rw [hν_mul, hν_mul, hsc_j, hsc₀, hν_pow, hν_pow] at heq
        exact hcoset_disj j j₀ c_j c₀ hc_j hc₀ heq
      have hsumJ : ∑ j ∈ J, s j * α ^ j.val = 0 := by
        rw [← hsum0]
        refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj_not => ?_
        have hall0 : ∀ i : Fin m, g (i, j) = 0 := by
          intro i
          by_contra hgi
          exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hgi⟩⟩)
        have hs0 : s j = 0 := Finset.sum_eq_zero fun i _ => by rw [hall0 i, zero_smul]
        rw [hs0, zero_mul]
      have hsplit : ∑ j ∈ J, s j * α ^ j.val =
          s j₀ * α ^ j₀.val + ∑ j ∈ J.erase j₀, s j * α ^ j.val :=
        (Finset.add_sum_erase J (fun j => s j * α ^ j.val) hj₀).symm
      have hrest_lt : spectralNorm K₀ M (∑ j ∈ J.erase j₀, s j * α ^ j.val) <
          spectralNorm K₀ M (s j₀ * α ^ j₀.val) :=
        νStr.map_sum_lt (J.erase j₀) (fun j => s j * α ^ j.val) _ hj₀_pos hstrict
      have hdom : spectralNorm K₀ M (∑ j ∈ J, s j * α ^ j.val) =
          spectralNorm K₀ M (s j₀ * α ^ j₀.val) := by
        rw [hsplit]
        exact νStr.map_add_eq_left hrest_lt
      rw [hsumJ, hν_zero] at hdom
      linarith
    have hcard := hw_li.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    omega
  -- Deduce `FiniteDimensional k_K k_M` and `5 * finrank k_K k_M ≤ finrank K₀ M`
  let B := Module.Basis.ofVectorSpace k_K k_M
  let ι := Module.Basis.ofVectorSpaceIndex k_K k_M
  have hι_fin : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let emb := Infinite.natEmbedding ι
    let N := Module.finrank K₀ M + 1
    let v : Fin N → k_M := fun i => B (emb i.val)
    have hv_li : LinearIndependent k_K v :=
      B.linearIndependent.comp (fun i : Fin N => emb i.val) (fun a b h =>
        Fin.ext (emb.injective h))
    have hle := hli_bound N v hv_li
    omega
  let : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional k_K k_M := Module.Finite.of_basis B
  have h5_le : 5 * Module.finrank k_K k_M ≤ Module.finrank K₀ M := by
    rw [Module.finrank_eq_card_basis B]
    let eFin : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    exact hli_bound (Fintype.card ι) (B ∘ eFin) (B.linearIndependent.comp eFin eFin.injective)
  -- Reduction map `Gal(M / K₀) → (k_M →ₐ[k_K] k_M)` and pigeonhole
  let red : (M ≃ₐ[K₀] M) → (k_M →ₐ[k_K] k_M) := fun σ =>
    let σO : O_M →+* O_M :=
      { toFun := fun x => ⟨σ x.1, by
          change spectralNorm K₀ M (σ x.1) ≤ 1
          rw [← spectralNorm_eq_of_equiv σ x.1]; exact x.2⟩
        map_one' := Subtype.ext (map_one σ)
        map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
        map_zero' := Subtype.ext (map_zero σ)
        map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1) }
    let σk : k_M →+* k_M :=
      Ideal.Quotient.lift m_M ((Ideal.Quotient.mk m_M).comp σO) (fun x hx => by
        change Ideal.Quotient.mk m_M (σO x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        change spectralNorm K₀ M (σ x.1) < 1
        rw [← spectralNorm_eq_of_equiv σ x.1]; exact hx)
    { toRingHom := σk
      commutes' := fun c => by
        obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective (I := m_K) c
        change Ideal.Quotient.mk m_M (σO (fO c₀)) = Ideal.Quotient.mk m_M (fO c₀)
        congr 1
        apply Subtype.ext
        exact σ.commutes c₀.1 }
  have hfin_pos : 0 < Module.finrank k_K k_M := Module.finrank_pos
  have hcard_lt : Fintype.card (k_M →ₐ[k_K] k_M) < Fintype.card (M ≃ₐ[K₀] M) := by
    have h1 : Fintype.card (k_M →ₐ[k_K] k_M) ≤ Module.finrank k_K k_M := AlgHom.card_le
    have h2 : Fintype.card (M ≃ₐ[K₀] M) = Module.finrank K₀ M := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    omega
  obtain ⟨σ₁, σ₂, hσ_ne, hred_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt red hcard_lt
  refine ⟨σ₁⁻¹ * σ₂, fun h1 => hσ_ne (eq_of_inv_mul_eq_one h1), fun x hx => ?_⟩
  let xO : O_M := ⟨x, hx⟩
  have hmk_eq : Ideal.Quotient.mk m_M ⟨σ₁ x, by
        change spectralNorm K₀ M (σ₁ x) ≤ 1; rw [← spectralNorm_eq_of_equiv σ₁ x]; exact hx⟩ =
      Ideal.Quotient.mk m_M ⟨σ₂ x, by
        change spectralNorm K₀ M (σ₂ x) ≤ 1; rw [← spectralNorm_eq_of_equiv σ₂ x]; exact hx⟩ :=
    congrArg (fun f : k_M →ₐ[k_K] k_M => f (Ideal.Quotient.mk m_M xO)) hred_eq
  have hdiff_m : (⟨σ₂ x, by
        change spectralNorm K₀ M (σ₂ x) ≤ 1; rw [← spectralNorm_eq_of_equiv σ₂ x]; exact hx⟩ : O_M) -
      ⟨σ₁ x, by
        change spectralNorm K₀ M (σ₁ x) ≤ 1; rw [← spectralNorm_eq_of_equiv σ₁ x]; exact hx⟩ ∈ m_M :=
    Ideal.Quotient.eq.mp hmk_eq.symm
  have h21_lt : spectralNorm K₀ M (σ₂ x - σ₁ x) < 1 := hdiff_m
  have hact : σ₁ ((σ₁⁻¹ * σ₂) x - x) = σ₂ x - σ₁ x := by
    rw [map_sub]
    change (σ₁ * (σ₁⁻¹ * σ₂)) x - σ₁ x = σ₂ x - σ₁ x
    rw [mul_inv_cancel_left]
  rw [spectralNorm_eq_of_equiv σ₁ ((σ₁⁻¹ * σ₂) x - x), hact]
  exact h21_lt

/-- Coordinate relations for `Q₂ - Q₁ = T` (and `Q₂ = Q₁ + T`) on `shortW a b` over `K`. -/
private lemma short_weierstrass_diff_coords (a b x₁ y₁ x₂ y₂ x_T y_T : K)
    (h1 : (shortW a b).Nonsingular x₁ y₁) (h2 : (shortW a b).Nonsingular x₂ y₂)
    (hT : (shortW a b).Nonsingular x_T y_T)
    (hsub : Affine.Point.some (W' := shortW a b) x₂ y₂ h2 -
      Affine.Point.some x₁ y₁ h1 = Affine.Point.some x_T y_T hT) :
    ((x₂ = x₁ ∧ y₂ = -y₁ ∧ y₂ ≠ 0 ∧ x_T = ((3 * x₂ ^ 2 + a) / (2 * y₂)) ^ 2 - 2 * x₂) ∨
     (x₂ ≠ x₁ ∧ x_T = ((y₂ + y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂)) ∧
    ((x_T = x₁ ∧ y_T = y₁ ∧ y₁ ≠ 0 ∧
        x₂ = ((3 * x₁ ^ 2 + a) / (2 * y₁)) ^ 2 - 2 * x₁ ∧
        y₂ = ((3 * x₁ ^ 2 + a) / (2 * y₁)) * (x₁ - x₂) - y₁) ∨
     (x_T ≠ x₁ ∧
        x₂ = ((y₁ - y_T) / (x₁ - x_T)) ^ 2 - x₁ - x_T ∧
        y₂ = ((y₁ - y_T) / (x₁ - x_T)) * (x₁ - x₂) - y₁)) := by
  have heq1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b := (short_weierstrass_eq a b x₁ y₁).mp h1.1
  have heq2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b := (short_weierstrass_eq a b x₂ y₂).mp h2.1
  have heqT : y_T ^ 2 = x_T ^ 3 + a * x_T + b := (short_weierstrass_eq a b x_T y_T).mp hT.1
  constructor
  · by_cases hx21 : x₂ = x₁
    · left
      have hy_sq : y₂ ^ 2 = y₁ ^ 2 := by rw [heq2, hx21, ← heq1]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_eq | hy_neg
      · exfalso
        have hsame : Affine.Point.some (W' := shortW a b) x₂ y₂ h2 =
            Affine.Point.some x₁ y₁ h1 := by congr 1
        rw [hsame, sub_self] at hsub
        change Affine.Point.zero = Affine.Point.some x_T y_T hT at hsub
        cases hsub
      · have hy2_ne : y₂ ≠ 0 := by
          intro hy0
          have hy1_0 : y₁ = 0 := by rw [hy0] at hy_neg; exact neg_eq_zero.mp hy_neg.symm
          have hsame : Affine.Point.some (W' := shortW a b) x₂ y₂ h2 =
              Affine.Point.some x₁ y₁ h1 := by congr 1; rw [hy0, hy1_0]
          rw [hsame, sub_self] at hsub
          change Affine.Point.zero = Affine.Point.some x_T y_T hT at hsub
          cases hsub
        have hneg1 : -(Affine.Point.some (W' := shortW a b) x₁ y₁ h1) =
            Affine.Point.some x₂ y₂ h2 := by
          rw [short_weierstrass_neg]
          congr 1
          · exact hx21.symm
          · exact hy_neg.symm
        obtain ⟨hd, hdeq⟩ := short_weierstrass_double a b x₂ y₂ h2 hy2_ne
        rw [sub_eq_add_neg, hneg1, hdeq] at hsub
        have hxT := (Affine.Point.some.inj hsub).1.symm
        exact ⟨hx21, hy_neg, hy2_ne, hxT⟩
    · right
      have hneg1 := short_weierstrass_neg a b x₁ y₁ h1
      obtain ⟨ha, haeq⟩ := short_weierstrass_add_ne a b x₂ y₂ x₁ (-y₁) h2
        (short_weierstrass_neg_ns a b x₁ y₁ h1) hx21
      rw [sub_eq_add_neg, hneg1, haeq] at hsub
      have hxT := (Affine.Point.some.inj hsub).1.symm
      refine ⟨hx21, ?_⟩
      rw [hxT]
      have hne1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx21)
      have hne2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx21
      field_simp [hne1, hne2]
      ring
  · have hadd : Affine.Point.some (W' := shortW a b) x₁ y₁ h1 +
        Affine.Point.some x_T y_T hT = Affine.Point.some x₂ y₂ h2 := by
      rw [← hsub, add_sub_cancel]
    by_cases hxT1 : x_T = x₁
    · left
      have hy_sq : y_T ^ 2 = y₁ ^ 2 := by rw [heqT, hxT1, ← heq1]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_eq | hy_neg
      · have hy1_ne : y₁ ≠ 0 := by
          intro hy0
          have hT_eq : Affine.Point.some (W' := shortW a b) x_T y_T hT =
              Affine.Point.some x₁ y₁ h1 := by congr 1
          rw [hT_eq, ← two_nsmul,
            (short_weierstrass_two_smul_zero_iff a b x₁ y₁ h1).mpr hy0] at hadd
          change Affine.Point.zero = Affine.Point.some x₂ y₂ h2 at hadd
          cases hadd
        have hT_eq : Affine.Point.some (W' := shortW a b) x_T y_T hT =
            Affine.Point.some x₁ y₁ h1 := by congr 1
        obtain ⟨hd, hdeq⟩ := short_weierstrass_double a b x₁ y₁ h1 hy1_ne
        rw [hT_eq, hdeq] at hadd
        obtain ⟨hx2_eq, hy2_eq⟩ := Affine.Point.some.inj hadd
        exact ⟨hxT1, hy_eq, hy1_ne, hx2_eq.symm, by rw [← hy2_eq, hx2_eq]⟩
      · exfalso
        have hT_neg : Affine.Point.some (W' := shortW a b) x_T y_T hT =
            -(Affine.Point.some x₁ y₁ h1) := by
          rw [short_weierstrass_neg]; congr 1
        rw [hT_neg, add_neg_cancel] at hadd
        change Affine.Point.zero = Affine.Point.some x₂ y₂ h2 at hadd
        cases hadd
    · right
      obtain ⟨ha, haeq⟩ := short_weierstrass_add_ne a b x₁ y₁ x_T y_T h1 hT (Ne.symm hxT1)
      rw [haeq] at hadd
      obtain ⟨hx2_eq, hy2_eq⟩ := Affine.Point.some.inj hadd
      have hsl : (y_T - y₁) / (x_T - x₁) = (y₁ - y_T) / (x₁ - x_T) := by
        have hne1 : x_T - x₁ ≠ 0 := sub_ne_zero.mpr hxT1
        have hne2 : x₁ - x_T ≠ 0 := sub_ne_zero.mpr (Ne.symm hxT1)
        field_simp [hne1, hne2]; ring
      rw [hsl] at hx2_eq hy2_eq
      exact ⟨hxT1, hx2_eq.symm, by rw [← hy2_eq, hx2_eq]⟩

/-- Core contradiction step for `sel5_char_unramified`, parameterized by an opaque
`[Algebra (w.adicCompletion L) Ω]` instance (`Ω = AlgebraicClosure Qv`) to prevent `whnf`
diamonds. -/
private lemma sel5_local_norm_contra (E : RatEllipticCurve)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L))
    (hw2 : w.valuation L (2 : L) = 1)
    (hw3 : w.valuation L (3 : L) = 1)
    (hw5 : w.valuation L (5 : L) = 1)
    (hwΔ : w.valuation L ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : L) = 1)
    (β : Lˣ) (γ : K) (hγ5 : γ ^ 5 = β.1.1)
    (hndvd : ¬ ((5 : ℤ) ∣ WithZero.log (w.valuation L β.1)))
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra (w.adicCompletion L) Ω]
    [Algebra.IsAlgebraic (w.adicCompletion L) Ω]
    (emb : K →+* Ω)
    (hemb_L : ∀ x : L, emb x.1 = algebraMap (w.adicCompletion L) Ω (algebraMap L (w.adicCompletion L) x))
    (x₀ y₀ : K) (heq₀ : y₀ ^ 2 = x₀ ^ 3 + (E.A : K) * x₀ + (E.B : K))
    (hgal_step : ∀ σ : Ω ≃ₐ[w.adicCompletion L] Ω,
      ∃ (T_is_zero : Bool) (x_T y_T : L),
        (T_is_zero = true → σ (emb x₀) = emb x₀ ∧ σ (emb y₀) = emb y₀ ∧ σ (emb γ) = emb γ) ∧
        (T_is_zero = false →
          psi5 (E.A : K) (E.B : K) x_T.1 = 0 ∧
          ((σ (emb x₀) = emb x₀ ∧ σ (emb y₀) = -emb y₀ ∧ σ (emb y₀) ≠ 0 ∧
              emb x_T.1 = ((3 * (σ (emb x₀)) ^ 2 + (E.A : Ω)) / (2 * σ (emb y₀))) ^ 2 - 2 * σ (emb x₀)) ∨
           (σ (emb x₀) ≠ emb x₀ ∧
              emb x_T.1 = ((σ (emb y₀) + emb y₀) / (σ (emb x₀) - emb x₀)) ^ 2 - emb x₀ - σ (emb x₀))) ∧
          ((emb x_T.1 = emb x₀ ∧ emb y_T.1 = emb y₀ ∧ emb y₀ ≠ 0 ∧
              σ (emb x₀) = ((3 * (emb x₀) ^ 2 + (E.A : Ω)) / (2 * emb y₀)) ^ 2 - 2 * emb x₀ ∧
              σ (emb y₀) = ((3 * (emb x₀) ^ 2 + (E.A : Ω)) / (2 * emb y₀)) * (emb x₀ - σ (emb x₀)) - emb y₀) ∨
           (emb x_T.1 ≠ emb x₀ ∧
              σ (emb x₀) = ((emb y₀ - emb y_T.1) / (emb x₀ - emb x_T.1)) ^ 2 - emb x₀ - emb x_T.1 ∧
              σ (emb y₀) = ((emb y₀ - emb y_T.1) / (emb x₀ - emb x_T.1)) * (emb x₀ - σ (emb x₀)) - emb y₀)))) :
    False := by
  let K₀ := w.adicCompletion L
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap ℚ K₀).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₀ Ω).injective
  have hΩ_norm : Normal K₀ Ω := { splits' := fun _ => IsAlgClosed.splits _ }
  have hgalΩ : IsGalois K₀ Ω := ⟨⟩
  let xw : Ω := emb x₀
  let yw : Ω := emb y₀
  let γw : Ω := emb γ
  let M : IntermediateField K₀ Ω := IntermediateField.adjoin K₀ ({xw, yw} : Set Ω)
  have hxM : xw ∈ M := IntermediateField.subset_adjoin K₀ _ (by simp)
  have hyM : yw ∈ M := IntermediateField.subset_adjoin K₀ _ (by simp)
  have hM_fin : FiniteDimensional K₀ M := IntermediateField.finiteDimensional_adjoin fun r _ =>
    (Algebra.IsAlgebraic.isAlgebraic r).isIntegral
  have hL_in_M : ∀ x : L, emb x.1 ∈ M := fun x => by
    rw [hemb_L x]
    exact M.algebraMap_mem (algebraMap L K₀ x)
  have hσ_mem : ∀ σ : Ω ≃ₐ[K₀] Ω, σ xw ∈ M ∧ σ yw ∈ M := by
    intro σ
    obtain ⟨b, x_T, y_T, htrue, hfalse⟩ := hgal_step σ
    cases b with
    | true =>
      obtain ⟨hx, hy, _⟩ := htrue rfl
      exact ⟨hx.symm ▸ hxM, hy.symm ▸ hyM⟩
    | false =>
      obtain ⟨_, _, hadd⟩ := hfalse rfl
      have hAM : (E.A : Ω) ∈ M := M.intCast_mem E.A
      have h2M : (2 : Ω) ∈ M := M.natCast_mem 2
      have h3M : (3 : Ω) ∈ M := M.natCast_mem 3
      rcases hadd with ⟨_, _, _, hsx, hsy⟩ | ⟨_, hsx, hsy⟩
      · have hlam : (3 * xw ^ 2 + (E.A : Ω)) / (2 * yw) ∈ M :=
          M.div_mem (M.add_mem (M.mul_mem h3M (pow_mem hxM 2)) hAM) (M.mul_mem h2M hyM)
        have hx_in : σ xw ∈ M := by
          rw [hsx]
          exact M.sub_mem (pow_mem hlam 2) (M.mul_mem h2M hxM)
        have hy_in : σ yw ∈ M := by
          rw [hsy]
          exact M.sub_mem (M.mul_mem hlam (M.sub_mem hxM hx_in)) hyM
        exact ⟨hx_in, hy_in⟩
      · have hxTM : emb x_T.1 ∈ M := hL_in_M x_T
        have hyTM : emb y_T.1 ∈ M := hL_in_M y_T
        have hlam : (yw - emb y_T.1) / (xw - emb x_T.1) ∈ M :=
          M.div_mem (M.sub_mem hyM hyTM) (M.sub_mem hxM hxTM)
        have hx_in : σ xw ∈ M := by
          rw [hsx]
          exact M.sub_mem (M.sub_mem (pow_mem hlam 2) hxM) hxTM
        have hy_in : σ yw ∈ M := by
          rw [hsy]
          exact M.sub_mem (M.mul_mem hlam (M.sub_mem hxM hx_in)) hyM
        exact ⟨hx_in, hy_in⟩
  have hM_eq_nc : IntermediateField.normalClosure K₀ M Ω = M := by
    refine le_antisymm ?_ (IntermediateField.le_normalClosure M)
    rw [IntermediateField.normalClosure_def'']
    refine iSup_le fun σ => ?_
    rintro _ ⟨a, ha, rfl⟩
    have hle : M ≤ M.comap σ.toAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      rcases hr with rfl | rfl
      · exact (hσ_mem σ).1
      · exact (hσ_mem σ).2
    exact hle ha
  have hM_norm : Normal K₀ M := hM_eq_nc ▸ normalClosure.normal K₀ M Ω
  have hM_gal : IsGalois K₀ M := ⟨⟩
  -- Prove `γw ∈ M` via Galois fixed field
  have hγM : γw ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M]
    intro ⟨σ, hσ⟩
    have hσx : σ xw = xw := hσ ⟨xw, hxM⟩
    have hσy : σ yw = yw := hσ ⟨yw, hyM⟩
    obtain ⟨b, x_T, y_T, htrue, hfalse⟩ := hgal_step σ
    cases b with
    | true => exact (htrue rfl).2.2
    | false =>
      exfalso
      obtain ⟨_, hdiff, _⟩ := hfalse rfl
      rcases hdiff with ⟨_, hyneg, hyne, _⟩ | ⟨hne, _⟩
      · rw [hσy] at hyneg hyne
        have h2y : (2 : Ω) * yw = 0 := by linear_combination hyneg
        exact hyne ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
      · exact hne hσx
  -- Apply `exists_inertia_elem` to `M / K₀` with `α = ⟨γw, hγM⟩`
  let α : M := ⟨γw, hγM⟩
  have hα5 : α ^ 5 = algebraMap K₀ M (algebraMap L K₀ β.1) := by
    apply Subtype.ext
    change γw ^ 5 = algebraMap K₀ Ω (algebraMap L K₀ β.1)
    rw [← map_pow emb, hγ5, hemb_L β.1]
  obtain ⟨σM, hσM_ne, hσM_inert⟩ := exists_inertia_elem L w M β α hα5 hndvd
  -- Lift `σM : M ≃ₐ[K₀] M` to `σ : Ω ≃ₐ[K₀] Ω`
  let σ : Ω ≃ₐ[K₀] Ω :=
    AlgEquiv.ofBijective ((M.val.comp σM.toAlgHom).liftNormal Ω)
      (AlgHom.normal_bijective K₀ Ω Ω _)
  have hσ_on_M : ∀ a : M, σ a.1 = (σM a).1 := fun a =>
    (M.val.comp σM.toAlgHom).liftNormal_commutes Ω a
  obtain ⟨b, x_T, y_T, htrue, hfalse⟩ := hgal_step σ
  cases b with
  | true =>
    obtain ⟨hx_fix, hy_fix, _⟩ := htrue rfl
    apply hσM_ne
    have hmem_fix : ∀ r : Ω, σ r = r → r ∈ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      intro r hr ⟨_, k, rfl⟩
      change (σ ^ k) r = r
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add_one]
        change (σ ^ (n : ℤ)) (σ r) = r
        rw [hr]; exact ih
      | pred n ih =>
        have hinv : σ⁻¹ r = r := by
          apply σ.injective
          change (σ * σ⁻¹) r = σ r
          rw [mul_inv_cancel, hr]; rfl
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
        change (σ ^ (-(n : ℤ))) (σ⁻¹ r) = r
        rw [hinv]; exact ih
    have hle : M ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      rcases hr with rfl | rfl
      · exact hmem_fix xw hx_fix
      · exact hmem_fix yw hy_fix
    ext a
    change (σM a).1 = a.1
    rw [← hσ_on_M a]
    exact hle a.2 ⟨σ, Subgroup.mem_zpowers σ⟩
  | false =>
    obtain ⟨hpsi_K, hdiff_Ω, _⟩ := hfalse rfl
    let : NontriviallyNormedField (w.adicCompletion L) :=
      { (inferInstance : NormedField (w.adicCompletion L)) with
        non_trivial := (Valued.toNontriviallyNormedField (w.adicCompletion L)
          (WithZero (Multiplicative ℤ))).non_trivial }
    have : IsUltrametricDist (w.adicCompletion L) := inferInstance
    have : CompleteSpace (w.adicCompletion L) := inferInstance
    have : Algebra.IsAlgebraic (w.adicCompletion L) M := Algebra.IsAlgebraic.of_finite _ _
    let νM : MulAlgebraNorm (w.adicCompletion L) M := spectralMulAlgNorm (w.adicCompletion L) M
    let ν : MulNonarchNorm M :=
      { val := spectralNorm (w.adicCompletion L) M
        map_zero := spectralNorm_zero
        map_one := spectralNorm_one
        nonneg := spectralNorm_nonneg
        map_mul := fun x y => by
          change νM (x * y) = νM x * νM y
          exact map_mul νM x y
        map_add_le := isNonarchimedean_spectralNorm }
    have hval1_M : ∀ c : L, w.valuation L c = 1 →
        ν.val (algebraMap K₀ M (algebraMap L K₀ c)) = 1 := by
      intro c hc
      change spectralNorm K₀ M (algebraMap K₀ M (algebraMap L K₀ c)) = 1
      rw [spectralNorm_extends, FinitePlace.norm_def, valued_adicCompletion_algebraMap L w c, hc,
        map_one, NNReal.coe_one]
    have hν2 : ν.val (2 : M) = 1 := by
      have h := hval1_M (2 : L) hw2
      simpa only [map_ofNat] using h
    have hν3 : ν.val (3 : M) = 1 := by
      have h := hval1_M (3 : L) hw3
      simpa only [map_ofNat] using h
    have hν5 : ν.val (5 : M) = 1 := by
      have h := hval1_M (5 : L) hw5
      simpa only [map_ofNat] using h
    have hνΔ : ν.val (4 * (E.A : M) ^ 3 + 27 * (E.B : M) ^ 2) = 1 := by
      have h := hval1_M ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : L) hwΔ
      rw [map_intCast, map_intCast] at h
      push_cast at h
      exact h
    have hνA : ν.val (E.A : M) ≤ 1 := ν.map_intCast_le_one E.A
    have hνB : ν.val (E.B : M) ≤ 1 := ν.map_intCast_le_one E.B
    let x₁ : M := ⟨xw, hxM⟩
    let y₁ : M := ⟨yw, hyM⟩
    let x₂ : M := σM x₁
    let y₂ : M := σM y₁
    let xTM : M := ⟨emb x_T.1, hL_in_M x_T⟩
    have hx₂_val : x₂.1 = σ xw := (hσ_on_M x₁).symm
    have hy₂_val : y₂.1 = σ yw := (hσ_on_M y₁).symm
    have heq₁ : y₁ ^ 2 = x₁ ^ 3 + (E.A : M) * x₁ + (E.B : M) := by
      apply Subtype.ext
      change yw ^ 2 = xw ^ 3 + (E.A : Ω) * xw + (E.B : Ω)
      have h := congrArg emb heq₀
      simpa only [map_pow, map_add, map_mul, map_intCast] using h
    have heq₂ : y₂ ^ 2 = x₂ ^ 3 + (E.A : M) * x₂ + (E.B : M) := by
      have h := congrArg σM heq₁
      simpa only [map_pow, map_add, map_mul, map_intCast] using h
    have hpsiM : psi5 (E.A : M) (E.B : M) xTM = 0 := by
      apply Subtype.ext
      change psi5 (E.A : Ω) (E.B : Ω) (emb x_T.1) = 0
      have h := congrArg emb hpsi_K
      simpa only [psi5, psi4t, psi3, map_sub, map_add, map_mul, map_pow, map_ofNat,
        map_intCast, map_zero] using h
    have hdiffM : (x₂ = x₁ ∧ y₂ = -y₁ ∧ y₂ ≠ 0 ∧
          xTM = ((3 * x₂ ^ 2 + (E.A : M)) / (2 * y₂)) ^ 2 - 2 * x₂) ∨
        (x₂ ≠ x₁ ∧ xTM = ((y₂ + y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂) := by
      rcases hdiff_Ω with ⟨hx21, hy21, hy2ne, hxT_eq⟩ | ⟨hx21, hxT_eq⟩
      · left
        refine ⟨Subtype.ext (hx₂_val.trans hx21), Subtype.ext (hy₂_val.trans hy21),
          fun h0 => hy2ne (hy₂_val.symm.trans (congrArg Subtype.val h0)), ?_⟩
        apply Subtype.ext
        change emb x_T.1 = ((3 * x₂.1 ^ 2 + (E.A : Ω)) / (2 * y₂.1)) ^ 2 - 2 * x₂.1
        rw [hx₂_val, hy₂_val]
        exact hxT_eq
      · right
        refine ⟨fun h0 => hx21 (hx₂_val.symm.trans (congrArg Subtype.val h0)), ?_⟩
        apply Subtype.ext
        change emb x_T.1 = ((y₂.1 + y₁.1) / (x₂.1 - x₁.1)) ^ 2 - x₁.1 - x₂.1
        rw [hx₂_val, hy₂_val]
        exact hxT_eq
    have hcond : (ν.val x₁ ≤ 1 ∧ ν.val (x₂ - x₁) < 1 ∧ ν.val (y₂ - y₁) < 1) ∨
        (1 < ν.val x₁ ∧ ν.val x₂ = ν.val x₁) := by
      by_cases hx1_le : ν.val x₁ ≤ 1
      · left
        have hy1_le : ν.val y₁ ≤ 1 := by
          have hsq : ν.val y₁ ^ 2 ≤ 1 := by
            rw [← ν.map_pow, heq₁]
            refine (ν.map_add_le _ _).trans (max_le ?_ hνB)
            refine (ν.map_add_le _ _).trans (max_le (by rw [ν.map_pow]; exact pow_le_one₀ (ν.nonneg _) hx1_le) ?_)
            rw [ν.map_mul]; exact mul_le_one₀ hνA (ν.nonneg _) hx1_le
          nlinarith [ν.nonneg y₁]
        exact ⟨hx1_le, hσM_inert x₁ hx1_le, hσM_inert y₁ hy1_le⟩
      · right
        exact ⟨lt_of_not_ge hx1_le, (spectralNorm_eq_of_equiv σM x₁).symm⟩
    have hgt1 : 1 < ν.val xTM :=
      smooth_reduction_diff_norm_gt_one ν (E.A : M) (E.B : M) x₁ y₁ x₂ y₂ xTM
        hν2 hν3 hνA hνB hνΔ heq₁ heq₂ hdiffM hcond
    have hle1 : ν.val xTM ≤ 1 :=
      lutz_nagell_five ν (E.A : M) (E.B : M) xTM hνA hνB hν5 hpsiM
    linarith

private lemma point_transport_nsmul {W₁ W₂ : Affine K} (hW : W₁ = W₂) (x y : K)
    (h1 : W₁.Nonsingular x y) (h2 : W₂.Nonsingular x y) (m : ℕ)
    (hm : m • Affine.Point.some x y h1 = 0) : m • Affine.Point.some x y h2 = 0 := by
  subst hW; exact hm

private lemma point_transport_sub {W₁ W₂ : Affine K} (hW : W₁ = W₂)
    (x₁ y₁ x₂ y₂ x₃ y₃ : K)
    (h1 : W₁.Nonsingular x₁ y₁) (h2 : W₁.Nonsingular x₂ y₂) (h3 : W₁.Nonsingular x₃ y₃)
    (h1' : W₂.Nonsingular x₁ y₁) (h2' : W₂.Nonsingular x₂ y₂) (h3' : W₂.Nonsingular x₃ y₃)
    (hsub : Affine.Point.some x₂ y₂ h2 - Affine.Point.some x₁ y₁ h1 = Affine.Point.some x₃ y₃ h3) :
    Affine.Point.some x₂ y₂ h2' - Affine.Point.some x₁ y₁ h1' = Affine.Point.some x₃ y₃ h3' := by
  subst hW; exact hsub

/-- Local unramifiedness of a `5`-Selmer Kummer character outside `{2, 3, 5, Δ}`. -/
private lemma sel5_char_unramified (E : RatEllipticCurve)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L] [Normal ℚ L] [NumberField L]
    (ζ : L) (_hζ5 : (ζ : K) ^ 5 = 1) (_hζne : (ζ : K) ≠ 1)
    (hfixW5 : ∀ (P : torsionSub E.toWeierstrass 5) (τ : L.fixingSubgroup),
      E.toWeierstrass.galoisRepresentation.ρ τ.1 P.1 = P.1)
    (χ : torsionSub E.toWeierstrass 5 → ZMod 5) (hχ0 : χ 0 = 0)
    (z : (TopRep.homogeneousCochains (torsionRep E.toWeierstrass 5)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep E.toWeierstrass 5)).d 1 2).hom z = 0)
    (hsel : mkH1 (torsionRep E.toWeierstrass 5) z hz ∈ sel5Of E.toWeierstrass)
    (β : Lˣ) (γ : K) (hγ5 : γ ^ 5 = β.1.1)
    (hγ_act : ∀ τ : L.fixingSubgroup,
      τ.1.toAlgHom γ = ((ζ : K) ^ (χ ((z.1 1) τ.1)).val) * γ)
    (w : HeightOneSpectrum (𝓞 L))
    (hw2 : w.valuation L (2 : L) = 1)
    (hw3 : w.valuation L (3 : L) = 1)
    (hw5 : w.valuation L (5 : L) = 1)
    (hwΔ : w.valuation L ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : L) = 1) :
    (5 : ℤ) ∣ WithZero.log (w.valuation L β.1) := by
  let W := E.toWeierstrass
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  let Qv := v.adicCompletion ℚ
  let Lw := w.adicCompletion L
  let φv : Field.absoluteGaloisGroup Qv →ₜ* Gℚ :=
    Field.absoluteGaloisGroup.map (algebraMap ℚ Qv)
  obtain ⟨Qv_pt, hQv_cob⟩ := sel5_local_coboundary W z hz hsel v
  obtain ⟨ιv, hιv_rat, hιv_eq⟩ := absoluteGaloisGroup_map_lift ℚ Qv (algebraMap ℚ Qv)
  obtain ⟨ψ, hψ_rat, hψ_Qv, hdesc⟩ := exists_adicCompletion_embed L w
  obtain ⟨τ, hτ⟩ := exists_galois_conj_of_embed L w ψ hψ_rat ιv hιv_rat
  let emb : K →+* AlgebraicClosure Qv := ιv.comp τ.toAlgHom.toRingHom
  have hemb_L : ∀ x : L, emb x.1 = ψ (algebraMap L Lw x) := fun x => hτ x
  let Q_K : W.galoisRepresentation.V :=
    W.galoisRepresentation.ρ τ⁻¹ Qv_pt - ((z.1 1) τ⁻¹).1
  -- For any `σ : Gal(AlgCl Qv / Qv)` fixing `ψ(Lw)`, set `g_σ = τ⁻¹ * φv σ * τ ∈ L.fixingSubgroup`
  have hloc_conj : ∀ σ : Field.absoluteGaloisGroup Qv,
      (∀ r : Lw, σ.toAlgHom (ψ r) = ψ r) →
      let g : Gℚ := τ⁻¹ * φv σ * τ
      g ∈ L.fixingSubgroup ∧
      (∀ a : K, σ.toAlgHom (emb a) = emb (g.toAlgHom a)) ∧
      ((z.1 1) g).1 = W.galoisRepresentation.ρ g Q_K - Q_K := by
    intro σ hσ_fix g
    have heq_emb : ∀ a : K, σ.toAlgHom (emb a) = emb (g.toAlgHom a) := by
      intro a
      change σ.toAlgHom (ιv (τ.toAlgHom a)) = ιv (τ.toAlgHom ((τ⁻¹ * φv σ * τ).toAlgHom a))
      rw [← hιv_eq σ (τ.toAlgHom a)]
      congr 1
      change (φv σ * τ).toAlgHom a = (τ * (τ⁻¹ * φv σ * τ)).toAlgHom a
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have hg_fix : g ∈ L.fixingSubgroup := by
      intro x
      change g.toAlgHom x.1 = x.1
      apply emb.injective
      rw [← heq_emb x.1, hemb_L x, hσ_fix (algebraMap L Lw x)]
    have hcob_g : ((z.1 1) g).1 = W.galoisRepresentation.ρ g Q_K - Q_K := by
      have h1 := cocycle1_mul W z hz τ⁻¹ (φv σ * τ)
      have h2 := cocycle1_mul W z hz (φv σ) τ
      have hinv_z : (torsionRep W 5).ρ τ ((z.1 1) τ⁻¹) = -((z.1 1) τ) := by
        have h11 := cocycle1_mul W z hz τ τ⁻¹
        rw [mul_inv_cancel, cocycle1_one W z hz] at h11
        exact eq_neg_of_add_eq_zero_right h11.symm
      have h1' : ((z.1 1) g).1 = ((z.1 1) τ⁻¹).1 +
          W.galoisRepresentation.ρ τ⁻¹ (((z.1 1) (φv σ)).1 +
            W.galoisRepresentation.ρ (φv σ) ((z.1 1) τ).1) := by
        have hmul_g : g = τ⁻¹ * (φv σ * τ) := by dsimp only [g]; rw [mul_assoc]
        rw [hmul_g, h1, h2]
        rfl
      rw [h1', hQv_cob σ, map_add, map_sub]
      have hrho_Q : W.galoisRepresentation.ρ g (W.galoisRepresentation.ρ τ⁻¹ Qv_pt) =
          W.galoisRepresentation.ρ τ⁻¹ (W.galoisRepresentation.ρ (φv σ) Qv_pt) := by
        change W.galoisRepresentation.ρ (τ⁻¹ * φv σ * τ) (W.galoisRepresentation.ρ τ⁻¹ Qv_pt) = _
        rw [map_mul W.galoisRepresentation.ρ, map_mul W.galoisRepresentation.ρ]
        change W.galoisRepresentation.ρ τ⁻¹ (W.galoisRepresentation.ρ (φv σ)
          (W.galoisRepresentation.ρ τ (W.galoisRepresentation.ρ τ⁻¹ Qv_pt))) = _
        have hτinv : W.galoisRepresentation.ρ τ (W.galoisRepresentation.ρ τ⁻¹ Qv_pt) = Qv_pt := by
          change (W.galoisRepresentation.ρ τ * W.galoisRepresentation.ρ τ⁻¹) Qv_pt = Qv_pt
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
        rw [hτinv]
      have hrho_z : W.galoisRepresentation.ρ g ((z.1 1) τ⁻¹).1 =
          -(W.galoisRepresentation.ρ τ⁻¹ (W.galoisRepresentation.ρ (φv σ) ((z.1 1) τ).1)) := by
        have hτz : W.galoisRepresentation.ρ τ ((z.1 1) τ⁻¹).1 = -((z.1 1) τ).1 :=
          congrArg Subtype.val hinv_z
        change W.galoisRepresentation.ρ (τ⁻¹ * φv σ * τ) ((z.1 1) τ⁻¹).1 = _
        rw [map_mul W.galoisRepresentation.ρ, map_mul W.galoisRepresentation.ρ]
        change W.galoisRepresentation.ρ τ⁻¹ (W.galoisRepresentation.ρ (φv σ)
          (W.galoisRepresentation.ρ τ ((z.1 1) τ⁻¹).1)) = _
        rw [hτz, map_neg, map_neg]
      dsimp only [Q_K]
      rw [map_sub, hrho_Q, hrho_z]
      abel
    exact ⟨hg_fix, heq_emb, hcob_g⟩
  -- Coordinates of any 5-torsion point lie in `L`
  have hT_coords_L : ∀ (T : torsionSub W 5) (x y : K) (hns), T.1 = Affine.Point.some x y hns →
      x ∈ L ∧ y ∈ L := by
    intro T x y hns hTeq
    have hgalK : IsGalois ℚ K := isGalois_algClosure ℚ
    constructor
    · rw [← InfiniteGalois.fixedField_fixingSubgroup L]
      intro τL
      have hfix := hfixW5 T τL
      rw [hTeq] at hfix
      change Affine.Point.some (τL.1.toAlgHom x) (τL.1.toAlgHom y) _ = Affine.Point.some x y hns at hfix
      exact (Affine.Point.some.inj hfix).1
    · rw [← InfiniteGalois.fixedField_fixingSubgroup L]
      intro τL
      have hfix := hfixW5 T τL
      rw [hTeq] at hfix
      change Affine.Point.some (τL.1.toAlgHom x) (τL.1.toAlgHom y) _ = Affine.Point.some x y hns at hfix
      exact (Affine.Point.some.inj hfix).2
  -- Case split on `Q_K`
  cases hQK : Q_K with
  | zero =>
    -- Every `σ` fixing `ψ(Lw)` fixes `emb γ`, so `emb γ ∈ ψ(Lw)` and `β` is a 5th power in `Lw`
    obtain ⟨r, hr⟩ := hdesc (emb γ) (fun σ hσ_fix => by
      obtain ⟨hg_fix, heq_emb, hcob_g⟩ := hloc_conj σ hσ_fix
      have hQK0 : Q_K = 0 := hQK
      rw [hQK0, map_zero, sub_self] at hcob_g
      have hz0 : (z.1 1) (τ⁻¹ * φv σ * τ) = 0 := Subtype.ext hcob_g
      have hga := hγ_act ⟨τ⁻¹ * φv σ * τ, hg_fix⟩
      change (τ⁻¹ * φv σ * τ).toAlgHom γ = _ at hga
      rw [heq_emb γ, hga, hz0, hχ0]
      simp)
    have hr5 : r ^ 5 = algebraMap L Lw β.1 := by
      apply ψ.injective
      rw [map_pow, hr, ← map_pow emb, hγ5, hemb_L β.1]
    have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hr5
      exact β.ne_zero ((algebraMap L Lw).injective (hr5.symm.trans (map_zero _).symm))
    have hvr_ne : Valued.v r ≠ 0 := (Valuation.ne_zero_iff _).mpr hr_ne
    refine ⟨WithZero.log (Valued.v r), ?_⟩
    rw [← valued_adicCompletion_algebraMap L w β.1, ← hr5, map_pow]
    have hlog5 : WithZero.log (Valued.v r ^ 5) = 5 * WithZero.log (Valued.v r) := by
      apply WithZero.exp_injective
      rw [WithZero.exp_log (pow_ne_zero 5 hvr_ne)]
      have h5 : (5 : ℤ) * WithZero.log (Valued.v r) = (5 : ℕ) • WithZero.log (Valued.v r) := by simp
      rw [h5, WithZero.exp_nsmul, WithZero.exp_log hvr_ne]
    exact hlog5
  | some x₀ y₀ hns₀ =>
    by_contra hndvd
    have hW_eq : baseChangeK W = shortW (E.A : K) (E.B : K) := toWeierstrass_baseChangeK E
    have hns₀' : (shortW (E.A : K) (E.B : K)).Nonsingular x₀ y₀ := hW_eq ▸ hns₀
    have heq₀ : y₀ ^ 2 = x₀ ^ 3 + (E.A : K) * x₀ + (E.B : K) :=
      (short_weierstrass_eq (E.A : K) (E.B : K) x₀ y₀).mp hns₀'.1
    let instAlgLwΩ : Algebra Lw (AlgebraicClosure Qv) := ψ.toAlgebra
    have halg_LwΩ : @Algebra.IsAlgebraic Lw (AlgebraicClosure Qv) _ _ instAlgLwΩ :=
      ⟨fun x => by
        obtain ⟨p, hp_ne, hp0⟩ := (AlgebraicClosure.isAlgebraic Qv).isAlgebraic x
        refine ⟨p.map (adicCompletionMap L w), ?_, ?_⟩
        · intro h0
          apply hp_ne
          exact Polynomial.map_injective (adicCompletionMap L w) (adicCompletionMap L w).injective
            (h0.trans (Polynomial.map_zero _).symm)
        · change Polynomial.eval₂ ψ x (p.map (adicCompletionMap L w)) = 0
          rw [Polynomial.eval₂_map]
          have hcomp : ψ.comp (adicCompletionMap L w) = algebraMap Qv (AlgebraicClosure Qv) := by
            ext c; exact hψ_Qv c
          rw [hcomp]
          exact hp0⟩
    refine @sel5_local_norm_contra E L _ _ w hw2 hw3 hw5 hwΔ β γ hγ5 hndvd
      (AlgebraicClosure Qv) _ _ instAlgLwΩ halg_LwΩ emb hemb_L x₀ y₀ heq₀ ?_
    intro σ
    -- Restrict `σ : AlgCl Qv ≃ₐ[Lw] AlgCl Qv` to `Gal(AlgCl Qv / Qv)` fixing `ψ(Lw)`
    let σQv : Field.absoluteGaloisGroup Qv :=
      { toRingEquiv := σ.toRingEquiv
        commutes' := fun c => by
          change σ (algebraMap Qv (AlgebraicClosure Qv) c) = algebraMap Qv (AlgebraicClosure Qv) c
          rw [← hψ_Qv c]
          exact σ.commutes (adicCompletionMap L w c) }
    have hσ_fix : ∀ r : Lw, σQv.toAlgHom (ψ r) = ψ r := fun r => σ.commutes r
    obtain ⟨hg_fix, heq_emb, hcob_g⟩ := hloc_conj σQv hσ_fix
    let g := τ⁻¹ * φv σQv * τ
    let T : torsionSub W 5 := (z.1 1) g
    have hσx : σ (emb x₀) = emb (g.toAlgHom x₀) := heq_emb x₀
    have hσy : σ (emb y₀) = emb (g.toAlgHom y₀) := heq_emb y₀
    have hσγ : σ (emb γ) = emb (g.toAlgHom γ) := heq_emb γ
    cases hTeq : T.1 with
    | zero =>
      refine ⟨true, 0, 0, ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩⟩
      have hT0 : T = 0 := Subtype.ext hTeq
      have hQ_fix : W.galoisRepresentation.ρ g Q_K = Q_K := by
        have h1 : W.galoisRepresentation.ρ g Q_K - Q_K = 0 := hcob_g.symm.trans hTeq
        exact sub_eq_zero.mp h1
      rw [hQK] at hQ_fix
      change Affine.Point.some (g.toAlgHom x₀) (g.toAlgHom y₀) _ = Affine.Point.some x₀ y₀ hns₀ at hQ_fix
      obtain ⟨hgx, hgy⟩ := Affine.Point.some.inj hQ_fix
      refine ⟨hσx.trans (congrArg emb hgx), hσy.trans (congrArg emb hgy), ?_⟩
      have hga := hγ_act ⟨g, hg_fix⟩
      change g.toAlgHom γ = ((ζ : K) ^ (χ T).val) * γ at hga
      rw [hσγ, hga, hT0, hχ0]
      simp
    | some xT yT hnsT =>
      obtain ⟨hxT_L, hyT_L⟩ := hT_coords_L T xT yT hnsT hTeq
      refine ⟨false, ⟨xT, hxT_L⟩, ⟨yT, hyT_L⟩, ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩⟩
      have hnsT' : (shortW (E.A : K) (E.B : K)).Nonsingular xT yT := hW_eq ▸ hnsT
      have h5T : (5 : ℕ) • (Affine.Point.some (W' := shortW (E.A : K) (E.B : K)) xT yT hnsT') = 0 := by
        have h5T0 : (5 : ℕ) • T.1 = 0 := T.2
        rw [hTeq] at h5T0
        exact point_transport_nsmul hW_eq xT yT hnsT hnsT' 5 h5T0
      have hpsi_T : psi5 (E.A : K) (E.B : K) xT = 0 :=
        (short_weierstrass_five_props (E.A : K) (E.B : K) xT yT hnsT').1.mp h5T
      have hns_gx : (shortW (E.A : K) (E.B : K)).Nonsingular (g.toAlgHom x₀) (g.toAlgHom y₀) := by
        refine short_weierstrass_nonsingular (E.A : K) (E.B : K) (toWeierstrass_disc_ne_zero E)
          (g.toAlgHom x₀) (g.toAlgHom y₀) ?_
        have h := congrArg g.toAlgHom heq₀
        simpa only [map_pow, map_add, map_mul, map_intCast] using h
      have hsub_short : Affine.Point.some (W' := shortW (E.A : K) (E.B : K))
            (g.toAlgHom x₀) (g.toAlgHom y₀) hns_gx -
          Affine.Point.some x₀ y₀ hns₀' = Affine.Point.some xT yT hnsT' := by
        have h1 : W.galoisRepresentation.ρ g Q_K - Q_K = T.1 := hcob_g.symm
        rw [hQK, hTeq] at h1
        exact point_transport_sub hW_eq x₀ y₀ (g.toAlgHom x₀) (g.toAlgHom y₀) xT yT
          hns₀ _ hnsT hns₀' hns_gx hnsT' h1
      obtain ⟨hdiffK, haddK⟩ := short_weierstrass_diff_coords (E.A : K) (E.B : K)
        x₀ y₀ (g.toAlgHom x₀) (g.toAlgHom y₀) xT yT hns₀' hns_gx hnsT' hsub_short
      refine ⟨hpsi_T, ?_, ?_⟩
      · rcases hdiffK with ⟨hx21, hy21, hy2ne, hxT_eq⟩ | ⟨hx21, hxT_eq⟩
        · left
          refine ⟨hσx.trans (congrArg emb hx21),
            hσy.trans ((congrArg emb hy21).trans (map_neg emb y₀)),
            fun h0 => hy2ne (emb.injective ((hσy.symm.trans h0).trans (map_zero emb).symm)), ?_⟩
          rw [hσx, hσy]
          have h := congrArg emb hxT_eq
          simpa only [map_sub, map_pow, map_div₀, map_add, map_mul, map_ofNat, map_intCast] using h
        · right
          refine ⟨fun h0 => hx21 (emb.injective (hσx.symm.trans h0)), ?_⟩
          rw [hσx, hσy]
          have h := congrArg emb hxT_eq
          simpa only [map_sub, map_pow, map_div₀, map_add] using h
      · rcases haddK with ⟨hxT1, hyT1, hy1ne, hx2_eq, hy2_eq⟩ | ⟨hxT1, hx2_eq, hy2_eq⟩
        · left
          refine ⟨congrArg emb hxT1, congrArg emb hyT1,
            fun h0 => hy1ne (emb.injective (h0.trans (map_zero emb).symm)), ?_, ?_⟩
          · rw [hσx]
            have h := congrArg emb hx2_eq
            simpa only [map_sub, map_pow, map_div₀, map_add, map_mul, map_ofNat, map_intCast] using h
          · rw [hσx, hσy]
            have h := congrArg emb hy2_eq
            simpa only [map_sub, map_div₀, map_add, map_mul, map_pow, map_ofNat, map_intCast] using h
        · right
          refine ⟨fun h0 => hxT1 (emb.injective h0), ?_, ?_⟩
          · rw [hσx]
            have h := congrArg emb hx2_eq
            simpa only [map_sub, map_pow, map_div₀] using h
          · rw [hσx, hσy]
            have h := congrArg emb hy2_eq
            simpa only [map_sub, map_div₀, map_mul] using h

end LocalUnramified5

/- ### Part 7: Finiteness of `Sel_5(E)` -/

section Sel5Finite

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

/-- For any finite normal intermediate field `L` of `AlgebraicClosure ℚ / ℚ`, the quotient
`Gal(AlgebraicClosure ℚ / ℚ) ⧸ L.fixingSubgroup` is finite. -/
private lemma finite_quot_fixingSubgroup_general
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [Normal ℚ L] :
    Finite (Gal(AlgebraicClosure ℚ / ℚ) ⧸ L.fixingSubgroup) := by
  let ψQ : Gal(AlgebraicClosure ℚ / ℚ) ⧸ L.fixingSubgroup → (L ≃ₐ[ℚ] L) := fun q =>
    Quotient.liftOn' q (fun g : Gℚ => g.restrictNormal L) (fun g₁ g₂ hrel => by
      have hmem : g₁⁻¹ * g₂ ∈ L.fixingSubgroup := QuotientGroup.leftRel_apply.mp hrel
      ext x
      change (algebraMap L K) ((g₁.restrictNormal L) x) = (algebraMap L K) ((g₂.restrictNormal L) x)
      rw [AlgEquiv.restrictNormal_commutes g₁ L x, AlgEquiv.restrictNormal_commutes g₂ L x]
      have h1 : (g₁⁻¹ * g₂).toAlgHom x.1 = x.1 := hmem x
      have h2 := congrArg g₁.toAlgHom h1
      have h3 : g₁.toAlgHom ((g₁⁻¹ * g₂).toAlgHom x.1) = g₂.toAlgHom x.1 := by
        change (g₁ * (g₁⁻¹ * g₂)).toAlgHom x.1 = g₂.toAlgHom x.1
        rw [mul_inv_cancel_left]
      exact h2.symm.trans h3)
  refine Finite.of_injective ψQ ?_
  intro q₁ q₂ hq
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  rw [QuotientGroup.eq]
  intro x
  change (g₁⁻¹ * g₂).toAlgHom x.1 = x.1
  have h1 : (algebraMap L K) ((g₁.restrictNormal L) x) = (algebraMap L K) ((g₂.restrictNormal L) x) :=
    congrArg (fun f : L ≃ₐ[ℚ] L => (f x).1) hq
  rw [AlgEquiv.restrictNormal_commutes g₁ L x, AlgEquiv.restrictNormal_commutes g₂ L x] at h1
  apply g₁.toAlgHom.injective
  change (g₁ * (g₁⁻¹ * g₂)).toAlgHom x.1 = g₁.toAlgHom x.1
  rw [mul_inv_cancel_left]
  exact h1.symm

/-- Every `5`-th root of unity in `K` lies in `L` once a primitive `5`-th root `ζ` lies in `L`. -/
private lemma fifth_root_unity_mem (L : IntermediateField ℚ K)
    (ζ : L) (hζ5 : (ζ : K) ^ 5 = 1) (hζne : (ζ : K) ≠ 1)
    {r : K} (hr5 : r ^ 5 = 1) : r ∈ L := by
  have hs : 1 + ζ.1 + ζ.1 ^ 2 + ζ.1 ^ 3 + ζ.1 ^ 4 = 0 := by
    have hmul : (ζ.1 - 1) * (1 + ζ.1 + ζ.1 ^ 2 + ζ.1 ^ 3 + ζ.1 ^ 4) = 0 := by
      linear_combination hζ5
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζne)
  have hprod : (r - 1) * (r - ζ.1) * (r - ζ.1 ^ 2) * (r - ζ.1 ^ 3) * (r - ζ.1 ^ 4) = 0 := by
    linear_combination hr5 +
      (-r ^ 4 + 2 * r ^ 3 - 2 * ζ.1 ^ 2 * r ^ 2 + ζ.1 ^ 6 * r) * hs +
      ((2 + ζ.1 + ζ.1 ^ 2) * r ^ 3 - ζ.1 ^ 2 * (2 + ζ.1 + ζ.1 ^ 2) * r ^ 2 - (ζ.1 ^ 5 + 1)) * hζ5
  rcases mul_eq_zero.mp hprod with h1234 | h4
  · rcases mul_eq_zero.mp h1234 with h123 | h3
    · rcases mul_eq_zero.mp h123 with h12 | h2
      · rcases mul_eq_zero.mp h12 with h0 | h1
        · rw [sub_eq_zero.mp h0]; exact L.one_mem
        · rw [sub_eq_zero.mp h1]; exact ζ.2
      · rw [sub_eq_zero.mp h2]; exact pow_mem ζ.2 2
    · rw [sub_eq_zero.mp h3]; exact pow_mem ζ.2 3
  · rw [sub_eq_zero.mp h4]; exact pow_mem ζ.2 4

/-- Distinct powers `ζ^a = ζ^b` (`a, b : ZMod 5`) force `a = b`. -/
private lemma zmod5_eq_of_zeta_pow_eq {ζ : K} (hζ5 : ζ ^ 5 = 1) (hζne : ζ ≠ 1)
    {a b : ZMod 5} (h : ζ ^ a.val = ζ ^ b.val) : a = b := by
  have hpow_ne : ∀ k : ℕ, 1 ≤ k → k < 5 → ζ ^ k ≠ 1 := by
    intro k hk1 hk5 hk
    interval_cases k
    · exact hζne (by simpa using hk)
    · apply hζne
      have h4 : ζ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hk, one_pow]
      have h54 : ζ ^ 5 = ζ ^ 4 * ζ := by ring
      rw [hζ5, h4, one_mul] at h54; exact h54.symm
    · apply hζne
      have h2 : ζ ^ 2 = 1 := by
        have h53 : ζ ^ 5 = ζ ^ 3 * ζ ^ 2 := by ring
        rw [hζ5, hk, one_mul] at h53; exact h53.symm
      have h4 : ζ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, one_pow]
      have h54 : ζ ^ 5 = ζ ^ 4 * ζ := by ring
      rw [hζ5, h4, one_mul] at h54; exact h54.symm
    · apply hζne
      have h54 : ζ ^ 5 = ζ ^ 4 * ζ := by ring
      rw [hζ5, hk, one_mul] at h54; exact h54.symm
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hζ5; norm_num at hζ5
  have hval : a.val = b.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : ζ ^ (b.val - a.val) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero a.val hζ0)
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, h]
      exact hpow_ne (b.val - a.val) (by omega) (by have := b.val_lt; omega) hd
    · have hd : ζ ^ (a.val - b.val) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero b.val hζ0)
        rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, h.symm]
      exact hpow_ne (a.val - b.val) (by omega) (by have := a.val_lt; omega) hd
  exact (ZMod.val_injective 5) hval

/-- Finite separating family of additive `ZMod 5`-characters on `E[5]`. -/
private lemma five_torsion_characters (E : RatEllipticCurve) :
    ∃ (ι : Type) (_ : Finite ι) (χ : ι → (torsionSub E.toWeierstrass 5 →+ ZMod 5)),
      ∀ T : torsionSub E.toWeierstrass 5, (∀ i : ι, χ i T = 0) → T = 0 := by
  let W := E.toWeierstrass
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5T : ∀ T : torsionSub W 5, (5 : ℕ) • T = 0 := fun T => Subtype.ext T.2
  have hmod_smul : ∀ (n : ℕ) (T : torsionSub W 5), (n % 5) • T = n • T := by
    intro n T
    have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_comm 5 (n / 5), mul_nsmul', h5T T, nsmul_zero, zero_add]
  let instMod : Module (ZMod 5) (torsionSub W 5) :=
    { smul := fun a T => a.val • T
      one_smul := fun T => by
        change (1 : ZMod 5).val • T = T
        have h1 : (1 : ZMod 5).val = 1 := rfl
        rw [h1, one_nsmul]
      mul_smul := fun a b T => by
        change (a * b).val • T = a.val • (b.val • T)
        rw [ZMod.val_mul, hmod_smul, mul_comm, mul_nsmul]
      smul_zero := fun a => nsmul_zero a.val
      smul_add := fun a T₁ T₂ => nsmul_add T₁ T₂ a.val
      add_smul := fun a b T => by
        change (a + b).val • T = a.val • T + b.val • T
        rw [ZMod.val_add, hmod_smul, add_nsmul]
      zero_smul := fun T => by change (0 : ZMod 5).val • T = 0; simp }
  let B := @Module.Basis.ofVectorSpace (ZMod 5) (torsionSub W 5) _ _ instMod
  let ι := @Module.Basis.ofVectorSpaceIndex (ZMod 5) (torsionSub W 5) _ _ instMod
  have hfin_ι : Finite ι := @Finite.of_injective _ _ (finite_five_torsion E) B B.injective
  refine ⟨ι, hfin_ι, fun i => (B.coord i).toAddMonoidHom, fun T hT => ?_⟩
  apply B.repr.injective
  rw [map_zero]
  ext i
  exact hT i

/-- Witness data attached to a `5`-Selmer class `c ∈ Sel_5(E)` via Hilbert 90 and local
unramifiedness outside `S`. -/
private structure Sel5Witness (W : Affine ℚ)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L] [NumberField L]
    (ζ : L) (S : Finset (HeightOneSpectrum (𝓞 L)))
    {ι : Type} (χ : ι → (torsionSub W 5 →+ ZMod 5)) (c : sel5Of W) where
  z : (TopRep.homogeneousCochains (torsionRep W 5)).X 1
  hz : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom z = 0
  β : ι → Lˣ
  γ : ι → K
  hmk : mkH1 (torsionRep W 5) z hz = c.1
  hγ5 : ∀ i : ι, (γ i) ^ 5 = (β i).1.1
  hγ_act : ∀ (i : ι) (τ : L.fixingSubgroup),
    τ.1.toAlgHom (γ i) = ((ζ : K) ^ (χ i ((z.1 1) τ.1)).val) * γ i
  hβ_unr : ∀ (i : ι) (w : HeightOneSpectrum (𝓞 L)),
    w ∉ S → (5 : ℤ) ∣ WithZero.log (w.valuation L (β i).1)

/-- Finiteness of the `5`-Selmer group `Sel_5(E)` for every rational elliptic curve `E`. -/
private lemma finite_sel5Of (E : RatEllipticCurve) :
    Finite (sel5Of E.toWeierstrass) := by
  let W := E.toWeierstrass
  obtain ⟨L, hL_fin, hL_norm, ζ, hζ5, hζne, hfixW5⟩ := exists_five_torsion_field E
  have : NumberField L := ⟨⟩
  obtain ⟨ι, hfin_ι, χ, hχ_inj⟩ := five_torsion_characters E
  -- Finite bad-place set `S` covering `{2, 3, 5, 4A³ + 27B²}`
  have hfin_ne : ∀ y : L, y ≠ 0 → {w : HeightOneSpectrum (𝓞 L) | w.valuation L y ≠ 1}.Finite := by
    intro y hy
    have h1 : {w : HeightOneSpectrum (𝓞 L) |
        FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ y) ≠ 0}.Finite :=
      Filter.eventually_cofinite.mp
        (FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton (𝓞 L)⁰ y))
    refine h1.subset ?_
    intro w hw
    simp only [Set.mem_ofPred_eq, ne_eq] at hw ⊢
    intro hc0
    apply hw
    have hlog := log_valuation_eq_neg_count w (Units.mk0 y hy)
    simp only [Units.val_mk0] at hlog
    rw [hc0, neg_zero] at hlog
    have hne0 : w.valuation L y ≠ 0 := (w.valuation L).ne_zero_iff.mpr hy
    rw [← WithZero.exp_log hne0, hlog, WithZero.exp_zero]
  have hΔL : ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : L) ≠ 0 := by
    exact_mod_cast E.Δ_ne_zero
  have hS_fin : {w : HeightOneSpectrum (𝓞 L) |
      w.valuation L (2 : L) ≠ 1 ∨ w.valuation L (3 : L) ≠ 1 ∨
      w.valuation L (5 : L) ≠ 1 ∨
      w.valuation L ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : L) ≠ 1}.Finite :=
    (hfin_ne (2 : L) (by norm_num)).union
      ((hfin_ne (3 : L) (by norm_num)).union
        ((hfin_ne (5 : L) (by norm_num)).union (hfin_ne _ hΔL)))
  let S : Finset (HeightOneSpectrum (𝓞 L)) := hS_fin.toFinset
  let HS := {q : Lˣ ⧸ pow5Subgroup L //
    ∃ x : Lˣ, QuotientGroup.mk (s := pow5Subgroup L) x = q ∧
      ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S → (5 : ℤ) ∣ WithZero.log (w.valuation L x.1)}
  have hHS_fin : Finite HS := finite_selmer_units5 L S
  have hU_fix_W5 : ∀ (τ : L.fixingSubgroup) (T : torsionSub W 5),
      (torsionRep W 5).ρ τ.1 T = T := fun τ T => Subtype.ext (hfixW5 T τ)
  have hwit_nonempty : ∀ c : sel5Of W, Nonempty (Sel5Witness W L ζ S χ c) := by
    intro c
    obtain ⟨z, hz, hzc⟩ := exists_mkH1 (torsionRep W 5) c.1
    have hsel_z : mkH1 (torsionRep W 5) z hz ∈ sel5Of W := by rw [hzc]; exact c.2
    have hfor_i : ∀ i : ι, ∃ (β : Lˣ) (γ : K), γ ^ 5 = β.1.1 ∧
        (∀ τ : L.fixingSubgroup, τ.1.toAlgHom γ = ((ζ : K) ^ (χ i ((z.1 1) τ.1)).val) * γ) ∧
        (∀ w : HeightOneSpectrum (𝓞 L), w ∉ S → (5 : ℤ) ∣ WithZero.log (w.valuation L β.1)) := by
      intro i
      let φ : L.fixingSubgroup →* Multiplicative (ZMod 5) :=
        { toFun := fun τ => Multiplicative.ofAdd (χ i ((z.1 1) τ.1))
          map_one' := by
            change Multiplicative.ofAdd (χ i ((z.1 1) 1)) = 1
            rw [cocycle1_one W z hz, map_zero]; rfl
          map_mul' := fun τ₁ τ₂ => by
            change Multiplicative.ofAdd (χ i ((z.1 1) (τ₁.1 * τ₂.1))) = _
            have h1 : (z.1 1) (τ₁.1 * τ₂.1) = (z.1 1) τ₁.1 + (z.1 1) τ₂.1 := by
              have hm := cocycle1_mul W z hz τ₁.1 τ₂.1
              rw [hU_fix_W5 τ₁] at hm
              exact hm
            rw [h1, map_add]; rfl }
      have hφ_cont : Continuous φ := by
        let : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
        exact (continuous_of_discreteTopology (f := fun T : torsionSub W 5 =>
            Multiplicative.ofAdd (χ i T))).comp
          (((z.1 1).continuous).comp continuous_subtype_val)
      obtain ⟨β, γ, hγ5, hγ_act⟩ := hilbert90_char5 L ζ hζ5 hζne φ hφ_cont
      have hγ_act' : ∀ τ : L.fixingSubgroup,
          τ.1.toAlgHom γ = ((ζ : K) ^ (χ i ((z.1 1) τ.1)).val) * γ := hγ_act
      have hβ_unr : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S →
          (5 : ℤ) ∣ WithZero.log (w.valuation L β.1) := by
        intro w hw
        have hnot : ¬(w.valuation L (2 : L) ≠ 1 ∨ w.valuation L (3 : L) ≠ 1 ∨
            w.valuation L (5 : L) ≠ 1 ∨
            w.valuation L ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : L) ≠ 1) := by
          simpa [S] using hw
        push Not at hnot
        exact sel5_char_unramified E L ζ hζ5 hζne hfixW5 (χ i) (map_zero (χ i))
          z hz hsel_z β γ hγ5 hγ_act' w hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
      exact ⟨β, γ, hγ5, hγ_act', hβ_unr⟩
    choose β γ hγ5 hγ_act hβ_unr using hfor_i
    exact ⟨⟨z, hz, β, γ, hzc, hγ5, hγ_act, hβ_unr⟩⟩
  let wit : ∀ c : sel5Of W, Sel5Witness W L ζ S χ c := fun c => Classical.choice (hwit_nonempty c)
  let Φ : sel5Of W → (ι → HS) := fun c i =>
    ⟨QuotientGroup.mk (s := pow5Subgroup L) ((wit c).β i),
      ⟨(wit c).β i, rfl, (wit c).hβ_unr i⟩⟩
  have hQ_fin : Finite (Gal(AlgebraicClosure ℚ / ℚ) ⧸ L.fixingSubgroup) :=
    finite_quot_fixingSubgroup_general L
  have hW5_fin : Finite (torsionSub W 5) := finite_five_torsion E
  have hfib_Φ : ∀ p : ι → HS, (Φ ⁻¹' {p}).Finite := by
    intro p
    by_cases hne : (Φ ⁻¹' {p}).Nonempty
    · obtain ⟨c₀, hc₀⟩ := hne
      let w₀ := wit c₀
      have hvanish : ∀ c : sel5Of W, c ∈ Φ ⁻¹' {p} →
          ∀ τ : L.fixingSubgroup, (((wit c).z - w₀.z).1 1) τ.1 = 0 := by
        intro c hc τ
        let wc := wit c
        have hΦeq : Φ c = Φ c₀ := by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hc hc₀
          rw [hc, hc₀]
        apply hχ_inj
        intro i
        have hqi : QuotientGroup.mk (s := pow5Subgroup L) (wc.β i) =
            QuotientGroup.mk (s := pow5Subgroup L) (w₀.β i) :=
          congrArg (fun f : ι → HS => (f i).1) hΦeq
        rw [QuotientGroup.eq] at hqi
        obtain ⟨s, hs⟩ := hqi
        have hγa_ne : wc.γ i ≠ 0 := fun h0 =>
          (wc.β i).ne_zero (Subtype.ext (by rw [← wc.hγ5 i, h0]; simp))
        have hγb_ne : w₀.γ i ≠ 0 := fun h0 =>
          (w₀.β i).ne_zero (Subtype.ext (by rw [← w₀.hγ5 i, h0]; simp))
        have hs_ne : s.1.1 ≠ 0 := fun h0 => s.ne_zero (Subtype.ext h0)
        have hs_eq : (w₀.β i).1.1 = (wc.β i).1.1 * s.1.1 ^ 5 := by
          have h1 : wc.β i * s ^ 5 = w₀.β i := by
            have h2 : (wc.β i)⁻¹ * w₀.β i = s ^ 5 := hs.symm
            rw [← h2, mul_inv_cancel_left]
          exact (congrArg (fun u : Lˣ => u.1.1) h1).symm
        let r : K := w₀.γ i / (wc.γ i * s.1.1)
        have hr5 : r ^ 5 = 1 := by
          dsimp only [r]
          rw [div_pow, mul_pow, wc.hγ5 i, w₀.hγ5 i, hs_eq,
            div_self (mul_ne_zero (by rw [← wc.hγ5 i]; exact pow_ne_zero 5 hγa_ne)
              (pow_ne_zero 5 hs_ne))]
        have hrL : r ∈ L := fifth_root_unity_mem L ζ hζ5 hζne hr5
        have hτr : τ.1.toAlgHom r = r := τ.2 ⟨r, hrL⟩
        have hτs : τ.1.toAlgHom s.1.1 = s.1.1 := τ.2 s.1
        have hγ_rel : w₀.γ i = r * (wc.γ i * s.1.1) := by
          dsimp only [r]; exact (div_mul_cancel₀ _ (mul_ne_zero hγa_ne hs_ne)).symm
        have hact_eq : ((ζ : K) ^ (χ i ((w₀.z.1 1) τ.1)).val) * w₀.γ i =
            ((ζ : K) ^ (χ i ((wc.z.1 1) τ.1)).val) * w₀.γ i := by
          rw [← w₀.hγ_act i τ]
          conv_lhs => rw [hγ_rel]
          rw [map_mul, map_mul, hτr, hτs, wc.hγ_act i τ]
          rw [hγ_rel]
          ring
        have hpow_eq : (ζ : K) ^ (χ i ((w₀.z.1 1) τ.1)).val =
            (ζ : K) ^ (χ i ((wc.z.1 1) τ.1)).val :=
          mul_right_cancel₀ hγb_ne hact_eq
        have hχ_eq : χ i ((wc.z.1 1) τ.1) = χ i ((w₀.z.1 1) τ.1) :=
          (zmod5_eq_of_zeta_pow_eq hζ5 hζne hpow_eq).symm
        change χ i ((wc.z.1 1) τ.1 - (w₀.z.1 1) τ.1) = 0
        rw [map_sub, hχ_eq, sub_self]
      let ψF : (Φ ⁻¹' {p} : Set (sel5Of W)) →
          (Gal(AlgebraicClosure ℚ / ℚ) ⧸ L.fixingSubgroup → torsionSub W 5) :=
        fun ⟨c, _⟩ q => (((wit c).z - w₀.z).1 1) (Quotient.out q)
      have hψF_inj : Function.Injective ψF := by
        rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
        apply Subtype.ext; apply Subtype.ext
        let w₁ := wit c₁
        let w₂ := wit c₂
        have hz_eq : w₁.z = w₂.z := by
          have h1g : ∀ g : Gal(AlgebraicClosure ℚ / ℚ),
              ((w₁.z - w₀.z).1 1) g = ((w₂.z - w₀.z).1 1) g := by
            intro g
            let q : Gal(AlgebraicClosure ℚ / ℚ) ⧸ L.fixingSubgroup := QuotientGroup.mk g
            have hrel : (Quotient.out q)⁻¹ * g ∈ L.fixingSubgroup :=
              QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q))
            let τ : L.fixingSubgroup := ⟨(Quotient.out q)⁻¹ * g, hrel⟩
            have hmul_g : g = Quotient.out q * τ.1 := by simp [τ]
            have hdz₁ : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom (w₁.z - w₀.z) = 0 := by
              rw [map_sub, w₁.hz, w₀.hz, sub_self]
            have hdz₂ : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom (w₂.z - w₀.z) = 0 := by
              rw [map_sub, w₂.hz, w₀.hz, sub_self]
            have hm₁ := cocycle1_mul W (w₁.z - w₀.z) hdz₁ (Quotient.out q) τ.1
            have hm₂ := cocycle1_mul W (w₂.z - w₀.z) hdz₂ (Quotient.out q) τ.1
            rw [hvanish c₁ hc₁ τ, map_zero, add_zero] at hm₁
            rw [hvanish c₂ hc₂ τ, map_zero, add_zero] at hm₂
            rw [hmul_g]
            exact hm₁.trans ((congrFun heq q).trans hm₂.symm)
          apply Subtype.ext; ext g₀ g₁
          have hinv1 := DFunLike.ext_iff.mp
            (DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp w₁.z.2 g₀) g₀) g₁
          have hinv2 := DFunLike.ext_iff.mp
            (DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp w₂.z.2 g₀) g₀) g₁
          have hz1_g : (w₁.z.1 g₀) g₁ = (torsionRep W 5).ρ g₀ ((w₁.z.1 1) (g₀⁻¹ * g₁)) := by
            have h1 : (w₁.z.1 g₀) g₁ = (torsionRep W 5).ρ g₀ ((w₁.z.1 (g₀⁻¹ * g₀)) (g₀⁻¹ * g₁)) :=
              hinv1.symm
            simpa only [inv_mul_cancel] using h1
          have hz2_g : (w₂.z.1 g₀) g₁ = (torsionRep W 5).ρ g₀ ((w₂.z.1 1) (g₀⁻¹ * g₁)) := by
            have h1 : (w₂.z.1 g₀) g₁ = (torsionRep W 5).ρ g₀ ((w₂.z.1 (g₀⁻¹ * g₀)) (g₀⁻¹ * g₁)) :=
              hinv2.symm
            simpa only [inv_mul_cancel] using h1
          have hsame1 : (w₁.z.1 1) (g₀⁻¹ * g₁) = (w₂.z.1 1) (g₀⁻¹ * g₁) := by
            have hdiff := h1g (g₀⁻¹ * g₁)
            change (w₁.z.1 1) (g₀⁻¹ * g₁) - (w₀.z.1 1) (g₀⁻¹ * g₁) =
              (w₂.z.1 1) (g₀⁻¹ * g₁) - (w₀.z.1 1) (g₀⁻¹ * g₁) at hdiff
            exact sub_left_inj.mp hdiff
          rw [hz1_g, hz2_g, hsame1]
        rw [← w₁.hmk, ← w₂.hmk]
        have : ∀ (a b : (TopRep.homogeneousCochains (torsionRep W 5)).X 1)
            (ha : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom a = 0)
            (hb : ((TopRep.homogeneousCochains (torsionRep W 5)).d 1 2).hom b = 0),
            a = b → mkH1 (torsionRep W 5) a ha = mkH1 (torsionRep W 5) b hb := by
          rintro a _ ha hb rfl; rfl
        exact this w₁.z w₂.z w₁.hz w₂.hz hz_eq
      have : Finite (Φ ⁻¹' {p} : Set (sel5Of W)) := Finite.of_injective ψF hψF_inj
      exact Set.finite_coe_iff.mp this
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have : Finite (ι → HS) := Pi.finite
  have : (Set.univ : Set (sel5Of W)).Finite := by
    have : (Set.univ : Set (sel5Of W)) = ⋃ p : ι → HS, Φ ⁻¹' {p} := by
      ext c; simp
    exact this ▸ Set.finite_iUnion hfib_Φ
  exact Set.finite_univ_iff.mp this

end Sel5Finite

end OMA.P_DensityRankZero_R1_H1_R1_H1

/- ### Part 8: Main Theorem `OMA.solution` -/

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1_H1_R1.H1 := by
  intro E
  have hfin := OMA.P_DensityRankZero_R1_H1_R1_H1.finite_sel5Of E
  obtain ⟨f, hf⟩ := OMA.P_DensityRankZero_R1_H1_R1_H1.kummer_quot5_injective E
  exact ⟨Finite.of_injective f hf,
    OMA.P_DensityRankZero_R1_H1_R1_H1.finite_sha5_of_finite_sel5 E hfin⟩
