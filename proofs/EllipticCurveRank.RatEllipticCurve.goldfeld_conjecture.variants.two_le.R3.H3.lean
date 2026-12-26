import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3

/-!
# Proof of `EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R3.H3`

Establishes that for every rational elliptic curve `E` and nonzero integer `d`, the Kummer map
injects `E^d(ℚ) / 2 E^d(ℚ)` into the `2`-divisible `2`-Selmer group `divSel2(E^d)`, and that
`Sel_2(E^d)` (hence `divSel2(E^d)`) is finite, giving
`Nat.card (W.Point ⧸ 2 • W.Point) ≤ Nat.card divSel2`.
-/

-- Credit: @GusEllerm

open EllipticCurveRank WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
open scoped Topology Classical

namespace OMA.P_Goldfeld_two_le_R3_H3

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

/- ### Part 2: Surjectivity of `[2]` and `[2^(k+1)]` on `W(ℚ̄)` -/

section Divisibility

private abbrev K := AlgebraicClosure ℚ
private abbrev Gℚ := Field.absoluteGaloisGroup ℚ

private lemma short_weierstrass_eq (a b x y : K) :
    (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve K).toAffine.Equation x y) ↔
      y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp only [zero_mul, add_zero]

private lemma short_weierstrass_nonsingular (a b : K) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (x y : K) (heq : y ^ 2 = x ^ 3 + a * x + b) :
    ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve K).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(short_weierstrass_eq a b x y).mpr heq, ?_⟩
  by_contra h
  push Not at h
  have hy0 : y = 0 := by
    have h2 : (2 : K) * y = 0 := by linear_combination h.2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h3 : 3 * x ^ 2 + a = 0 := by linear_combination -h.1
  have hcub : x ^ 3 + a * x + b = 0 := by rw [← heq, hy0]; ring
  have hzero : 4 * a ^ 3 + 27 * b ^ 2 = 0 := by
    have ha : a = -(3 * x ^ 2) := by linear_combination h3
    have hb : b = 2 * x ^ 3 := by linear_combination hcub - x * h3
    rw [ha, hb]
    ring
  exact hΔ hzero

private lemma two_smul_surjective (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := ((E.quadraticTwist d).baseChange K).toAffine.Point) 2) := by
  let W := E.quadraticTwist d
  let a : K := ((d ^ 2 * E.A : ℚ) : K)
  let b : K := ((d ^ 3 * E.B : ℚ) : K)
  have hWK : (W.baseChange K).toAffine =
      ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve K).toAffine := by
    ext <;> simp [W, RatEllipticCurve.quadraticTwist, a, b]
  have hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hq : (4 * (d ^ 2 * E.A : ℚ) ^ 3 + 27 * (d ^ 3 * E.B : ℚ) ^ 2 : ℚ) ≠ 0 := by
      have : (4 * (d ^ 2 * E.A : ℚ) ^ 3 + 27 * (d ^ 3 * E.B : ℚ) ^ 2 : ℚ) =
          (d : ℚ) ^ 6 * ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : ℚ) := by push_cast; ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero 6 (Int.cast_ne_zero.mpr hd))
        (Int.cast_ne_zero.mpr E.Δ_ne_zero)
    have : 4 * a ^ 3 + 27 * b ^ 2 =
        ((4 * (d ^ 2 * E.A : ℚ) ^ 3 + 27 * (d ^ 3 * E.B : ℚ) ^ 2 : ℚ) : K) := by
      simp [a, b]
    rw [this]
    exact_mod_cast hq
  intro P
  cases P with
  | zero => exact ⟨0, by simp; rfl⟩
  | some x₀ y₀ hP =>
    have hEq₀ : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
      have h1 := hP.left
      rw [hWK] at h1
      exact (short_weierstrass_eq a b x₀ y₀).mp h1
    let F : Polynomial K :=
      (Polynomial.X ^ 4 - Polynomial.C (2 * a) * Polynomial.X ^ 2 -
        Polynomial.C (8 * b) * Polynomial.X + Polynomial.C (a ^ 2)) -
      Polynomial.C (4 * x₀) * (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b)
    have hF_deg : F.degree ≠ 0 := by
      have hmon : F.Monic := by
        have hlt :
            (-Polynomial.C (2 * a) * Polynomial.X ^ 2 -
              Polynomial.C (8 * b) * Polynomial.X + Polynomial.C (a ^ 2) -
              Polynomial.C (4 * x₀) *
                (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b)).degree <
            (Polynomial.X ^ 4 : Polynomial K).degree := by
          compute_degree!
        have hFeq : F = Polynomial.X ^ 4 +
            (-Polynomial.C (2 * a) * Polynomial.X ^ 2 -
              Polynomial.C (8 * b) * Polynomial.X + Polynomial.C (a ^ 2) -
              Polynomial.C (4 * x₀) *
                (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b)) := by
          ring
        rw [hFeq]
        exact (Polynomial.monic_X_pow 4).add_of_left hlt
      have hnat : F.natDegree = 4 := by
        have hlt :
            (-Polynomial.C (2 * a) * Polynomial.X ^ 2 -
              Polynomial.C (8 * b) * Polynomial.X + Polynomial.C (a ^ 2) -
              Polynomial.C (4 * x₀) *
                (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree < 4 := by
          compute_degree!
        have hFeq : F = Polynomial.X ^ 4 +
            (-Polynomial.C (2 * a) * Polynomial.X ^ 2 -
              Polynomial.C (8 * b) * Polynomial.X + Polynomial.C (a ^ 2) -
              Polynomial.C (4 * x₀) *
                (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b)) := by
          ring
        rw [hFeq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 4
        · simpa [Polynomial.natDegree_X_pow] using hlt
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnat]
      decide
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hF_deg
    have hFx : (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) -
        4 * x₀ * (x ^ 3 + a * x + b) = 0 := by
      simpa [F, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hx
    let G : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + a * x + b)
    have hG_deg : G.degree ≠ 0 := by
      have h1 : G.natDegree = 2 := by
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
      have hne : G ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at h1; omega
      rw [Polynomial.degree_eq_natDegree hne, h1]
      decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root G hG_deg
    have hyEq : y ^ 2 = x ^ 3 + a * x + b := by
      have : y ^ 2 - (x ^ 3 + a * x + b) = 0 := by
        simpa [G, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] using hy
      linear_combination this
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hcub : x ^ 3 + a * x + b = 0 := by rw [← hyEq, hy0]; ring
      have h3sq : (3 * x ^ 2 + a) ^ 2 = 0 := by
        linear_combination hFx + (4 * x₀ + 8 * x) * hcub
      have h3 : 3 * x ^ 2 + a = 0 := sq_eq_zero_iff.mp h3sq
      have ha : a = -(3 * x ^ 2) := by linear_combination h3
      have hb : b = 2 * x ^ 3 := by linear_combination hcub - x * h3
      exact hΔ (by rw [ha, hb]; ring)
    have hQ : (W.baseChange K).toAffine.Nonsingular x y := by
      rw [hWK]; exact short_weierstrass_nonsingular a b hΔ x y hyEq
    let Q : (W.baseChange K).toAffine.Point := Affine.Point.some x y hQ
    have hneY : y ≠ (W.baseChange K).toAffine.negY x y := by
      rw [hWK]
      simp only [Affine.negY, zero_mul, sub_zero]
      intro heq
      have h2y : (2 : K) * y = 0 := by linear_combination heq
      exact hy_ne ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
    have h2Q : (2 : ℕ) • Q = Affine.Point.some _ _
        ((W.baseChange K).toAffine.nonsingular_add hQ hQ (fun h => hneY h.2)) := by
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_ne hneY
    have hsl : (W.baseChange K).toAffine.slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
      have hne_neg : y ≠ -y := by
        intro heq
        have h2y : (2 : K) * y = 0 := by linear_combination heq
        exact hy_ne ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
      rw [hWK]
      simp [Affine.slope, hne_neg]
      ring
    have hx2 : (W.baseChange K).toAffine.addX x x ((W.baseChange K).toAffine.slope x x y y) = x₀ := by
      have h2y_ne : (2 : K) * y ≠ 0 := mul_ne_zero (by norm_num) hy_ne
      rw [hsl, hWK]
      simp only [Affine.addX, zero_mul, add_zero, sub_zero]
      field_simp [h2y_ne]
      linear_combination hFx - (8 * x + 4 * x₀) * hyEq
    set y₂ := (W.baseChange K).toAffine.addY x x y ((W.baseChange K).toAffine.slope x x y y)
    have hy2_sq : y₂ ^ 2 = y₀ ^ 2 := by
      have hns := (W.baseChange K).toAffine.nonsingular_add hQ hQ (fun h => hneY h.2)
      have h1 : (W.baseChange K).toAffine.Equation x₀ y₂ := by
        simpa only [hx2, y₂] using hns.left
      rw [hWK] at h1
      rw [(short_weierstrass_eq a b x₀ y₂).mp h1, ← hEq₀]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2_sq with hy_pos | hy_neg
    · refine ⟨Q, ?_⟩
      change (2 : ℕ) • Q = Affine.Point.some x₀ y₀ hP
      rw [h2Q]
      congr 1
    · refine ⟨-Q, ?_⟩
      change (2 : ℕ) • (-Q) = Affine.Point.some x₀ y₀ hP
      rw [two_nsmul, ← neg_add, ← two_nsmul, h2Q, Affine.Point.neg_some]
      have hnegY : (W.baseChange K).toAffine.negY
          ((W.baseChange K).toAffine.addX x x ((W.baseChange K).toAffine.slope x x y y)) y₂ = y₀ := by
        rw [hWK]
        simp only [Affine.negY, zero_mul, sub_zero]
        linear_combination -hy_neg
      congr 1

private lemma two_pow_smul_surjective (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) (k : ℕ) :
    Function.Surjective
      (nsmulAddMonoidHom (α := ((E.quadraticTwist d).baseChange K).toAffine.Point) (2 ^ k)) := by
  induction k with
  | zero =>
    intro P; exact ⟨P, by simp⟩
  | succ k ih =>
    intro P
    obtain ⟨R, hR⟩ := ih P
    obtain ⟨Q, hQ⟩ := two_smul_surjective E hd R
    refine ⟨Q, ?_⟩
    change (2 ^ (k + 1) : ℕ) • Q = P
    rw [pow_succ, mul_comm, mul_nsmul]
    exact (congrArg (fun X => (2 ^ k : ℕ) • X) hQ).trans hR

/- ### Part 3: Galois Continuity & Kummer Injection into `divSel2` -/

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

end Divisibility

/- ### Part 4: Kummer Map into `divSel2` and Injectivity on `W(ℚ) / 2 W(ℚ)` -/

section KummerMap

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

private noncomputable abbrev torsionMul2 (W : Affine ℚ) (k : ℕ) :
    TopRep.res idG (torsionRep W (2 ^ (k + 1))) ⟶ torsionRep W 2 :=
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let ρ := W.galoisRepresentation.ρ
  TopRep.ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
    (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
    Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
    torsionSub W (2 ^ (k + 1)) →+ torsionSub W 2).toIntLinearMap, continuous_of_discreteTopology⟩,
    fun σ ↦ by ext P; exact (map_nsmul (ρ σ) (2 ^ k) P.1).symm⟩

private noncomputable abbrev divSel2Of (W : Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (torsionRep W 2)) :=
  ⨅ k : ℕ, (W.tateShafarevich.comap
    (ContinuousCohomology.map idG (torsionIncl W (2 ^ (k + 1))) 1).hom.toAddMonoidHom).map
    (ContinuousCohomology.map idG (torsionMul2 W k) 1).hom.toAddMonoidHom

private noncomputable abbrev sel2Of (W : Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (torsionRep W 2)) :=
  W.tateShafarevich.comap
    (ContinuousCohomology.map idG (torsionIncl W 2) 1).hom.toAddMonoidHom

private lemma divSel2Of_le_sel2Of (W : Affine ℚ) : divSel2Of W ≤ sel2Of W := by
  intro x hx
  have h0 := AddSubgroup.mem_iInf.mp hx 0
  rcases h0 with ⟨y, hy, rfl⟩
  have hmul : torsionMul2 W 0 = 𝟙 (torsionRep W 2) := by
    ext P
    change ((2 ^ 0 : ℕ) • P.1) = P.1
    simp
  have hmap : ContinuousCohomology.map idG (torsionMul2 W 0) 1 = 𝟙 _ := by
    rw [hmul]
    exact ContinuousCohomology.map_id (torsionRep W 2) 1
  change (ContinuousCohomology.map idG (torsionIncl W 2) 1).hom
      ((ContinuousCohomology.map idG (torsionMul2 W 0) 1).hom y) ∈ W.tateShafarevich
  rw [hmap]
  exact hy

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

private lemma kummerClass_mul2 (W : Affine ℚ) (k : ℕ) (Q : W.galoisRepresentation.V)
    (hQ : ∀ g : Gℚ, W.galoisRepresentation.ρ g ((2 ^ (k + 1) : ℕ) • Q) = (2 ^ (k + 1) : ℕ) • Q) :
    (ContinuousCohomology.map idG (torsionMul2 W k) 1).hom (kummerClass W (2 ^ (k + 1)) Q hQ) =
      kummerClass W 2 ((2 ^ k : ℕ) • Q) (by
        intro g
        rw [← mul_nsmul, ← pow_succ]
        exact hQ g) := by
  unfold kummerClass
  apply map_mkH1 idG (torsionMul2 W k)
  intro g₀ g₁
  apply Subtype.ext
  change (((kummerCochain W 2 ((2 ^ k : ℕ) • Q) _).1 g₀) g₁).1 =
    (2 ^ k : ℕ) • (((kummerCochain W (2 ^ (k + 1)) Q hQ).1 g₀) g₁).1
  rw [kummerCochain_eval, kummerCochain_eval, map_nsmul, map_nsmul, smul_sub]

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
private noncomputable def kummerHom (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) :
    (E.quadraticTwist d).Point →+ divSel2Of (E.quadraticTwist d) := by
  let W := E.quadraticTwist d
  have hsurj : ∀ (k : ℕ) (P : W.Point), ∃ Q : W.galoisRepresentation.V,
      (2 ^ (k + 1) : ℕ) • Q = ratToGeom W P :=
    fun k P => two_pow_smul_surjective E hd (k + 1) (ratToGeom W P)
  let Q0 (P : W.Point) : W.galoisRepresentation.V := Classical.choose (hsurj 0 P)
  have hQ0 (P : W.Point) : (2 : ℕ) • Q0 P = ratToGeom W P := by
    simpa only [zero_add, pow_one] using Classical.choose_spec (hsurj 0 P)
  have hQ0_fix (P : W.Point) (g : Gℚ) :
      W.galoisRepresentation.ρ g ((2 : ℕ) • Q0 P) = (2 : ℕ) • Q0 P := by
    rw [hQ0 P]; exact galois_fix_rat_point W P g
  refine
    { toFun := fun P => ⟨kummerClass W 2 (Q0 P) (hQ0_fix P), ?_⟩
      map_zero' := ?_
      map_add' := ?_ }
  · rw [AddSubgroup.mem_iInf]
    intro k
    obtain ⟨Qk, hQk⟩ := hsurj k P
    have hQk_fix : ∀ g : Gℚ,
        W.galoisRepresentation.ρ g ((2 ^ (k + 1) : ℕ) • Qk) = (2 ^ (k + 1) : ℕ) • Qk := by
      intro g; rw [hQk]; exact galois_fix_rat_point W P g
    refine ⟨kummerClass W (2 ^ (k + 1)) Qk hQk_fix, ?_, ?_⟩
    · change (ContinuousCohomology.map idG (torsionIncl W (2 ^ (k + 1))) 1).hom
          (kummerClass W (2 ^ (k + 1)) Qk hQk_fix) ∈ W.tateShafarevich
      rw [kummerClass_incl_eq_zero]
      exact W.tateShafarevich.zero_mem
    · change (ContinuousCohomology.map idG (torsionMul2 W k) 1).hom
          (kummerClass W (2 ^ (k + 1)) Qk hQk_fix) = kummerClass W 2 (Q0 P) (hQ0_fix P)
      rw [kummerClass_mul2]
      apply kummerClass_eq_of_same_smul
      rw [← mul_nsmul, ← pow_succ, hQk, hQ0 P]
  · apply Subtype.ext
    change kummerClass W 2 (Q0 0) (hQ0_fix 0) = 0
    have h0fix : ∀ g : Gℚ, W.galoisRepresentation.ρ g ((2 : ℕ) • (0 : W.galoisRepresentation.V)) =
        (2 : ℕ) • (0 : W.galoisRepresentation.V) := by intro g; simp
    rw [kummerClass_eq_of_same_smul W 2 (Q0 0) 0 (hQ0_fix 0) h0fix (by rw [hQ0 0]; simp)]
    unfold kummerClass
    rw [mkH1_eq_zero_iff]
    refine ⟨0, ?_⟩
    apply Subtype.ext; ext g₀ g₁
    change (((((TopRep.homogeneousCochains (torsionRep W 2)).d 0 1).hom 0).1 g₀) g₁).1 =
      (((kummerCochain W 2 0 h0fix).1 g₀) g₁).1
    rw [map_zero, kummerCochain_eval]
    simp only [map_zero, sub_self]
    rfl
  · intro P₁ P₂
    apply Subtype.ext
    change kummerClass W 2 (Q0 (P₁ + P₂)) (hQ0_fix (P₁ + P₂)) =
      kummerClass W 2 (Q0 P₁) (hQ0_fix P₁) + kummerClass W 2 (Q0 P₂) (hQ0_fix P₂)
    have hsum_fix : ∀ g : Gℚ,
        W.galoisRepresentation.ρ g ((2 : ℕ) • (Q0 P₁ + Q0 P₂)) = (2 : ℕ) • (Q0 P₁ + Q0 P₂) := by
      intro g; rw [smul_add, hQ0 P₁, hQ0 P₂, ← map_add]; exact galois_fix_rat_point W (P₁ + P₂) g
    rw [kummerClass_eq_of_same_smul W 2 (Q0 (P₁ + P₂)) (Q0 P₁ + Q0 P₂)
      (hQ0_fix (P₁ + P₂)) hsum_fix (by rw [hQ0, smul_add, hQ0, hQ0, map_add])]
    unfold kummerClass
    rw [← mkH1_add]
    congr 1
    apply Subtype.ext; ext g₀ g₁
    change (((kummerCochain W 2 (Q0 P₁ + Q0 P₂) hsum_fix).1 g₀) g₁).1 =
      (((kummerCochain W 2 (Q0 P₁) (hQ0_fix P₁)).1 g₀) g₁).1 +
        (((kummerCochain W 2 (Q0 P₂) (hQ0_fix P₂)).1 g₀) g₁).1
    rw [kummerCochain_eval, kummerCochain_eval, kummerCochain_eval]
    simp only [map_add]; abel

private lemma kummerHom_val (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0)
    (P : (E.quadraticTwist d).Point) (Q : (E.quadraticTwist d).galoisRepresentation.V)
    (hQ : (2 : ℕ) • Q = ratToGeom (E.quadraticTwist d) P)
    (hQfix : ∀ g : Gℚ,
      (E.quadraticTwist d).galoisRepresentation.ρ g ((2 : ℕ) • Q) = (2 : ℕ) • Q) :
    (kummerHom E hd P).1 = kummerClass (E.quadraticTwist d) 2 Q hQfix := by
  let W := E.quadraticTwist d
  have hQ0 : (2 : ℕ) • Classical.choose
        (two_pow_smul_surjective E hd 1 (ratToGeom W P)) = ratToGeom W P := by
    have hs := Classical.choose_spec (two_pow_smul_surjective E hd 1 (ratToGeom W P))
    simpa only [pow_one, nsmulAddMonoidHom_apply] using hs
  exact kummerClass_eq_of_same_smul W 2 _ Q _ hQfix (hQ0.trans hQ.symm)

private lemma kummerHom_ker (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) :
    (kummerHom E hd).ker = (nsmulAddMonoidHom (α := (E.quadraticTwist d).Point) 2).range := by
  let W := E.quadraticTwist d
  ext P
  constructor
  · intro hP
    obtain ⟨Q, hQ⟩ : ∃ Q : W.galoisRepresentation.V, (2 : ℕ) • Q = ratToGeom W P :=
      two_smul_surjective E hd (ratToGeom W P)
    have hQfix : ∀ g : Gℚ, W.galoisRepresentation.ρ g ((2 : ℕ) • Q) = (2 : ℕ) • Q := by
      intro g; rw [hQ]; exact galois_fix_rat_point W P g
    have hkc : kummerClass W 2 Q hQfix = 0 := by
      rw [← kummerHom_val E hd P Q hQ hQfix]
      exact congrArg Subtype.val hP
    unfold kummerClass at hkc
    rw [mkH1_eq_zero_iff] at hkc
    obtain ⟨h, hh⟩ := hkc
    let T : torsionSub W 2 := h.1 1
    have hfix : ∀ g : Gℚ, Affine.Point.map (W' := W) g.toAlgHom (Q - T.1) = Q - T.1 := by
      intro g
      have hinv := DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp h.2 g) g
      have hg_val : (h.1 g).1 = W.galoisRepresentation.ρ g T.1 := by
        have h1 : (h.1 g).1 = ((torsionRep W 2).ρ g (h.1 (g⁻¹ * g))).1 :=
          congrArg Subtype.val hinv.symm
        rw [inv_mul_cancel] at h1
        exact h1
      have hdiff : W.galoisRepresentation.ρ g T.1 - T.1 =
          W.galoisRepresentation.ρ g Q - Q := by
        have h0 := congrArg (fun u => ((u.1 1) g).1) hh
        change (((((TopRep.homogeneousCochains (torsionRep W 2)).d 0 1).hom h).1 1) g).1 =
          (((kummerCochain W 2 Q hQfix).1 1) g).1 at h0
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
    change ratToGeom W ((2 : ℕ) • R) = ratToGeom W P
    rw [map_nsmul, ratToGeom_apply, hR, smul_sub, hQ, show (2 : ℕ) • T.1 = 0 from T.2, sub_zero]
  · rintro ⟨R, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change (kummerHom E hd ((2 : ℕ) • R)).1 = 0
    have hQ : (2 : ℕ) • ratToGeom W R = ratToGeom W ((2 : ℕ) • R) :=
      (map_nsmul (ratToGeom W) 2 R).symm
    have hQfix : ∀ g : Gℚ,
        W.galoisRepresentation.ρ g ((2 : ℕ) • ratToGeom W R) = (2 : ℕ) • ratToGeom W R := by
      intro g; rw [hQ]; exact galois_fix_rat_point W ((2 : ℕ) • R) g
    rw [kummerHom_val E hd ((2 : ℕ) • R) (ratToGeom W R) hQ hQfix]
    unfold kummerClass
    rw [mkH1_eq_zero_iff]
    refine ⟨0, ?_⟩
    apply Subtype.ext; ext g₀ g₁
    change (((((TopRep.homogeneousCochains (torsionRep W 2)).d 0 1).hom 0).1 g₀) g₁).1 =
      (((kummerCochain W 2 (ratToGeom W R) hQfix).1 g₀) g₁).1
    rw [map_zero, kummerCochain_eval, galois_fix_rat_point, galois_fix_rat_point, sub_self]
    rfl

private lemma kummer_quot_injective (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) :
    ∃ f : (E.quadraticTwist d).Point ⧸
        (nsmulAddMonoidHom (α := (E.quadraticTwist d).Point) 2).range →
        divSel2Of (E.quadraticTwist d),
      Function.Injective f := by
  let φ := QuotientAddGroup.lift
    (nsmulAddMonoidHom (α := (E.quadraticTwist d).Point) 2).range
    (kummerHom E hd) (fun x hx => by rw [← kummerHom_ker E hd] at hx; exact hx)
  refine ⟨φ, ?_⟩
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [AddMonoidHom.mem_ker] at hq
  change kummerHom E hd P = 0 at hq
  rw [← AddMonoidHom.mem_ker, kummerHom_ker E hd] at hq
  rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
  exact hq

end KummerMap

/- ### Part 5: Splitting Field `L = ℚ(W[2])`, Hilbert 90, and Explicit 2-Descent Algebra -/

section TwoTorsionDescent

/-- Factoring the monic cubic `X³ + aX + b` over `K = ℚ̄` into three distinct algebraic integers. -/
private lemma exists_cubic_roots (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ e₁ e₂ e₃ : K,
      (∀ x : K, x ^ 3 + (a : K) * x + (b : K) = (x - e₁) * (x - e₂) * (x - e₃)) ∧
      e₁ + e₂ + e₃ = 0 ∧
      e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = (a : K) ∧
      e₁ * e₂ * e₃ = -(b : K) ∧
      e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
      IsIntegral ℤ e₁ ∧ IsIntegral ℤ e₂ ∧ IsIntegral ℤ e₃ := by
  let fZ : Polynomial ℤ := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b
  let fK : Polynomial K := Polynomial.X ^ 3 + Polynomial.C (a : K) * Polynomial.X + Polynomial.C (b : K)
  have hfZ_mon : fZ.Monic := by
    have hlt : (Polynomial.C a * Polynomial.X + Polynomial.C b).degree <
        (Polynomial.X ^ 3 : Polynomial ℤ).degree := by compute_degree!
    rw [show fZ = Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X + Polynomial.C b) by ring]
    exact (Polynomial.monic_X_pow 3).add_of_left hlt
  have hfK_deg : fK.degree ≠ 0 := by
    have hlt : (Polynomial.C (a : K) * Polynomial.X + Polynomial.C (b : K)).natDegree < 3 := by
      compute_degree!
    have hnat : fK.natDegree = 3 := by
      rw [show fK = Polynomial.X ^ 3 +
          (Polynomial.C (a : K) * Polynomial.X + Polynomial.C (b : K)) by ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 3
      · simpa [Polynomial.natDegree_X_pow] using hlt
    have hne : fK ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; omega
    rw [Polynomial.degree_eq_natDegree hne, hnat]; decide
  obtain ⟨e₁, he₁⟩ := IsAlgClosed.exists_root fK hfK_deg
  have h1 : e₁ ^ 3 + (a : K) * e₁ + (b : K) = 0 := by
    simpa [fK, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using he₁
  let qK : Polynomial K := Polynomial.X ^ 2 + Polynomial.C e₁ * Polynomial.X +
    Polynomial.C (e₁ ^ 2 + (a : K))
  have hqK_deg : qK.degree ≠ 0 := by
    have hlt : (Polynomial.C e₁ * Polynomial.X + Polynomial.C (e₁ ^ 2 + (a : K))).natDegree < 2 := by
      compute_degree!
    have hnat : qK.natDegree = 2 := by
      rw [show qK = Polynomial.X ^ 2 +
          (Polynomial.C e₁ * Polynomial.X + Polynomial.C (e₁ ^ 2 + (a : K))) by ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · simpa [Polynomial.natDegree_X_pow] using hlt
    have hne : qK ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; omega
    rw [Polynomial.degree_eq_natDegree hne, hnat]; decide
  obtain ⟨e₂, he₂⟩ := IsAlgClosed.exists_root qK hqK_deg
  have h2 : e₂ ^ 2 + e₁ * e₂ + (e₁ ^ 2 + (a : K)) = 0 := by
    simpa [qK, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using he₂
  let e₃ : K := -(e₁ + e₂)
  have hsum : e₁ + e₂ + e₃ = 0 := by dsimp only [e₃]; ring
  have hpair : e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = (a : K) := by
    dsimp only [e₃]; linear_combination -h2
  have hprod : e₁ * e₂ * e₃ = -(b : K) := by
    dsimp only [e₃]; linear_combination h1 - e₁ * h2
  have hpoly : ∀ x : K, x ^ 3 + (a : K) * x + (b : K) = (x - e₁) * (x - e₂) * (x - e₃) := by
    intro x
    dsimp only [e₃]
    linear_combination h1 + (x - e₁) * h2
  have hΔK : 4 * (a : K) ^ 3 + 27 * (b : K) ^ 2 ≠ 0 := by
    have : (4 * (a : K) ^ 3 + 27 * (b : K) ^ 2 : K) = ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : K) := by
      push_cast; ring
    rw [this]
    exact_mod_cast hΔ
  have hne : ∀ u v w : K, u + v + w = 0 → u * v + v * w + w * u = (a : K) →
      u * v * w = -(b : K) → u ≠ v := by
    intro u v w hs hp hr huv
    apply hΔK
    have hw : w = -(2 * u) := by linear_combination hs + huv
    have ha : (a : K) = -(3 * u ^ 2) := by
      rw [← hp, ← huv, hw]; ring
    have hb : (b : K) = 2 * u ^ 3 := by
      have : -(b : K) = u * v * w := hr.symm
      rw [← huv, hw] at this
      linear_combination -this
    rw [ha, hb]; ring
  have h12 : e₁ ≠ e₂ := hne e₁ e₂ e₃ hsum hpair hprod
  have h23 : e₂ ≠ e₃ := hne e₂ e₃ e₁ (by linear_combination hsum)
    (by linear_combination hpair) (by linear_combination hprod)
  have h13 : e₁ ≠ e₃ := hne e₁ e₃ e₂ (by linear_combination hsum)
    (by linear_combination hpair) (by linear_combination hprod)
  have hint : ∀ r : K, r ^ 3 + (a : K) * r + (b : K) = 0 → IsIntegral ℤ r := by
    intro r hr
    refine ⟨fZ, hfZ_mon, ?_⟩
    dsimp only [fZ]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simpa only [eq_intCast] using hr
  exact ⟨e₁, e₂, e₃, hpoly, hsum, hpair, hprod, h12, h23, h13,
    hint e₁ (by rw [hpoly]; ring),
    hint e₂ (by rw [hpoly]; ring),
    hint e₃ (by rw [hpoly]; ring)⟩

private lemma isGalois_algClosure (F : Type*) [Field F] [CharZero F] :
    IsGalois F (AlgebraicClosure F) := by
  have : Algebra.IsAlgebraic F (AlgebraicClosure F) := AlgebraicClosure.isAlgebraic F
  have : Normal F (AlgebraicClosure F) := { splits' := fun _ => IsAlgClosed.splits _ }
  exact {}

/-- Hilbert 90 for continuous quadratic characters on an open subgroup `U_L = L.fixingSubgroup`. -/
private lemma hilbert90_quad_char (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ L]
    (φ : L.fixingSubgroup →* ℤˣ) (hφ_cont : Continuous φ) :
    ∃ (β : Lˣ) (γ : AlgebraicClosure ℚ), γ ^ 2 = (β.1 : AlgebraicClosure ℚ) ∧
      ∀ τ : L.fixingSubgroup, τ.1.toAlgHom γ = ((φ τ : ℤ) : AlgebraicClosure ℚ) * γ := by
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosure ℚ
  by_cases htriv : ∀ τ : L.fixingSubgroup, φ τ = 1
  · refine ⟨1, 1, by simp, fun τ => by simp [htriv τ]⟩
  · push Not at htriv
    obtain ⟨τ₀, hτ₀⟩ := htriv
    have hτ₀_neg : φ τ₀ = -1 := by
      rcases Int.units_eq_one_or (φ τ₀) with h1 | h2
      · exact (hτ₀ h1).elim
      · exact h2
    let V : Subgroup Gal(AlgebraicClosure ℚ/ℚ) := (φ.ker).map L.fixingSubgroup.subtype
    have hV_open : IsOpen (V : Set Gal(AlgebraicClosure ℚ/ℚ)) := by
      have hU_open : IsOpen (L.fixingSubgroup : Set Gal(AlgebraicClosure ℚ/ℚ)) :=
        IntermediateField.fixingSubgroup_isOpen L
      have hker_open : IsOpen (φ.ker : Set L.fixingSubgroup) := by
        have h1 : (φ.ker : Set L.fixingSubgroup) = φ ⁻¹' {1} := by ext x; simp
        rw [h1]
        exact (isOpen_discrete ({1} : Set ℤˣ)).preimage hφ_cont
      have hopen_map : IsOpenMap (Subtype.val : L.fixingSubgroup → Gal(AlgebraicClosure ℚ/ℚ)) :=
        hU_open.isOpenMap_subtype_val
      exact hopen_map _ hker_open
    have hV_closed : IsClosed (V : Set Gal(AlgebraicClosure ℚ/ℚ)) :=
      Subgroup.isClosed_of_isOpen V hV_open
    let Vc : ClosedSubgroup Gal(AlgebraicClosure ℚ/ℚ) := ⟨V, hV_closed⟩
    have hfix_V : (IntermediateField.fixedField V).fixingSubgroup = V :=
      InfiniteGalois.fixingSubgroup_fixedField Vc
    have hτ₀_not_V : τ₀.1 ∉ V := by
      rintro ⟨τ, hτ, heq⟩
      have : τ = τ₀ := Subtype.ext heq
      subst this
      exact hτ₀ hτ
    rw [← hfix_V] at hτ₀_not_V
    have hex : ∃ α : AlgebraicClosure ℚ,
        α ∈ IntermediateField.fixedField V ∧ τ₀.1.toAlgHom α ≠ α := by
      by_contra h
      push Not at h
      exact hτ₀_not_V (fun ⟨α, hα⟩ => h α hα)
    obtain ⟨α, hα, hα_ne⟩ := hex
    let γ : AlgebraicClosure ℚ := α - τ₀.1.toAlgHom α
    have hγ_ne : γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hα_ne)
    have hV_fix_α : ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ ∈ V → σ.toAlgHom α = α :=
      fun σ hσ => hα ⟨σ, hσ⟩
    have hτ_action : ∀ τ : L.fixingSubgroup,
        τ.1.toAlgHom γ = ((φ τ : ℤ) : AlgebraicClosure ℚ) * γ := by
      intro τ
      rcases Int.units_eq_one_or (φ τ) with h1 | hneg
      · have hτV : τ.1 ∈ V := ⟨τ, h1, rfl⟩
        have hconjV : (τ₀⁻¹ * τ * τ₀).1 ∈ V := by
          refine ⟨τ₀⁻¹ * τ * τ₀, ?_, rfl⟩
          change φ (τ₀⁻¹ * τ * τ₀) = 1
          rw [map_mul, map_mul, map_inv, h1, mul_one, inv_mul_cancel]
        have h1α : τ.1.toAlgHom α = α := hV_fix_α τ.1 hτV
        have h2α : τ.1.toAlgHom (τ₀.1.toAlgHom α) = τ₀.1.toAlgHom α := by
          have hc := hV_fix_α (τ₀⁻¹ * τ * τ₀).1 hconjV
          have hc' : τ₀.1.toAlgHom ((τ₀⁻¹ * τ * τ₀).1.toAlgHom α) = τ₀.1.toAlgHom α :=
            congrArg τ₀.1.toAlgHom hc
          have hmul : (τ₀.1 * (τ₀⁻¹ * τ * τ₀).1) = τ.1 * τ₀.1 := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
          have hlhs : τ₀.1.toAlgHom ((τ₀⁻¹ * τ * τ₀).1.toAlgHom α) =
              (τ₀.1 * (τ₀⁻¹ * τ * τ₀).1).toAlgHom α := rfl
          rw [hlhs, hmul] at hc'
          exact hc'
        simp only [γ, map_sub, h1α, h2α, h1, Units.val_one, Int.cast_one, one_mul]
      · have hprodV : (τ₀⁻¹ * τ).1 ∈ V := by
          refine ⟨τ₀⁻¹ * τ, ?_, rfl⟩
          change φ (τ₀⁻¹ * τ) = 1
          rw [map_mul, map_inv, hτ₀_neg, hneg]
          decide
        have hsqV : (τ₀ * τ₀).1 ∈ V := by
          refine ⟨τ₀ * τ₀, ?_, rfl⟩
          change φ (τ₀ * τ₀) = 1
          rw [map_mul, hτ₀_neg]
          decide
        have hτ0_γ : τ₀.1.toAlgHom γ = -γ := by
          have hsq : (τ₀ * τ₀).1.toAlgHom α = α := hV_fix_α _ hsqV
          have hsq' : τ₀.1.toAlgHom (τ₀.1.toAlgHom α) = α := hsq
          simp only [γ, map_sub, hsq', neg_sub]
        have hσ_γ : (τ₀⁻¹ * τ).1.toAlgHom γ = γ := by
          have h1α : (τ₀⁻¹ * τ).1.toAlgHom α = α := hV_fix_α _ hprodV
          have hconjV : (τ₀⁻¹ * (τ₀⁻¹ * τ) * τ₀).1 ∈ V := by
            refine ⟨τ₀⁻¹ * (τ₀⁻¹ * τ) * τ₀, ?_, rfl⟩
            change φ (τ₀⁻¹ * (τ₀⁻¹ * τ) * τ₀) = 1
            rw [map_mul, map_mul, map_mul, map_inv, hτ₀_neg, hneg]
            decide
          have h2α : (τ₀⁻¹ * τ).1.toAlgHom (τ₀.1.toAlgHom α) = τ₀.1.toAlgHom α := by
            have hc := hV_fix_α _ hconjV
            have hc' : τ₀.1.toAlgHom ((τ₀⁻¹ * (τ₀⁻¹ * τ) * τ₀).1.toAlgHom α) =
                τ₀.1.toAlgHom α := congrArg τ₀.1.toAlgHom hc
            have hmul : τ₀.1 * (τ₀⁻¹ * (τ₀⁻¹ * τ) * τ₀).1 = (τ₀⁻¹ * τ).1 * τ₀.1 := by
              simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
            have hlhs : τ₀.1.toAlgHom ((τ₀⁻¹ * (τ₀⁻¹ * τ) * τ₀).1.toAlgHom α) =
                (τ₀.1 * (τ₀⁻¹ * (τ₀⁻¹ * τ) * τ₀).1).toAlgHom α := rfl
            rw [hlhs, hmul] at hc'
            exact hc'
          simp only [γ, map_sub, h1α, h2α]
        have hdecomp : τ.1 = τ₀.1 * (τ₀⁻¹ * τ).1 := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
        have hact : τ.1.toAlgHom γ = τ₀.1.toAlgHom ((τ₀⁻¹ * τ).1.toAlgHom γ) := by
          rw [hdecomp]; rfl
        rw [hact, hσ_γ, hτ0_γ, hneg]
        simp
    have hγ2_in_L : γ ^ 2 ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L]
      intro τ
      change τ.1.toAlgHom (γ ^ 2) = γ ^ 2
      rw [map_pow, hτ_action τ, mul_pow]
      have hsq : ((φ τ : ℤ) : AlgebraicClosure ℚ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (φ τ) with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hsq, one_mul]
    have hγ2_ne : (⟨γ ^ 2, hγ2_in_L⟩ : L) ≠ 0 := by
      intro h0
      exact hγ_ne (sq_eq_zero_iff.mp (congrArg Subtype.val h0))
    exact ⟨Units.mk0 ⟨γ ^ 2, hγ2_in_L⟩ hγ2_ne, γ, rfl, hτ_action⟩

/-- Explicit 2-descent algebraic identity: `u_i(Q)² = x(2Q) - e_i`. -/
private lemma two_descent_u_sq (a e₁ e₂ e₃ x y : K)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hpair : e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = a)
    (hyEq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃))
    (hy : y ≠ 0) :
    let u := ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y)
    let lam := (3 * x ^ 2 + a) / (2 * y)
    u ^ 2 = (lam ^ 2 - 2 * x) - e₁ := by
  intro u lam
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero (by norm_num) hy
  dsimp only [u, lam]
  field_simp [h2y]
  have ha : a = e₁ * e₂ + e₂ * e₃ + e₃ * e₁ := hpair.symm
  have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
  rw [ha, hyEq, he3]
  ring

/-- Explicit 2-descent translation sign: adding `T₁ = (e₁, 0)` fixes `u₁(Q)`. -/
private lemma two_descent_u_add_same (e₁ e₂ e₃ x y : K)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hyEq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃))
    (hy : y ≠ 0) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) :
    let s := y / (x - e₁)
    let x' := s ^ 2 - x - e₁
    let y' := -(s * (x' - x) + y)
    ((x' - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y') =
      ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y) := by
  intro s x' y'
  have hx1 : x - e₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hyEq; exact hy (sq_eq_zero_iff.mp hyEq)
  have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
  have hx' : x' - e₁ = (e₁ - e₂) * (e₁ - e₃) / (x - e₁) := by
    dsimp only [x', s]
    field_simp [hx1]
    rw [hyEq, he3]; ring
  have hy' : y' = -y * ((e₁ - e₂) * (e₁ - e₃)) / (x - e₁) ^ 2 := by
    have h1 : y' = -s * (x' - e₁) := by
      dsimp only [y', s]
      field_simp [hx1]; ring
    rw [h1, hx']
    dsimp only [s]
    field_simp [hx1]
  have hdd : (e₁ - e₂) * (e₁ - e₃) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero (by norm_num) hy
  rw [hx', hy']
  field_simp [hx1, h2y, hdd]
  ring

/-- Explicit 2-descent translation sign: adding `T₂ = (e₂, 0)` negates `u₁(Q)`. -/
private lemma two_descent_u_add_other (e₁ e₂ e₃ x y : K)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hyEq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃))
    (hy : y ≠ 0) (h21 : e₂ ≠ e₁) (h23 : e₂ ≠ e₃) :
    let s := y / (x - e₂)
    let x' := s ^ 2 - x - e₂
    let y' := -(s * (x' - x) + y)
    ((x' - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y') =
      -(((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y)) := by
  intro s x' y'
  have hx2 : x - e₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hyEq; exact hy (sq_eq_zero_iff.mp hyEq)
  have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
  have hx' : x' - e₂ = (e₂ - e₁) * (e₂ - e₃) / (x - e₂) := by
    dsimp only [x', s]
    field_simp [hx2]
    rw [hyEq, he3]; ring
  have hy' : y' = -y * ((e₂ - e₁) * (e₂ - e₃)) / (x - e₂) ^ 2 := by
    have h1 : y' = -s * (x' - e₂) := by
      dsimp only [y', s]
      field_simp [hx2]; ring
    rw [h1, hx']
    dsimp only [s]
    field_simp [hx2]
  have hdd : (e₂ - e₁) * (e₂ - e₃) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h21) (sub_ne_zero.mpr h23)
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero (by norm_num) hy
  have hx'1 : x' - e₁ = (e₂ - e₁) * (e₂ - e₃) / (x - e₂) + (e₂ - e₁) := by
    linear_combination hx'
  rw [hx'1, hy']
  field_simp [hx2, h2y, hdd]
  rw [he3]
  ring

end TwoTorsionDescent

/- ### Part 6: Finiteness of `L(S, 2)` and Ultrametric Valuation Parity -/

section SelmerUnits

open IsDedekindDomain NumberField
open scoped WithZero nonZeroDivisors

/-- Subgroup of squares `(Lˣ)²` inside `Lˣ`. -/
private def sqSubgroup (L : Type*) [Field L] : Subgroup Lˣ :=
  (powMonoidHom (α := Lˣ) 2).range

private lemma mem_sqSubgroup_iff {L : Type*} [Field L] (x : Lˣ) :
    x ∈ sqSubgroup L ↔ ∃ y : Lˣ, y ^ 2 = x := Iff.rfl

/-- Ultrametric valuation parity: if `y² = (x - e₁)(x - e₂)(x - e₃)` in a field with discrete
valuation `val : Valuation F ℤᵐ⁰`, `val(e_m) ≤ 1`, and `val(e_m - e_n) = 1` for `m ≠ n`,
and `x ≠ e₁`, then `WithZero.log (val (x - e₁))` is even. -/
private lemma valuation_parity_cubic {F : Type*} [Field F] (val : Valuation F ℤᵐ⁰)
    (e₁ e₂ e₃ x y : F)
    (he1 : val e₁ ≤ 1) (he2 : val e₂ ≤ 1) (he3 : val e₃ ≤ 1)
    (h12 : val (e₁ - e₂) = 1) (h13 : val (e₁ - e₃) = 1)
    (heq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃))
    (hx1 : x ≠ e₁) :
    Even (WithZero.log (val (x - e₁))) := by
  have hx1_ne : x - e₁ ≠ 0 := sub_ne_zero.mpr hx1
  have hv1_ne : val (x - e₁) ≠ 0 := (val.ne_zero_iff).mpr hx1_ne
  by_cases hgt : 1 < val x
  · have hxe : ∀ e : F, val e ≤ 1 → val (x - e) = val x := fun e he => by
      have hle : val (x - e) ≤ val x := by
        rw [sub_eq_add_neg]
        exact le_trans (val.map_add x (-e)) (max_le le_rfl (by rw [val.map_neg]; exact le_of_lt (lt_of_le_of_lt he hgt)))
      have hge : val x ≤ val (x - e) := by
        by_contra hlt
        push Not at hlt
        have h1 : val x ≤ max (val (x - e)) (val e) := by
          have : x = (x - e) + e := by ring
          conv_lhs => rw [this]
          exact val.map_add (x - e) e
        exact not_le_of_gt (max_lt hlt (lt_of_le_of_lt he hgt)) h1
      exact le_antisymm hle hge
    have hv1 : val (x - e₁) = val x := hxe e₁ he1
    have hv2 : val (x - e₂) = val x := hxe e₂ he2
    have hv3 : val (x - e₃) = val x := hxe e₃ he3
    have hx_ne : val x ≠ 0 := by rw [← hv1]; exact hv1_ne
    have hy_ne : val y ≠ 0 := by
      intro hy0
      have h0 : val (y ^ 2) = 0 := by rw [map_pow, hy0, zero_pow (by norm_num)]
      rw [heq, map_mul, map_mul, hv1, hv2, hv3] at h0
      exact mul_ne_zero (mul_ne_zero hx_ne hx_ne) hx_ne h0
    have hlog : 2 * WithZero.log (val y) = 3 * WithZero.log (val x) := by
      have h1 := congrArg (fun t => WithZero.log (val t)) heq
      rw [map_pow, map_mul, map_mul, hv1, hv2, hv3, WithZero.log_pow,
        WithZero.log_mul (mul_ne_zero hx_ne hx_ne) hx_ne,
        WithZero.log_mul hx_ne hx_ne] at h1
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1
      linarith
    rw [hv1]
    exact ⟨WithZero.log (val y) - WithZero.log (val x), by omega⟩
  · push Not at hgt
    have hle1 : val (x - e₁) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact le_trans (val.map_add x (-e₁)) (max_le hgt (by rwa [val.map_neg]))
    rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · have hge_other : ∀ e : F, val e ≤ 1 → val (e₁ - e) = 1 → val (x - e) = 1 := by
        intro e he hdiff
        have hle : val (x - e) ≤ 1 := by
          rw [sub_eq_add_neg]
          exact le_trans (val.map_add x (-e)) (max_le hgt (by rwa [val.map_neg]))
        have hsplit : e₁ - e = (x - e) - (x - e₁) := by ring
        have h1 : (1 : ℤᵐ⁰) ≤ max (val (x - e)) (val (x - e₁)) := by
          rw [← hdiff, hsplit, sub_eq_add_neg]
          simpa only [val.map_neg] using val.map_add (x - e) (-(x - e₁))
        have hge : 1 ≤ val (x - e) := by
          by_contra hlt
          push Not at hlt
          exact not_le_of_gt (max_lt hlt hlt1) h1
        exact le_antisymm hle hge
      have hv2 : val (x - e₂) = 1 := hge_other e₂ he2 h12
      have hv3 : val (x - e₃) = 1 := hge_other e₃ he3 h13
      have hv_eq : val (x - e₁) = val y ^ 2 := by
        have h1 := congrArg val heq
        rw [map_pow, map_mul, map_mul, hv2, hv3, mul_one, mul_one] at h1
        exact h1.symm
      rw [hv_eq, WithZero.log_pow]
      exact ⟨WithZero.log (val y), by simp [two_mul]⟩
    · rw [heq1, WithZero.log_one]
      exact ⟨0, by norm_num⟩

/-- Finiteness of `(𝓞 L)ˣ` modulo squares via Dirichlet's Unit Theorem. -/
private lemma finite_units_mod_sq (L : Type*) [Field L] [NumberField L] :
    Finite (Set.range (fun u : (𝓞 L)ˣ =>
      QuotientGroup.mk (s := sqSubgroup L)
        (Units.map (algebraMap (𝓞 L) L).toMonoidHom u))) := by
  let f : NumberField.Units.torsion L × (Fin (NumberField.Units.rank L) → Fin 2) →
      Lˣ ⧸ sqSubgroup L := fun p =>
    QuotientGroup.mk (s := sqSubgroup L)
      (Units.map (algebraMap (𝓞 L) L).toMonoidHom
        (p.1.1 * ∏ i : Fin (NumberField.Units.rank L),
          (NumberField.Units.fundSystem L i) ^ (p.2 i : ℕ)))
  have hsub : Set.range (fun u : (𝓞 L)ˣ =>
      QuotientGroup.mk (s := sqSubgroup L)
        (Units.map (algebraMap (𝓞 L) L).toMonoidHom u)) ⊆ Set.range f := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨⟨ζ, exp⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
    let r : Fin (NumberField.Units.rank L) → Fin 2 := fun i =>
      ⟨(exp i % 2).toNat, by
        have h1 : 0 ≤ exp i % 2 := Int.emod_nonneg _ (by norm_num)
        have h2 : exp i % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
        omega⟩
    let w : (𝓞 L)ˣ := ∏ i : Fin (NumberField.Units.rank L),
      (NumberField.Units.fundSystem L i) ^ (exp i / 2)
    have hu_eq : u = (ζ.1 * ∏ i, (NumberField.Units.fundSystem L i) ^ (r i : ℕ)) * w ^ 2 := by
      rw [hu, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_natCast, ← zpow_natCast (n := 2), ← zpow_mul, ← zpow_add]
      congr 1
      dsimp only
      have hrem : ((r i : ℕ) : ℤ) = exp i % 2 := by
        dsimp only [r]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
      rw [hrem]
      have hdiv := Int.emod_add_mul_ediv (exp i) 2
      norm_cast
      linarith
    refine ⟨(ζ, r), ?_⟩
    dsimp only [f]
    symm
    rw [hu_eq, map_mul, map_pow, QuotientGroup.mk_mul]
    have hsq : QuotientGroup.mk (s := sqSubgroup L)
        ((Units.map (algebraMap (𝓞 L) L).toMonoidHom w) ^ 2) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact ⟨Units.map (algebraMap (𝓞 L) L).toMonoidHom w, rfl⟩
    rw [hsq]
    exact mul_one (QuotientGroup.mk (s := sqSubgroup L) _)
  exact (Set.finite_range f).subset hsub

/-- Relation between `WithZero.log (v.valuation L x)` and `FractionalIdeal.count`. -/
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

/-- Finiteness of `L(S, 2)` (the `S`-unramified subgroup of `Lˣ / (Lˣ)²`). -/
private lemma finite_selmer_units (L : Type*) [Field L] [NumberField L]
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Finite {q : Lˣ ⧸ sqSubgroup L //
      ∃ x : Lˣ, QuotientGroup.mk (s := sqSubgroup L) x = q ∧
        ∀ v : HeightOneSpectrum (𝓞 L), v ∉ S → Even (WithZero.log (v.valuation L x.1))} := by
  let H_S : Set (Lˣ ⧸ sqSubgroup L) := {q | ∃ x : Lˣ, QuotientGroup.mk (s := sqSubgroup L) x = q ∧
    ∀ v : HeightOneSpectrum (𝓞 L), v ∉ S → Even (WithZero.log (v.valuation L x.1))}
  change H_S.Finite
  let H0 : Set (Lˣ ⧸ sqSubgroup L) := {q | ∃ x : Lˣ, QuotientGroup.mk (s := sqSubgroup L) x = q ∧
    ∀ v : HeightOneSpectrum (𝓞 L), Even (WithZero.log (v.valuation L x.1))}
  have hH0_fin : H0.Finite := by
    let Uimg : Set (Lˣ ⧸ sqSubgroup L) := Set.range (fun u : (𝓞 L)ˣ =>
      QuotientGroup.mk (s := sqSubgroup L) (Units.map (algebraMap (𝓞 L) L).toMonoidHom u))
    have hUimg_fin : Uimg.Finite := finite_units_mod_sq L
    have hroot : ∀ x : Lˣ, (∀ v : HeightOneSpectrum (𝓞 L), Even (WithZero.log (v.valuation L x.1))) →
        ∃ I : (FractionalIdeal (𝓞 L)⁰ L)ˣ,
          (I.1 : FractionalIdeal (𝓞 L)⁰ L) ^ 2 = FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1 := by
      intro x hx
      let e : HeightOneSpectrum (𝓞 L) → ℤ :=
        fun v => FractionalIdeal.count L v (FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1) / 2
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
      have hJ_sq : J ^ 2 = FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1 := by
        dsimp only [J]
        rw [sq, ← finprod_mul_distrib he_supp he_supp]
        have hcongr : ∀ v : HeightOneSpectrum (𝓞 L),
            (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ (e v) *
              (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ (e v) =
              (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^
                (FractionalIdeal.count L v (FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1)) := by
          intro v
          rw [← sq, ← zpow_natCast, ← zpow_mul]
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
        rw [h0, zero_pow (by norm_num)] at hJ_sq
        exact (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero) hJ_sq.symm
      exact ⟨Units.mk0 J hJ_ne, hJ_sq⟩
    let cls : H0 → ClassGroup (𝓞 L) := fun q =>
      ClassGroup.mk L (Classical.choose (hroot (Classical.choose q.2) (Classical.choose_spec q.2).2))
    have hfib : ∀ c : ClassGroup (𝓞 L), (cls ⁻¹' {c}).Finite := by
      intro c
      by_cases hne : (cls ⁻¹' {c}).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        let x₀ := Classical.choose q₀.2
        have hx₀_q : QuotientGroup.mk (s := sqSubgroup L) x₀ = q₀.1 := (Classical.choose_spec q₀.2).1
        let I₀ := Classical.choose (hroot x₀ (Classical.choose_spec q₀.2).2)
        have hI₀_sq : I₀.1 ^ 2 = FractionalIdeal.spanSingleton (𝓞 L)⁰ x₀.1 :=
          Classical.choose_spec (hroot x₀ (Classical.choose_spec q₀.2).2)
        have hsub : Subtype.val '' (cls ⁻¹' {c}) ⊆ (fun u => q₀.1 * u) '' Uimg := by
          rintro _ ⟨q, hq, rfl⟩
          let x := Classical.choose q.2
          have hx_q : QuotientGroup.mk (s := sqSubgroup L) x = q.1 := (Classical.choose_spec q.2).1
          let I := Classical.choose (hroot x (Classical.choose_spec q.2).2)
          have hI_sq : I.1 ^ 2 = FractionalIdeal.spanSingleton (𝓞 L)⁰ x.1 :=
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
          have hspan1 : FractionalIdeal.spanSingleton (𝓞 L)⁰ ((x * x₀⁻¹ * (yU ^ 2)⁻¹).1) = 1 := by
            have h1 : (I.1 * I₀.1⁻¹) ^ 2 = FractionalIdeal.spanSingleton (𝓞 L)⁰ (y ^ 2) := by
              rw [hy_eq, sq, FractionalIdeal.spanSingleton_mul_spanSingleton, sq]
            have h2 : (I.1 * I₀.1⁻¹) ^ 2 =
                FractionalIdeal.spanSingleton (𝓞 L)⁰ (x.1 * x₀.1⁻¹) := by
              rw [mul_pow, inv_pow, hI_sq, hI₀_sq, FractionalIdeal.spanSingleton_inv,
                FractionalIdeal.spanSingleton_mul_spanSingleton]
            have h3 : FractionalIdeal.spanSingleton (𝓞 L)⁰ (x.1 * x₀.1⁻¹) =
                FractionalIdeal.spanSingleton (𝓞 L)⁰ (y ^ 2) := h2.symm.trans h1
            have h4 : FractionalIdeal.spanSingleton (𝓞 L)⁰ ((x * x₀⁻¹ * (yU ^ 2)⁻¹).1) =
                FractionalIdeal.spanSingleton (𝓞 L)⁰ (x.1 * x₀.1⁻¹) *
                (FractionalIdeal.spanSingleton (𝓞 L)⁰ (y ^ 2))⁻¹ := by
              rw [FractionalIdeal.spanSingleton_inv,
                FractionalIdeal.spanSingleton_mul_spanSingleton]
              congr 1
              simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
                yU, Units.val_mk0]
            rw [h4, h3, mul_inv_cancel₀]
            rw [FractionalIdeal.spanSingleton_ne_zero_iff]
            exact pow_ne_zero 2 hy_ne
          let z : Lˣ := x * x₀⁻¹ * (yU ^ 2)⁻¹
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
          refine ⟨QuotientGroup.mk (s := sqSubgroup L)
              (Units.map (algebraMap (𝓞 L) L).toMonoidHom u), ⟨u, rfl⟩, ?_⟩
          dsimp only
          rw [hu_val, ← hx₀_q, ← hx_q, ← QuotientGroup.mk_mul]
          dsimp only [z]
          have hmul : x₀ * (x * x₀⁻¹ * (yU ^ 2)⁻¹) = x * (yU⁻¹) ^ 2 := by
            rw [← mul_assoc, ← mul_assoc, mul_comm x₀ x, mul_assoc x x₀ x₀⁻¹, mul_inv_cancel,
              mul_one, inv_pow]
          rw [hmul, QuotientGroup.mk_mul]
          have hsq : QuotientGroup.mk (s := sqSubgroup L) ((yU⁻¹) ^ 2) = 1 := by
            rw [QuotientGroup.eq_one_iff]; exact ⟨yU⁻¹, rfl⟩
          rw [hsq]
          exact mul_one (QuotientGroup.mk (s := sqSubgroup L) x)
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
  let par : H_S → (S → ZMod 2) := fun q v =>
    ((WithZero.log (v.1.valuation L (Classical.choose q.2).1) : ℤ) : ZMod 2)
  have hfib_S : ∀ p : S → ZMod 2, (par ⁻¹' {p}).Finite := by
    intro p
    by_cases hne : (par ⁻¹' {p}).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      let x₀ := Classical.choose q₀.2
      have hx₀_q : QuotientGroup.mk (s := sqSubgroup L) x₀ = q₀.1 := (Classical.choose_spec q₀.2).1
      have hx₀_S : ∀ v, v ∉ S → Even (WithZero.log (v.valuation L x₀.1)) :=
        (Classical.choose_spec q₀.2).2
      have hsub : Subtype.val '' (par ⁻¹' {p}) ⊆ (fun r => q₀.1 * r) '' H0 := by
        rintro _ ⟨q, hq, rfl⟩
        let x := Classical.choose q.2
        have hx_q : QuotientGroup.mk (s := sqSubgroup L) x = q.1 := (Classical.choose_spec q.2).1
        have hx_S : ∀ v, v ∉ S → Even (WithZero.log (v.valuation L x.1)) :=
          (Classical.choose_spec q.2).2
        refine ⟨QuotientGroup.mk (s := sqSubgroup L) (x * x₀⁻¹), ?_, ?_⟩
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
                WithZero.log (v.valuation L x₀.1) : ℤ) : ZMod 2) = 0 := by
              push_cast
              exact sub_eq_zero.mpr hp_eq
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
            rcases hmod with ⟨k, hk⟩
            exact ⟨k, by omega⟩
          · rcases hx_S v hv with ⟨k₁, hk₁⟩
            rcases hx₀_S v hv with ⟨k₂, hk₂⟩
            exact ⟨k₁ - k₂, by omega⟩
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
    have : (Set.univ : Set H_S) = ⋃ p : S → ZMod 2, par ⁻¹' {p} := by
      ext q; simp
    exact Set.finite_univ_iff.mp (this ▸ Set.finite_iUnion hfib_S)
  exact Set.finite_coe_iff.mp this

end SelmerUnits

/- ### Part 7: Local Unramifiedness & Finiteness of `Sel_2(W)` -/

section Sel2Finite

open IsDedekindDomain NumberField
open scoped WithZero nonZeroDivisors

/-- Exact base change `W ⁄ AlgebraicClosure ℚ` matching `W.galoisRepresentation.V`
(using `AlgebraicClosure.instAlgebra ℚ` to avoid the `DivisionRing.toRatAlgebra` diamond). -/
private noncomputable abbrev baseChangeK (W : Affine ℚ) : Affine (AlgebraicClosure ℚ) :=
  @WeierstrassCurve.Affine.baseChange ℚ _ W (AlgebraicClosure ℚ) _ (AlgebraicClosure.instAlgebra ℚ)

/-- Short Weierstrass equation for the base change of `E.quadraticTwist d` to `AlgebraicClosure ℚ`
using the exact `AlgebraicClosure.instAlgebra ℚ` instance from `galoisRepresentation`. -/
private lemma twist_baseChange_eq (E : RatEllipticCurve) (d : ℤ) :
    @WeierstrassCurve.Affine.baseChange ℚ _ (E.quadraticTwist d) (AlgebraicClosure ℚ) _
      (AlgebraicClosure.instAlgebra ℚ) =
    ({ a₁ := 0, a₂ := 0, a₃ := 0,
       a₄ := ((d ^ 2 * E.A : ℤ) : AlgebraicClosure ℚ),
       a₆ := ((d ^ 3 * E.B : ℤ) : AlgebraicClosure ℚ) } :
      WeierstrassCurve (AlgebraicClosure ℚ)).toAffine := by
  ext <;> simp [RatEllipticCurve.quadraticTwist]

/-- Structure of `W[2]` for a short Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)`. -/
private lemma two_torsion_structure (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0)
    (e₁ e₂ e₃ : K)
    (hpoly : ∀ x : K, x ^ 3 + ((d ^ 2 * E.A : ℤ) : K) * x + ((d ^ 3 * E.B : ℤ) : K) =
      (x - e₁) * (x - e₂) * (x - e₃))
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃) :
    let W := E.quadraticTwist d
    ∃ (T₁ T₂ T₃ : torsionSub W 2) (χ : torsionSub W 2 → ℤˣ),
      (∃ h₁ : (baseChangeK W).Nonsingular e₁ 0, T₁.1 = Affine.Point.some e₁ 0 h₁) ∧
      (∃ h₂ : (baseChangeK W).Nonsingular e₂ 0, T₂.1 = Affine.Point.some e₂ 0 h₂) ∧
      (∃ h₃ : (baseChangeK W).Nonsingular e₃ 0, T₃.1 = Affine.Point.some e₃ 0 h₃) ∧
      (∀ T : torsionSub W 2, T = 0 ∨ T = T₁ ∨ T = T₂ ∨ T = T₃) ∧
      χ 0 = 1 ∧ χ T₁ = 1 ∧ χ T₂ = -1 ∧ χ T₃ = -1 ∧
      (∀ A B : torsionSub W 2, χ (A + B) = χ A * χ B) := by
  intro W
  let a : AlgebraicClosure ℚ := ((d ^ 2 * E.A : ℤ) : AlgebraicClosure ℚ)
  let b : AlgebraicClosure ℚ := ((d ^ 3 * E.B : ℤ) : AlgebraicClosure ℚ)
  have hWK : @WeierstrassCurve.Affine.baseChange ℚ _ W (AlgebraicClosure ℚ) _
      (AlgebraicClosure.instAlgebra ℚ) =
      ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } :
        WeierstrassCurve (AlgebraicClosure ℚ)).toAffine :=
    twist_baseChange_eq E d
  have hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hq : 4 * (d ^ 2 * E.A) ^ 3 + 27 * (d ^ 3 * E.B) ^ 2 ≠ 0 := by
      have : 4 * (d ^ 2 * E.A) ^ 3 + 27 * (d ^ 3 * E.B) ^ 2 =
          d ^ 6 * (4 * E.A ^ 3 + 27 * E.B ^ 2) := by ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero 6 hd) E.Δ_ne_zero
    have : 4 * a ^ 3 + 27 * b ^ 2 =
        ((4 * (d ^ 2 * E.A) ^ 3 + 27 * (d ^ 3 * E.B) ^ 2 : ℤ) : AlgebraicClosure ℚ) := by
      simp [a, b]
    rw [this]
    exact_mod_cast hq
  have mkT : ∀ e : AlgebraicClosure ℚ, (0 : AlgebraicClosure ℚ) ^ 2 = e ^ 3 + a * e + b →
      ∃ T : torsionSub W 2, ∃ h : (baseChangeK W).Nonsingular e 0,
        T.1 = Affine.Point.some e 0 h := by
    intro e he
    have hns : (baseChangeK W).Nonsingular e 0 := by
      dsimp only [baseChangeK]; rw [hWK]; exact short_weierstrass_nonsingular a b hΔ e 0 he
    have h2T : (2 : ℕ) • (Affine.Point.some e 0 hns : W.galoisRepresentation.V) = 0 := by
      rw [two_nsmul]
      apply Affine.Point.add_self_of_Y_eq
      rw [hWK]; simp [Affine.negY]
    exact ⟨⟨Affine.Point.some e 0 hns, h2T⟩, hns, rfl⟩
  obtain ⟨T₁, h₁, hT₁⟩ := mkT e₁ (by rw [hpoly e₁]; ring)
  obtain ⟨T₂, h₂, hT₂⟩ := mkT e₂ (by rw [hpoly e₂]; ring)
  obtain ⟨T₃, h₃, hT₃⟩ := mkT e₃ (by rw [hpoly e₃]; ring)
  have hall : ∀ T : torsionSub W 2, T = 0 ∨ T = T₁ ∨ T = T₂ ∨ T = T₃ := by
    intro T
    rcases hT : T.1 with _ | ⟨x, y, hP⟩
    · left; exact Subtype.ext hT
    · have h2 : (Affine.Point.some x y hP : (baseChangeK W).Point) +
          Affine.Point.some x y hP = 0 := by
        have ht2 : (2 : ℕ) • T.1 = 0 := T.2
        rw [two_nsmul, hT] at ht2
        exact ht2
      have hy0 : y = 0 := by
        by_contra hyne
        have hneY : y ≠ (baseChangeK W).negY x y := by
          dsimp only [baseChangeK]; rw [hWK]; simp only [Affine.negY, zero_mul, sub_zero]
          intro heq
          have h2y : (2 : AlgebraicClosure ℚ) * y = 0 := by linear_combination heq
          exact hyne ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
        rw [Affine.Point.add_self_of_Y_ne hneY] at h2
        exact Affine.Point.some_ne_zero _ h2
      have hEq : y ^ 2 = x ^ 3 + a * x + b := by
        have h1 := hP.left
        rw [hWK] at h1
        exact (short_weierstrass_eq a b x y).mp h1
      rw [hy0, hpoly x] at hEq
      have hzero : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by linear_combination -hEq
      rcases mul_eq_zero.mp hzero with h12' | hx3
      · rcases mul_eq_zero.mp h12' with hx1 | hx2
        · right; left; apply Subtype.ext; rw [hT, hT₁]; subst hy0
          have : x = e₁ := sub_eq_zero.mp hx1
          subst this; rfl
        · right; right; left; apply Subtype.ext; rw [hT, hT₂]; subst hy0
          have : x = e₂ := sub_eq_zero.mp hx2
          subst this; rfl
      · right; right; right; apply Subtype.ext; rw [hT, hT₃]; subst hy0
        have : x = e₃ := sub_eq_zero.mp hx3
        subst this; rfl
  have hT1_ne0 : T₁ ≠ 0 := fun h => Affine.Point.some_ne_zero _ (hT₁.symm.trans (congrArg Subtype.val h))
  have hT2_ne0 : T₂ ≠ 0 := fun h => Affine.Point.some_ne_zero _ (hT₂.symm.trans (congrArg Subtype.val h))
  have hT3_ne0 : T₃ ≠ 0 := fun h => Affine.Point.some_ne_zero _ (hT₃.symm.trans (congrArg Subtype.val h))
  have hT12 : T₁ ≠ T₂ := fun h => h12 (Affine.Point.some.inj (hT₁.symm.trans ((congrArg Subtype.val h).trans hT₂))).1
  have hT13 : T₁ ≠ T₃ := fun h => h13 (Affine.Point.some.inj (hT₁.symm.trans ((congrArg Subtype.val h).trans hT₃))).1
  have hself : ∀ T : torsionSub W 2, T + T = 0 := fun T => by
    apply Subtype.ext
    have ht2 : (2 : ℕ) • T.1 = 0 := T.2
    rwa [two_nsmul] at ht2
  have h12_3 : T₁ + T₂ = T₃ := by
    rcases hall (T₁ + T₂) with h0 | h1' | h2' | h3'
    · exfalso; apply hT12
      have : T₁ = T₁ + (T₁ + T₂) := by rw [h0, add_zero]
      rw [← add_assoc, hself, zero_add] at this
      exact this
    · exfalso; apply hT2_ne0
      have : T₁ + T₂ = T₁ + 0 := by rw [add_zero]; exact h1'
      exact add_left_cancel this
    · exfalso; apply hT1_ne0
      have : T₁ + T₂ = 0 + T₂ := by rw [zero_add]; exact h2'
      exact add_right_cancel this
    · exact h3'
  have h13_2 : T₁ + T₃ = T₂ := by rw [← h12_3, ← add_assoc, hself, zero_add]
  have h23_1 : T₂ + T₃ = T₁ := by rw [← h12_3, add_comm T₁ T₂, ← add_assoc, hself, zero_add]
  have h21_3 : T₂ + T₁ = T₃ := by rw [add_comm, h12_3]
  have h31_2 : T₃ + T₁ = T₂ := by rw [add_comm, h13_2]
  have h32_1 : T₃ + T₂ = T₁ := by rw [add_comm, h23_1]
  let χ : torsionSub W 2 → ℤˣ := fun T => if T = 0 ∨ T = T₁ then 1 else -1
  refine ⟨T₁, T₂, T₃, χ, ⟨h₁, hT₁⟩, ⟨h₂, hT₂⟩, ⟨h₃, hT₃⟩, hall,
    by simp [χ], by simp [χ],
    by simp [χ, hT2_ne0, hT12.symm], by simp [χ, hT3_ne0, hT13.symm], ?_⟩
  intro A B
  rcases hall A with hA | hA | hA | hA <;>
    rcases hall B with hB | hB | hB | hB <;>
    rw [hA, hB] <;>
    simp [χ, hself, h12_3, h13_2, h23_1, h21_3, h31_2, h32_1,
      hT2_ne0, hT3_ne0, hT12.symm, hT13.symm]

/-- Helper: point addition `(x, y) + (e, 0)` on `y² = x³ + ax + b` when `y ≠ 0`. -/
private lemma add_two_torsion_coords (W' : Affine K) (a b e x y : K)
    (hWK : W' =
      ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve K).toAffine)
    (hQ : W'.Nonsingular x y)
    (hT : W'.Nonsingular e 0)
    (hy : y ≠ 0) :
    let s := y / (x - e)
    let x' := s ^ 2 - x - e
    let y' := -(s * (x' - x) + y)
    ∃ hQ' : W'.Nonsingular x' y',
      (Affine.Point.some x y hQ : W'.Point) +
        Affine.Point.some e 0 hT = Affine.Point.some x' y' hQ' := by
  intro s x' y'
  have hxne : x ≠ e := by
    intro rfl
    have h1 := hQ.left; have h2 := hT.left
    rw [hWK] at h1 h2
    have heq1 := (short_weierstrass_eq a b x y).mp h1
    have heq2 := (short_weierstrass_eq a b x 0).mp h2
    have : y ^ 2 = 0 := by linear_combination heq1 - heq2
    exact hy (sq_eq_zero_iff.mp this)
  have hadd := Affine.Point.add_of_X_ne (h₁ := hQ) (h₂ := hT) hxne
  have hsl : W'.slope x e y 0 = s := by
    rw [hWK]; simp [Affine.slope, hxne, s]
  have hx_eq : W'.addX x e (W'.slope x e y 0) = x' := by
    rw [hsl, hWK]; simp [Affine.addX, x']
  have hy_eq : W'.addY x e y (W'.slope x e y 0) = y' := by
    rw [hsl, hWK]; simp [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, x', y']
  have hns : W'.Nonsingular x' y' := by
    have h0 := W'.nonsingular_add hQ hT (fun h => hxne h.1)
    rwa [hx_eq, hy_eq] at h0
  refine ⟨hns, ?_⟩
  rw [hadd]
  congr 1

/-- Cocycle multiplication identity for 1-cocycles in `torsionRep W 2`. -/
private lemma cocycle1_mul (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z = 0)
    (g h : Gℚ) :
    (z.1 1) (g * h) = (z.1 1) g + (torsionRep W 2).ρ g ((z.1 1) h) := by
  have hd12 : (((((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z).1 1) g) (g * h) = 0 := by
    rw [hz]; rfl
  rw [d12_eval] at hd12
  have hinv := DFunLike.ext_iff.mp
    (DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp z.2 g) g) (g * h)
  have hgh : (z.1 g) (g * h) = (torsionRep W 2).ρ g ((z.1 1) h) := by
    have h1 : (z.1 g) (g * h) =
        (torsionRep W 2).ρ g ((z.1 (g⁻¹ * g)) (g⁻¹ * (g * h))) := hinv.symm
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using h1
  rw [hgh] at hd12
  calc (z.1 1) (g * h)
      = (z.1 1) (g * h) + (((torsionRep W 2).ρ g ((z.1 1) h) - (z.1 1) (g * h)) + (z.1 1) g) := by
        rw [hd12, add_zero]
    _ = (z.1 1) g + (torsionRep W 2).ρ g ((z.1 1) h) := by abel

/-- Normalization `z(1, 1) = 0` for 1-cocycles in `torsionRep W 2`. -/
private lemma cocycle1_one (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z = 0) :
    (z.1 1) 1 = 0 := by
  have h1 := cocycle1_mul W z hz 1 1
  rw [mul_one] at h1
  have hr1 : (torsionRep W 2).ρ 1 ((z.1 1) 1) = (z.1 1) 1 := Subtype.ext (rho_one W _)
  rw [hr1] at h1
  have h2 : (z.1 1) 1 + 0 = (z.1 1) 1 + (z.1 1) 1 := by rw [add_zero]; exact h1
  exact (add_left_cancel h2).symm

/-- Standalone diamond-free lift characterizing `Field.absoluteGaloisGroup.map f`. -/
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

/-- Valuation on `w.adicCompletion L` agrees with `w.valuation L` on `algebraMap L _`. -/
private lemma valued_adicCompletion_algebraMap (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Valued.v (algebraMap L (w.adicCompletion L) x) = w.valuation L x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x

/-- Canonical continuous ring map `(w.under (𝓞 ℚ)).adicCompletion ℚ →+* w.adicCompletion L`
defined as an opaque top-level definition to prevent `whnf` unfolding of `Completion.mapRingHom`. -/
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

/-- Auxiliary embedding of `w.adicCompletion L` into `AlgebraicClosure (v.adicCompletion ℚ)`
parameterized by opaque algebra/topology instances so `whnf` never unfolds `Completion.mapRingHom`. -/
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
  refine ⟨ψ.toRingHom, ?_, ?_⟩
  · intro q
    let f1 : ℚ →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ) :=
      ψ.toRingHom.comp (algebraMap ℚ (w.adicCompletion L))
    let f2 : ℚ →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ) :=
      (algebraMap ((w.under (𝓞 ℚ)).adicCompletion ℚ)
        (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))).comp
        (@algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ) _ _
          (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (w.under (𝓞 ℚ))))
    exact RingHom.congr_fun (Subsingleton.elim f1 f2) q
  · intro t ht
    let Fw : IntermediateField Qv (AlgebraicClosure Qv) := AlgHom.fieldRange ψ
    have hmem : t ∈ Fw := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup Fw]
      intro ⟨σ, hσ⟩
      exact ht σ (fun x => hσ ⟨ψ x, ⟨x, rfl⟩⟩)
    exact hmem

/-- Embed `w.adicCompletion L` into `AlgebraicClosure (v.adicCompletion ℚ)` over `ℚ`,
together with Galois descent from `AlgebraicClosure (v.adicCompletion ℚ)` back to
`w.adicCompletion L`. -/
private lemma exists_adicCompletion_embed (L : Type*) [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
    ∃ ψ : w.adicCompletion L →+* AlgebraicClosure (v.adicCompletion ℚ),
      (∀ q : ℚ, ψ (algebraMap ℚ (w.adicCompletion L) q) =
        algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
          (algebraMap ℚ (v.adicCompletion ℚ) q)) ∧
      (∀ t : AlgebraicClosure (v.adicCompletion ℚ),
        (∀ σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) → σ.toAlgHom t = t) →
        ∃ r : w.adicCompletion L, ψ r = t) :=
  @exists_adicCompletion_embed_aux L _ _ w
    (adicCompletionMap L w).toAlgebra
    (continuousSMul_of_ringHom (adicCompletionMap L w) (adicCompletionMap_continuous L w))
    (isScalarTower_of_ringHom (adicCompletionMap L w) (adicCompletionMap_rat L w))

/-- Auxiliary conjugation of `ιv : K →+* AlgebraicClosure Qv` by `τ ∈ Gℚ` parameterized by an
opaque `[Algebra ℚ (AlgebraicClosure Qv)]` instance. -/
private lemma exists_galois_conj_of_embed_aux (E : RatEllipticCurve) {d : ℤ}
    (e₁ e₂ e₃ : K)
    (hpoly : ∀ x : K, x ^ 3 + ((d ^ 2 * E.A : ℤ) : K) * x + ((d ^ 3 * E.B : ℤ) : K) =
      (x - e₁) * (x - e₂) * (x - e₃))
    (hsum : e₁ + e₂ + e₃ = 0)
    (hpair : e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = ((d ^ 2 * E.A : ℤ) : K))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [NumberField L]
    (hL_eq : L = IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)))
    (he1L : e₁ ∈ L) (he2L : e₂ ∈ L) (he3L : e₃ ∈ L)
    (w : HeightOneSpectrum (𝓞 L))
    [Algebra ℚ (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))]
    (ψ : w.adicCompletion L →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (hψ_rat : ∀ q : ℚ, ψ (algebraMap ℚ (w.adicCompletion L) q) =
      algebraMap ℚ (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ)) q)
    (ιv_ring : AlgebraicClosure ℚ →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (hιv_rat : ∀ q : ℚ, ιv_ring (algebraMap ℚ (AlgebraicClosure ℚ) q) =
      algebraMap ℚ (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ)) q) :
    ∃ τ : Gℚ, ∀ x : L, ιv_ring (τ.toAlgHom x.1) = ψ (algebraMap L (w.adicCompletion L) x) := by
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  let Qv := v.adicCompletion ℚ
  let Lw := w.adicCompletion L
  let ιv : K →ₐ[ℚ] AlgebraicClosure Qv :=
    { toRingHom := ιv_ring
      commutes' := hιv_rat }
  let f2 : L →ₐ[ℚ] AlgebraicClosure Qv :=
    { toRingHom := ψ.comp (algebraMap L Lw)
      commutes' := fun q => by
        change ψ (algebraMap L Lw (algebraMap ℚ L q)) = algebraMap ℚ (AlgebraicClosure Qv) q
        rw [← IsScalarTower.algebraMap_apply ℚ L Lw, hψ_rat q] }
  have hfact : ∀ t : AlgebraicClosure Qv,
      t ^ 3 + ((d ^ 2 * E.A : ℤ) : AlgebraicClosure Qv) * t +
        ((d ^ 3 * E.B : ℤ) : AlgebraicClosure Qv) =
        (t - ιv e₁) * (t - ιv e₂) * (t - ιv e₃) := by
    intro t
    have h1 : ιv e₁ + ιv e₂ + ιv e₃ = 0 := by
      rw [← map_add, ← map_add, hsum, map_zero]
    have h2 : ιv e₁ * ιv e₂ + ιv e₂ * ιv e₃ + ιv e₃ * ιv e₁ =
        ((d ^ 2 * E.A : ℤ) : AlgebraicClosure Qv) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, hpair, map_intCast]
    have h3 : ιv e₁ * ιv e₂ * ιv e₃ = -((d ^ 3 * E.B : ℤ) : AlgebraicClosure Qv) := by
      have hp0 : e₁ * e₂ * e₃ = -((d ^ 3 * E.B : ℤ) : K) := by linear_combination hpoly 0
      rw [← map_mul, ← map_mul, hp0, map_neg, map_intCast]
    linear_combination t * (-h2) + h3 + t ^ 2 * h1
  have hroot_mem : ∀ (e : K) (heL : e ∈ L),
      e ^ 3 + ((d ^ 2 * E.A : ℤ) : K) * e + ((d ^ 3 * E.B : ℤ) : K) = 0 →
      f2 ⟨e, heL⟩ ∈ AlgHom.fieldRange ιv := by
    intro e heL he0
    have h0 : (⟨e, heL⟩ : L) ^ 3 + ((d ^ 2 * E.A : ℤ) : L) * ⟨e, heL⟩ +
        ((d ^ 3 * E.B : ℤ) : L) = 0 := by
      apply Subtype.ext
      change e ^ 3 + ((d ^ 2 * E.A : ℤ) : K) * e + ((d ^ 3 * E.B : ℤ) : K) = 0
      exact he0
    have hroot : f2 ⟨e, heL⟩ ^ 3 + ((d ^ 2 * E.A : ℤ) : AlgebraicClosure Qv) * f2 ⟨e, heL⟩ +
        ((d ^ 3 * E.B : ℤ) : AlgebraicClosure Qv) = 0 := by
      have := congrArg f2 h0
      simpa only [map_add, map_mul, map_pow, map_intCast, map_zero] using this
    rw [hfact] at hroot
    rcases mul_eq_zero.mp hroot with h12' | h3'
    · rcases mul_eq_zero.mp h12' with h1' | h2'
      · exact ⟨e₁, (sub_eq_zero.mp h1').symm⟩
      · exact ⟨e₂, (sub_eq_zero.mp h2').symm⟩
    · exact ⟨e₃, (sub_eq_zero.mp h3').symm⟩
  have hf2_in_img : ∀ x : L, ∃ r : K, ιv r = f2 x := by
    have hle : IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)) ≤
        (IntermediateField.comap f2 (AlgHom.fieldRange ιv)).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      rcases hr with hr | hr | hr
      · rw [hr]; exact ⟨⟨e₁, he1L⟩, hroot_mem e₁ he1L (by rw [hpoly e₁]; ring), rfl⟩
      · rw [hr]; exact ⟨⟨e₂, he2L⟩, hroot_mem e₂ he2L (by rw [hpoly e₂]; ring), rfl⟩
      · rw [hr]; exact ⟨⟨e₃, he3L⟩, hroot_mem e₃ he3L (by rw [hpoly e₃]; ring), rfl⟩
    intro x
    have hx' : x.1 ∈ IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)) :=
      hL_eq ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hle hx'
    have : y = x := Subtype.ext hyx
    subst this
    exact hy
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

/-- Conjugate `ιv : K →+* AlgebraicClosure Qv` by `τ ∈ Gℚ` so `ιv ∘ τ|_L = ψ ∘ (L ↪ Lw)`. -/
private lemma exists_galois_conj_of_embed (E : RatEllipticCurve) {d : ℤ}
    (e₁ e₂ e₃ : K)
    (hpoly : ∀ x : K, x ^ 3 + ((d ^ 2 * E.A : ℤ) : K) * x + ((d ^ 3 * E.B : ℤ) : K) =
      (x - e₁) * (x - e₂) * (x - e₃))
    (hsum : e₁ + e₂ + e₃ = 0)
    (hpair : e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = ((d ^ 2 * E.A : ℤ) : K))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [NumberField L]
    (hL_eq : L = IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)))
    (he1L : e₁ ∈ L) (he2L : e₂ ∈ L) (he3L : e₃ ∈ L)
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
  @exists_galois_conj_of_embed_aux E d e₁ e₂ e₃ hpoly hsum hpair L _ _ hL_eq he1L he2L he3L w
    instAlg ψ hψ_rat ιv_ring hιv_rat

/-- Direct explicit pullback of a 1-cochain in `torsionRep W 2` along `φ : H →ₜ* Gℚ` into
`TopRep.res φ.toMonoidHom W.galoisRepresentation`, avoiding `cochainsMap` `whnf` blowup. -/
private noncomputable def res1Cochain {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (W : Affine ℚ) (φ : H →ₜ* Gℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1) :
    (TopRep.homogeneousCochains (TopRep.res φ.toMonoidHom W.galoisRepresentation)).X 1 :=
  let inc : C((torsionRep W 2).V, W.galoisRepresentation.V) :=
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
    (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z = 0) :
    ((TopRep.homogeneousCochains (TopRep.res φ.toMonoidHom W.galoisRepresentation)).d 1 2).hom
      (res1Cochain W φ z) = 0 := by
  apply Subtype.ext; ext g₀ g₁ g₂
  change (((((TopRep.homogeneousCochains (TopRep.res φ.toMonoidHom W.galoisRepresentation)).d 1 2).hom
    (res1Cochain W φ z)).1 g₀) g₁) g₂ = 0
  rw [d12_eval]
  have hd : (((((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z).1 (φ g₀)) (φ g₁))
      (φ g₂) = 0 := by
    rw [hz]; rfl
  rw [d12_eval] at hd
  change (((z.1 (φ g₁)) (φ g₂) - (z.1 (φ g₀)) (φ g₂)) + (z.1 (φ g₀)) (φ g₁)).1 = (0 : torsionSub W 2).1
  exact congrArg Subtype.val hd

/-- Direct inclusion of a 1-cochain from `torsionRep W 2` into `W.galoisRepresentation`. -/
private noncomputable def incl1Cochain (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1) :
    (TopRep.homogeneousCochains W.galoisRepresentation).X 1 :=
  let inc : C((torsionRep W 2).V, W.galoisRepresentation.V) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  ⟨⟨fun g₀ => inc.comp (z.1 g₀),
      (ContinuousMap.continuous_postcomp inc).comp z.1.continuous⟩,
    (ContRepresentation.mem_invariants _).mpr fun g => by
      ext g₀ g₁
      have hinv := DFunLike.ext_iff.mp
        (DFunLike.ext_iff.mp (ContRepresentation.mem_invariants _ |>.mp z.2 g) g₀) g₁
      exact congrArg Subtype.val hinv⟩

private lemma incl1Cochain_d12 (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z = 0) :
    ((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom (incl1Cochain W z) = 0 := by
  apply Subtype.ext; ext g₀ g₁ g₂
  change (((((TopRep.homogeneousCochains W.galoisRepresentation).d 1 2).hom
    (incl1Cochain W z)).1 g₀) g₁) g₂ = 0
  rw [d12_eval]
  have hd : (((((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z).1 g₀) g₁) g₂ = 0 := by
    rw [hz]; rfl
  rw [d12_eval] at hd
  change (((z.1 g₁) g₂ - (z.1 g₀) g₂) + (z.1 g₀) g₁).1 = (0 : torsionSub W 2).1
  exact congrArg Subtype.val hd

/-- The restricted 1-cocycle `res1Cochain W φv z` represents `0` in `H^1(G_{ℚ_v}, W(ℚ̄))`. -/
private lemma sel2_local_mkH1_eq_zero (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z = 0)
    (hsel : mkH1 (torsionRep W 2) z hz ∈ sel2Of W)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let Qv := v.adicCompletion ℚ
    let φv : Field.absoluteGaloisGroup Qv →ₜ* Gℚ :=
      Field.absoluteGaloisGroup.map (algebraMap ℚ Qv)
    mkH1 (TopRep.res φv.toMonoidHom W.galoisRepresentation)
      (res1Cochain W φv z) (res1Cochain_d12 W φv z hz) = 0 := by
  intro Qv φv
  have hloc_zero : (ContinuousCohomology.map φv (𝟙 _) 1).hom
      ((ContinuousCohomology.map idG (torsionIncl W 2) 1).hom
        (mkH1 (torsionRep W 2) z hz)) = 0 :=
    AddSubgroup.mem_iInf.mp (AddSubgroup.mem_inf.mp hsel).2 v
  have h1 := map_mkH1 idG (torsionIncl W 2) z hz
    (incl1Cochain W z) (incl1Cochain_d12 W z hz) (fun _ _ => rfl)
  have h2 := map_mkH1 φv (𝟙 (TopRep.res φv.toMonoidHom W.galoisRepresentation))
    (incl1Cochain W z) (incl1Cochain_d12 W z hz)
    (res1Cochain W φv z) (res1Cochain_d12 W φv z hz) (fun _ _ => rfl)
  rw [← h2, ← h1]
  exact hloc_zero

/-- Unpack local triviality of a 2-Selmer 1-cocycle at a finite place `v` of `ℚ`. -/
private lemma sel2_local_coboundary (W : Affine ℚ)
    (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z = 0)
    (hsel : mkH1 (torsionRep W 2) z hz ∈ sel2Of W)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let Qv := v.adicCompletion ℚ
    let φv : Field.absoluteGaloisGroup Qv →ₜ* Gℚ :=
      Field.absoluteGaloisGroup.map (algebraMap ℚ Qv)
    ∃ Qv_pt : W.galoisRepresentation.V,
      ∀ σ : Field.absoluteGaloisGroup Qv,
        ((z.1 1) (φv σ)).1 = W.galoisRepresentation.ρ (φv σ) Qv_pt - Qv_pt := by
  intro Qv φv
  have hzv_zero := sel2_local_mkH1_eq_zero W z hz hsel v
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

/-- Local trivialization and conjugation of a 2-Selmer 1-cocycle at a finite place `w` of `L`. -/
private lemma sel2_local_lift (E : RatEllipticCurve) {d : ℤ}
    (e₁ e₂ e₃ : K)
    (hpoly : ∀ x : K, x ^ 3 + ((d ^ 2 * E.A : ℤ) : K) * x + ((d ^ 3 * E.B : ℤ) : K) =
      (x - e₁) * (x - e₂) * (x - e₃))
    (hsum : e₁ + e₂ + e₃ = 0)
    (hpair : e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = ((d ^ 2 * E.A : ℤ) : K))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [NumberField L]
    (hL_eq : L = IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)))
    (he1L : e₁ ∈ L) (he2L : e₂ ∈ L) (he3L : e₃ ∈ L)
    (z : (TopRep.homogeneousCochains (torsionRep (E.quadraticTwist d) 2)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep (E.quadraticTwist d) 2)).d 1 2).hom z = 0)
    (hsel : mkH1 (torsionRep (E.quadraticTwist d) 2) z hz ∈ sel2Of (E.quadraticTwist d))
    (w : HeightOneSpectrum (𝓞 L))
    (ψ : w.adicCompletion L →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (hψ_rat : ∀ q : ℚ, ψ (algebraMap ℚ (w.adicCompletion L) q) =
      algebraMap ((w.under (𝓞 ℚ)).adicCompletion ℚ)
        (AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
        (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ) q))
    (hψ_desc : ∀ t : AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ),
      (∀ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
        (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) → σ.toAlgHom t = t) →
      ∃ r : w.adicCompletion L, ψ r = t) :
    let W := E.quadraticTwist d
    let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
    let Qv := v.adicCompletion ℚ
    let Lw := w.adicCompletion L
    let φv : Field.absoluteGaloisGroup Qv →ₜ* Gℚ :=
      Field.absoluteGaloisGroup.map (algebraMap ℚ Qv)
    ∃ (ιv : K →+* AlgebraicClosure Qv) (τ : Gℚ) (Q' : W.galoisRepresentation.V),
      (∀ x : L, ιv (τ.toAlgHom x.1) = ψ (algebraMap L Lw x)) ∧
      (∀ σ : Field.absoluteGaloisGroup Qv,
        (∀ x : Lw, σ.toAlgHom (ψ x) = ψ x) →
        ∃ g : L.fixingSubgroup, g.1 = τ⁻¹ * φv σ * τ ∧
          ((z.1 1) g.1).1 = W.galoisRepresentation.ρ g.1 Q' - Q') ∧
      (∀ t : K,
        (∀ g : L.fixingSubgroup,
          (∃ σ : Field.absoluteGaloisGroup Qv,
            (∀ x : Lw, σ.toAlgHom (ψ x) = ψ x) ∧ g.1 = τ⁻¹ * φv σ * τ) →
          g.1.toAlgHom t = t) →
        ∃ r : Lw, ψ r = ιv (τ.toAlgHom t)) := by
  intro W v Qv Lw φv
  obtain ⟨ιv_ring, hιv_rat, hφv_comm⟩ :=
    absoluteGaloisGroup_map_lift ℚ Qv (algebraMap ℚ Qv)
  obtain ⟨τ, hτ⟩ := exists_galois_conj_of_embed E e₁ e₂ e₃ hpoly hsum hpair
    L hL_eq he1L he2L he3L w ψ hψ_rat ιv_ring hιv_rat
  obtain ⟨Qv_pt, hcocycle_loc⟩ := sel2_local_coboundary W z hz hsel v
  have hc_mul : ∀ g h : Gℚ,
      ((z.1 1) (g * h)).1 = ((z.1 1) g).1 + W.galoisRepresentation.ρ g (((z.1 1) h).1) :=
    fun g h => congrArg Subtype.val (cocycle1_mul W z hz g h)
  let Q' : W.galoisRepresentation.V := W.galoisRepresentation.ρ τ⁻¹ (Qv_pt + ((z.1 1) τ).1)
  have hQ'_cocycle : ∀ σ : Field.absoluteGaloisGroup Qv,
      (∀ x : Lw, σ.toAlgHom (ψ x) = ψ x) →
      ∃ g : L.fixingSubgroup, g.1 = τ⁻¹ * φv σ * τ ∧
        ((z.1 1) g.1).1 = W.galoisRepresentation.ρ g.1 Q' - Q' := by
    intro σ hσ
    let g0 : Gℚ := τ⁻¹ * φv σ * τ
    have hg0_mem : g0 ∈ L.fixingSubgroup := by
      intro ⟨x, hx⟩
      change (τ⁻¹ * φv σ * τ).toAlgHom x = x
      apply ιv_ring.injective
      have hstep : ιv_ring ((φv σ).toAlgHom (τ.toAlgHom x)) = ιv_ring (τ.toAlgHom x) := by
        rw [hφv_comm σ (τ.toAlgHom x), hτ ⟨x, hx⟩, hσ (algebraMap L Lw ⟨x, hx⟩)]
      have hstep2 : (φv σ).toAlgHom (τ.toAlgHom x) = τ.toAlgHom x := ιv_ring.injective hstep
      have hact : (τ⁻¹ * φv σ * τ).toAlgHom x =
          τ⁻¹.toAlgHom ((φv σ).toAlgHom (τ.toAlgHom x)) := rfl
      rw [hact, hstep2]
      have hcancel : τ⁻¹.toAlgHom (τ.toAlgHom x) = (τ⁻¹ * τ).toAlgHom x := rfl
      rw [hcancel, inv_mul_cancel]
      rfl
    refine ⟨⟨g0, hg0_mem⟩, rfl, ?_⟩
    have h1 : W.galoisRepresentation.ρ τ (((z.1 1) g0).1) =
        W.galoisRepresentation.ρ (φv σ) (Qv_pt + ((z.1 1) τ).1) - (Qv_pt + ((z.1 1) τ).1) := by
      have hA := hc_mul τ g0
      have htg : τ * g0 = φv σ * τ := by dsimp only [g0]; group
      rw [htg, hc_mul (φv σ) τ, hcocycle_loc σ] at hA
      rw [map_add]
      calc W.galoisRepresentation.ρ τ (((z.1 1) g0).1)
          = (((z.1 1) τ).1 + W.galoisRepresentation.ρ τ (((z.1 1) g0).1)) - ((z.1 1) τ).1 := by abel
        _ = ((W.galoisRepresentation.ρ (φv σ) Qv_pt - Qv_pt) +
            W.galoisRepresentation.ρ (φv σ) (((z.1 1) τ).1)) - ((z.1 1) τ).1 := by rw [← hA]
        _ = (W.galoisRepresentation.ρ (φv σ) Qv_pt + W.galoisRepresentation.ρ (φv σ) (((z.1 1) τ).1)) -
            (Qv_pt + ((z.1 1) τ).1) := by abel
    have h2 := congrArg (W.galoisRepresentation.ρ τ⁻¹) h1
    rw [rho_mul, inv_mul_cancel, rho_one, map_sub, rho_mul] at h2
    have h3 : W.galoisRepresentation.ρ (τ⁻¹ * φv σ) (Qv_pt + ((z.1 1) τ).1) =
        W.galoisRepresentation.ρ g0 Q' := by
      dsimp only [Q', g0]
      rw [rho_mul]
      congr 1
      group
    rw [h3] at h2
    exact h2
  refine ⟨ιv_ring, τ, Q', hτ, hQ'_cocycle, ?_⟩
  intro t ht
  apply hψ_desc (ιv_ring (τ.toAlgHom t))
  intro σ hσ_ψ
  obtain ⟨g, hg_eq, _⟩ := hQ'_cocycle σ hσ_ψ
  have hgt : g.1.toAlgHom t = t := ht g ⟨σ, hσ_ψ, hg_eq⟩
  rw [← hφv_comm σ (τ.toAlgHom t)]
  have hmul : (φv σ).toAlgHom (τ.toAlgHom t) = τ.toAlgHom (g.1.toAlgHom t) := by
    let gG : Gℚ := g.1
    have h1 : φv σ * τ = τ * gG := by
      have hgG : gG = τ⁻¹ * φv σ * τ := hg_eq
      rw [hgG]; group
    change (φv σ * τ).toAlgHom t = (τ * gG).toAlgHom t
    rw [h1]
  rw [hmul, hgt]

/-- Galois action on the 2-descent algebraic function `u(Q') = ((x - i₁)² - (i₁ - i₂)(i₁ - i₃)) / (2y)`
under translation of `Q'` by a 2-torsion point `T ∈ W[2]`. -/
private lemma two_descent_u_galois_action (W : Affine ℚ) (a b : K)
    (hWK : @WeierstrassCurve.Affine.baseChange ℚ _ W (AlgebraicClosure ℚ) _
      (AlgebraicClosure.instAlgebra ℚ) =
      ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve K).toAffine)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    (Q : W.galoisRepresentation.V) (x y : K)
    (hQns : (baseChangeK W).Nonsingular x y) (hQeq : Q = Affine.Point.some x y hQns) (hy_ne : y ≠ 0)
    (i₁ i₂ i₃ : K) (hsi : i₁ + i₂ + i₃ = 0) (hi12 : i₁ ≠ i₂) (hi23 : i₂ ≠ i₃) (hi13 : i₁ ≠ i₃)
    (hi1L : i₁ ∈ L) (hi2L : i₂ ∈ L) (hi3L : i₃ ∈ L)
    (h1' : (baseChangeK W).Nonsingular i₁ 0)
    (S₁ : torsionSub W 2) (hS1 : S₁.1 = Affine.Point.some i₁ 0 h1')
    (h2' : (baseChangeK W).Nonsingular i₂ 0)
    (S₂ : torsionSub W 2) (hS2 : S₂.1 = Affine.Point.some i₂ 0 h2')
    (h3' : (baseChangeK W).Nonsingular i₃ 0)
    (S₃ : torsionSub W 2) (hS3 : S₃.1 = Affine.Point.some i₃ 0 h3')
    (hallS : ∀ T : torsionSub W 2, T = 0 ∨ T = S₁ ∨ T = S₂ ∨ T = S₃)
    (g : L.fixingSubgroup) (T : torsionSub W 2)
    (hρg : W.galoisRepresentation.ρ g.1 Q = Q + T.1) :
    let u := ((x - i₁) ^ 2 - (i₁ - i₂) * (i₁ - i₃)) / (2 * y)
    g.1.toAlgHom u =
      (if T.1 = 0 ∨ (∃ h1'', T.1 = Affine.Point.some i₁ 0 h1'') then (1 : K) else -1) * u := by
  dsimp only
  have hyeq_i : y ^ 2 = (x - i₁) * (x - i₂) * (x - i₃) := by
    have h1 := hQns.left; dsimp only [baseChangeK] at h1; rw [hWK] at h1
    have h2 := (short_weierstrass_eq a b x y).mp h1
    have hr1 : i₁ ^ 3 + a * i₁ + b = 0 := by
      have h := h1'.left; dsimp only [baseChangeK] at h; rw [hWK] at h
      linear_combination -((short_weierstrass_eq a b i₁ 0).mp h)
    have hr2 : i₂ ^ 3 + a * i₂ + b = 0 := by
      have h := h2'.left; dsimp only [baseChangeK] at h; rw [hWK] at h
      linear_combination -((short_weierstrass_eq a b i₂ 0).mp h)
    have hpair_i : i₁ * i₂ + i₂ * i₃ + i₃ * i₁ = a := by
      have hdiff : (i₁ - i₂) * (i₁ ^ 2 + i₁ * i₂ + i₂ ^ 2 + a) = 0 := by
        linear_combination hr1 - hr2
      have hq := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hi12)
      have hi3 : i₃ = -(i₁ + i₂) := by linear_combination hsi
      rw [hi3]; linear_combination -hq
    have hprod_i : i₁ * i₂ * i₃ = -b := by
      have hi3 : i₃ = -(i₁ + i₂) := by linear_combination hsi
      rw [hi3]
      linear_combination hr1 - i₁ * (by rw [hi3] at hpair_i; linear_combination -hpair_i :
        i₁ ^ 2 + i₁ * i₂ + i₂ ^ 2 + a = 0)
    rw [h2]
    have hi3 : i₃ = -(i₁ + i₂) := by linear_combination hsi
    linear_combination x * (-hpair_i) + hprod_i + (by rw [hi3]; ring :
      x ^ 3 + (i₁ * i₂ + i₂ * i₃ + i₃ * i₁) * x - i₁ * i₂ * i₃ -
        (x - i₁) * (x - i₂) * (x - i₃) = 0)
  have hgi1 : g.1.toAlgHom i₁ = i₁ := g.2 ⟨i₁, hi1L⟩
  have hgi2 : g.1.toAlgHom i₂ = i₂ := g.2 ⟨i₂, hi2L⟩
  have hgi3 : g.1.toAlgHom i₃ = i₃ := g.2 ⟨i₃, hi3L⟩
  have hu_map : g.1.toAlgHom (((x - i₁) ^ 2 - (i₁ - i₂) * (i₁ - i₃)) / (2 * y)) =
      (((g.1.toAlgHom x - i₁) ^ 2 - (i₁ - i₂) * (i₁ - i₃)) / (2 * g.1.toAlgHom y)) := by
    simp only [map_div₀, map_sub, map_pow, map_mul, map_ofNat, hgi1, hgi2, hgi3]
  rw [hu_map]
  rcases hallS T with hT | hT | hT | hT <;> rw [hT] at hρg ⊢
  · simp only [ZeroMemClass.coe_zero, true_or, ↓reduceIte, one_mul] at hρg ⊢
    rw [add_zero, hQeq] at hρg
    change Affine.Point.some (g.1.toAlgHom x) (g.1.toAlgHom y) _ =
      Affine.Point.some x y hQns at hρg
    have ⟨hx', hy'⟩ := Affine.Point.some.inj hρg
    rw [hx', hy']
  · have hcond : S₁.1 = 0 ∨ ∃ h1'', S₁.1 = Affine.Point.some i₁ 0 h1'' := Or.inr ⟨h1', hS1⟩
    rw [if_pos hcond, one_mul]
    obtain ⟨hns', hsum'⟩ := add_two_torsion_coords (baseChangeK W) a b i₁ x y hWK hQns h1' hy_ne
    rw [hQeq, hS1] at hρg
    have hρg' : W.galoisRepresentation.ρ g.1 (Affine.Point.some x y hQns) =
        Affine.Point.some _ _ hns' := hρg.trans hsum'
    change Affine.Point.some (g.1.toAlgHom x) (g.1.toAlgHom y) _ =
      Affine.Point.some _ _ hns' at hρg'
    have ⟨hx', hy'⟩ := Affine.Point.some.inj hρg'
    rw [hx', hy']
    exact two_descent_u_add_same i₁ i₂ i₃ x y hsi hyeq_i hy_ne hi12 hi13
  · have hcond : ¬(S₂.1 = 0 ∨ ∃ h1'', S₂.1 = Affine.Point.some i₁ 0 h1'') := by
      rintro (h0 | ⟨_, h1''eq⟩)
      · exact Affine.Point.some_ne_zero _ (hS2.symm.trans h0)
      · exact hi12.symm (Affine.Point.some.inj (hS2.symm.trans h1''eq)).1
    rw [if_neg hcond]
    obtain ⟨hns', hsum'⟩ := add_two_torsion_coords (baseChangeK W) a b i₂ x y hWK hQns h2' hy_ne
    rw [hQeq, hS2] at hρg
    have hρg' : W.galoisRepresentation.ρ g.1 (Affine.Point.some x y hQns) =
        Affine.Point.some _ _ hns' := hρg.trans hsum'
    change Affine.Point.some (g.1.toAlgHom x) (g.1.toAlgHom y) _ =
      Affine.Point.some _ _ hns' at hρg'
    have ⟨hx', hy'⟩ := Affine.Point.some.inj hρg'
    rw [hx', hy']
    simpa only [neg_one_mul] using
      two_descent_u_add_other i₁ i₂ i₃ x y hsi hyeq_i hy_ne hi12.symm hi23
  · have hcond : ¬(S₃.1 = 0 ∨ ∃ h1'', S₃.1 = Affine.Point.some i₁ 0 h1'') := by
      rintro (h0 | ⟨_, h1''eq⟩)
      · exact Affine.Point.some_ne_zero _ (hS3.symm.trans h0)
      · exact hi13.symm (Affine.Point.some.inj (hS3.symm.trans h1''eq)).1
    rw [if_neg hcond]
    obtain ⟨hns', hsum'⟩ := add_two_torsion_coords (baseChangeK W) a b i₃ x y hWK hQns h3' hy_ne
    rw [hQeq, hS3] at hρg
    have hρg' : W.galoisRepresentation.ρ g.1 (Affine.Point.some x y hQns) =
        Affine.Point.some _ _ hns' := hρg.trans hsum'
    change Affine.Point.some (g.1.toAlgHom x) (g.1.toAlgHom y) _ =
      Affine.Point.some _ _ hns' at hρg'
    have ⟨hx', hy'⟩ := Affine.Point.some.inj hρg'
    rw [hx', hy']
    have hswap := two_descent_u_add_other i₁ i₃ i₂ x y (by linear_combination hsi)
      (by linear_combination hyeq_i) hy_ne hi13.symm hi23.symm
    simpa only [neg_one_mul, mul_comm (i₁ - i₃) (i₁ - i₂)] using hswap

/-- Subcase B2 of `sel2_char_unramified`: when `xP = e₁` (`u₁ = 0`), we descend `γ / (u₂ * u₃)`
to `w.adicCompletion L` and read off parity from `(e₁ - e₂)(e₁ - e₃)` being a `w`-unit. -/
private lemma sel2_char_unramified_caseB2 (E : RatEllipticCurve) {d : ℤ}
    (e₁ e₂ e₃ : K) (hsum : e₁ + e₂ + e₃ = 0)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [NumberField L]
    (he1L : e₁ ∈ L) (he2L : e₂ ∈ L) (he3L : e₃ ∈ L)
    (T₁ T₂ T₃ : torsionSub (E.quadraticTwist d) 2)
    (χ : torsionSub (E.quadraticTwist d) 2 → ℤˣ)
    (h1' : (baseChangeK (E.quadraticTwist d)).Nonsingular e₁ 0)
    (hT1' : T₁.1 = Affine.Point.some e₁ 0 h1')
    (h2' : (baseChangeK (E.quadraticTwist d)).Nonsingular e₂ 0)
    (hT2' : T₂.1 = Affine.Point.some e₂ 0 h2')
    (h3' : (baseChangeK (E.quadraticTwist d)).Nonsingular e₃ 0)
    (hT3' : T₃.1 = Affine.Point.some e₃ 0 h3')
    (hall : ∀ T : torsionSub (E.quadraticTwist d) 2, T = 0 ∨ T = T₁ ∨ T = T₂ ∨ T = T₃)
    (hχ0 : χ 0 = 1) (hχ1 : χ T₁ = 1) (hχ2 : χ T₂ = -1) (hχ3 : χ T₃ = -1)
    (z : (TopRep.homogeneousCochains (torsionRep (E.quadraticTwist d) 2)).X 1)
    (β : Lˣ) (γ : K) (hγ2 : γ ^ 2 = β.1.1)
    (hγ_act : ∀ τ : L.fixingSubgroup, τ.1.toAlgHom γ = ((χ ((z.1 1) τ.1) : ℤ) : K) * γ)
    (w : HeightOneSpectrum (𝓞 L))
    (hw12' : Valued.v (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ -
      algebraMap L (w.adicCompletion L) ⟨e₂, he2L⟩) = 1)
    (hw13' : Valued.v (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ -
      algebraMap L (w.adicCompletion L) ⟨e₃, he3L⟩) = 1)
    (ψ : w.adicCompletion L →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (ιv : K →+* AlgebraicClosure ((w.under (𝓞 ℚ)).adicCompletion ℚ))
    (τ : Gℚ) (Q' : (E.quadraticTwist d).galoisRepresentation.V)
    (hτ : ∀ x : L, ιv (τ.toAlgHom x.1) = ψ (algebraMap L (w.adicCompletion L) x))
    (hQ'_cocycle : ∀ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
      (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) →
      ∃ g : L.fixingSubgroup,
        g.1 = τ⁻¹ * Field.absoluteGaloisGroup.map
          (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) σ * τ ∧
        ((z.1 1) g.1).1 = (E.quadraticTwist d).galoisRepresentation.ρ g.1 Q' - Q')
    (hdesc : ∀ t : K,
      (∀ g : L.fixingSubgroup,
        (∃ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
          (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) ∧
            g.1 = τ⁻¹ * Field.absoluteGaloisGroup.map
              (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) σ * τ) →
        g.1.toAlgHom t = t) →
      ∃ r : w.adicCompletion L, ψ r = ιv (τ.toAlgHom t))
    (x y xP : K) (hQns : (baseChangeK (E.quadraticTwist d)).Nonsingular x y)
    (hQ'eq : Q' = Affine.Point.some x y hQns) (hy_ne : y ≠ 0)
    (hu₂_sq : (((x - e₂) ^ 2 - (e₂ - e₁) * (e₂ - e₃)) / (2 * y)) ^ 2 = xP - e₂)
    (hu₃_sq : (((x - e₃) ^ 2 - (e₃ - e₁) * (e₃ - e₂)) / (2 * y)) ^ 2 = xP - e₃)
    (hxP1 : xP = e₁) :
    Even (WithZero.log (w.valuation L β.1)) := by
  let a : AlgebraicClosure ℚ := ((d ^ 2 * E.A : ℤ) : AlgebraicClosure ℚ)
  let b : AlgebraicClosure ℚ := ((d ^ 3 * E.B : ℤ) : AlgebraicClosure ℚ)
  have hWK : @WeierstrassCurve.Affine.baseChange ℚ _ (E.quadraticTwist d) (AlgebraicClosure ℚ) _
      (AlgebraicClosure.instAlgebra ℚ) =
      ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } :
        WeierstrassCurve (AlgebraicClosure ℚ)).toAffine :=
    twist_baseChange_eq E d
  let u₂ : K := ((x - e₂) ^ 2 - (e₂ - e₁) * (e₂ - e₃)) / (2 * y)
  let u₃ : K := ((x - e₃) ^ 2 - (e₃ - e₁) * (e₃ - e₂)) / (2 * y)
  have hu2_ne : u₂ ≠ 0 := fun h0 => h12 (sub_eq_zero.mp (by
    rw [← hxP1, ← hu₂_sq]; change u₂ ^ 2 = 0; rw [h0]; ring))
  have hu3_ne : u₃ ≠ 0 := fun h0 => h13 (sub_eq_zero.mp (by
    rw [← hxP1, ← hu₃_sq]; change u₃ ^ 2 = 0; rw [h0]; ring))
  let w₁ : K := u₂ * u₃
  have hw1_ne : w₁ ≠ 0 := mul_ne_zero hu2_ne hu3_ne
  have hw1_sq : w₁ ^ 2 = (e₁ - e₂) * (e₁ - e₃) := by
    dsimp only [w₁]; rw [mul_pow, hu₂_sq, hu₃_sq, hxP1]
  have hr_fix : ∀ g : L.fixingSubgroup,
      (∃ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
        (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) ∧
          g.1 = τ⁻¹ * Field.absoluteGaloisGroup.map
            (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) σ * τ) →
      g.1.toAlgHom (γ / w₁) = γ / w₁ := by
    rintro g ⟨σ, hσ, hg_eq⟩
    obtain ⟨g', hg'_eq, hQ'_g⟩ := hQ'_cocycle σ hσ
    have hgg : g = g' := Subtype.ext (hg_eq.trans hg'_eq.symm)
    subst hgg
    have hρg : (E.quadraticTwist d).galoisRepresentation.ρ g.1 Q' = Q' + ((z.1 1) g.1).1 := by
      rw [hQ'_g]; abel
    have hu2_g := two_descent_u_galois_action (E.quadraticTwist d) a b hWK L Q' x y hQns hQ'eq hy_ne
      e₂ e₁ e₃ (by linear_combination hsum) h12.symm h13 h23 he2L he1L he3L
      h2' T₂ hT2' h1' T₁ hT1' h3' T₃ hT3'
      (fun T => by
        rcases hall T with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))) g ((z.1 1) g.1) hρg
    have hu3_g := two_descent_u_galois_action (E.quadraticTwist d) a b hWK L Q' x y hQns hQ'eq hy_ne
      e₃ e₁ e₂ (by linear_combination hsum) h13.symm h12 h23.symm he3L he1L he2L
      h3' T₃ hT3' h1' T₁ hT1' h2' T₂ hT2'
      (fun T => by
        rcases hall T with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)) g ((z.1 1) g.1) hρg
    have hw1_g : g.1.toAlgHom w₁ = ((χ ((z.1 1) g.1) : ℤ) : K) * w₁ := by
      dsimp only [w₁]
      rw [map_mul, hu2_g, hu3_g]
      rcases hall ((z.1 1) g.1) with h | h | h | h
      · have h0' : ((z.1 1) g.1).1 = 0 := by rw [h]; rfl
        rw [if_pos (Or.inl h0'), if_pos (Or.inl h0'), h, hχ0]
        simp only [Units.val_one, Int.cast_one, one_mul]; rfl
      · rw [h, hχ1]
        have hn2 : ¬(T₁.1 = 0 ∨ ∃ h'', T₁.1 = Affine.Point.some e₂ 0 h'') := by
          rintro (h0 | ⟨_, h0⟩)
          · exact Affine.Point.some_ne_zero _ (hT1'.symm.trans h0)
          · exact h12 (Affine.Point.some.inj (hT1'.symm.trans h0)).1
        have hn3 : ¬(T₁.1 = 0 ∨ ∃ h'', T₁.1 = Affine.Point.some e₃ 0 h'') := by
          rintro (h0 | ⟨_, h0⟩)
          · exact Affine.Point.some_ne_zero _ (hT1'.symm.trans h0)
          · exact h13 (Affine.Point.some.inj (hT1'.symm.trans h0)).1
        rw [if_neg hn2, if_neg hn3]
        simp only [Units.val_one, Int.cast_one, one_mul, neg_mul, mul_neg, neg_neg]; rfl
      · rw [h, hχ2]
        have hp2 : T₂.1 = 0 ∨ ∃ h'', T₂.1 = Affine.Point.some e₂ 0 h'' := Or.inr ⟨h2', hT2'⟩
        have hn3 : ¬(T₂.1 = 0 ∨ ∃ h'', T₂.1 = Affine.Point.some e₃ 0 h'') := by
          rintro (h0 | ⟨_, h0⟩)
          · exact Affine.Point.some_ne_zero _ (hT2'.symm.trans h0)
          · exact h23 (Affine.Point.some.inj (hT2'.symm.trans h0)).1
        rw [if_pos hp2, if_neg hn3]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul,
          neg_one_mul, mul_neg]; rfl
      · rw [h, hχ3]
        have hn2 : ¬(T₃.1 = 0 ∨ ∃ h'', T₃.1 = Affine.Point.some e₂ 0 h'') := by
          rintro (h0 | ⟨_, h0⟩)
          · exact Affine.Point.some_ne_zero _ (hT3'.symm.trans h0)
          · exact h23.symm (Affine.Point.some.inj (hT3'.symm.trans h0)).1
        have hp3 : T₃.1 = 0 ∨ ∃ h'', T₃.1 = Affine.Point.some e₃ 0 h'' := Or.inr ⟨h3', hT3'⟩
        rw [if_neg hn2, if_pos hp3]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul,
          neg_mul]; rfl
    have hχ_ne : ((χ ((z.1 1) g.1) : ℤ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or (χ ((z.1 1) g.1)) with h | h <;> simp [h]
    rw [map_div₀, hγ_act g, hw1_g, mul_div_mul_left _ _ hχ_ne]
  obtain ⟨rw_val, hrw⟩ := hdesc (γ / w₁) hr_fix
  have hβ_eq : algebraMap L (w.adicCompletion L) β.1 =
      (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ -
        algebraMap L (w.adicCompletion L) ⟨e₂, he2L⟩) *
      (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ -
        algebraMap L (w.adicCompletion L) ⟨e₃, he3L⟩) * rw_val ^ 2 := by
    apply ψ.injective
    have hL : ψ (algebraMap L (w.adicCompletion L) β.1) = ιv (τ.toAlgHom β.1.1) := (hτ β.1).symm
    have hR : ψ ((algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ -
          algebraMap L (w.adicCompletion L) ⟨e₂, he2L⟩) *
        (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ -
          algebraMap L (w.adicCompletion L) ⟨e₃, he3L⟩) * rw_val ^ 2) =
        ιv (τ.toAlgHom ((e₁ - e₂) * (e₁ - e₃) * (γ / w₁) ^ 2)) := by
      simp only [map_mul, map_sub, map_pow, hrw,
        ← hτ ⟨e₁, he1L⟩, ← hτ ⟨e₂, he2L⟩, ← hτ ⟨e₃, he3L⟩]
    rw [hL, hR]
    congr 2
    rw [div_pow, hγ2, hw1_sq, mul_div_cancel₀ _ (by rw [← hw1_sq]; exact pow_ne_zero 2 hw1_ne)]
  rw [← valued_adicCompletion_algebraMap L w, hβ_eq, map_mul, map_mul, map_pow,
    hw12', hw13', one_mul, one_mul, WithZero.log_pow]
  exact ⟨WithZero.log (Valued.v rw_val), by simp [two_mul]⟩

/-- Local unramifiedness of a 2-Selmer quadratic character at a good prime `w` of `L`. -/
private lemma sel2_char_unramified (E : RatEllipticCurve) {d : ℤ}
    (e₁ e₂ e₃ : K)
    (hpoly : ∀ x : K, x ^ 3 + ((d ^ 2 * E.A : ℤ) : K) * x + ((d ^ 3 * E.B : ℤ) : K) =
      (x - e₁) * (x - e₂) * (x - e₃))
    (hsum : e₁ + e₂ + e₃ = 0)
    (hpair : e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = ((d ^ 2 * E.A : ℤ) : K))
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hint1 : IsIntegral ℤ e₁) (hint2 : IsIntegral ℤ e₂) (hint3 : IsIntegral ℤ e₃)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [NumberField L]
    (hL_eq : L = IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)))
    (he1L : e₁ ∈ L) (he2L : e₂ ∈ L) (he3L : e₃ ∈ L)
    (T₁ T₂ T₃ : torsionSub (E.quadraticTwist d) 2)
    (χ : torsionSub (E.quadraticTwist d) 2 → ℤˣ)
    (hT₁_coord : ∃ h₁ : (baseChangeK (E.quadraticTwist d)).Nonsingular e₁ 0,
      T₁.1 = Affine.Point.some e₁ 0 h₁)
    (hT₂_coord : ∃ h₂ : (baseChangeK (E.quadraticTwist d)).Nonsingular e₂ 0,
      T₂.1 = Affine.Point.some e₂ 0 h₂)
    (hT₃_coord : ∃ h₃ : (baseChangeK (E.quadraticTwist d)).Nonsingular e₃ 0,
      T₃.1 = Affine.Point.some e₃ 0 h₃)
    (hall : ∀ T : torsionSub (E.quadraticTwist d) 2, T = 0 ∨ T = T₁ ∨ T = T₂ ∨ T = T₃)
    (hχ0 : χ 0 = 1) (hχ1 : χ T₁ = 1) (hχ2 : χ T₂ = -1) (hχ3 : χ T₃ = -1)
    (z : (TopRep.homogeneousCochains (torsionRep (E.quadraticTwist d) 2)).X 1)
    (hz : ((TopRep.homogeneousCochains (torsionRep (E.quadraticTwist d) 2)).d 1 2).hom z = 0)
    (hsel : mkH1 (torsionRep (E.quadraticTwist d) 2) z hz ∈ sel2Of (E.quadraticTwist d))
    (β : Lˣ) (γ : K) (hγ2 : γ ^ 2 = β.1.1)
    (hγ_act : ∀ τ : L.fixingSubgroup, τ.1.toAlgHom γ = ((χ ((z.1 1) τ.1) : ℤ) : K) * γ)
    (w : HeightOneSpectrum (𝓞 L))
    (hw12 : w.valuation L (⟨e₁, he1L⟩ - ⟨e₂, he2L⟩ : L) = 1)
    (hw13 : w.valuation L (⟨e₁, he1L⟩ - ⟨e₃, he3L⟩ : L) = 1) :
    Even (WithZero.log (w.valuation L β.1)) := by
  let a : AlgebraicClosure ℚ := ((d ^ 2 * E.A : ℤ) : AlgebraicClosure ℚ)
  let b : AlgebraicClosure ℚ := ((d ^ 3 * E.B : ℤ) : AlgebraicClosure ℚ)
  have hWK : @WeierstrassCurve.Affine.baseChange ℚ _ (E.quadraticTwist d) (AlgebraicClosure ℚ) _
      (AlgebraicClosure.instAlgebra ℚ) =
      ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } :
        WeierstrassCurve (AlgebraicClosure ℚ)).toAffine :=
    twist_baseChange_eq E d
  obtain ⟨ψ, hψ_rat, hψ_desc⟩ := exists_adicCompletion_embed L w
  obtain ⟨ιv, τ, Q', hτ, hQ'_cocycle, hdesc⟩ :=
    sel2_local_lift E e₁ e₂ e₃ hpoly hsum hpair L hL_eq he1L he2L he3L z hz hsel w ψ hψ_rat hψ_desc
  have he_le : ∀ (e : K) (heL : e ∈ L) (hint : IsIntegral ℤ e),
      Valued.v (algebraMap L (w.adicCompletion L) ⟨e, heL⟩) ≤ 1 := by
    intro e heL hint
    rw [valued_adicCompletion_algebraMap L w]
    have hintL : IsIntegral ℤ (⟨e, heL⟩ : L) := by
      rcases hint with ⟨p, hpm, hp0⟩
      refine ⟨p, hpm, L.val.injective ?_⟩
      have hcomp : L.val.toRingHom.comp (algebraMap ℤ L) = algebraMap ℤ K := Subsingleton.elim _ _
      rw [map_zero, Polynomial.hom_eval₂, hcomp]
      exact hp0
    let eO : 𝓞 L := ⟨⟨e, heL⟩, hintL⟩
    change w.valuation L (algebraMap (𝓞 L) L eO) ≤ 1
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact w.intValuation_le_one eO
  have he1_le : Valued.v (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩) ≤ 1 := he_le e₁ he1L hint1
  have he2_le : Valued.v (algebraMap L (w.adicCompletion L) ⟨e₂, he2L⟩) ≤ 1 := he_le e₂ he2L hint2
  have he3_le : Valued.v (algebraMap L (w.adicCompletion L) ⟨e₃, he3L⟩) ≤ 1 := he_le e₃ he3L hint3
  have hw12' : Valued.v (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ -
      algebraMap L (w.adicCompletion L) ⟨e₂, he2L⟩) = 1 := by
    rw [← map_sub, valued_adicCompletion_algebraMap L w]; exact hw12
  have hw13' : Valued.v (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ -
      algebraMap L (w.adicCompletion L) ⟨e₃, he3L⟩) = 1 := by
    rw [← map_sub, valued_adicCompletion_algebraMap L w]; exact hw13
  by_cases h2Q0 : (2 : ℕ) • Q' = 0
  · -- Case A: `Q' ∈ W[2]`
    have hγ_fix : ∀ g : L.fixingSubgroup,
        (∃ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
          (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) ∧
            g.1 = τ⁻¹ * Field.absoluteGaloisGroup.map
              (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) σ * τ) →
        g.1.toAlgHom γ = γ := by
      rintro g ⟨σ, hσ, hg_eq⟩
      obtain ⟨g', hg'_eq, hQ'_g⟩ := hQ'_cocycle σ hσ
      have hgg : g = g' := Subtype.ext (hg_eq.trans hg'_eq.symm)
      subst hgg
      have hfixQ' : (E.quadraticTwist d).galoisRepresentation.ρ g.1 Q' = Q' := by
        let QT : torsionSub (E.quadraticTwist d) 2 := ⟨Q', h2Q0⟩
        rcases hall QT with h0 | h1 | h2 | h3
        · have : Q' = 0 := congrArg Subtype.val h0
          rw [this, map_zero]
        · obtain ⟨h1', hT1'⟩ := hT₁_coord
          have hQ1 : Q' = Affine.Point.some e₁ 0 h1' := (congrArg Subtype.val h1).trans hT1'
          rw [hQ1]
          change Affine.Point.some (g.1.toAlgHom e₁) (g.1.toAlgHom 0) _ =
            Affine.Point.some e₁ 0 h1'
          congr 1
          · exact g.2 ⟨e₁, he1L⟩
          · exact map_zero _
        · obtain ⟨h2', hT2'⟩ := hT₂_coord
          have hQ2 : Q' = Affine.Point.some e₂ 0 h2' := (congrArg Subtype.val h2).trans hT2'
          rw [hQ2]
          change Affine.Point.some (g.1.toAlgHom e₂) (g.1.toAlgHom 0) _ =
            Affine.Point.some e₂ 0 h2'
          congr 1
          · exact g.2 ⟨e₂, he2L⟩
          · exact map_zero _
        · obtain ⟨h3', hT3'⟩ := hT₃_coord
          have hQ3 : Q' = Affine.Point.some e₃ 0 h3' := (congrArg Subtype.val h3).trans hT3'
          rw [hQ3]
          change Affine.Point.some (g.1.toAlgHom e₃) (g.1.toAlgHom 0) _ =
            Affine.Point.some e₃ 0 h3'
          congr 1
          · exact g.2 ⟨e₃, he3L⟩
          · exact map_zero _
      have hzg : (z.1 1) g.1 = 0 := Subtype.ext (by rw [hQ'_g, hfixQ', sub_self]; rfl)
      rw [hγ_act g, hzg, hχ0]
      simp
    obtain ⟨rw_val, hrw⟩ := hdesc γ hγ_fix
    have hβ_sq : algebraMap L (w.adicCompletion L) β.1 = rw_val ^ 2 := by
      apply ψ.injective
      have h1 : ψ (rw_val ^ 2) = ιv (τ.toAlgHom (γ ^ 2)) := by simp only [map_pow, hrw]
      rw [h1, hγ2, hτ β.1]
    rw [← valued_adicCompletion_algebraMap L w, hβ_sq, map_pow, WithZero.log_pow]
    exact ⟨WithZero.log (Valued.v rw_val), by simp [two_mul]⟩
  · -- Case B: `2 • Q' ≠ 0`, so `Q' = (x, y)` with `y ≠ 0` and `2 • Q' = (xP, yP)`
    rcases hQ'eq : Q' with _ | ⟨x, y, hQns⟩
    · exfalso; apply h2Q0; rw [hQ'eq]; exact smul_zero 2
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply h2Q0
      rw [two_nsmul, hQ'eq]
      apply Affine.Point.add_self_of_Y_eq
      rw [hWK, hy0]; simp [Affine.negY]
    have hyEq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
      have h1 := hQns.left
      rw [hWK] at h1
      rw [(short_weierstrass_eq a b x y).mp h1, hpoly x]
    have hneY : y ≠ (baseChangeK (E.quadraticTwist d)).negY x y := by
      dsimp only [baseChangeK]; rw [hWK]; simp only [Affine.negY, zero_mul, sub_zero]
      intro heq
      have h2y : (2 : K) * y = 0 := by linear_combination heq
      exact hy_ne ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
    have h2Q_some : (2 : ℕ) • Q' = Affine.Point.some _ _
        ((baseChangeK (E.quadraticTwist d)).nonsingular_add
          hQns hQns (fun h => hneY h.2)) := by
      rw [two_nsmul, hQ'eq]; exact Affine.Point.add_self_of_Y_ne hneY
    let lam : K := (3 * x ^ 2 + a) / (2 * y)
    have hsl : (baseChangeK (E.quadraticTwist d)).slope x x y y = lam := by
      have hne_neg : y ≠ -y := by
        intro heq
        have h2y : (2 : K) * y = 0 := by linear_combination heq
        exact hy_ne ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
      dsimp only [baseChangeK]; rw [hWK]; simp [Affine.slope, hne_neg, lam]; ring
    let xP : K := (baseChangeK (E.quadraticTwist d)).addX x x
      ((baseChangeK (E.quadraticTwist d)).slope x x y y)
    let yP : K := (baseChangeK (E.quadraticTwist d)).addY x x y
      ((baseChangeK (E.quadraticTwist d)).slope x x y y)
    have hxP_eq : xP = lam ^ 2 - 2 * x := by
      dsimp only [xP]; rw [hsl]; dsimp only [baseChangeK]; rw [hWK]; simp [Affine.addX]; ring
    have hPns : (baseChangeK (E.quadraticTwist d)).Nonsingular xP yP :=
      (baseChangeK (E.quadraticTwist d)).nonsingular_add
        hQns hQns (fun h => hneY h.2)
    have hyP_eq : yP ^ 2 = (xP - e₁) * (xP - e₂) * (xP - e₃) := by
      have h1 := hPns.left
      dsimp only [baseChangeK] at h1
      rw [hWK] at h1
      rw [(short_weierstrass_eq a b xP yP).mp h1, hpoly xP]
    have h2Q_fix : ∀ g : L.fixingSubgroup,
        (∃ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
          (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) ∧
            g.1 = τ⁻¹ * Field.absoluteGaloisGroup.map
              (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) σ * τ) →
        (E.quadraticTwist d).galoisRepresentation.ρ g.1 ((2 : ℕ) • Q') = (2 : ℕ) • Q' := by
      rintro g ⟨σ, hσ, hg_eq⟩
      obtain ⟨g', hg'_eq, hQ'_g⟩ := hQ'_cocycle σ hσ
      have hgg : g = g' := Subtype.ext (hg_eq.trans hg'_eq.symm)
      subst hgg
      have h1 : (E.quadraticTwist d).galoisRepresentation.ρ g.1 Q' = Q' + ((z.1 1) g.1).1 := by
        rw [hQ'_g]; abel
      rw [map_nsmul, h1, smul_add, show (2 : ℕ) • ((z.1 1) g.1).1 = 0 from ((z.1 1) g.1).2,
        add_zero]
    have hxP_fix : ∀ g : L.fixingSubgroup,
        (∃ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
          (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) ∧
            g.1 = τ⁻¹ * Field.absoluteGaloisGroup.map
              (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) σ * τ) →
        g.1.toAlgHom xP = xP := by
      intro g hg
      have h1 := h2Q_fix g hg
      rw [h2Q_some] at h1
      change Affine.Point.some (g.1.toAlgHom xP) (g.1.toAlgHom yP) _ =
        Affine.Point.some xP yP _ at h1
      exact (Affine.Point.some.inj h1).1
    have hyP_fix : ∀ g : L.fixingSubgroup,
        (∃ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
          (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) ∧
            g.1 = τ⁻¹ * Field.absoluteGaloisGroup.map
              (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) σ * τ) →
        g.1.toAlgHom yP = yP := by
      intro g hg
      have h1 := h2Q_fix g hg
      rw [h2Q_some] at h1
      change Affine.Point.some (g.1.toAlgHom xP) (g.1.toAlgHom yP) _ =
        Affine.Point.some xP yP _ at h1
      exact (Affine.Point.some.inj h1).2
    obtain ⟨xw, hxw⟩ := hdesc xP hxP_fix
    obtain ⟨yw, hyw⟩ := hdesc yP hyP_fix
    have hcurve_w : yw ^ 2 = (xw - algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩) *
        (xw - algebraMap L (w.adicCompletion L) ⟨e₂, he2L⟩) *
        (xw - algebraMap L (w.adicCompletion L) ⟨e₃, he3L⟩) := by
      apply ψ.injective
      have hL : ψ (yw ^ 2) = ιv (τ.toAlgHom (yP ^ 2)) := by
        simp only [map_pow, hyw]
      have hR : ψ ((xw - algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩) *
          (xw - algebraMap L (w.adicCompletion L) ⟨e₂, he2L⟩) *
          (xw - algebraMap L (w.adicCompletion L) ⟨e₃, he3L⟩)) =
          ιv (τ.toAlgHom ((xP - e₁) * (xP - e₂) * (xP - e₃))) := by
        simp only [map_mul, map_sub, hxw, ← hτ ⟨e₁, he1L⟩, ← hτ ⟨e₂, he2L⟩, ← hτ ⟨e₃, he3L⟩]
      rw [hL, hR, hyP_eq]
    let u₁ : K := ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y)
    let u₂ : K := ((x - e₂) ^ 2 - (e₂ - e₁) * (e₂ - e₃)) / (2 * y)
    let u₃ : K := ((x - e₃) ^ 2 - (e₃ - e₁) * (e₃ - e₂)) / (2 * y)
    have hu₁_sq : u₁ ^ 2 = xP - e₁ := by
      rw [hxP_eq]; exact two_descent_u_sq a e₁ e₂ e₃ x y hsum hpair hyEq hy_ne
    have hu₂_sq : u₂ ^ 2 = xP - e₂ := by
      rw [hxP_eq]
      exact two_descent_u_sq a e₂ e₁ e₃ x y (by linear_combination hsum)
        (by linear_combination hpair) (by linear_combination hyEq) hy_ne
    have hu₃_sq : u₃ ^ 2 = xP - e₃ := by
      rw [hxP_eq]
      exact two_descent_u_sq a e₃ e₁ e₂ x y (by linear_combination hsum)
        (by linear_combination hpair) (by linear_combination hyEq) hy_ne
    obtain ⟨h1', hT1'⟩ := hT₁_coord
    obtain ⟨h2', hT2'⟩ := hT₂_coord
    obtain ⟨h3', hT3'⟩ := hT₃_coord
    by_cases hu1_ne : u₁ ≠ 0
    · -- Subcase B1: `u₁ ≠ 0` (`xP ≠ e₁`)
      have hr_fix : ∀ g : L.fixingSubgroup,
          (∃ σ : Field.absoluteGaloisGroup ((w.under (𝓞 ℚ)).adicCompletion ℚ),
            (∀ x : w.adicCompletion L, σ.toAlgHom (ψ x) = ψ x) ∧
              g.1 = τ⁻¹ * Field.absoluteGaloisGroup.map
                (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) σ * τ) →
          g.1.toAlgHom (γ / u₁) = γ / u₁ := by
        rintro g ⟨σ, hσ, hg_eq⟩
        obtain ⟨g', hg'_eq, hQ'_g⟩ := hQ'_cocycle σ hσ
        have hgg : g = g' := Subtype.ext (hg_eq.trans hg'_eq.symm)
        subst hgg
        have hρg : (E.quadraticTwist d).galoisRepresentation.ρ g.1 Q' = Q' + ((z.1 1) g.1).1 := by
          rw [hQ'_g]; abel
        have hu1_g := two_descent_u_galois_action (E.quadraticTwist d) a b hWK L Q' x y hQns hQ'eq hy_ne
          e₁ e₂ e₃ hsum h12 h23 h13 he1L he2L he3L h1' T₁ hT1' h2' T₂ hT2' h3' T₃ hT3' hall
          g ((z.1 1) g.1) hρg
        have hsign : (if ((z.1 1) g.1).1 = 0 ∨ ∃ h1'', ((z.1 1) g.1).1 = Affine.Point.some e₁ 0 h1''
            then (1 : K) else -1) = ((χ ((z.1 1) g.1) : ℤ) : K) := by
          rcases hall ((z.1 1) g.1) with h | h | h | h
          · rw [h, hχ0]; simp
          · rw [h, hχ1, if_pos (Or.inr ⟨h1', hT1'⟩)]; simp
          · rw [h, hχ2]
            have hn : ¬(T₂.1 = 0 ∨ ∃ h1'', T₂.1 = Affine.Point.some e₁ 0 h1'') := by
              rintro (h0 | ⟨_, h0⟩)
              · exact Affine.Point.some_ne_zero _ (hT2'.symm.trans h0)
              · exact h12.symm (Affine.Point.some.inj (hT2'.symm.trans h0)).1
            rw [if_neg hn]; simp
          · rw [h, hχ3]
            have hn : ¬(T₃.1 = 0 ∨ ∃ h1'', T₃.1 = Affine.Point.some e₁ 0 h1'') := by
              rintro (h0 | ⟨_, h0⟩)
              · exact Affine.Point.some_ne_zero _ (hT3'.symm.trans h0)
              · exact h13.symm (Affine.Point.some.inj (hT3'.symm.trans h0)).1
            rw [if_neg hn]; simp
        rw [hsign] at hu1_g
        have hχ_ne : ((χ ((z.1 1) g.1) : ℤ) : K) ≠ 0 := by
          rcases Int.units_eq_one_or (χ ((z.1 1) g.1)) with h | h <;> simp [h]
        rw [map_div₀, hγ_act g, hu1_g, mul_div_mul_left _ _ hχ_ne]
      obtain ⟨rw_val, hrw⟩ := hdesc (γ / u₁) hr_fix
      have hβ_eq : algebraMap L (w.adicCompletion L) β.1 =
          (xw - algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩) * rw_val ^ 2 := by
        apply ψ.injective
        have hL : ψ (algebraMap L (w.adicCompletion L) β.1) = ιv (τ.toAlgHom β.1.1) := (hτ β.1).symm
        have hR : ψ ((xw - algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩) * rw_val ^ 2) =
            ιv (τ.toAlgHom ((xP - e₁) * (γ / u₁) ^ 2)) := by
          simp only [map_mul, map_sub, map_pow, hxw, hrw, ← hτ ⟨e₁, he1L⟩]
        rw [hL, hR]
        congr 2
        rw [div_pow, hγ2, hu₁_sq, mul_div_cancel₀ _ (by rw [← hu₁_sq]; exact pow_ne_zero 2 hu1_ne)]
      have hxw_ne : xw ≠ algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩ := by
        intro heq
        rw [heq, sub_self, zero_mul] at hβ_eq
        exact β.ne_zero
          ((RingHom.injective (algebraMap L (w.adicCompletion L))) (hβ_eq.trans (map_zero _).symm))
      have hev_x : Even (WithZero.log (Valued.v
          (xw - algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩))) :=
        valuation_parity_cubic Valued.v
          (algebraMap L (w.adicCompletion L) ⟨e₁, he1L⟩)
          (algebraMap L (w.adicCompletion L) ⟨e₂, he2L⟩)
          (algebraMap L (w.adicCompletion L) ⟨e₃, he3L⟩)
          xw yw he1_le he2_le he3_le hw12' hw13' hcurve_w hxw_ne
      have hrw_ne : rw_val ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num), mul_zero] at hβ_eq
        exact β.ne_zero
          ((RingHom.injective (algebraMap L (w.adicCompletion L))) (hβ_eq.trans (map_zero _).symm))
      rw [← valued_adicCompletion_algebraMap L w, hβ_eq, map_mul, map_pow,
        WithZero.log_mul (Valued.v.ne_zero_iff.mpr (sub_ne_zero.mpr hxw_ne))
          (pow_ne_zero 2 (Valued.v.ne_zero_iff.mpr hrw_ne)),
        WithZero.log_pow]
      rcases hev_x with ⟨k, hk⟩
      exact ⟨k + WithZero.log (Valued.v rw_val), by simp [hk]; ring⟩
    · -- Subcase B2: `u₁ = 0` (`xP = e₁`), delegated to `sel2_char_unramified_caseB2`
      push Not at hu1_ne
      have hxP1 : xP = e₁ := by
        have : xP - e₁ = 0 := by rw [← hu₁_sq, hu1_ne]; ring
        exact sub_eq_zero.mp this
      exact sel2_char_unramified_caseB2 E e₁ e₂ e₃ hsum h12 h23 h13 L he1L he2L he3L
        T₁ T₂ T₃ χ h1' hT1' h2' hT2' h3' hT3' hall hχ0 hχ1 hχ2 hχ3
        z β γ hγ2 hγ_act w hw12' hw13' ψ ιv τ Q' hτ hQ'_cocycle hdesc
        x y xP hQns hQ'eq hy_ne hu₂_sq hu₃_sq hxP1

/-- If `g ∈ Gℚ` fixes `x ∈ K`, then `x` lies in the fixed field of `Subgroup.zpowers g`. -/
private lemma mem_fixedField_zpowers_of_fix {g : Gℚ} {x : K} (hx : g.toAlgHom x = x) :
    x ∈ IntermediateField.fixedField (Subgroup.zpowers g) := by
  intro ⟨_, k, rfl⟩
  change (g ^ k).toAlgHom x = x
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one]
    change (g ^ (n : ℤ)).toAlgHom (g.toAlgHom x) = x
    rw [hx]; exact ih
  | pred n ih =>
    have hinv : g⁻¹.toAlgHom x = x := by
      apply g.toAlgHom.injective
      change (g * g⁻¹).toAlgHom x = g.toAlgHom x
      rw [mul_inv_cancel, hx]; rfl
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    change (g ^ (-(n : ℤ))).toAlgHom (g⁻¹.toAlgHom x) = x
    rw [hinv]; exact ih

/-- The quotient `Gal(AlgebraicClosure ℚ / ℚ) ⧸ L.fixingSubgroup` is finite for the splitting
field `L = ℚ(e₁, e₂, e₃)` of `x³ + aZ x + bZ`. -/
private lemma finite_quot_fixingSubgroup (aZ bZ : ℤ) (e₁ e₂ e₃ : K)
    (hpoly : ∀ x : K, x ^ 3 + (aZ : K) * x + (bZ : K) = (x - e₁) * (x - e₂) * (x - e₃)) :
    let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ))
    Finite (Gal(AlgebraicClosure ℚ/ℚ) ⧸ L.fixingSubgroup) := by
  intro L
  have he1L : e₁ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have he2L : e₂ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have he3L : e₃ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  let rootsFin : Finset K := {e₁, e₂, e₃}
  have hmap_root : ∀ (g : Gℚ) (e : K),
      e ^ 3 + (aZ : K) * e + (bZ : K) = 0 → g.toAlgHom e ∈ rootsFin := by
    intro g e he0
    have h0 : g.toAlgHom e ^ 3 + (aZ : K) * g.toAlgHom e + (bZ : K) = 0 := by
      have := congrArg g.toAlgHom he0
      simpa only [map_add, map_mul, map_pow, map_intCast, map_zero] using this
    rw [hpoly] at h0
    simp only [rootsFin, Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp h0 with h12' | h3'
    · rcases mul_eq_zero.mp h12' with h1' | h2'
      · left; exact sub_eq_zero.mp h1'
      · right; left; exact sub_eq_zero.mp h2'
    · right; right; exact sub_eq_zero.mp h3'
  let ψQ : Gal(AlgebraicClosure ℚ/ℚ) ⧸ L.fixingSubgroup → Fin 3 → rootsFin := fun q =>
    Quotient.liftOn' q (fun g i =>
      match i with
      | ⟨0, _⟩ => ⟨g.toAlgHom e₁, hmap_root g e₁ (by rw [hpoly]; ring)⟩
      | ⟨1, _⟩ => ⟨g.toAlgHom e₂, hmap_root g e₂ (by rw [hpoly]; ring)⟩
      | ⟨2, _⟩ => ⟨g.toAlgHom e₃, hmap_root g e₃ (by rw [hpoly]; ring)⟩)
      (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ L.fixingSubgroup := QuotientGroup.leftRel_apply.mp hrel
        have heq_on : ∀ e ∈ L, g₁.toAlgHom e = g₂.toAlgHom e := fun e he => by
          have h1 := hmem ⟨e, he⟩
          change (g₁⁻¹ * g₂).toAlgHom e = e at h1
          have h2 := congrArg g₁.toAlgHom h1
          have h3 : g₁.toAlgHom ((g₁⁻¹ * g₂).toAlgHom e) = g₂.toAlgHom e := by
            change (g₁ * (g₁⁻¹ * g₂)).toAlgHom e = g₂.toAlgHom e
            rw [mul_inv_cancel_left]
          exact h2.symm.trans h3
        funext i
        fin_cases i
        · exact Subtype.ext (heq_on e₁ he1L)
        · exact Subtype.ext (heq_on e₂ he2L)
        · exact Subtype.ext (heq_on e₃ he3L))
  refine Finite.of_injective ψQ ?_
  intro q₁ q₂ hq
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  rw [QuotientGroup.eq]
  have h0 : g₁.toAlgHom e₁ = g₂.toAlgHom e₁ := congrArg Subtype.val (congrFun hq ⟨0, by omega⟩)
  have h1 : g₁.toAlgHom e₂ = g₂.toAlgHom e₂ := congrArg Subtype.val (congrFun hq ⟨1, by omega⟩)
  have h2 : g₁.toAlgHom e₃ = g₂.toAlgHom e₃ := congrArg Subtype.val (congrFun hq ⟨2, by omega⟩)
  have hfix : ∀ e : K, g₁.toAlgHom e = g₂.toAlgHom e → (g₁⁻¹ * g₂).toAlgHom e = e := by
    intro e he
    apply g₁.toAlgHom.injective
    change (g₁ * (g₁⁻¹ * g₂)).toAlgHom e = g₁.toAlgHom e
    rw [mul_inv_cancel_left]; exact he.symm
  have hle : L ≤ IntermediateField.fixedField (Subgroup.zpowers (g₁⁻¹ * g₂)) := by
    rw [IntermediateField.adjoin_le_iff]
    intro r hr
    rcases hr with hr | hr | hr
    · rw [hr]; exact mem_fixedField_zpowers_of_fix (hfix e₁ h0)
    · rw [hr]; exact mem_fixedField_zpowers_of_fix (hfix e₂ h1)
    · rw [hr]; exact mem_fixedField_zpowers_of_fix (hfix e₃ h2)
  intro ⟨x, hx⟩
  exact hle hx ⟨g₁⁻¹ * g₂, Subgroup.mem_zpowers _⟩

/-- Witness data attached to a 2-Selmer class `c ∈ Sel_2(W)` via Hilbert 90 and local
unramifiedness outside `S`. -/
private structure Sel2Witness (W : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [NumberField L]
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (χ₁ χ₂ : torsionSub W 2 → ℤˣ) (c : sel2Of W) where
  z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1
  hz : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z = 0
  β₁ : Lˣ
  β₂ : Lˣ
  γ₁ : K
  γ₂ : K
  hmk : mkH1 (torsionRep W 2) z hz = c.1
  hγ₁2 : γ₁ ^ 2 = β₁.1.1
  hγ₂2 : γ₂ ^ 2 = β₂.1.1
  hγ₁_act : ∀ τ : L.fixingSubgroup, τ.1.toAlgHom γ₁ = ((χ₁ ((z.1 1) τ.1) : ℤ) : K) * γ₁
  hγ₂_act : ∀ τ : L.fixingSubgroup, τ.1.toAlgHom γ₂ = ((χ₂ ((z.1 1) τ.1) : ℤ) : K) * γ₂
  hβ₁_unr : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S → Even (WithZero.log (w.valuation L β₁.1))
  hβ₂_unr : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S → Even (WithZero.log (w.valuation L β₂.1))

/-- Finiteness of `Sel_2(W)` for every quadratic twist `W = E^d` (`d ≠ 0`). -/
private lemma finite_sel2Of (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) :
    Finite (sel2Of (E.quadraticTwist d)) := by
  let W := E.quadraticTwist d
  let aZ : ℤ := d ^ 2 * E.A
  let bZ : ℤ := d ^ 3 * E.B
  have hΔZ : 4 * aZ ^ 3 + 27 * bZ ^ 2 ≠ 0 := by
    have : 4 * aZ ^ 3 + 27 * bZ ^ 2 = d ^ 6 * (4 * E.A ^ 3 + 27 * E.B ^ 2) := by
      dsimp only [aZ, bZ]; ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 6 hd) E.Δ_ne_zero
  obtain ⟨e₁, e₂, e₃, hpoly, hsum, hpair, _, h12, h23, h13, hint1, hint2, hint3⟩ :=
    exists_cubic_roots aZ bZ hΔZ
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ))
  have : FiniteDimensional ℚ L := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z _
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
  have : NumberField L := ⟨⟩
  have he1L : e₁ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have he2L : e₂ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have he3L : e₃ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  obtain ⟨T₁, T₂, T₃, χ₁, hT1, hT2, hT3, hall, hχ1_0, hχ1_1, hχ1_2, hχ1_3, hχ1_mul⟩ :=
    two_torsion_structure E hd e₁ e₂ e₃ hpoly h12 h23 h13
  obtain ⟨T₁', T₂', T₃', χ₂, hT1', hT2', hT3', hall', hχ2_0, hχ2_1, hχ2_2, hχ2_3, hχ2_mul⟩ :=
    two_torsion_structure E hd e₂ e₁ e₃
      (fun x => by rw [hpoly x]; ring) h12.symm h13 h23
  have hT1'_eq : T₁' = T₂ := by
    obtain ⟨_, h1⟩ := hT1'; obtain ⟨_, h2⟩ := hT2
    exact Subtype.ext (h1.trans h2.symm)
  have hT2'_eq : T₂' = T₁ := by
    obtain ⟨_, h1⟩ := hT2'; obtain ⟨_, h2⟩ := hT1
    exact Subtype.ext (h1.trans h2.symm)
  have hχ_inj : ∀ T : torsionSub W 2, χ₁ T = 1 → χ₂ T = 1 → T = 0 := by
    intro T h1 h2
    rcases hall T with rfl | rfl | rfl | rfl
    · rfl
    · rw [← hT2'_eq, hχ2_2] at h2; exact absurd h2 (by decide)
    · rw [hχ1_2] at h1; exact absurd h1 (by decide)
    · rw [hχ1_3] at h1; exact absurd h1 (by decide)
  have hS_fin : {w : HeightOneSpectrum (𝓞 L) |
      w.valuation L (⟨e₁, he1L⟩ - ⟨e₂, he2L⟩ : L) ≠ 1 ∨
      w.valuation L (⟨e₂, he2L⟩ - ⟨e₃, he3L⟩ : L) ≠ 1 ∨
      w.valuation L (⟨e₁, he1L⟩ - ⟨e₃, he3L⟩ : L) ≠ 1}.Finite := by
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
    exact (hfin_ne _ (sub_ne_zero.mpr (fun h => h12 (congrArg Subtype.val h)))).union
      ((hfin_ne _ (sub_ne_zero.mpr (fun h => h23 (congrArg Subtype.val h)))).union
       (hfin_ne _ (sub_ne_zero.mpr (fun h => h13 (congrArg Subtype.val h)))))
  let S : Finset (HeightOneSpectrum (𝓞 L)) := hS_fin.toFinset
  let HS := {q : Lˣ ⧸ sqSubgroup L //
    ∃ x : Lˣ, QuotientGroup.mk (s := sqSubgroup L) x = q ∧
      ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S → Even (WithZero.log (w.valuation L x.1))}
  have : Finite HS := finite_selmer_units L S
  have hU_fix_W2 : ∀ (τ : L.fixingSubgroup) (T : torsionSub W 2),
      (torsionRep W 2).ρ τ.1 T = T := by
    intro τ T
    rcases hall T with hT | hT | hT | hT <;> rw [hT]
    · exact map_zero _
    · obtain ⟨h1, hT1_eq⟩ := hT1
      apply Subtype.ext; change W.galoisRepresentation.ρ τ.1 T₁.1 = T₁.1; rw [hT1_eq]
      change Affine.Point.some (τ.1.toAlgHom e₁) (τ.1.toAlgHom 0) _ = Affine.Point.some e₁ 0 h1
      congr 1
      · exact τ.2 ⟨e₁, he1L⟩
      · exact map_zero _
    · obtain ⟨h2, hT2_eq⟩ := hT2
      apply Subtype.ext; change W.galoisRepresentation.ρ τ.1 T₂.1 = T₂.1; rw [hT2_eq]
      change Affine.Point.some (τ.1.toAlgHom e₂) (τ.1.toAlgHom 0) _ = Affine.Point.some e₂ 0 h2
      congr 1
      · exact τ.2 ⟨e₂, he2L⟩
      · exact map_zero _
    · obtain ⟨h3, hT3_eq⟩ := hT3
      apply Subtype.ext; change W.galoisRepresentation.ρ τ.1 T₃.1 = T₃.1; rw [hT3_eq]
      change Affine.Point.some (τ.1.toAlgHom e₃) (τ.1.toAlgHom 0) _ = Affine.Point.some e₃ 0 h3
      congr 1
      · exact τ.2 ⟨e₃, he3L⟩
      · exact map_zero _
  have hmkChar : ∀ (z : (TopRep.homogeneousCochains (torsionRep W 2)).X 1)
      (_hz : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom z = 0)
      (χ : torsionSub W 2 → ℤˣ) (_hχ0 : χ 0 = 1)
      (_hχmul : ∀ A B, χ (A + B) = χ A * χ B),
      ∃ φ : L.fixingSubgroup →* ℤˣ, Continuous φ ∧ ∀ τ : L.fixingSubgroup, φ τ = χ ((z.1 1) τ.1) := by
    intro z hz χ hχ0 hχmul
    let φ : L.fixingSubgroup →* ℤˣ :=
      { toFun := fun τ => χ ((z.1 1) τ.1)
        map_one' := (congrArg χ (cocycle1_one W z hz)).trans hχ0
        map_mul' := fun τ₁ τ₂ => by
          have h1 : (z.1 1) (τ₁.1 * τ₂.1) = (z.1 1) τ₁.1 + (z.1 1) τ₂.1 := by
            have hm := cocycle1_mul W z hz τ₁.1 τ₂.1
            rw [hU_fix_W2 τ₁] at hm
            exact hm
          exact (congrArg χ h1).trans (hχmul _ _) }
    have hcont : Continuous φ := by
      let : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
      exact (continuous_of_discreteTopology (f := χ)).comp
        (((z.1 1).continuous).comp continuous_subtype_val)
    exact ⟨φ, hcont, fun _ => rfl⟩
  have hwit_nonempty : ∀ c : sel2Of W, Nonempty (Sel2Witness W L S χ₁ χ₂ c) := by
    intro c
    obtain ⟨z, hz, hzc⟩ := exists_mkH1 (torsionRep W 2) c.1
    obtain ⟨φ₁, hφ₁_cont, hφ₁⟩ := hmkChar z hz χ₁ hχ1_0 hχ1_mul
    obtain ⟨φ₂, hφ₂_cont, hφ₂⟩ := hmkChar z hz χ₂ hχ2_0 hχ2_mul
    obtain ⟨β₁, γ₁, hγ₁2, hγ₁_act⟩ := hilbert90_quad_char L φ₁ hφ₁_cont
    obtain ⟨β₂, γ₂, hγ₂2, hγ₂_act⟩ := hilbert90_quad_char L φ₂ hφ₂_cont
    have hγ₁' : ∀ τ : L.fixingSubgroup, τ.1.toAlgHom γ₁ = ((χ₁ ((z.1 1) τ.1) : ℤ) : K) * γ₁ :=
      fun τ => by rw [← hφ₁ τ]; exact hγ₁_act τ
    have hγ₂' : ∀ τ : L.fixingSubgroup, τ.1.toAlgHom γ₂ = ((χ₂ ((z.1 1) τ.1) : ℤ) : K) * γ₂ :=
      fun τ => by rw [← hφ₂ τ]; exact hγ₂_act τ
    have hsel_z : mkH1 (torsionRep W 2) z hz ∈ sel2Of W := by rw [hzc]; exact c.2
    have hβ₁_unr : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S → Even (WithZero.log (w.valuation L β₁.1)) := by
      intro w hw
      have hnot : ¬(w.valuation L (⟨e₁, he1L⟩ - ⟨e₂, he2L⟩ : L) ≠ 1 ∨
          w.valuation L (⟨e₂, he2L⟩ - ⟨e₃, he3L⟩ : L) ≠ 1 ∨
          w.valuation L (⟨e₁, he1L⟩ - ⟨e₃, he3L⟩ : L) ≠ 1) := by
        simpa [S] using hw
      push Not at hnot
      exact sel2_char_unramified E e₁ e₂ e₃ hpoly hsum hpair h12 h23 h13 hint1 hint2 hint3
        L rfl he1L he2L he3L T₁ T₂ T₃ χ₁ hT1 hT2 hT3 hall hχ1_0 hχ1_1 hχ1_2 hχ1_3
        z hz hsel_z β₁ γ₁ hγ₁2 hγ₁' w hnot.1 hnot.2.2
    have hβ₂_unr : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S → Even (WithZero.log (w.valuation L β₂.1)) := by
      intro w hw
      have hnot : ¬(w.valuation L (⟨e₁, he1L⟩ - ⟨e₂, he2L⟩ : L) ≠ 1 ∨
          w.valuation L (⟨e₂, he2L⟩ - ⟨e₃, he3L⟩ : L) ≠ 1 ∨
          w.valuation L (⟨e₁, he1L⟩ - ⟨e₃, he3L⟩ : L) ≠ 1) := by
        simpa [S] using hw
      push Not at hnot
      have hw21 : w.valuation L (⟨e₂, he2L⟩ - ⟨e₁, he1L⟩ : L) = 1 := by
        rw [← neg_sub, (w.valuation L).map_neg]; exact hnot.1
      have hL_eq2 : L = IntermediateField.adjoin ℚ ({e₂, e₁, e₃} : Set (AlgebraicClosure ℚ)) := by
        dsimp only [L]; congr 1; ext x; simp; tauto
      exact sel2_char_unramified E e₂ e₁ e₃
        (fun x => by rw [hpoly x]; ring) (by linear_combination hsum) (by linear_combination hpair)
        h12.symm h13 h23 hint2 hint1 hint3 L hL_eq2 he2L he1L he3L
        T₁' T₂' T₃' χ₂ hT1' hT2' hT3' hall' hχ2_0 hχ2_1 hχ2_2 hχ2_3
        z hz hsel_z β₂ γ₂ hγ₂2 hγ₂' w hw21 hnot.2.1
    exact ⟨⟨z, hz, β₁, β₂, γ₁, γ₂, hzc, hγ₁2, hγ₂2, hγ₁', hγ₂', hβ₁_unr, hβ₂_unr⟩⟩
  let wit : ∀ c : sel2Of W, Sel2Witness W L S χ₁ χ₂ c := fun c => Classical.choice (hwit_nonempty c)
  let Φ : sel2Of W → HS × HS := fun c =>
    (⟨QuotientGroup.mk (s := sqSubgroup L) (wit c).β₁, ⟨(wit c).β₁, rfl, (wit c).hβ₁_unr⟩⟩,
     ⟨QuotientGroup.mk (s := sqSubgroup L) (wit c).β₂, ⟨(wit c).β₂, rfl, (wit c).hβ₂_unr⟩⟩)
  have hQ_fin : Finite (Gal(AlgebraicClosure ℚ/ℚ) ⧸ L.fixingSubgroup) :=
    finite_quot_fixingSubgroup aZ bZ e₁ e₂ e₃ hpoly
  have hW2_fin : Finite (torsionSub W 2) := by
    have hsub : (Set.univ : Set (torsionSub W 2)) ⊆ {0, T₁, T₂, T₃} := by
      intro T _; rcases hall T with rfl | rfl | rfl | rfl <;> simp
    exact Set.finite_univ_iff.mp ((Set.toFinite _).subset hsub)
  have hfib_Φ : ∀ p : HS × HS, (Φ ⁻¹' {p}).Finite := by
    intro p
    by_cases hne : (Φ ⁻¹' {p}).Nonempty
    · obtain ⟨c₀, hc₀⟩ := hne
      let w₀ := wit c₀
      have hvanish : ∀ c : sel2Of W, c ∈ Φ ⁻¹' {p} →
          ∀ τ : L.fixingSubgroup, (((wit c).z - w₀.z).1 1) τ.1 = 0 := by
        intro c hc τ
        let wc := wit c
        have hΦeq : Φ c = Φ c₀ := by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hc hc₀
          rw [hc, hc₀]
        have hq1 : QuotientGroup.mk (s := sqSubgroup L) wc.β₁ =
            QuotientGroup.mk (s := sqSubgroup L) w₀.β₁ :=
          congrArg (fun x => x.1.1) hΦeq
        have hq2 : QuotientGroup.mk (s := sqSubgroup L) wc.β₂ =
            QuotientGroup.mk (s := sqSubgroup L) w₀.β₂ :=
          congrArg (fun x => x.2.1) hΦeq
        have hsame_χ : ∀ (βa βb : Lˣ) (γa γb : K) (χ : torsionSub W 2 → ℤˣ)
            (hχa : τ.1.toAlgHom γa = ((χ ((wc.z.1 1) τ.1) : ℤ) : K) * γa)
            (hχb : τ.1.toAlgHom γb = ((χ ((w₀.z.1 1) τ.1) : ℤ) : K) * γb),
            γa ^ 2 = βa.1.1 → γb ^ 2 = βb.1.1 →
            QuotientGroup.mk (s := sqSubgroup L) βa = QuotientGroup.mk (s := sqSubgroup L) βb →
            χ ((wc.z.1 1) τ.1) = χ ((w₀.z.1 1) τ.1) := by
          intro βa βb γa γb χ hχa hχb hγa2 hγb2 hq
          rw [QuotientGroup.eq] at hq
          obtain ⟨s, hs⟩ := hq
          have hγa_ne : γa ≠ 0 := fun h0 => βa.ne_zero (Subtype.ext (by rw [← hγa2, h0]; simp))
          have hγb_ne : γb ≠ 0 := fun h0 => βb.ne_zero (Subtype.ext (by rw [← hγb2, h0]; simp))
          have hs_ne : s.1.1 ≠ 0 := fun h0 => s.ne_zero (Subtype.ext h0)
          have hs_eq : βb.1.1 = βa.1.1 * s.1.1 ^ 2 := by
            have h1 : βa * s ^ 2 = βb := by
              have h2 : βa⁻¹ * βb = s ^ 2 := hs.symm
              rw [← h2, mul_inv_cancel_left]
            exact (congrArg (fun u : Lˣ => u.1.1) h1).symm
          have hsq_eq : (γb / (γa * s.1.1)) ^ 2 = 1 := by
            rw [div_pow, mul_pow, hγa2, hγb2, hs_eq,
              div_self (mul_ne_zero (by rw [← hγa2]; exact pow_ne_zero 2 hγa_ne)
                (pow_ne_zero 2 hs_ne))]
          have hpm : γb = γa * s.1.1 ∨ γb = -(γa * s.1.1) := by
            rcases sq_eq_one_iff.mp hsq_eq with h1 | h1
            · left; exact (div_eq_iff (mul_ne_zero hγa_ne hs_ne)).mp h1 |>.trans (by ring)
            · right; exact (div_eq_iff (mul_ne_zero hγa_ne hs_ne)).mp h1 |>.trans (by ring)
          have hτs : τ.1.toAlgHom s.1.1 = s.1.1 := τ.2 s.1
          have heqK : ((χ ((wc.z.1 1) τ.1) : ℤ) : K) = ((χ ((w₀.z.1 1) τ.1) : ℤ) : K) := by
            rcases hpm with hpm | hpm
            · have h1 : τ.1.toAlgHom γb = ((χ ((wc.z.1 1) τ.1) : ℤ) : K) * γb := by
                rw [hpm, map_mul, hχa, hτs]; ring
              rw [hχb] at h1
              exact (mul_right_cancel₀ hγb_ne h1).symm
            · have h1 : τ.1.toAlgHom γb = ((χ ((wc.z.1 1) τ.1) : ℤ) : K) * γb := by
                rw [hpm, map_neg, map_mul, hχa, hτs]; ring
              rw [hχb] at h1
              exact (mul_right_cancel₀ hγb_ne h1).symm
          have heqZ : (χ ((wc.z.1 1) τ.1) : ℤ) = (χ ((w₀.z.1 1) τ.1) : ℤ) := by exact_mod_cast heqK
          exact Units.ext heqZ
        have h1eq := hsame_χ wc.β₁ w₀.β₁ wc.γ₁ w₀.γ₁ χ₁ (wc.hγ₁_act τ) (w₀.hγ₁_act τ) wc.hγ₁2 w₀.hγ₁2 hq1
        have h2eq := hsame_χ wc.β₂ w₀.β₂ wc.γ₂ w₀.γ₂ χ₂ (wc.hγ₂_act τ) (w₀.hγ₂_act τ) wc.hγ₂2 w₀.hγ₂2 hq2
        have hsub_t : ((wc.z - w₀.z).1 1) τ.1 = (wc.z.1 1) τ.1 + (w₀.z.1 1) τ.1 := by
          change (wc.z.1 1) τ.1 - (w₀.z.1 1) τ.1 = (wc.z.1 1) τ.1 + (w₀.z.1 1) τ.1
          have h2x : (w₀.z.1 1) τ.1 + (w₀.z.1 1) τ.1 = 0 := by
            apply Subtype.ext; have ht2 : (2 : ℕ) • ((w₀.z.1 1) τ.1).1 = 0 := ((w₀.z.1 1) τ.1).2
            rwa [two_nsmul] at ht2
          rw [sub_eq_add_neg]
          congr 1
          exact neg_eq_of_add_eq_zero_right h2x
        apply hχ_inj
        · rw [hsub_t, hχ1_mul, h1eq]
          rcases Int.units_eq_one_or (χ₁ ((w₀.z.1 1) τ.1)) with h' | h' <;> simp [h']
        · rw [hsub_t, hχ2_mul, h2eq]
          rcases Int.units_eq_one_or (χ₂ ((w₀.z.1 1) τ.1)) with h' | h' <;> simp [h']
      let ψF : (Φ ⁻¹' {p} : Set (sel2Of W)) →
          (Gal(AlgebraicClosure ℚ/ℚ) ⧸ L.fixingSubgroup → torsionSub W 2) :=
        fun ⟨c, _⟩ q => (((wit c).z - w₀.z).1 1) (Quotient.out q)
      have hψF_inj : Function.Injective ψF := by
        rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
        apply Subtype.ext; apply Subtype.ext
        let w₁ := wit c₁
        let w₂ := wit c₂
        have hz_eq : w₁.z = w₂.z := by
          have h1g : ∀ g : Gal(AlgebraicClosure ℚ/ℚ),
              ((w₁.z - w₀.z).1 1) g = ((w₂.z - w₀.z).1 1) g := by
            intro g
            let q : Gal(AlgebraicClosure ℚ/ℚ) ⧸ L.fixingSubgroup := QuotientGroup.mk g
            have hrel : (Quotient.out q)⁻¹ * g ∈ L.fixingSubgroup :=
              QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q))
            let τ : L.fixingSubgroup := ⟨(Quotient.out q)⁻¹ * g, hrel⟩
            have hmul_g : g = Quotient.out q * τ.1 := by simp [τ]
            have hdz₁ : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom (w₁.z - w₀.z) = 0 := by
              rw [map_sub, w₁.hz, w₀.hz, sub_self]
            have hdz₂ : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom (w₂.z - w₀.z) = 0 := by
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
          have hz1_g : (w₁.z.1 g₀) g₁ = (torsionRep W 2).ρ g₀ ((w₁.z.1 1) (g₀⁻¹ * g₁)) := by
            have h1 : (w₁.z.1 g₀) g₁ = (torsionRep W 2).ρ g₀ ((w₁.z.1 (g₀⁻¹ * g₀)) (g₀⁻¹ * g₁)) :=
              hinv1.symm
            simpa only [inv_mul_cancel] using h1
          have hz2_g : (w₂.z.1 g₀) g₁ = (torsionRep W 2).ρ g₀ ((w₂.z.1 1) (g₀⁻¹ * g₁)) := by
            have h1 : (w₂.z.1 g₀) g₁ = (torsionRep W 2).ρ g₀ ((w₂.z.1 (g₀⁻¹ * g₀)) (g₀⁻¹ * g₁)) :=
              hinv2.symm
            simpa only [inv_mul_cancel] using h1
          have hsame1 : (w₁.z.1 1) (g₀⁻¹ * g₁) = (w₂.z.1 1) (g₀⁻¹ * g₁) := by
            have hdiff := h1g (g₀⁻¹ * g₁)
            change (w₁.z.1 1) (g₀⁻¹ * g₁) - (w₀.z.1 1) (g₀⁻¹ * g₁) =
              (w₂.z.1 1) (g₀⁻¹ * g₁) - (w₀.z.1 1) (g₀⁻¹ * g₁) at hdiff
            exact sub_left_inj.mp hdiff
          rw [hz1_g, hz2_g, hsame1]
        rw [← w₁.hmk, ← w₂.hmk]
        have : ∀ (a b : (TopRep.homogeneousCochains (torsionRep W 2)).X 1)
            (ha : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom a = 0)
            (hb : ((TopRep.homogeneousCochains (torsionRep W 2)).d 1 2).hom b = 0),
            a = b → mkH1 (torsionRep W 2) a ha = mkH1 (torsionRep W 2) b hb := by
          rintro a _ ha hb rfl; rfl
        exact this w₁.z w₂.z w₁.hz w₂.hz hz_eq
      have : Finite (Φ ⁻¹' {p} : Set (sel2Of W)) := Finite.of_injective ψF hψF_inj
      exact Set.finite_coe_iff.mp this
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have : (Set.univ : Set (sel2Of W)).Finite := by
    have : (Set.univ : Set (sel2Of W)) = ⋃ p : HS × HS, Φ ⁻¹' {p} := by
      ext c; simp
    exact this ▸ Set.finite_iUnion hfib_Φ
  exact Set.finite_univ_iff.mp this

end Sel2Finite

end OMA.P_Goldfeld_two_le_R3_H3

/- ### Part 8: Main Theorem `OMA.solution` -/

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3.H3 := by
  intro E d hd
  obtain ⟨f, hf⟩ := OMA.P_Goldfeld_two_le_R3_H3.kummer_quot_injective E hd
  have hfin_sel : Finite (OMA.P_Goldfeld_two_le_R3_H3.sel2Of (E.quadraticTwist d)) :=
    OMA.P_Goldfeld_two_le_R3_H3.finite_sel2Of E hd
  have hfin_div : Finite (OMA.P_Goldfeld_two_le_R3_H3.divSel2Of (E.quadraticTwist d)) :=
    Finite.of_injective (AddSubgroup.inclusion
      (OMA.P_Goldfeld_two_le_R3_H3.divSel2Of_le_sel2Of (E.quadraticTwist d)))
      (AddSubgroup.inclusion_injective _)
  exact Nat.card_le_card_of_injective f hf
