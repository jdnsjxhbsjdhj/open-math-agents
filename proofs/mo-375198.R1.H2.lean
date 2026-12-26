import OMAReductions.R_mo_375198_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
# Proof of `mo-375198.R1.H2`: vertical minimal tori from simple closed geodesics

Given a smooth embedded closed geodesic `γ : Circle → S` on a closed Riemannian surface `(S, g)`,
the product map `Prod.map γ id : Circle × Circle → S × Circle` is a smooth embedded minimal torus
whose `torusArea` equals `2 * Real.pi` times the curve length of `γ`.

The first variation splits into two parts:
1. The surface variation `∂_t √E₁|_{t=0}`, whose `θ`-integral vanishes for every fixed `φ` by the
   geodesic criticality hypothesis on `γ`.
2. The circle variation `(√E₁ / 2) * ∂_t ‖∂_φ z‖²|_{t=0}` for `z(t, θ, φ) ∈ S¹ ⊂ ℂ`, where
   `‖z‖² = 1` implies `⟨z, ∂_t z⟩ = 0`, so Schwarz symmetry turns `∂_t ‖∂_φ z‖²|_{t=0}` into an
   exact `φ`-derivative `2 * ∂_φ ⟨I * e^{iφ}, ∂_t z(0, θ, φ)⟩`, whose integral over `[0, 2π]`
   vanishes by `2π`-periodicity and the fundamental theorem of calculus.
The cross terms `E₂`, `G₁`, and `B²` are nonnegative and vanish at `t = 0`, so their `t`-derivatives
at `t = 0` vanish by Fermat's theorem (`IsLocalMin.deriv_eq_zero`).
-/

open OMA.S_mo_375198 OMA.R_mo_375198_R1 Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace OMA.P_mo_375198_R1_H2

noncomputable section

private lemma contMDiff_fromAngles :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) TorusModel ∞ fromAngles :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

private lemma hasDerivAt_complexExpMulI (φ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.I * Complex.exp (φ * Complex.I)) φ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I φ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I
  have h2 := h1.cexp
  simpa [mul_comm] using h2

private lemma contMDiff_coe_circle :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere

private lemma mfderiv_coe_circleExp (φ : ℝ) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp φ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ 1) = Complex.I * Complex.exp (φ * Complex.I) := by
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp φ) :=
    contMDiff_coe_circle.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ :=
    (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) φ =
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp φ)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ) :=
    mfderiv_comp φ h1 h2
  have heval := DFunLike.congr_fun hcomp.symm 1
  change mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp φ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ 1) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => Complex.exp (t * Complex.I)) φ 1 at heval
  rw [heval, mfderiv_eq_fderiv, (hasDerivAt_complexExpMulI φ).hasFDerivAt.fderiv]
  exact one_smul ℝ _

private lemma inner_I_mul_exp_self (φ : ℝ) :
    @inner ℝ ℂ _ (Complex.I * Complex.exp (φ * Complex.I))
      (Complex.I * Complex.exp (φ * Complex.I)) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma mfderiv_circleExp_ne_zero (φ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ 1 ≠ 0 := by
  intro h0
  have h := mfderiv_coe_circleExp φ
  rw [h0, map_zero] at h
  have hne : Complex.I * Complex.exp (φ * Complex.I) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  exact hne h.symm

private lemma mfderiv_injective_of_isImmersion
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {γ : Circle → S} (hγ : IsImmersion (𝓡 1) (𝓡 2) ∞ γ) (u : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) γ u) := by
  rcases hγ with ⟨F, hF1, hF2, hF⟩
  have hu := hF u
  have hdom_md : hu.domChart.MDifferentiable (𝓡 1) (𝓡 1) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hu.domChart_mem_maximalAtlas).mdifferentiableOn (by simp),
     (contMDiffOn_symm_of_mem_maximalAtlas hu.domChart_mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  have hdom : MDifferentiableAt (𝓡 1) (𝓡 1) hu.domChart u :=
    hdom_md.mdifferentiableAt hu.mem_domChart_source
  have hcod : MDifferentiableAt (𝓡 2) (𝓡 2) hu.codChart (γ u) :=
    (contMDiffAt_of_mem_maximalAtlas hu.codChart_mem_maximalAtlas hu.mem_codChart_source).mdifferentiableAt (by simp)
  have hγ_diff : MDifferentiableAt (𝓡 1) (𝓡 2) γ u :=
    hF.contMDiff.mdifferentiableAt (by simp)
  have hev : (hu.codChart ∘ γ) =ᶠ[nhds u] (fun y => hu.equiv (hu.domChart y, 0)) := by
    filter_upwards [hu.domChart.open_source.mem_nhds hu.mem_domChart_source] with y hy
    have hmem : hu.domChart y ∈ (hu.domChart.extend (𝓡 1)).target := by
      simpa [OpenPartialHomeomorph.extend] using hu.domChart.map_source hy
    have hw := hu.writtenInCharts hmem
    simpa [OpenPartialHomeomorph.extend, hu.domChart.left_inv hy] using hw
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] Coordinates :=
    hu.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) F)
  have hL_diff : HasMFDerivAt (𝓡 1) (𝓡 2) (fun x : EuclideanSpace ℝ (Fin 1) => hu.equiv (x, 0))
      (hu.domChart u) L := L.hasFDerivAt.hasMFDerivAt
  have hcomp_eq : (mfderiv (𝓡 2) (𝓡 2) hu.codChart (γ u)).comp (mfderiv (𝓡 1) (𝓡 2) γ u) =
      L.comp (mfderiv (𝓡 1) (𝓡 1) hu.domChart u) := by
    rw [← mfderiv_comp u hcod hγ_diff, hev.mfderiv_eq]
    exact (hL_diff.comp u hdom.hasMFDerivAt).mfderiv
  intro v w hvw
  let v' : EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡 1) (𝓡 1) hu.domChart u v
  let w' : EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡 1) (𝓡 1) hu.domChart u w
  have heq : L v' = L w' := by
    have h1 := DFunLike.congr_fun hcomp_eq v
    have h2 := DFunLike.congr_fun hcomp_eq w
    change (mfderiv (𝓡 2) (𝓡 2) hu.codChart (γ u)) (mfderiv (𝓡 1) (𝓡 2) γ u v) = L v' at h1
    change (mfderiv (𝓡 2) (𝓡 2) hu.codChart (γ u)) (mfderiv (𝓡 1) (𝓡 2) γ u w) = L w' at h2
    rw [← h1, ← h2, hvw]
  have hdom_eq : mfderiv (𝓡 1) (𝓡 1) hu.domChart u v = mfderiv (𝓡 1) (𝓡 1) hu.domChart u w :=
    congrArg Prod.fst (hu.equiv.injective heq)
  exact hdom_md.mfderiv_injective hu.mem_domChart_source hdom_eq

private lemma prodMap_mfderiv_eval
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {γ : Circle → S} (hγ : ContMDiff (𝓡 1) (𝓡 2) ∞ γ) (a : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a (1, 0) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1, 0) ∧
    mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a (0, 1) =
      (0, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a.2 1) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun b : ℝ × ℝ => γ (Circle.exp b.1)) a
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
    have hγe : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 :=
      (hγ.comp contMDiff_circleExp).mdifferentiableAt (by simp)
    have hfst : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst a (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
    exact hγe.hasMFDerivAt.comp a hfst
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun b : ℝ × ℝ => Circle.exp b.2) a
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a.2 :=
      (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
    have hsnd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd a (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
    exact he.hasMFDerivAt.comp a hsnd
  have hprod : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a
      (((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
    h1.prodMk h2
  rw [hprod.mfderiv]
  constructor
  · exact Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a.2))
  · exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1)) rfl

private lemma productInner_fst_zero
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (v : TangentSpace (𝓡 2) p.1) :
    productInner g p (v, (0 : TangentSpace (𝓡 1) p.2)) (v, (0 : TangentSpace (𝓡 1) p.2)) =
      g.inner p.1 v v := by
  have h0 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 0 = 0 := map_zero _
  exact (congrArg (fun x : ℂ => g.inner p.1 v v + @inner ℝ ℂ _ x x) h0).trans
    ((congrArg (g.inner p.1 v v + ·) (inner_zero_left (0 : ℂ))).trans (add_zero _))

private lemma productInner_zero_snd
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (w : TangentSpace (𝓡 1) p.2) :
    productInner g p ((0 : TangentSpace (𝓡 2) p.1), w) ((0 : TangentSpace (𝓡 2) p.1), w) =
      @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 w)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 w) := by
  have h0 : g.inner p.1 0 0 = 0 := by
    have h1 : g.inner p.1 0 = 0 := map_zero (g.inner p.1)
    rw [h1]
    rfl
  exact (congrArg (· + _) h0).trans (zero_add _)

private lemma productInner_fst_snd_zero
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle)
    (v : TangentSpace (𝓡 2) p.1) (w : TangentSpace (𝓡 1) p.2) :
    productInner g p (v, (0 : TangentSpace (𝓡 1) p.2)) ((0 : TangentSpace (𝓡 2) p.1), w) = 0 := by
  have h1 : g.inner p.1 v 0 = 0 := map_zero (g.inner p.1 v)
  have h2 : @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 0)
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 w) = 0 :=
    (congrArg (fun x : ℂ => @inner ℝ ℂ _ x _) (map_zero _)).trans (inner_zero_left _)
  exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)

private lemma torusArea_prodMap_id
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {γ : Circle → S} (hγ : ContMDiff (𝓡 1) (𝓡 2) ∞ γ) :
    torusArea g (Prod.map γ id) = 2 * Real.pi *
      ∫ θ in Icc 0 (2 * Real.pi),
        let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
        Real.sqrt (g.inner (γ (Circle.exp θ)) v v) := by
  unfold torusArea
  have hint : ∀ a : ℝ × ℝ,
      let p := (Prod.map γ id) (fromAngles a)
      let D := mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a
      let v := D (1, 0)
      let w := D (0, 1)
      Real.sqrt (productInner g p v v * productInner g p w w - productInner g p v w ^ 2) =
      Real.sqrt (g.inner (γ (Circle.exp a.1))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1)) * (1 : ℝ) := by
    intro a
    obtain ⟨hv, hw⟩ := prodMap_mfderiv_eval hγ a
    let p0 : S × Circle := (γ (Circle.exp a.1), Circle.exp a.2)
    let v1 : TangentSpace (𝓡 2) p0.1 := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1
    let w2 : TangentSpace (𝓡 1) p0.2 := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a.2 1
    have hp1 : productInner g p0 (v1, (0 : TangentSpace (𝓡 1) p0.2))
        (v1, (0 : TangentSpace (𝓡 1) p0.2)) = g.inner p0.1 v1 v1 :=
      productInner_fst_zero g p0 v1
    have hp2 : productInner g p0 ((0 : TangentSpace (𝓡 2) p0.1), w2)
        ((0 : TangentSpace (𝓡 2) p0.1), w2) = 1 := by
      rw [productInner_zero_snd g p0 w2]
      dsimp only [p0, w2]
      rw [mfderiv_coe_circleExp, inner_I_mul_exp_self]
    have hp3 : productInner g p0 (v1, (0 : TangentSpace (𝓡 1) p0.2))
        ((0 : TangentSpace (𝓡 2) p0.1), w2) = 0 :=
      productInner_fst_snd_zero g p0 v1 w2
    change Real.sqrt (productInner g p0
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a (1, 0)) *
      productInner g p0
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a (0, 1))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a (0, 1)) -
      productInner g p0
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a (0, 1)) ^ 2) =
      Real.sqrt (g.inner p0.1 v1 v1) * 1
    rw [hv, hw]
    change Real.sqrt (productInner g p0 (v1, (0 : TangentSpace (𝓡 1) p0.2))
        (v1, (0 : TangentSpace (𝓡 1) p0.2)) *
      productInner g p0 ((0 : TangentSpace (𝓡 2) p0.1), w2)
        ((0 : TangentSpace (𝓡 2) p0.1), w2) -
      productInner g p0 (v1, (0 : TangentSpace (𝓡 1) p0.2))
        ((0 : TangentSpace (𝓡 2) p0.1), w2) ^ 2) = _
    rw [hp1, hp2, hp3]
    simp
  have hfun : (fun a : ℝ × ℝ =>
      let p := (Prod.map γ id) (fromAngles a)
      let D := mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((Prod.map γ id) ∘ fromAngles) a
      let v := D (1, 0)
      let w := D (0, 1)
      Real.sqrt (productInner g p v v * productInner g p w w - productInner g p v w ^ 2)) =
      (fun a : ℝ × ℝ =>
        Real.sqrt (g.inner (γ (Circle.exp a.1))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1)) * (1 : ℝ)) :=
    funext hint
  rw [hfun]
  have hprod := MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume)
    (f := fun θ : ℝ => Real.sqrt (g.inner (γ (Circle.exp θ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)))
    (g := fun _ : ℝ => (1 : ℝ))
    (s := Icc (0 : ℝ) (2 * Real.pi)) (t := Icc (0 : ℝ) (2 * Real.pi))
  rw [Measure.volume_eq_prod, hprod]
  have hone : ∫ _ in Icc (0 : ℝ) (2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by positivity), sub_zero]
  rw [hone, mul_comm]

/-- For a smooth `2π`-periodic unit-modulus variation `u : ℝ × ℝ → ℂ` of `φ ↦ exp(φ * I)`,
the first variation of `∫₀^{2π} ‖∂_φ u(t, φ)‖² dφ` vanishes at `t = 0`. -/
private lemma integral_deriv_circle_energy_eq_zero
    (u : ℝ × ℝ → ℂ) (hu : ContDiff ℝ ∞ u)
    (hnorm : ∀ t φ, ‖u (t, φ)‖ = 1)
    (hu0 : ∀ φ, u (0, φ) = Complex.exp (φ * Complex.I))
    (hper : ∀ t φ, u (t, φ + 2 * Real.pi) = u (t, φ)) :
    ∫ φ in Icc 0 (2 * Real.pi),
      deriv (fun t => @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1))) 0 = 0 := by
  let h : ℝ → ℝ := fun φ =>
    2 * @inner ℝ ℂ _ (Complex.I * Complex.exp (φ * Complex.I)) (fderiv ℝ u (0, φ) (1, 0))
  have hderiv_eq : ∀ φ : ℝ,
      HasDerivAt h
        (deriv (fun t => @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1))) 0) φ := by
    intro φ
    have hu_at : ContDiffAt ℝ ∞ u (0, φ) := hu.contDiffAt
    have hfd_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ u p) :=
      hu.fderiv_right (by simp)
    have hfd_at : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ u p)
        (fderiv ℝ (fderiv ℝ u) (0, φ)) (0, φ) :=
      (hfd_smooth.differentiable (by simp) (0, φ)).hasFDerivAt
    have hdt_uφ : HasDerivAt (fun t : ℝ => fderiv ℝ u (t, φ) (0, 1))
        (fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1)) 0 := by
      have hpath : HasDerivAt (fun t : ℝ => (t, φ)) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 φ)
      have h1 := hfd_at.comp_hasDerivAt 0 hpath
      exact (ContinuousLinearMap.apply ℝ ℂ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h1
    have hdφ_ut : HasDerivAt (fun ψ : ℝ => fderiv ℝ u (0, ψ) (1, 0))
        (fderiv ℝ (fderiv ℝ u) (0, φ) (0, 1) (1, 0)) φ := by
      have hpath : HasDerivAt (fun ψ : ℝ => ((0 : ℝ), ψ)) (0, 1) φ :=
        (hasDerivAt_const φ (0 : ℝ)).prodMk (hasDerivAt_id φ)
      have h1 := HasFDerivAt.comp_hasDerivAt (f := fun ψ : ℝ => ((0 : ℝ), ψ)) φ hfd_at hpath
      exact (ContinuousLinearMap.apply ℝ ℂ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt φ h1
    have hsymm : fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ u) (0, φ) (0, 1) (1, 0) :=
      (hu_at.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq (1, 0) (0, 1)
    have huφ0 : fderiv ℝ u (0, φ) (0, 1) = Complex.I * Complex.exp (φ * Complex.I) := by
      have h1 : HasDerivAt (fun ψ : ℝ => u (0, ψ)) (fderiv ℝ u (0, φ) (0, 1)) φ := by
        have hpath : HasDerivAt (fun ψ : ℝ => ((0 : ℝ), ψ)) (0, 1) φ :=
          (hasDerivAt_const φ (0 : ℝ)).prodMk (hasDerivAt_id φ)
        change HasDerivAt (u ∘ fun ψ : ℝ => ((0 : ℝ), ψ)) _ φ
        exact ((hu.differentiable (by simp) (0, φ)).hasFDerivAt).comp_hasDerivAt φ hpath
      have h2 : HasDerivAt (fun ψ : ℝ => u (0, ψ)) (Complex.I * Complex.exp (φ * Complex.I)) φ := by
        simpa [hu0] using hasDerivAt_complexExpMulI φ
      exact h1.unique h2
    have horth : @inner ℝ ℂ _ (Complex.exp (φ * Complex.I)) (fderiv ℝ u (0, φ) (1, 0)) = 0 := by
      have hdt_u : HasDerivAt (fun t : ℝ => u (t, φ)) (fderiv ℝ u (0, φ) (1, 0)) 0 := by
        have hpath : HasDerivAt (fun t : ℝ => (t, φ)) (1, 0) 0 :=
          (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 φ)
        exact ((hu.differentiable (by simp) (0, φ)).hasFDerivAt).comp_hasDerivAt 0 hpath
      have hinner_const : (fun t : ℝ => @inner ℝ ℂ _ (u (t, φ)) (u (t, φ))) = fun _ => (1 : ℝ) := by
        ext t
        rw [real_inner_self_eq_norm_sq, hnorm t φ]
        norm_num
      have hd1 : HasDerivAt (fun t : ℝ => @inner ℝ ℂ _ (u (t, φ)) (u (t, φ)))
          (@inner ℝ ℂ _ (u (0, φ)) (fderiv ℝ u (0, φ) (1, 0)) +
           @inner ℝ ℂ _ (fderiv ℝ u (0, φ) (1, 0)) (u (0, φ))) 0 :=
        hdt_u.inner ℝ hdt_u
      have hd0 : HasDerivAt (fun t : ℝ => @inner ℝ ℂ _ (u (t, φ)) (u (t, φ))) 0 0 := by
        rw [hinner_const]
        exact hasDerivAt_const 0 (1 : ℝ)
      have hsum := hd1.unique hd0
      rw [hu0 φ, real_inner_comm (Complex.exp (φ * Complex.I)) (fderiv ℝ u (0, φ) (1, 0))] at hsum
      linarith
    have hdE : HasDerivAt
        (fun t : ℝ => @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1)))
        (2 * @inner ℝ ℂ _ (Complex.I * Complex.exp (φ * Complex.I))
          (fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1))) 0 := by
      have h1 := hdt_uφ.inner ℝ hdt_uφ
      rw [huφ0, real_inner_comm (Complex.I * Complex.exp (φ * Complex.I))
        (fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1)), ← two_mul] at h1
      exact h1
    rw [hdE.deriv, hsymm]
    have hdIexp : HasDerivAt (fun ψ : ℝ => Complex.I * Complex.exp (ψ * Complex.I))
        (-Complex.exp (φ * Complex.I)) φ := by
      have h1 := (hasDerivAt_complexExpMulI φ).const_mul Complex.I
      have heq : Complex.I * (Complex.I * Complex.exp (φ * Complex.I)) = -Complex.exp (φ * Complex.I) := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      rwa [heq] at h1
    have hdh := (hdIexp.inner ℝ hdφ_ut).const_mul (2 : ℝ)
    have hzero : @inner ℝ ℂ _ (-Complex.exp (φ * Complex.I)) (fderiv ℝ u (0, φ) (1, 0)) = 0 := by
      rw [inner_neg_left, horth, neg_zero]
    rw [hzero, add_zero] at hdh
    exact hdh
  have hcont_deriv : Continuous (fun φ : ℝ =>
      deriv (fun t => @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1))) 0) := by
    have hfd_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ u p) := hu.fderiv_right (by simp)
    have hsmooth2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) p) :=
      hfd_smooth.fderiv_right (by simp)
    have hfd2 : Continuous (fun φ : ℝ =>
        2 * @inner ℝ ℂ _ (Complex.I * Complex.exp (φ * Complex.I))
          (fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1))) := by
      have hc1 : Continuous (fun φ : ℝ => Complex.I * Complex.exp (φ * Complex.I)) := by fun_prop
      have hc2 : Continuous (fun φ : ℝ => fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1)) := by
        have hcomp : Continuous (fun φ : ℝ => fderiv ℝ (fderiv ℝ u) (0, φ)) :=
          hsmooth2.continuous.comp (continuous_const.prodMk continuous_id)
        exact ((hcomp.clm_apply continuous_const).clm_apply continuous_const)
      exact continuous_const.mul (hc1.inner hc2)
    refine hfd2.congr (fun φ => ?_)
    have hfd_at : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ u p)
        (fderiv ℝ (fderiv ℝ u) (0, φ)) (0, φ) :=
      (hfd_smooth.differentiable (by simp) (0, φ)).hasFDerivAt
    have hdt_uφ : HasDerivAt (fun t : ℝ => fderiv ℝ u (t, φ) (0, 1))
        (fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1)) 0 := by
      have hpath : HasDerivAt (fun t : ℝ => (t, φ)) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 φ)
      have h1 := hfd_at.comp_hasDerivAt 0 hpath
      exact (ContinuousLinearMap.apply ℝ ℂ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h1
    have huφ0 : fderiv ℝ u (0, φ) (0, 1) = Complex.I * Complex.exp (φ * Complex.I) := by
      have h1 : HasDerivAt (fun ψ : ℝ => u (0, ψ)) (fderiv ℝ u (0, φ) (0, 1)) φ := by
        have hpath : HasDerivAt (fun ψ : ℝ => ((0 : ℝ), ψ)) (0, 1) φ :=
          (hasDerivAt_const φ (0 : ℝ)).prodMk (hasDerivAt_id φ)
        change HasDerivAt (u ∘ fun ψ : ℝ => ((0 : ℝ), ψ)) _ φ
        exact ((hu.differentiable (by simp) (0, φ)).hasFDerivAt).comp_hasDerivAt φ hpath
      have h2 : HasDerivAt (fun ψ : ℝ => u (0, ψ)) (Complex.I * Complex.exp (φ * Complex.I)) φ := by
        simpa [hu0] using hasDerivAt_complexExpMulI φ
      exact h1.unique h2
    have hdE : HasDerivAt
        (fun t : ℝ => @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1)))
        (2 * @inner ℝ ℂ _ (Complex.I * Complex.exp (φ * Complex.I))
          (fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1))) 0 := by
      have h1 := hdt_uφ.inner ℝ hdt_uφ
      rw [huφ0, real_inner_comm (Complex.I * Complex.exp (φ * Complex.I))
        (fderiv ℝ (fderiv ℝ u) (0, φ) (1, 0) (0, 1)), ← two_mul] at h1
      exact h1
    exact hdE.deriv.symm
  have hint_eq : ∫ φ in Icc (0 : ℝ) (2 * Real.pi),
      deriv (fun t => @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1))) 0 =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t => @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1))) 0 := by
    rw [intervalIntegral.integral_of_le (by positivity), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hderiv_eq φ)
    (hcont_deriv.intervalIntegrable 0 (2 * Real.pi))]
  have h2pi_exp : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = Complex.exp ((0 : ℝ) * Complex.I) := by
    simp [Complex.exp_two_pi_mul_I]
  have h2pi_dt : fderiv ℝ u (0, 2 * Real.pi) (1, 0) = fderiv ℝ u (0, 0) (1, 0) := by
    have h1 : HasDerivAt (fun t : ℝ => u (t, 2 * Real.pi)) (fderiv ℝ u (0, 2 * Real.pi) (1, 0)) 0 := by
      have hpath : HasDerivAt (fun t : ℝ => (t, (2 * Real.pi : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (2 * Real.pi))
      exact ((hu.differentiable (by simp) (0, 2 * Real.pi)).hasFDerivAt).comp_hasDerivAt 0 hpath
    have h2 : HasDerivAt (fun t : ℝ => u (t, 0)) (fderiv ℝ u (0, 0) (1, 0)) 0 := by
      have hpath : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) 0
        ((hu.differentiable (by simp) ((0 : ℝ), (0 : ℝ))).hasFDerivAt) hpath
      exact hcomp
    have heq : (fun t : ℝ => u (t, 2 * Real.pi)) = (fun t : ℝ => u (t, 0)) := by
      ext t
      simpa using hper t 0
    rw [heq] at h1
    exact h1.unique h2
  dsimp only [h]
  rw [h2pi_exp, h2pi_dt, sub_self]

/-- Smoothness of inner products of partial derivatives along a smooth family `F₁ : ℝ × (ℝ × ℝ) → S`. -/
private lemma contDiff_surface_partial_inner
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (F₁ : ℝ × (ℝ × ℝ) → S)
    (hF₁ : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) ∞ F₁)
    (e₁ e₂ : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      g.inner (F₁ p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 e₁)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 e₂)) := by
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 2) (M := S)) := ⟨g.toRiemannianMetric⟩
  have hpart : ∀ (e : ℝ × ℝ) (p : ℝ × (ℝ × ℝ)),
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 e =
      mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p (0, e) := by
    intro e p
    have hinc : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) (fun a : ℝ × ℝ => (p.1, a)) p.2
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) :=
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasMFDerivAt
    have hF₁d : MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p :=
      hF₁.mdifferentiableAt (by simp)
    have hcomp := hF₁d.hasMFDerivAt.comp p.2 hinc
    change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (F₁ ∘ fun a => (p.1, a)) p.2 e = _
    rw [hcomp.mfderiv]
    rfl
  have htan : ∀ e : ℝ × ℝ,
      ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2).tangent ∞
        (fun p : ℝ × (ℝ × ℝ) =>
          Bundle.TotalSpace.mk' Coordinates (F₁ p)
            (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p (0, e))) := by
    intro e
    have htm := hF₁.contMDiff_tangentMap (m := ∞) (by simp)
    have hsec : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × (ℝ × ℝ)).tangent ∞
        (fun p : ℝ × (ℝ × ℝ) =>
          (⟨p, ((0, e) : TangentSpace 𝓘(ℝ, ℝ × (ℝ × ℝ)) p)⟩ :
            TangentBundle 𝓘(ℝ, ℝ × (ℝ × ℝ)) (ℝ × (ℝ × ℝ)))) := by
      intro p
      rw [contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      simpa [TangentBundle.trivializationAt_apply] using
        (contMDiffAt_const (I := 𝓘(ℝ, ℝ × (ℝ × ℝ))) (I' := 𝓘(ℝ, ℝ × (ℝ × ℝ))) (n := ∞)
          (x := p) (c := ((0, e) : ℝ × (ℝ × ℝ))))
    exact htm.comp hsec
  have hinner : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (ℝ × ℝ) =>
        @inner ℝ (TangentSpace (𝓡 2) (F₁ p)) _
          (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p (0, e₁))
          (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p (0, e₂))) :=
    (htan e₁).inner_bundle (htan e₂)
  rw [contMDiff_iff_contDiff] at hinner
  have heq : (fun p : ℝ × (ℝ × ℝ) =>
      g.inner (F₁ p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 e₁)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 e₂)) =
      (fun p : ℝ × (ℝ × ℝ) =>
        @inner ℝ (TangentSpace (𝓡 2) (F₁ p)) _
          (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p (0, e₁))
          (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p (0, e₂))) := by
    funext p
    rw [hpart e₁ p, hpart e₂ p]
    rfl
  rwa [heq]

/-- Leibniz rule for differentiating `t ↦ ∫ a in s, √(H (t, a))` at `t = 0` when `H` is smooth
and strictly positive on `{0} × s`, for compact finite-measure `s`. -/
private lemma hasDerivAt_setIntegral_sqrt_of_smooth_pos
    {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ] {s : Set α} (hs_comp : IsCompact s)
    (hs_meas : MeasurableSet s) (hs_fin : μ s ≠ ⊤)
    {H : ℝ × α → ℝ} (hH : ContDiff ℝ ∞ H) (hHpos : ∀ a ∈ s, 0 < H (0, a)) :
    HasDerivAt (fun t => ∫ a in s, Real.sqrt (H (t, a)) ∂μ)
      (∫ a in s, deriv (fun t => Real.sqrt (H (t, a))) 0 ∂μ) 0 := by
  let W : Set (ℝ × α) := {p | 0 < H p}
  have hW_open : IsOpen W := isOpen_lt continuous_const hH.continuous
  have h0s_sub : ({(0 : ℝ)} ×ˢ s) ⊆ W := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    exact hHpos a ha
  obtain ⟨U, V, hU_open, hV_open, h0U, hsV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hs_comp hW_open h0s_sub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open 0 (h0U (Set.mem_singleton 0))
  let δ' := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hIcc_sub : Icc (-δ') δ' ×ˢ s ⊆ W := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    apply hUV_sub
    refine ⟨hball ?_, hsV ha⟩
    dsimp only [δ'] at ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  let Φ : ℝ × α → ℝ := fun p => Real.sqrt (H p)
  let Φ' : ℝ → α → ℝ := fun t a => fderiv ℝ H (t, a) (1, 0) / (2 * Real.sqrt (H (t, a)))
  have hΦ_deriv : ∀ a ∈ s, ∀ t ∈ Icc (-δ') δ', HasDerivAt (fun r => Φ (r, a)) (Φ' t a) t := by
    intro a ha t ht
    have hpos : 0 < H (t, a) := hIcc_sub ⟨ht, ha⟩
    have hpath : HasDerivAt (fun r : ℝ => (r, a)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t a)
    have hHt : HasDerivAt (fun r : ℝ => H (r, a)) (fderiv ℝ H (t, a) (1, 0)) t :=
      ((hH.differentiable (by simp) (t, a)).hasFDerivAt).comp_hasDerivAt t hpath
    have hsq := Real.hasDerivAt_sqrt hpos.ne'
    have hcomp := hsq.comp t hHt
    change HasDerivAt (fun r => Φ (r, a)) _ t at hcomp
    have hval : 1 / (2 * Real.sqrt (H (t, a))) * fderiv ℝ H (t, a) (1, 0) = Φ' t a := by
      dsimp only [Φ']
      ring
    rwa [hval] at hcomp
  have hΦ'_cont : ContinuousOn (fun p : ℝ × α => Φ' p.1 p.2) (Icc (-δ') δ' ×ˢ s) := by
    have hfd_cont : Continuous (fun p : ℝ × α => fderiv ℝ H p (1, 0)) :=
      ((hH.fderiv_right (m := ∞) (by simp)).continuous).clm_apply continuous_const
    have hden_cont : Continuous (fun p : ℝ × α => 2 * Real.sqrt (H p)) :=
      continuous_const.mul (Real.continuous_sqrt.comp hH.continuous)
    refine hfd_cont.continuousOn.div hden_cont.continuousOn ?_
    intro p hp
    exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (hIcc_sub hp))
  have hcomp_prod : IsCompact (Icc (-δ') δ' ×ˢ s) := isCompact_Icc.prod hs_comp
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p ∈ Icc (-δ') δ' ×ˢ s, ‖Φ' p.1 p.2‖ ≤ C := by
    by_cases hne : (Icc (-δ') δ' ×ˢ s).Nonempty
    · obtain ⟨p₀, hp₀, hmax⟩ := hcomp_prod.exists_isMaxOn hne hΦ'_cont.norm
      exact ⟨‖Φ' p₀.1 p₀.2‖, fun p hp => hmax hp⟩
    · exact ⟨0, fun p hp => (hne ⟨p, hp⟩).elim⟩
  have hμ_fin : IsFiniteMeasure (μ.restrict s) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hs_fin⟩
  have hΦ_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (fun a => Φ (t, a)) (μ.restrict s) :=
    Filter.Eventually.of_forall (fun t =>
      (Real.continuous_sqrt.comp (hH.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
  have hΦ_int : Integrable (fun a => Φ (0, a)) (μ.restrict s) :=
    (Real.continuous_sqrt.comp (hH.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact hs_comp
  have hΦ'_meas : AEStronglyMeasurable (Φ' 0) (μ.restrict s) := by
    have hcont0 : ContinuousOn (Φ' 0) s := by
      have hmap : ContinuousOn (fun a => ((0 : ℝ), a)) s :=
        continuousOn_const.prodMk continuousOn_id
      refine hΦ'_cont.comp hmap (fun a ha => ⟨⟨by linarith, by linarith⟩, ha⟩)
    exact hcont0.aestronglyMeasurable hs_meas
  have h_bound : ∀ᵐ a ∂(μ.restrict s), ∀ t ∈ Ioo (-δ') δ', ‖Φ' t a‖ ≤ C := by
    filter_upwards [ae_restrict_mem hs_meas] with a ha t ht
    exact hC (t, a) ⟨Ioo_subset_Icc_self ht, ha⟩
  have h_diff : ∀ᵐ a ∂(μ.restrict s), ∀ t ∈ Ioo (-δ') δ', HasDerivAt (fun r => Φ (r, a)) (Φ' t a) t := by
    filter_upwards [ae_restrict_mem hs_meas] with a ha t ht
    exact hΦ_deriv a ha t (Ioo_subset_Icc_self ht)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) hδ') hΦ_meas hΦ_int hΦ'_meas h_bound
    (integrable_const C) h_diff).2
  have heq_int : ∫ a in s, Φ' 0 a ∂μ = ∫ a in s, deriv (fun t => Real.sqrt (H (t, a))) 0 ∂μ := by
    refine setIntegral_congr_fun hs_meas (fun a ha => ?_)
    exact (hΦ_deriv a ha 0 ⟨by linarith, by linarith⟩).deriv.symm
  rwa [heq_int] at hres

end

end OMA.P_mo_375198_R1_H2

theorem OMA.solution : OMA.R_mo_375198_R1.H2 := by
  intro S _ _ _ _ _ _ g γ hγEmb hγCrit
  have hγSmooth : ContMDiff (𝓡 1) (𝓡 2) ∞ γ := hγEmb.contMDiff
  refine ⟨⟨hγEmb.prodMap IsSmoothEmbedding.id, ?_⟩,
    OMA.P_mo_375198_R1_H2.torusArea_prodMap_id g hγSmooth⟩
  intro F hF hF0
  let Q : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_fin : volume Q ≠ ⊤ := hQ_comp.measure_lt_top.ne
  -- Define F₁ : ℝ × (ℝ × ℝ) → S and z : ℝ × (ℝ × ℝ) → ℂ
  let F₁ : ℝ × (ℝ × ℝ) → S := fun p => (F (p.1, fromAngles p.2)).1
  let F₂ : ℝ × (ℝ × ℝ) → Circle := fun p => (F (p.1, fromAngles p.2)).2
  let z : ℝ × (ℝ × ℝ) → ℂ := fun p => (F₂ p : ℂ)
  have hF_ang : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) SurfaceCircleModel ∞ (fun p : ℝ × (ℝ × ℝ) => F (p.1, fromAngles p.2)) := by
    have hmap : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓘(ℝ, ℝ).prod TorusModel) ∞
        (fun p : ℝ × (ℝ × ℝ) => (p.1, fromAngles p.2)) :=
      (contDiff_fst.contMDiff).prodMk (OMA.P_mo_375198_R1_H2.contMDiff_fromAngles.comp contDiff_snd.contMDiff)
    exact hF.comp hmap
  have hF₁ : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) ∞ F₁ := contMDiff_fst.comp hF_ang
  have hF₂ : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 1) ∞ F₂ := contMDiff_snd.comp hF_ang
  have hz : ContDiff ℝ ∞ z := by
    rw [← contMDiff_iff_contDiff]
    exact OMA.P_mo_375198_R1_H2.contMDiff_coe_circle.comp hF₂
  -- Metric coefficients
  let E₁ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    let v := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 (1, 0)
    g.inner (F₁ p) v v
  let G₁ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    let w := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 (0, 1)
    g.inner (F₁ p) w w
  let B₁ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    let v := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 (1, 0)
    let w := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (p.1, a)) p.2 (0, 1)
    g.inner (F₁ p) v w
  let E₂ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    let v := fderiv ℝ (fun a => z (p.1, a)) p.2 (1, 0)
    @inner ℝ ℂ _ v v
  let G₂ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    let w := fderiv ℝ (fun a => z (p.1, a)) p.2 (0, 1)
    @inner ℝ ℂ _ w w
  let B₂ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    let v := fderiv ℝ (fun a => z (p.1, a)) p.2 (1, 0)
    let w := fderiv ℝ (fun a => z (p.1, a)) p.2 (0, 1)
    @inner ℝ ℂ _ v w
  let H : ℝ × (ℝ × ℝ) → ℝ := fun p => (E₁ p + E₂ p) * (G₁ p + G₂ p) - (B₁ p + B₂ p) ^ 2
  -- Show torusArea g (fun x => F (t, x)) = ∫ a in Q, Real.sqrt (H (t, a))
  have htorus_eq : ∀ t : ℝ, torusArea g (fun x => F (t, x)) = ∫ a in Q, Real.sqrt (H (t, a)) := by
    intro t
    unfold torusArea
    congr 1
    ext a
    have hF1t : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun b => F₁ (t, b)) a :=
      (hF₁.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
    have hF2t : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun b => F₂ (t, b)) a :=
      (hF₂.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
    have hprod_d : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((fun x => F (t, x)) ∘ fromAngles) a =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun b => F₁ (t, b)) a).prod
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun b => F₂ (t, b)) a) :=
      (hF1t.hasMFDerivAt.prodMk hF2t.hasMFDerivAt).mfderiv
    have hcoe_d : ∀ e : ℝ × ℝ,
        mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (F₂ (t, a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun b => F₂ (t, b)) a e) =
        fderiv ℝ (fun b => z (t, b)) a e := by
      intro e
      have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (F₂ (t, a)) :=
        OMA.P_mo_375198_R1_H2.contMDiff_coe_circle.mdifferentiableAt (by simp)
      have hc := mfderiv_comp a h1 hF2t
      have hev := DFunLike.congr_fun hc.symm e
      change mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (F₂ (t, a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun b => F₂ (t, b)) a e) =
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun b => z (t, b)) a e at hev
      rw [hev, mfderiv_eq_fderiv]
      rfl
    have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((fun x => F (t, x)) ∘ fromAngles) a (1, 0) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun b => F₁ (t, b)) a (1, 0),
         mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun b => F₂ (t, b)) a (1, 0)) :=
      DFunLike.congr_fun hprod_d (1, 0)
    have hw : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((fun x => F (t, x)) ∘ fromAngles) a (0, 1) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun b => F₁ (t, b)) a (0, 1),
         mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun b => F₂ (t, b)) a (0, 1)) :=
      DFunLike.congr_fun hprod_d (0, 1)
    dsimp only [H, E₁, E₂, G₁, G₂, B₁, B₂, productInner]
    rw [hv, hw]
    dsimp only
    rw [hcoe_d (1, 0), hcoe_d (0, 1)]
  -- Smoothness of all coefficients
  have hE₁_sm : ContDiff ℝ ∞ E₁ :=
    OMA.P_mo_375198_R1_H2.contDiff_surface_partial_inner g F₁ hF₁ (1, 0) (1, 0)
  have hG₁_sm : ContDiff ℝ ∞ G₁ :=
    OMA.P_mo_375198_R1_H2.contDiff_surface_partial_inner g F₁ hF₁ (0, 1) (0, 1)
  have hB₁_sm : ContDiff ℝ ∞ B₁ :=
    OMA.P_mo_375198_R1_H2.contDiff_surface_partial_inner g F₁ hF₁ (1, 0) (0, 1)
  have hz_part : ∀ (e : ℝ × ℝ) (p : ℝ × (ℝ × ℝ)),
      fderiv ℝ (fun a => z (p.1, a)) p.2 e = fderiv ℝ z p (0, e) := by
    intro e p
    have hinc : HasFDerivAt (fun a : ℝ × ℝ => (p.1, a)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := ((hz.differentiable (by simp) p).hasFDerivAt).comp p.2 hinc
    change fderiv ℝ (z ∘ fun a => (p.1, a)) p.2 e = _
    rw [hcomp.fderiv]
    rfl
  have hz_dir_sm : ∀ e : ℝ × ℝ, ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (fun a => z (p.1, a)) p.2 e) := by
    intro e
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ z p (0, e)) :=
      (hz.fderiv_right (by simp)).clm_apply contDiff_const
    have heq : (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (fun a => z (p.1, a)) p.2 e) =
        (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ z p (0, e)) := funext (hz_part e)
    rwa [heq]
  have hE₂_sm : ContDiff ℝ ∞ E₂ := (hz_dir_sm (1, 0)).inner ℝ (hz_dir_sm (1, 0))
  have hG₂_sm : ContDiff ℝ ∞ G₂ := (hz_dir_sm (0, 1)).inner ℝ (hz_dir_sm (0, 1))
  have hB₂_sm : ContDiff ℝ ∞ B₂ := (hz_dir_sm (1, 0)).inner ℝ (hz_dir_sm (0, 1))
  have hH_sm : ContDiff ℝ ∞ H := ((hE₁_sm.add hE₂_sm).mul (hG₁_sm.add hG₂_sm)).sub ((hB₁_sm.add hB₂_sm).pow 2)
  -- Values at t = 0
  have hF1_0 : ∀ a : ℝ × ℝ, F₁ (0, a) = γ (Circle.exp a.1) := fun a => by
    dsimp only [F₁]
    rw [hF0 (fromAngles a)]
    rfl
  have hz_0 : ∀ a : ℝ × ℝ, z (0, a) = Complex.exp (a.2 * Complex.I) := fun a => by
    dsimp only [z, F₂]
    rw [hF0 (fromAngles a)]
    rfl
  have hv1_0 : ∀ a : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun b => F₁ (0, b)) a (1, 0) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1 := by
    intro a
    have heq : (fun b : ℝ × ℝ => F₁ (0, b)) = (γ ∘ Circle.exp) ∘ Prod.fst := funext hF1_0
    rw [heq]
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 :=
      (hγSmooth.comp contMDiff_circleExp).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst a (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
    rw [(h1.hasMFDerivAt.comp a h2).mfderiv]
    rfl
  have hw1_0 : ∀ a : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun b => F₁ (0, b)) a (0, 1) = 0 := by
    intro a
    have heq : (fun b : ℝ × ℝ => F₁ (0, b)) = (γ ∘ Circle.exp) ∘ Prod.fst := funext hF1_0
    rw [heq]
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 :=
      (hγSmooth.comp contMDiff_circleExp).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst a (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
    rw [(h1.hasMFDerivAt.comp a h2).mfderiv]
    exact map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1)
  have hv2_0 : ∀ a : ℝ × ℝ, fderiv ℝ (fun b => z (0, b)) a (1, 0) = 0 := by
    intro a
    have heq : (fun b : ℝ × ℝ => z (0, b)) = (fun φ : ℝ => Complex.exp (φ * Complex.I)) ∘ Prod.snd :=
      funext hz_0
    rw [heq]
    have h1 := (OMA.P_mo_375198_R1_H2.hasDerivAt_complexExpMulI a.2).hasFDerivAt.comp a
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    rw [h1.fderiv]
    simp
  have hw2_0 : ∀ a : ℝ × ℝ, fderiv ℝ (fun b => z (0, b)) a (0, 1) = Complex.I * Complex.exp (a.2 * Complex.I) := by
    intro a
    have heq : (fun b : ℝ × ℝ => z (0, b)) = (fun φ : ℝ => Complex.exp (φ * Complex.I)) ∘ Prod.snd :=
      funext hz_0
    rw [heq]
    have h1 := (OMA.P_mo_375198_R1_H2.hasDerivAt_complexExpMulI a.2).hasFDerivAt.comp a
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    rw [h1.fderiv]
    simp
  have hE1_0_pos : ∀ a : ℝ × ℝ, 0 < E₁ (0, a) := by
    intro a
    dsimp only [E₁]
    rw [hv1_0 a]
    have hne : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1 ≠ 0 := by
      have h1 : MDifferentiableAt (𝓡 1) (𝓡 2) γ (Circle.exp a.1) := hγSmooth.mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a.1 :=
        (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
      rw [mfderiv_comp a.1 h1 h2]
      simp only [ContinuousLinearMap.comp_apply]
      intro h0
      have hinj := OMA.P_mo_375198_R1_H2.mfderiv_injective_of_isImmersion hγEmb.isImmersion (Circle.exp a.1)
      exact OMA.P_mo_375198_R1_H2.mfderiv_circleExp_ne_zero a.1 (hinj (by simpa using h0))
    have hpt : F₁ (0, a) = γ (Circle.exp a.1) := hF1_0 a
    have hpos := g.pos (γ (Circle.exp a.1)) _ hne
    have hinner_eq : g.inner (F₁ (0, a)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1) =
        g.inner (γ (Circle.exp a.1)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) a.1 1) := by
      have hfn : ∀ (p q : S), p = q → ∀ v : Coordinates, g.inner p v v = g.inner q v v := by
        intro p q hpq v; subst hpq; rfl
      exact hfn _ _ hpt _
    rwa [hinner_eq]
  have hE2_0 : ∀ a, E₂ (0, a) = 0 := fun a => by simp [E₂, hv2_0 a]
  have hG1_0 : ∀ a, G₁ (0, a) = 0 := fun a => by simp [G₁, hw1_0 a]
  have hG2_0 : ∀ a, G₂ (0, a) = 1 := fun a => by
    simp [G₂, hw2_0 a]
  have hB1_0 : ∀ a, B₁ (0, a) = 0 := fun a => by simp [B₁, hw1_0 a]
  have hB2_0 : ∀ a, B₂ (0, a) = 0 := fun a => by simp [B₂, hv2_0 a]
  have hH_0 : ∀ a, H (0, a) = E₁ (0, a) := fun a => by
    simp [H, hE2_0 a, hG1_0 a, hG2_0 a, hB1_0 a, hB2_0 a]
  have hH_0_pos : ∀ a ∈ Q, 0 < H (0, a) := fun a _ => by rw [hH_0 a]; exact hE1_0_pos a
  -- Differentiate torusArea under the integral sign
  have hArea_deriv := OMA.P_mo_375198_R1_H2.hasDerivAt_setIntegral_sqrt_of_smooth_pos
    hQ_comp hQ_meas hQ_fin hH_sm hH_0_pos
  have htorus_fun : (fun t => torusArea g (fun x => F (t, x))) = (fun t => ∫ a in Q, Real.sqrt (H (t, a))) :=
    funext htorus_eq
  rw [htorus_fun]
  -- Show the integral of the t-derivative at 0 is 0
  suffices hzero : ∫ a in Q, deriv (fun t => Real.sqrt (H (t, a))) 0 = 0 by
    rwa [hzero] at hArea_deriv
  -- Pointwise decomposition of deriv (fun t => √(H(t, a))) 0
  have hpointwise : ∀ a : ℝ × ℝ,
      deriv (fun t => Real.sqrt (H (t, a))) 0 =
      deriv (fun t => Real.sqrt (E₁ (t, a))) 0 +
      (Real.sqrt (E₁ (0, a)) / 2) * deriv (fun t => G₂ (t, a)) 0 := by
    intro a
    have hdiff_E1 : DifferentiableAt ℝ (fun t : ℝ => E₁ (t, a)) 0 := by
      change DifferentiableAt ℝ (E₁ ∘ fun t : ℝ => (t, a)) 0
      exact (hE₁_sm.differentiable (by simp) (0, a)).comp (0 : ℝ) ((differentiableAt_id).prodMk (differentiableAt_const a))
    have hdiff_E2 : DifferentiableAt ℝ (fun t : ℝ => E₂ (t, a)) 0 := by
      change DifferentiableAt ℝ (E₂ ∘ fun t : ℝ => (t, a)) 0
      exact (hE₂_sm.differentiable (by simp) (0, a)).comp (0 : ℝ) ((differentiableAt_id).prodMk (differentiableAt_const a))
    have hdiff_G1 : DifferentiableAt ℝ (fun t : ℝ => G₁ (t, a)) 0 := by
      change DifferentiableAt ℝ (G₁ ∘ fun t : ℝ => (t, a)) 0
      exact (hG₁_sm.differentiable (by simp) (0, a)).comp (0 : ℝ) ((differentiableAt_id).prodMk (differentiableAt_const a))
    have hdiff_G2 : DifferentiableAt ℝ (fun t : ℝ => G₂ (t, a)) 0 := by
      change DifferentiableAt ℝ (G₂ ∘ fun t : ℝ => (t, a)) 0
      exact (hG₂_sm.differentiable (by simp) (0, a)).comp (0 : ℝ) ((differentiableAt_id).prodMk (differentiableAt_const a))
    have hdiff_B1 : DifferentiableAt ℝ (fun t : ℝ => B₁ (t, a)) 0 := by
      change DifferentiableAt ℝ (B₁ ∘ fun t : ℝ => (t, a)) 0
      exact (hB₁_sm.differentiable (by simp) (0, a)).comp (0 : ℝ) ((differentiableAt_id).prodMk (differentiableAt_const a))
    have hdiff_B2 : DifferentiableAt ℝ (fun t : ℝ => B₂ (t, a)) 0 := by
      change DifferentiableAt ℝ (B₂ ∘ fun t : ℝ => (t, a)) 0
      exact (hB₂_sm.differentiable (by simp) (0, a)).comp (0 : ℝ) ((differentiableAt_id).prodMk (differentiableAt_const a))
    -- Fermat's theorem: E₂, G₁, (B₁ + B₂)^2 have global min 0 at t = 0
    have hd_E2 : deriv (fun t => E₂ (t, a)) 0 = 0 := by
      have hmin : IsLocalMin (fun t => E₂ (t, a)) 0 :=
        Filter.Eventually.of_forall (fun t => by dsimp only; rw [hE2_0 a]; exact real_inner_self_nonneg)
      exact hmin.deriv_eq_zero
    have hd_G1 : deriv (fun t => G₁ (t, a)) 0 = 0 := by
      have hmin : IsLocalMin (fun t => G₁ (t, a)) 0 :=
        Filter.Eventually.of_forall (fun t => by
          dsimp only
          rw [hG1_0 a]
          dsimp only [G₁]
          by_cases hv : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun b => F₁ (t, b)) a (0, 1) = 0
          · simp [hv]
          · exact le_of_lt (g.pos _ _ hv))
      exact hmin.deriv_eq_zero
    have hd_Bsq : HasDerivAt (fun t => (B₁ (t, a) + B₂ (t, a)) ^ 2) 0 0 := by
      have hsum := hdiff_B1.hasDerivAt.add hdiff_B2.hasDerivAt
      change HasDerivAt (fun t => B₁ (t, a) + B₂ (t, a)) _ 0 at hsum
      have hpow := hsum.pow 2
      change HasDerivAt (fun t => (B₁ (t, a) + B₂ (t, a)) ^ 2) _ 0 at hpow
      simpa [hB1_0 a, hB2_0 a] using hpow
    have hd_E : HasDerivAt (fun t => E₁ (t, a) + E₂ (t, a)) (deriv (fun t => E₁ (t, a)) 0) 0 := by
      have h := hdiff_E1.hasDerivAt.add hdiff_E2.hasDerivAt
      change HasDerivAt (fun t => E₁ (t, a) + E₂ (t, a)) _ 0 at h
      simpa [hd_E2] using h
    have hd_G : HasDerivAt (fun t => G₁ (t, a) + G₂ (t, a)) (deriv (fun t => G₂ (t, a)) 0) 0 := by
      have h := hdiff_G1.hasDerivAt.add hdiff_G2.hasDerivAt
      change HasDerivAt (fun t => G₁ (t, a) + G₂ (t, a)) _ 0 at h
      simpa [hd_G1] using h
    have hd_H : HasDerivAt (fun t => H (t, a))
        (deriv (fun t => E₁ (t, a)) 0 + E₁ (0, a) * deriv (fun t => G₂ (t, a)) 0) 0 := by
      have hmul := hd_E.mul hd_G
      have hsub := hmul.sub hd_Bsq
      change HasDerivAt (fun t => (E₁ (t, a) + E₂ (t, a)) * (G₁ (t, a) + G₂ (t, a)) -
        (B₁ (t, a) + B₂ (t, a)) ^ 2) _ 0 at hsub
      simpa [H, hE2_0 a, hG1_0 a, hG2_0 a] using hsub
    have hpos : 0 < E₁ (0, a) := hE1_0_pos a
    have hsq_H := (Real.hasDerivAt_sqrt (by rw [hH_0 a]; exact hpos.ne')).comp 0 hd_H
    have hsq_E1 := (Real.hasDerivAt_sqrt hpos.ne').comp 0 hdiff_E1.hasDerivAt
    change deriv ((fun x => Real.sqrt x) ∘ fun t => H (t, a)) 0 =
      deriv ((fun x => Real.sqrt x) ∘ fun t => E₁ (t, a)) 0 +
      (Real.sqrt (E₁ (0, a)) / 2) * deriv (fun t => G₂ (t, a)) 0
    rw [hsq_H.deriv, hsq_E1.deriv, hH_0 a]
    have hsq_ne : Real.sqrt (E₁ (0, a)) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hpos.le]
  -- Continuity of both terms on Q (hence integrable on Q)
  have hterm1_cont : ContinuousOn (fun a : ℝ × ℝ => deriv (fun t => Real.sqrt (E₁ (t, a))) 0) Q := by
    have hrew : ∀ a : ℝ × ℝ, deriv (fun t => Real.sqrt (E₁ (t, a))) 0 =
        fderiv ℝ E₁ (0, a) (1, 0) / (2 * Real.sqrt (E₁ (0, a))) := by
      intro a
      have hpath : HasDerivAt (fun t : ℝ => (t, a)) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 a)
      have hEt := ((hE₁_sm.differentiable (by simp) (0, a)).hasFDerivAt).comp_hasDerivAt 0 hpath
      have hsq := (Real.hasDerivAt_sqrt (hE1_0_pos a).ne').comp 0 hEt
      simpa [Function.comp_def, div_eq_inv_mul] using hsq.deriv
    have hc : Continuous (fun a : ℝ × ℝ => fderiv ℝ E₁ (0, a) (1, 0) / (2 * Real.sqrt (E₁ (0, a)))) := by
      have hc1 : Continuous (fun a : ℝ × ℝ => fderiv ℝ E₁ (0, a) (1, 0)) :=
        (((hE₁_sm.fderiv_right (m := ∞) (by simp)).continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
          continuous_const)
      have hc2 : Continuous (fun a : ℝ × ℝ => 2 * Real.sqrt (E₁ (0, a))) :=
        continuous_const.mul (Real.continuous_sqrt.comp (hE₁_sm.continuous.comp (continuous_const.prodMk continuous_id)))
      exact hc1.div hc2 (fun a => mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (hE1_0_pos a)))
    exact (hc.congr (fun a => (hrew a).symm)).continuousOn
  have hterm2_cont : ContinuousOn (fun a : ℝ × ℝ => (Real.sqrt (E₁ (0, a)) / 2) * deriv (fun t => G₂ (t, a)) 0) Q := by
    have hrew : ∀ a : ℝ × ℝ, deriv (fun t => G₂ (t, a)) 0 = fderiv ℝ G₂ (0, a) (1, 0) := by
      intro a
      have hpath : HasDerivAt (fun t : ℝ => (t, a)) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 a)
      exact (((hG₂_sm.differentiable (by simp) (0, a)).hasFDerivAt).comp_hasDerivAt 0 hpath).deriv
    have hc : Continuous (fun a : ℝ × ℝ => (Real.sqrt (E₁ (0, a)) / 2) * fderiv ℝ G₂ (0, a) (1, 0)) := by
      have hc1 : Continuous (fun a : ℝ × ℝ => Real.sqrt (E₁ (0, a)) / 2) :=
        (Real.continuous_sqrt.comp (hE₁_sm.continuous.comp (continuous_const.prodMk continuous_id))).div_const 2
      have hc2 : Continuous (fun a : ℝ × ℝ => fderiv ℝ G₂ (0, a) (1, 0)) :=
        (((hG₂_sm.fderiv_right (m := ∞) (by simp)).continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
          continuous_const)
      exact hc1.mul hc2
    exact (hc.congr (fun a => by rw [hrew a])).continuousOn
  have hint1 : IntegrableOn (fun a : ℝ × ℝ => deriv (fun t => Real.sqrt (E₁ (t, a))) 0) Q :=
    hterm1_cont.integrableOn_compact hQ_comp
  have hint2 : IntegrableOn (fun a : ℝ × ℝ => (Real.sqrt (E₁ (0, a)) / 2) * deriv (fun t => G₂ (t, a)) 0) Q :=
    hterm2_cont.integrableOn_compact hQ_comp
  have hsplit : ∫ a in Q, deriv (fun t => Real.sqrt (H (t, a))) 0 =
      (∫ a in Q, deriv (fun t => Real.sqrt (E₁ (t, a))) 0) +
      (∫ a in Q, (Real.sqrt (E₁ (0, a)) / 2) * deriv (fun t => G₂ (t, a)) 0) := by
    rw [← MeasureTheory.integral_add hint1 hint2]
    exact setIntegral_congr_fun hQ_meas (fun a _ => hpointwise a)
  rw [hsplit]
  -- Part A: First integral vanishes by geodesic criticality hγCrit for every fixed φ
  have hpartA : ∫ a in Q, deriv (fun t => Real.sqrt (E₁ (t, a))) 0 = 0 := by
    have hint1' : Integrable (fun a : ℝ × ℝ => deriv (fun t => Real.sqrt (E₁ (t, a))) 0)
        ((volume.restrict (Icc 0 (2 * Real.pi))).prod (volume.restrict (Icc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint1
    have hswap : (∫ a in Q, deriv (fun t => Real.sqrt (E₁ (t, a))) 0) =
        ∫ φ in Icc 0 (2 * Real.pi), ∫ θ in Icc 0 (2 * Real.pi),
          deriv (fun t => Real.sqrt (E₁ (t, (θ, φ)))) 0 := by
      dsimp only [Q]
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod]),
        MeasureTheory.integral_integral_swap hint1']
    rw [hswap]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun φ _ => ?_)
    -- Apply hγCrit to Γ_φ (t, u) := (F (t, (u, Circle.exp φ))).1
    let Γφ : ℝ × Circle → S := fun p => (F (p.1, (p.2, Circle.exp φ))).1
    have hΓφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γφ := by
      have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod TorusModel) ∞
          (fun p : ℝ × Circle => (p.1, (p.2, Circle.exp φ))) :=
        contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)
      exact contMDiff_fst.comp (hF.comp hmap)
    have hΓφ0 : ∀ u, Γφ (0, u) = γ u := fun u => by
      simp [Γφ, hF0 (u, Circle.exp φ)]
    have hcrit := hγCrit Γφ hΓφ hΓφ0
    -- Compare curveLength of Γφ(t, ·) with ∫ θ, √(E₁(t, (θ, φ)))
    have hlen_eq : ∀ t : ℝ,
        (∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γφ (t, u)) ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (Γφ (t, Circle.exp θ)) v v)) =
        ∫ θ in Icc 0 (2 * Real.pi), Real.sqrt (E₁ (t, (θ, φ))) := by
      intro t
      congr 1
      ext θ
      have hv_eq : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γφ (t, u)) ∘ Circle.exp) θ 1 =
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (t, a)) (θ, φ) (1, 0) := by
        have hF1t : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun a => F₁ (t, a)) (θ, φ) :=
          (hF₁.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
        have hinc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun θ' : ℝ => (θ', φ)) θ
            (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
          ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const φ θ)).hasMFDerivAt
        have hcomp := hF1t.hasMFDerivAt.comp θ hinc
        change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun a => F₁ (t, a)) ∘ (fun θ' => (θ', φ))) θ 1 = _
        rw [hcomp.mfderiv]
        rfl
      dsimp only [E₁]
      rw [hv_eq]
      rfl
    have hE1φ_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => E₁ (p.1, (p.2, φ))) :=
      hE₁_sm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have hderiv_φ := OMA.P_mo_375198_R1_H2.hasDerivAt_setIntegral_sqrt_of_smooth_pos
      (μ := volume) (s := Icc (0 : ℝ) (2 * Real.pi))
      isCompact_Icc measurableSet_Icc isCompact_Icc.measure_lt_top.ne hE1φ_sm
      (fun θ _ => hE1_0_pos (θ, φ))
    have hfun_eq : (fun t => ∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γφ (t, u)) ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (Γφ (t, Circle.exp θ)) v v)) =
        (fun t => ∫ θ in Icc 0 (2 * Real.pi), Real.sqrt (E₁ (t, (θ, φ)))) :=
      funext hlen_eq
    rw [hfun_eq] at hcrit
    exact hderiv_φ.unique hcrit
  -- Part B: Second integral vanishes by FTC + 2π-periodicity in φ for every fixed θ
  have hpartB : ∫ a in Q, (Real.sqrt (E₁ (0, a)) / 2) * deriv (fun t => G₂ (t, a)) 0 = 0 := by
    dsimp only [Q]
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun θ _ => ?_)
    -- Notice E₁ (0, (θ, φ)) is independent of φ!
    have hE1_indep : ∀ φ : ℝ, E₁ (0, (θ, φ)) = E₁ (0, (θ, 0)) := by
      intro φ
      dsimp only [E₁]
      rw [hv1_0 (θ, φ), hv1_0 (θ, 0)]
      have hfn : ∀ (p q : S), p = q → ∀ v : Coordinates, g.inner p v v = g.inner q v v := by
        intro p q hpq v; subst hpq; rfl
      exact hfn _ _ ((hF1_0 (θ, φ)).trans (hF1_0 (θ, 0)).symm) _
    have hpull : (∫ φ in Icc 0 (2 * Real.pi),
          (Real.sqrt (E₁ (0, (θ, φ))) / 2) * deriv (fun t => G₂ (t, (θ, φ))) 0) =
        (Real.sqrt (E₁ (0, (θ, 0))) / 2) *
          ∫ φ in Icc 0 (2 * Real.pi), deriv (fun t => G₂ (t, (θ, φ))) 0 := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc (fun φ _ => by rw [hE1_indep φ])
    rw [hpull]
    -- Apply integral_deriv_circle_energy_eq_zero to u(t, φ) := z(t, (θ, φ))
    let u : ℝ × ℝ → ℂ := fun p => z (p.1, (θ, p.2))
    have hu : ContDiff ℝ ∞ u :=
      hz.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hnorm : ∀ t φ, ‖u (t, φ)‖ = 1 := fun t φ => by
      dsimp only [u, z]
      exact mem_sphere_zero_iff_norm.mp (F₂ (t, (θ, φ))).2
    have hu0 : ∀ φ, u (0, φ) = Complex.exp (φ * Complex.I) := fun φ => hz_0 (θ, φ)
    have hper : ∀ t φ, u (t, φ + 2 * Real.pi) = u (t, φ) := fun t φ => by
      dsimp only [u, z, F₂, fromAngles]
      have hexp : Circle.exp (φ + 2 * Real.pi) = Circle.exp φ := by
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
      rw [hexp]
    have hG2_eq : ∀ t φ, G₂ (t, (θ, φ)) =
        @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1)) := by
      intro t φ
      have hfd_eq : fderiv ℝ (fun a => z (t, a)) (θ, φ) (0, 1) = fderiv ℝ u (t, φ) (0, 1) := by
        have h1 : HasDerivAt (fun ψ : ℝ => z (t, (θ, ψ))) (fderiv ℝ (fun a => z (t, a)) (θ, φ) (0, 1)) φ := by
          have hpath : HasDerivAt (fun ψ : ℝ => (θ, ψ)) (0, 1) φ :=
            (hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ)
          have hzt : DifferentiableAt ℝ (fun a => z (t, a)) (θ, φ) :=
            (hz.differentiable (by simp) (t, (θ, φ))).comp (θ, φ)
              ((differentiableAt_const _).prodMk differentiableAt_id)
          exact hzt.hasFDerivAt.comp_hasDerivAt φ hpath
        have h2 : HasDerivAt (fun ψ : ℝ => u (t, ψ)) (fderiv ℝ u (t, φ) (0, 1)) φ := by
          have hpath : HasDerivAt (fun ψ : ℝ => (t, ψ)) (0, 1) φ :=
            (hasDerivAt_const φ t).prodMk (hasDerivAt_id φ)
          exact ((hu.differentiable (by simp) (t, φ)).hasFDerivAt).comp_hasDerivAt φ hpath
        exact h1.unique h2
      dsimp only [G₂]
      rw [hfd_eq]
    have hzero_φ : ∫ φ in Icc 0 (2 * Real.pi), deriv (fun t => G₂ (t, (θ, φ))) 0 = 0 := by
      have heq : (fun φ => deriv (fun t => G₂ (t, (θ, φ))) 0) =
          (fun φ => deriv (fun t => @inner ℝ ℂ _ (fderiv ℝ u (t, φ) (0, 1)) (fderiv ℝ u (t, φ) (0, 1))) 0) := by
        ext φ
        congr 1
        ext t
        exact hG2_eq t φ
      rw [heq]
      exact OMA.P_mo_375198_R1_H2.integral_deriv_circle_energy_eq_zero u hu hnorm hu0 hper
    rw [hzero_φ, mul_zero]
  rw [hpartA, hpartB, add_zero]
