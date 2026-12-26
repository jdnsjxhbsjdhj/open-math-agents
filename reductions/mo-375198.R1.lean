import OMAStatements.S_mo_375198
import Mathlib

-- Credit: @bigdegenenergy
/-!
# Reduction of MO 375198 (infinitely many noncongruent minimal tori in `S × S¹`)

We reduce `OMA.S_mo_375198.main` in three verified steps:
1. Universe shrinking: every compact manifold `S : Type u` modelled on `ℝ²` is `Small.{0}`, so
   diffeomorphism transport reduces `S : Type u` to `Type 0`.
2. Genus dichotomy via `Diffeomorph (𝓡 2) (𝓡 2) S UnitSphere2 ∞`:
   - Genus 0 (`S ≃ₘ^∞ UnitSphere2`): diffeomorphism transport reduces to `UnitSphere2` (`H4`).
   - Genus ≥ 1 (`¬ Nonempty (S ≃ₘ^∞ UnitSphere2)`): unbounded-length simple closed geodesics (`H3`)
     produce vertical minimal tori `γ × S¹` of unbounded area (`H2`).
3. Area-based noncongruence: recursion selects a sequence of minimal tori with strictly increasing
   `torusArea`, which are pairwise noncongruent by area invariance under ambient isometries (`H1`).
-/

namespace OMA.R_mo_375198_R1

open OMA.S_mo_375198 Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

/-- Ambient Riemannian isometries preserve the area of embedded tori. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (f h : Circle × Circle → S × Circle),
    IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ f →
    IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ h →
    AreCongruent g f h → torusArea g f = torusArea g h

/-- A simple closed geodesic `γ` on `(S, g)` gives a vertical minimal torus `γ × S¹`
whose area is `2π` times the length of `γ`. -/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (γ : Circle → S),
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ →
    (∀ Γ : ℝ × Circle → S,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γ →
      (∀ u, Γ (0, u) = γ u) →
      HasDerivAt
        (fun t => ∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (t, u)) ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (Γ (t, Circle.exp θ)) v v)) 0 0) →
      IsMinimalTorus g (Prod.map γ id) ∧
      torusArea g (Prod.map γ id) = 2 * Real.pi *
        ∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (γ (Circle.exp θ)) v v)

/-- Every closed connected orientable smooth surface not diffeomorphic to `S²` carries
simple closed geodesics of arbitrarily large length for any smooth Riemannian metric. -/
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ¬ Nonempty (Diffeomorph (𝓡 2) (𝓡 2) S (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) →
    ∀ g : SurfaceMetric S, ∀ M : ℝ,
      ∃ γ : Circle → S,
        IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ ∧
        (∀ Γ : ℝ × Circle → S,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γ →
          (∀ u, Γ (0, u) = γ u) →
          HasDerivAt
            (fun t => ∫ θ in Icc 0 (2 * Real.pi),
              let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (t, u)) ∘ Circle.exp) θ 1
              Real.sqrt (g.inner (Γ (t, Circle.exp θ)) v v)) 0 0) ∧
        M < ∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (γ (Circle.exp θ)) v v)

/-- For every smooth Riemannian metric on the 2-sphere `S²`, `S² × S¹` contains embedded
minimal tori of arbitrarily large area (e.g. via catenoidal doubling of horizontal spheres
in `(S², k² g) × S¹` and `k`-fold vertical lifting). -/
def H4 : Prop :=
  ∀ g : SurfaceMetric (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ∀ M : ℝ,
    ∃ f : Circle × Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      IsMinimalTorus g f ∧ M < torusArea g f

/-! ### Helper lemmas: diffeomorphism transport and universe shrinking -/

section DiffeomorphTransport

universe u v

variable {S₁ : Type u} [TopologicalSpace S₁] [ChartedSpace Coordinates S₁] [IsManifold (𝓡 2) ∞ S₁]
variable {S₂ : Type v} [TopologicalSpace S₂] [ChartedSpace Coordinates S₂] [IsManifold (𝓡 2) ∞ S₂]

private lemma isSmoothEmbedding_diffeo_comp
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) M]
    [IsManifold TorusModel ∞ M]
    (Φ : Diffeomorph SurfaceCircleModel SurfaceCircleModel (S₁ × Circle) (S₂ × Circle) ∞)
    {f : M → S₁ × Circle} (hf : IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ f) :
    IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ (Φ ∘ f) := by
  refine ⟨?_, Φ.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
  rcases hf.isImmersion with ⟨F, hF1, hF2, hF⟩
  refine ⟨F, hF1, hF2, fun x => ?_⟩
  have hx := hF x
  let cod' := Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans hx.codChart
  have hcod'_mem : cod' ∈ IsManifold.maximalAtlas SurfaceCircleModel ∞ (S₂ × Circle) := by
    refine cod'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · intro y hy
      have hy' : Φ.symm y ∈ hx.codChart.source := by simpa [cod'] using hy
      exact (contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas (Φ.symm y) hy').comp y
        (Φ.symm.contMDiff y).contMDiffWithinAt (fun z hz => by simpa [cod'] using hz)
    · intro z hz
      have htarget : cod'.target = hx.codChart.target := by simp [cod']
      rw [htarget] at hz ⊢
      have hcomp := (Φ.contMDiff (hx.codChart.symm z)).comp_contMDiffWithinAt z
        (contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas z hz)
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl)) rfl
  refine IsImmersionAtOfComplement.mk_of_charts hx.equiv hx.domChart cod'
    hx.mem_domChart_source (by simpa [cod'] using hx.mem_codChart_source)
    hx.domChart_mem_maximalAtlas hcod'_mem
    (fun y hy => by simpa [cod'] using hx.source_subset_preimage_source hy) ?_
  intro u hu
  have hwritten := hx.writtenInCharts hu
  simpa [cod', OpenPartialHomeomorph.extend] using hwritten

private lemma mfderiv_diffeo_symm_comp (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞) (p : S₁) :
    (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)).comp (mfderiv (𝓡 2) (𝓡 2) φ p) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) φ p := φ.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) φ.symm (φ p) :=
    φ.symm.contMDiff.mdifferentiableAt (by simp)
  rw [← mfderiv_comp p h2 h1]
  have heq : (φ.symm ∘ φ) = id := funext φ.left_inv
  rw [heq, mfderiv_id]

private lemma mfderiv_diffeo_comp_symm (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞) (q : S₂) :
    (mfderiv (𝓡 2) (𝓡 2) φ (φ.symm q)).comp (mfderiv (𝓡 2) (𝓡 2) φ.symm q) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) q) :=
  mfderiv_diffeo_symm_comp φ.symm q

private lemma mfderiv_diffeo_injective (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞) (p : S₁) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) φ p) := by
  intro v w hvw
  have h := congrArg (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)) hvw
  have hcomp := mfderiv_diffeo_symm_comp φ p
  have hv : mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p v) = v :=
    DFunLike.congr_fun hcomp v
  have hw : mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p w) = w :=
    DFunLike.congr_fun hcomp w
  rwa [hv, hw] at h

/-- Bilinear pullback of a continuous bilinear form by a continuous linear map. -/
private def bilPullback {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  (L.precomp (G := ℝ)).comp (B.comp L)

private lemma bilPullback_apply {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : E →L[ℝ] F) (v w : E) :
    bilPullback B L v w = B (L v) (L w) := rfl

/-- Pull back a smooth Riemannian metric along a diffeomorphism `φ : S₁ ≃ₘ^∞ S₂`. -/
private def pullbackMetric (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞) (g : SurfaceMetric S₂) :
    SurfaceMetric S₁ where
  inner p := bilPullback (g.inner (φ p)) (mfderiv (𝓡 2) (𝓡 2) φ p)
  symm p v w := g.symm (φ p) _ _
  pos p v hv := g.pos (φ p) _ (fun h0 => hv (mfderiv_diffeo_injective φ p (by simpa using h0)))
  isVonNBounded p := by
    have hsub : {v : TangentSpace (𝓡 2) p |
        bilPullback (g.inner (φ p)) (mfderiv (𝓡 2) (𝓡 2) φ p) v v < 1} ⊆
        (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)) ''
          {w : TangentSpace (𝓡 2) (φ p) | g.inner (φ p) w w < 1} := by
      intro v hv
      refine ⟨mfderiv (𝓡 2) (𝓡 2) φ p v, hv, ?_⟩
      exact DFunLike.congr_fun (mfderiv_diffeo_symm_comp φ p) v
    exact ((g.isVonNBounded (φ p)).image (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p))).subset hsub
  contMDiff := by
    intro p₀
    rw [contMDiffAt_section]
    let G : S₁ → Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ := fun x =>
      (trivializationAt (Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)
        (fun y : S₂ => TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ) (φ p₀)
        ⟨φ x, g.inner (φ x)⟩).2
    let L : S₁ → Coordinates →L[ℝ] Coordinates :=
      inTangentCoordinates (𝓡 2) (𝓡 2) id φ (mfderiv (𝓡 2) (𝓡 2) φ) p₀
    have hg_sec : ContMDiffAt (𝓡 2) 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) ∞
        (fun y => (trivializationAt (Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)
          (fun x : S₂ => TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) (φ p₀)
          ⟨y, g.inner y⟩).2) (φ p₀) := by
      have := g.contMDiff (φ p₀)
      rwa [contMDiffAt_section] at this
    have hg_comp : ContMDiffAt (𝓡 2) 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) ∞ G p₀ :=
      hg_sec.comp p₀ (φ.contMDiff p₀)
    have hD : ContMDiffAt (𝓡 2) 𝓘(ℝ, Coordinates →L[ℝ] Coordinates) ∞ L p₀ :=
      ContMDiffAt.mfderiv_const (φ.contMDiff p₀) (by simp)
    have hcomb : ContMDiffAt (𝓡 2) 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) ∞
        (fun x => bilPullback (G x) (L x)) p₀ :=
      (hD.clm_precomp (F₃ := ℝ)).clm_comp (hg_comp.clm_comp hD)
    refine hcomb.congr_of_eventuallyEq ?_
    have h1' : ∀ᶠ x in nhds p₀, x ∈ (chartAt Coordinates p₀).source :=
      (chartAt Coordinates p₀).open_source.mem_nhds (mem_chart_source _ p₀)
    have h2' : ∀ᶠ x in nhds p₀, φ x ∈ (chartAt Coordinates (φ p₀)).source :=
      (φ.continuous.continuousAt).preimage_mem_nhds
        ((chartAt Coordinates (φ p₀)).open_source.mem_nhds (mem_chart_source _ (φ p₀)))
    filter_upwards [h1', h2'] with x hx1 hx2
    have hx1' : x ∈ (trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₁)) p₀).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hx1
    have hx2' : φ x ∈ (trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₂)) (φ p₀)).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hx2
    have hx1'' : x ∈ (trivializationAt (Coordinates →L[ℝ] ℝ)
        (fun y : S₁ => TangentSpace (𝓡 2) y →L[ℝ] ℝ) p₀).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hx1', Set.mem_univ _⟩
    have hx2'' : φ x ∈ (trivializationAt (Coordinates →L[ℝ] ℝ)
        (fun y : S₂ => TangentSpace (𝓡 2) y →L[ℝ] ℝ) (φ p₀)).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hx2', Set.mem_univ _⟩
    have htriv1 : x ∈ (trivializationAt ℝ (Bundle.Trivial S₁ ℝ) p₀).baseSet := Set.mem_univ _
    have htriv2 : φ x ∈ (trivializationAt ℝ (Bundle.Trivial S₂ ℝ) (φ p₀)).baseSet := Set.mem_univ _
    have hsymm : ∀ u : TangentSpace (𝓡 2) (φ x),
        (trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₂)) (φ p₀)).symmL ℝ (φ x)
          ((trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₂)) (φ p₀)).continuousLinearMapAt ℝ
            (φ x) u) = u :=
      fun u => (trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₂)) (φ p₀)).symmL_continuousLinearMapAt hx2' u
    ext v w
    dsimp only [G, L]
    simp only [bilPullback_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      inTangentCoordinates, ContinuousLinearMap.comp_apply, id_eq]
    rw [hsymm]
    have hL : (trivializationAt (Coordinates →L[ℝ] ℝ)
        (fun y : S₁ => TangentSpace (𝓡 2) y →L[ℝ] ℝ) p₀).continuousLinearMapAt ℝ x
        (bilPullback (g.inner (φ x)) (mfderiv (𝓡 2) (𝓡 2) φ x)
          ((trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₁)) p₀).symmL ℝ x v)) =
        ((trivializationAt (Coordinates →L[ℝ] ℝ)
          (fun y : S₁ => TangentSpace (𝓡 2) y →L[ℝ] ℝ) p₀)
          ⟨x, bilPullback (g.inner (φ x)) (mfderiv (𝓡 2) (𝓡 2) φ x)
            ((trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₁)) p₀).symmL ℝ x v)⟩).2 :=
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx1'' _
    have hR : (trivializationAt (Coordinates →L[ℝ] ℝ)
        (fun y : S₂ => TangentSpace (𝓡 2) y →L[ℝ] ℝ) (φ p₀)).continuousLinearMapAt ℝ (φ x)
        (g.inner (φ x)
          (mfderiv (𝓡 2) (𝓡 2) φ x
            ((trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₁)) p₀).symmL ℝ x v))) =
        ((trivializationAt (Coordinates →L[ℝ] ℝ)
          (fun y : S₂ => TangentSpace (𝓡 2) y →L[ℝ] ℝ) (φ p₀))
          ⟨φ x, g.inner (φ x)
            (mfderiv (𝓡 2) (𝓡 2) φ x
              ((trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S₁)) p₀).symmL ℝ x v))⟩).2 :=
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx2'' _
    rw [hL, hR]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    have hT1 : ∀ r : ℝ,
        (trivializationAt ℝ (Bundle.Trivial S₁ ℝ) p₀).continuousLinearMapAt ℝ x r = r :=
      fun r => Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt ℝ (Bundle.Trivial S₁ ℝ) p₀) htriv1 r
    have hT2 : ∀ r : ℝ,
        (trivializationAt ℝ (Bundle.Trivial S₂ ℝ) (φ p₀)).continuousLinearMapAt ℝ (φ x) r = r :=
      fun r => Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt ℝ (Bundle.Trivial S₂ ℝ) (φ p₀)) htriv2 r
    rw [hT1, hT2, hsymm]
    rfl

private def prodDiffeo (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞) :
    Diffeomorph SurfaceCircleModel SurfaceCircleModel (S₁ × Circle) (S₂ × Circle) ∞ :=
  φ.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)

private lemma productInner_prodDiffeo (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞)
    (g : SurfaceMetric S₂) (p : S₁ × Circle) (v w : TangentSpace SurfaceCircleModel p) :
    productInner g (prodDiffeo φ p)
      (mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ) p v)
      (mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ) p w) =
    productInner (pullbackMetric φ g) p v w := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) φ p.1 := φ.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 1) (𝓡 1) (id : Circle → Circle) p.2 := mdifferentiableAt_id
  have hprod : mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ) p =
      (mfderiv (𝓡 2) (𝓡 2) φ p.1).prodMap (mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) p.2) := by
    change mfderiv SurfaceCircleModel SurfaceCircleModel (Prod.map φ id) p = _
    exact mfderiv_prodMap h1 h2
  rw [hprod, mfderiv_id]
  rfl

private lemma torusArea_prodDiffeo (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞)
    (g : SurfaceMetric S₂) (f : Circle × Circle → S₁ × Circle)
    (hf : ContMDiff TorusModel SurfaceCircleModel ∞ f) :
    torusArea g (prodDiffeo φ ∘ f) = torusArea (pullbackMetric φ g) f := by
  unfold torusArea
  congr 1
  ext a
  have hfa : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) TorusModel ∞ fromAngles :=
      (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
        (contMDiff_circleExp.comp contDiff_snd.contMDiff)
    exact (hf.comp h1).mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ) (f (fromAngles a)) :=
    (prodDiffeo φ).contMDiff.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a =
      (mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ) (f (fromAngles a))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a) := by
    change mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ) ∘ (f ∘ fromAngles)) a = _
    exact mfderiv_comp a hΦ hfa
  let e1 : TangentSpace 𝓘(ℝ, ℝ × ℝ) a := (1, 0)
  let e2 : TangentSpace 𝓘(ℝ, ℝ × ℝ) a := (0, 1)
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a e1 =
      mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ) (f (fromAngles a))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a e1) :=
    DFunLike.congr_fun hcomp e1
  have hw : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a e2 =
      mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ) (f (fromAngles a))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a e2) :=
    DFunLike.congr_fun hcomp e2
  dsimp only [Function.comp_apply]
  change Real.sqrt (productInner g (prodDiffeo φ (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a e1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a e1) *
    productInner g (prodDiffeo φ (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a e2)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a e2) -
    productInner g (prodDiffeo φ (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a e1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((prodDiffeo φ ∘ f) ∘ fromAngles) a e2) ^ 2) = _
  rw [hv, hw, productInner_prodDiffeo, productInner_prodDiffeo, productInner_prodDiffeo]

private lemma isMinimalTorus_prodDiffeo (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞)
    (g : SurfaceMetric S₂) (f : Circle × Circle → S₁ × Circle)
    (hf : IsMinimalTorus (pullbackMetric φ g) f) :
    IsMinimalTorus g (prodDiffeo φ ∘ f) := by
  refine ⟨isSmoothEmbedding_diffeo_comp (prodDiffeo φ) hf.1, ?_⟩
  intro F hF hF0
  let G : ℝ × (Circle × Circle) → S₁ × Circle := (prodDiffeo φ).symm ∘ F
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod TorusModel) SurfaceCircleModel ∞ G :=
    (prodDiffeo φ).symm.contMDiff.comp hF
  have hG0 : ∀ x, G (0, x) = f x := by
    intro x
    simp [G, hF0 x]
  have hderiv := hf.2 G hG hG0
  have heq : (fun t => torusArea g (fun x => F (t, x))) =
      (fun t => torusArea (pullbackMetric φ g) (fun x => G (t, x))) := by
    ext t
    have hGt : ContMDiff TorusModel SurfaceCircleModel ∞ (fun x => G (t, x)) :=
      hG.comp (contMDiff_const.prodMk contMDiff_id)
    have hFt : (fun x => F (t, x)) = (prodDiffeo φ) ∘ (fun x => G (t, x)) := by
      funext x
      simp [G]
    rw [hFt]
    exact torusArea_prodDiffeo φ g (fun x => G (t, x)) hGt
  rwa [heq]

private lemma productInner_eq_of_eq (g : SurfaceMetric S₂) {p q : S₂ × Circle} (hpq : p = q)
    (v w : Coordinates × EuclideanSpace ℝ (Fin 1)) :
    productInner g p v w = productInner g q v w := by
  subst hpq
  rfl

private lemma mfderiv_prodDiffeo_comp_symm (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞)
    (p : S₂ × Circle) (u : Coordinates × EuclideanSpace ℝ (Fin 1)) :
    mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ) ((prodDiffeo φ).symm p)
      (mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ).symm p u) = u := by
  let Φ := prodDiffeo φ
  have h1 : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel Φ (Φ.symm p) :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel Φ.symm p :=
    Φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hcomp : mfderiv SurfaceCircleModel SurfaceCircleModel Φ (Φ.symm p)
      (mfderiv SurfaceCircleModel SurfaceCircleModel Φ.symm p u) =
      mfderiv SurfaceCircleModel SurfaceCircleModel (Φ ∘ Φ.symm) p u :=
    DFunLike.congr_fun (mfderiv_comp p h1 h2).symm u
  have hid : Φ ∘ Φ.symm = id := funext Φ.right_inv
  rw [hcomp]
  have hfn : ∀ (F G : S₂ × Circle → S₂ × Circle), F = G →
      (mfderiv SurfaceCircleModel SurfaceCircleModel F p u : Coordinates × EuclideanSpace ℝ (Fin 1)) =
      mfderiv SurfaceCircleModel SurfaceCircleModel G p u := by
    intro F G hFG
    subst hFG
    rfl
  rw [hfn (Φ ∘ Φ.symm) id hid, mfderiv_id]
  rfl

private lemma productInner_prodDiffeo_symm (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞)
    (g : SurfaceMetric S₂) (p : S₂ × Circle) (v w : TangentSpace SurfaceCircleModel p) :
    productInner (pullbackMetric φ g) ((prodDiffeo φ).symm p)
      (mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ).symm p v)
      (mfderiv SurfaceCircleModel SurfaceCircleModel (prodDiffeo φ).symm p w) =
    productInner g p v w := by
  let Φ := prodDiffeo φ
  have hv : (mfderiv SurfaceCircleModel SurfaceCircleModel Φ (Φ.symm p)
      (mfderiv SurfaceCircleModel SurfaceCircleModel Φ.symm p v) :
        Coordinates × EuclideanSpace ℝ (Fin 1)) = v :=
    mfderiv_prodDiffeo_comp_symm φ p v
  have hw : (mfderiv SurfaceCircleModel SurfaceCircleModel Φ (Φ.symm p)
      (mfderiv SurfaceCircleModel SurfaceCircleModel Φ.symm p w) :
        Coordinates × EuclideanSpace ℝ (Fin 1)) = w :=
    mfderiv_prodDiffeo_comp_symm φ p w
  rw [← productInner_prodDiffeo φ g (Φ.symm p)]
  exact (congrArg₂ (fun a b => productInner g (Φ (Φ.symm p)) a b) hv hw).trans
    (productInner_eq_of_eq g (Φ.apply_symm_apply p) v w)

private lemma areCongruent_prodDiffeo_iff (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞)
    (g : SurfaceMetric S₂) (f h : Circle × Circle → S₁ × Circle) :
    AreCongruent g (prodDiffeo φ ∘ f) (prodDiffeo φ ∘ h) ↔
      AreCongruent (pullbackMetric φ g) f h := by
  let Φ := prodDiffeo φ
  constructor
  · rintro ⟨A, hA_iso, hA_img⟩
    refine ⟨(Φ.trans A).trans Φ.symm, ?_, ?_⟩
    · intro p v w
      have hΦp : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel Φ p :=
        Φ.contMDiff.mdifferentiableAt (by simp)
      have hAΦp : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel A (Φ p) :=
        A.contMDiff.mdifferentiableAt (by simp)
      have hΦsp : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel Φ.symm (A (Φ p)) :=
        Φ.symm.contMDiff.mdifferentiableAt (by simp)
      have hcomp1 : mfderiv SurfaceCircleModel SurfaceCircleModel (Φ.symm ∘ (A ∘ Φ)) p =
          (mfderiv SurfaceCircleModel SurfaceCircleModel Φ.symm (A (Φ p))).comp
            ((mfderiv SurfaceCircleModel SurfaceCircleModel A (Φ p)).comp
              (mfderiv SurfaceCircleModel SurfaceCircleModel Φ p)) := by
        rw [mfderiv_comp p hΦsp (hAΦp.comp p hΦp), mfderiv_comp p hAΦp hΦp]
        rfl
      change productInner (pullbackMetric φ g) (Φ.symm (A (Φ p)))
        (mfderiv SurfaceCircleModel SurfaceCircleModel (Φ.symm ∘ (A ∘ Φ)) p v)
        (mfderiv SurfaceCircleModel SurfaceCircleModel (Φ.symm ∘ (A ∘ Φ)) p w) = _
      rw [hcomp1]
      simp only [ContinuousLinearMap.comp_apply]
      dsimp only [Φ]
      rw [productInner_prodDiffeo_symm φ g (A (prodDiffeo φ p)),
        hA_iso (prodDiffeo φ p), productInner_prodDiffeo φ g p]
    · ext y
      simp only [Set.mem_image, Set.mem_range, Diffeomorph.coe_trans, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        have hmem : A (Φ (f x)) ∈ A '' range (Φ ∘ f) := ⟨Φ (f x), ⟨x, rfl⟩, rfl⟩
        rw [hA_img] at hmem
        rcases hmem with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        simpa [Φ] using congrArg Φ.symm hz
      · rintro ⟨z, rfl⟩
        have hmem : Φ (h z) ∈ A '' range (Φ ∘ f) := by
          rw [hA_img]
          exact ⟨z, rfl⟩
        rcases hmem with ⟨_, ⟨x, rfl⟩, hx⟩
        refine ⟨f x, ⟨x, rfl⟩, ?_⟩
        simpa [Φ] using congrArg Φ.symm hx
  · rintro ⟨B, hB_iso, hB_img⟩
    refine ⟨(Φ.symm.trans B).trans Φ, ?_, ?_⟩
    · intro p v w
      have hΦsp : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel Φ.symm p :=
        Φ.symm.contMDiff.mdifferentiableAt (by simp)
      have hBp : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel B (Φ.symm p) :=
        B.contMDiff.mdifferentiableAt (by simp)
      have hΦp : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel Φ (B (Φ.symm p)) :=
        Φ.contMDiff.mdifferentiableAt (by simp)
      have hcomp1 : mfderiv SurfaceCircleModel SurfaceCircleModel (Φ ∘ (B ∘ Φ.symm)) p =
          (mfderiv SurfaceCircleModel SurfaceCircleModel Φ (B (Φ.symm p))).comp
            ((mfderiv SurfaceCircleModel SurfaceCircleModel B (Φ.symm p)).comp
              (mfderiv SurfaceCircleModel SurfaceCircleModel Φ.symm p)) := by
        rw [mfderiv_comp p hΦp (hBp.comp p hΦsp), mfderiv_comp p hBp hΦsp]
        rfl
      change productInner g (Φ (B (Φ.symm p)))
        (mfderiv SurfaceCircleModel SurfaceCircleModel (Φ ∘ (B ∘ Φ.symm)) p v)
        (mfderiv SurfaceCircleModel SurfaceCircleModel (Φ ∘ (B ∘ Φ.symm)) p w) = _
      rw [hcomp1]
      simp only [ContinuousLinearMap.comp_apply]
      dsimp only [Φ]
      rw [productInner_prodDiffeo φ g (B ((prodDiffeo φ).symm p)),
        hB_iso ((prodDiffeo φ).symm p), productInner_prodDiffeo_symm φ g p]
    · ext y
      simp only [Set.mem_image, Set.mem_range, Diffeomorph.coe_trans, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        have hmem : B (f x) ∈ B '' range f := ⟨f x, ⟨x, rfl⟩, rfl⟩
        rw [hB_img] at hmem
        rcases hmem with ⟨z, hz⟩
        exact ⟨z, by simpa [Φ] using congrArg Φ hz⟩
      · rintro ⟨z, rfl⟩
        have hmem : h z ∈ B '' range f := by
          rw [hB_img]
          exact ⟨z, rfl⟩
        rcases hmem with ⟨_, ⟨x, rfl⟩, hx⟩
        exact ⟨Φ (f x), ⟨x, rfl⟩, by simpa [Φ] using congrArg Φ hx⟩

private lemma isOrientableSurface_of_diffeo (φ : Diffeomorph (𝓡 2) (𝓡 2) S₁ S₂ ∞)
    (h : IsOrientableSurface (S := S₂)) : IsOrientableSurface (S := S₁) := by
  rcases h with ⟨charts, hcharts, hdet⟩
  refine ⟨fun p => φ.toHomeomorph.toOpenPartialHomeomorph.trans (charts (φ p)), ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · simp [(hcharts (φ p)).1]
    · intro x hx
      have hx' : φ x ∈ (charts (φ p)).source := by simpa using hx
      exact ((hcharts (φ p)).2.1 (φ x) hx').comp x (φ.contMDiff x).contMDiffWithinAt
        (fun y hy => by simpa using hy)
    · intro z hz
      have htarget : (φ.toHomeomorph.toOpenPartialHomeomorph.trans (charts (φ p))).target =
          (charts (φ p)).target := by simp
      rw [htarget] at hz ⊢
      have hcomp := (φ.symm.contMDiff ((charts (φ p)).symm z)).comp_contMDiffWithinAt z
        ((hcharts (φ p)).2.2 z hz)
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl)) rfl
  · intro p q x hxp hxq
    have hxp' : φ x ∈ (charts (φ p)).source := by simpa using hxp
    have hxq' : φ x ∈ (charts (φ q)).source := by simpa using hxq
    have heq : (fun z => (φ.toHomeomorph.toOpenPartialHomeomorph.trans (charts (φ q)))
        ((φ.toHomeomorph.toOpenPartialHomeomorph.trans (charts (φ p))).symm z)) =
        (fun z => charts (φ q) ((charts (φ p)).symm z)) := by
      ext z
      simp
    simpa [heq] using hdet (φ p) (φ q) (φ x) hxp' hxq'

end DiffeomorphTransport

section UniverseShrink

universe u

private lemma small_of_compact_manifold (S : Type u) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace Coordinates S] : Small.{0} S := by
  have hcov : (Set.univ : Set S) ⊆ ⋃ x : S, (chartAt Coordinates x).source := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, mem_chart_source _ y⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : S => (chartAt Coordinates x).source)
    (fun x => (chartAt Coordinates x).open_source) hcov
  have hsmall_chart : ∀ x : S, Small.{0} ((chartAt Coordinates x).source) := by
    intro x
    exact small_of_injective (f := fun y : (chartAt Coordinates x).source => chartAt Coordinates x y.1)
      (fun y₁ y₂ h => Subtype.ext ((chartAt Coordinates x).injOn y₁.2 y₂.2 h))
  have hsmall_union : Small.{0} (⋃ x ∈ F, (chartAt Coordinates x).source) := by
    have : Finite F := Finset.finite_toSet F
    let f : (Σ x : F, (chartAt Coordinates x.1).source) → ⋃ x ∈ F, (chartAt Coordinates x).source :=
      fun ⟨x, y⟩ => ⟨y.1, Set.mem_biUnion x.2 y.2⟩
    have hf : Function.Surjective f := by
      rintro ⟨y, hy⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨x, hxF, hyx⟩
      exact ⟨⟨⟨x, hxF⟩, ⟨y, hyx⟩⟩, rfl⟩
    have : Small.{0} (Σ x : F, (chartAt Coordinates x.1).source) := by
      have : ∀ x : F, Small.{0} ((chartAt Coordinates x.1).source) := fun x => hsmall_chart x.1
      infer_instance
    exact small_of_surjective hf
  have hbij : (Set.univ : Set S) = ⋃ x ∈ F, (chartAt Coordinates x).source :=
    Set.Subset.antisymm hF (Set.subset_univ _)
  have hsurj : Function.Surjective (fun y : (⋃ x ∈ F, (chartAt Coordinates x).source) => y.1) := by
    intro y
    exact ⟨⟨y, hbij ▸ Set.mem_univ y⟩, rfl⟩
  exact small_of_surjective hsurj

/-- Pull back a `ChartedSpace` along a homeomorphism `e : S' ≃ₜ S`. -/
private def homeoChartedSpace {S : Type u} {S' : Type}
    [TopologicalSpace S] [TopologicalSpace S'] [ChartedSpace Coordinates S]
    (e : S' ≃ₜ S) : ChartedSpace Coordinates S' where
  atlas := {c' | ∃ c ∈ atlas Coordinates S, c' = e.toOpenPartialHomeomorph.trans c}
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt Coordinates (e x))
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨chartAt Coordinates (e x), chart_mem_atlas _ (e x), rfl⟩

private lemma homeoIsManifold {S : Type u} {S' : Type}
    [TopologicalSpace S] [TopologicalSpace S'] [ChartedSpace Coordinates S]
    [IsManifold (𝓡 2) ∞ S] (e : S' ≃ₜ S) :
    letI := homeoChartedSpace e
    IsManifold (𝓡 2) ∞ S' := by
  letI : ChartedSpace Coordinates S' := homeoChartedSpace e
  refine { compatible := ?_ }
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  have hcompat := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 2)) hc₁ hc₂
  have heq : (e.toOpenPartialHomeomorph.trans c₁).symm.trans (e.toOpenPartialHomeomorph.trans c₂) =
      c₁.symm.trans c₂ := by
    ext x
    · simp [OpenPartialHomeomorph.trans_source]
    · simp
    · simp
  rwa [heq]

private def homeoDiffeo {S : Type u} {S' : Type}
    [TopologicalSpace S] [TopologicalSpace S'] [ChartedSpace Coordinates S]
    [IsManifold (𝓡 2) ∞ S] (e : S' ≃ₜ S) :
    letI := homeoChartedSpace e
    Diffeomorph (𝓡 2) (𝓡 2) S' S ∞ := by
  letI : ChartedSpace Coordinates S' := homeoChartedSpace e
  have : IsManifold (𝓡 2) ∞ S' := homeoIsManifold e
  refine
    { toEquiv := e.toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hmem : (chartAt Coordinates (e x)) (e x) ∈ (chartAt Coordinates (e x)).target :=
      (chartAt Coordinates (e x)).map_source (mem_chart_source _ (e x))
    refine (contDiffWithinAt_id).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((chartAt Coordinates (e x)).open_target.mem_nhds hmem)]
        with y hy
      change (chartAt Coordinates (e x)) (e (e.symm ((chartAt Coordinates (e x)).symm y))) = y
      simp [(chartAt Coordinates (e x)).right_inv hy]
    · change (chartAt Coordinates (e x)) (e (e.symm ((chartAt Coordinates (e x)).symm
        ((chartAt Coordinates (e x)) (e x))))) = (chartAt Coordinates (e x)) (e x)
      simp [(chartAt Coordinates (e x)).right_inv hmem]
  · intro y
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hmem : (chartAt Coordinates y) y ∈ (chartAt Coordinates y).target :=
      (chartAt Coordinates y).map_source (mem_chart_source _ y)
    refine (contDiffWithinAt_id).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((chartAt Coordinates y).open_target.mem_nhds hmem)]
        with z hz
      change (chartAt Coordinates (e (e.symm y)))
        (e (e.symm ((chartAt Coordinates y).symm z))) = z
      simp [(chartAt Coordinates y).right_inv hz]
    · change (chartAt Coordinates (e (e.symm y)))
        (e (e.symm ((chartAt Coordinates y).symm ((chartAt Coordinates y) y)))) =
        (chartAt Coordinates y) y
      simp [(chartAt Coordinates y).right_inv hmem]

end UniverseShrink

section SequenceFromUnbounded

private lemma exists_noncongruent_of_unbounded
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S)
    (hAreaInv : ∀ f h : Circle × Circle → S × Circle,
      IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ f →
      IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ h →
      AreCongruent g f h → torusArea g f = torusArea g h)
    (hUnb : ∀ M : ℝ, ∃ f : Circle × Circle → S × Circle,
      IsMinimalTorus g f ∧ M < torusArea g f) :
    ∃ f : ℕ → Circle × Circle → S × Circle,
      (∀ i, IsMinimalTorus g (f i)) ∧
      (∀ i j, i ≠ j → ¬ AreCongruent g (f i) (f j)) := by
  let step : ℕ → {f : Circle × Circle → S × Circle // IsMinimalTorus g f} :=
    Nat.rec
      (let h := Classical.choose (hUnb 0)
       ⟨h, (Classical.choose_spec (hUnb 0)).1⟩)
      (fun _ prev =>
       let h := Classical.choose (hUnb (torusArea g prev.1))
       ⟨h, (Classical.choose_spec (hUnb (torusArea g prev.1))).1⟩)
  have hlt : ∀ n, torusArea g (step n).1 < torusArea g (step (n + 1)).1 := by
    intro n
    exact (Classical.choose_spec (hUnb (torusArea g (step n).1))).2
  have hstrict : StrictMono (fun n => torusArea g (step n).1) :=
    strictMono_nat_of_lt_succ hlt
  refine ⟨fun n => (step n).1, fun n => (step n).2, ?_⟩
  intro i j hij hcong
  have heq := hAreaInv (step i).1 (step j).1 (step i).2.1 (step j).2.1 hcong
  exact hij (hstrict.injective heq)

end SequenceFromUnbounded

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_375198.main := by
  intro h1 h2 h3 h4 S _ _ _ _ _ _ hOrient g
  have : Small.{0} S := small_of_compact_manifold S
  let S' : Type := Shrink.{0} S
  let eEquiv : S' ≃ S := (equivShrink S).symm
  let : TopologicalSpace S' := TopologicalSpace.induced eEquiv inferInstance
  let eHomeo : S' ≃ₜ S :=
    { toEquiv := eEquiv
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_id.congr (fun x => (eEquiv.apply_symm_apply x).symm)) }
  have : T2Space S' := eHomeo.symm.t2Space
  have : CompactSpace S' := eHomeo.symm.compactSpace
  have : ConnectedSpace S' := eHomeo.connectedSpace_iff.mpr inferInstance
  let : ChartedSpace Coordinates S' := homeoChartedSpace eHomeo
  have : IsManifold (𝓡 2) ∞ S' := homeoIsManifold eHomeo
  let φ : Diffeomorph (𝓡 2) (𝓡 2) S' S ∞ := homeoDiffeo eHomeo
  let g' : SurfaceMetric S' := pullbackMetric φ g
  have hOrient' : IsOrientableSurface (S := S') := isOrientableSurface_of_diffeo φ hOrient
  have hUnb' : ∀ M : ℝ, ∃ f : Circle × Circle → S' × Circle,
      IsMinimalTorus g' f ∧ M < torusArea g' f := by
    by_cases hSph : Nonempty (Diffeomorph (𝓡 2) (𝓡 2) S' (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    · rcases hSph with ⟨ψ⟩
      let gSph : SurfaceMetric (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := pullbackMetric ψ.symm g'
      intro M
      obtain ⟨fSph, hfMin, hfArea⟩ := h4 gSph M
      refine ⟨prodDiffeo ψ.symm ∘ fSph, ?_, ?_⟩
      · exact isMinimalTorus_prodDiffeo ψ.symm g' fSph hfMin
      · rwa [torusArea_prodDiffeo ψ.symm g' fSph hfMin.1.contMDiff]
    · intro M
      obtain ⟨γ, hγEmb, hγCrit, hγLen⟩ := h3 S' hOrient' hSph g' (M / (2 * Real.pi))
      obtain ⟨hMin, hArea⟩ := h2 S' g' γ hγEmb hγCrit
      refine ⟨Prod.map γ id, hMin, ?_⟩
      rw [hArea]
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      exact (div_lt_iff₀' h2pi).mp hγLen
  obtain ⟨f', hf'Min, hf'NonCong⟩ :=
    exists_noncongruent_of_unbounded g' (h1 S' g') hUnb'
  refine ⟨fun i => prodDiffeo φ ∘ f' i, ?_, ?_⟩
  · intro i
    exact isMinimalTorus_prodDiffeo φ g (f' i) (hf'Min i)
  · intro i j hij hcong
    exact hf'NonCong i j hij ((areCongruent_prodDiffeo_iff φ g (f' i) (f' j)).mp hcong)

end

end OMA.R_mo_375198_R1
