import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1.H2 into three independent
components via smooth G2-structures on compact 7-manifolds with boundary:

  * Proved directly in this file:
    1. Nondegeneracy of the standard associative 3-form phi0 on R^7: every R-linear
       endomorphism of R^7 preserving phi0 is injective and hence bijective.
    2. SU(3) -> G2 collar transport: every smooth 6-manifold M with a smooth SU(3)-structure
       induces a diffeomorphic half-space 7-manifold collar M x HS 1 -> Q equipped with a
       smooth G2-structure (using su3_preserves_phi0 from the parent reduction).
    3. Boundary-collar shrinking and transport: given a boundary-neighborhood diffeomorphism
       V0 -> V arising from interior surgery, compactness of M (tube lemma) and the smooth
       rescaling diffeomorphism t -> eps * t / (1 + t) from HS 1 onto [0, eps) transport
       open boundary collars from W0 to W while preserving disjointness and boundary maps.
    4. Collar-homotopy boundary upgrade: modifying a continuous map F' : W -> K inside two
       disjoint open boundary collars realizes boundary homotopies strictly on both boundary
       components.
  * Remaining hypotheses:
    * H1: Zhubr Spin-bordism injectivity over K(G, 2): homeomorphic closed simply connected
      smooth 6-manifolds equipped with G2-collars are cobordant over K (up to boundary homotopy)
      via a compact smooth 7-manifold equipped with a smooth G2-structure.
    * H2: Interior 0- and 1-surgery: any nonempty compact smooth G2 7-manifold W0 with a map
      F0 : W0 -> K into a simply connected space K can be surgered in the interior (away from
      an open neighborhood V0 of the boundary) to a compact simply connected smooth G2
      7-manifold W over K.
    * H3: Whitney general position and G2 normal framing: in any compact simply connected
      smooth 7-manifold W with a smooth G2-structure, every continuous 2-sphere S^2 -> W
      is homotopic to a smoothly framed embedding S^2 x R^5 -> W.
-/

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped ContDiff Manifold Topology
open TopologicalSpace ContinuousMap Function Set Metric

/-- Zhubr Spin-bordism injectivity over K(G, 2) yielding a compact smooth G2 7-cobordism up to
boundary homotopy. -/
def H1 : Prop :=
  let S := EuclideanSpace ℝ; let E := S (Fin 6); let E7 := S (Fin 7); let HS := EuclideanHalfSpace
  let I6 := (𝓡 6).prod (𝓡∂ 1); let I7 := 𝓡∂ 7
  let φ (x y z : E7) := let d i j k := x i*(y j*z k-y k*z j)-x j*(y i*z k-y k*z i)+x k*(y i*z j-y j*z i); d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4
  let g2 (W : Type) [TopologicalSpace W] [ChartedSpace (HS 7) W] := let c := extChartAt I7; let t p q u := c q ((c p).symm u)
    ∃ (U : W → Set E7) (F : W → E7 → E7 →L[ℝ] E7), (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧
    (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧ (∀ p z, z ∈ U p → Bijective (F p z)) ∧
    (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → t p q z ∈ U q →
      ∃ L : E7 →ₗ[ℝ] E7, (∀ a b r, φ (L a) (L b) (L r) = φ a b r) ∧
      ∀ w, L (F p z w) = F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w))
  let M6 (P : Type) [TopologicalSpace P] [ChartedSpace E P] :=
    IsManifold (𝓡 6) ∞ P ∧ CompactSpace P ∧ T2Space P ∧ SecondCountableTopology P ∧ SimplyConnectedSpace P ∧
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace (HS 7) Q) (_ : (P × HS 1) ≃ₘ⟮I6, I7⟯ Q), IsManifold I7 ∞ Q ∧ g2 Q
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  (h : M ≃ₜ N) (K : Type) [TopologicalSpace K] [SimplyConnectedSpace K] (f : C(M, K)), M6 M → M6 N →
  (∀ n ≥ 3, ∀ g : C(sphere (0 : S (Fin (n + 1))) 1, K), ∃ k, g.Homotopic (.const _ k)) →
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (HS 7) W) (U₀ U₁ : Opens W) (c₀ : (M × HS 1) ≃ₘ⟮I6, I7⟯ U₀)
  (c₁ : (N × HS 1) ≃ₘ⟮I6, I7⟯ U₁) (F : C(W, K)),
  let b₀ : C(M, W) := ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩; let b₁ : C(N, W) := ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩
  IsManifold I7 ∞ W ∧ CompactSpace W ∧ T2Space W ∧ SecondCountableTopology W ∧ g2 W ∧
  Disjoint (U₀ : Set W) U₁ ∧ range b₀ ∪ range b₁ = I7.boundary W ∧
  (F.comp b₀).Homotopic f ∧ (F.comp b₁).Homotopic (f.comp ⟨h.symm, by fun_prop⟩)

/-- Interior 0- and 1-surgery upgrading a nonempty compact smooth G2 7-manifold over a simply
connected space K to a compact simply connected smooth G2 7-manifold with a boundary-neighborhood
diffeomorphism preserving the map to K. -/
def H2 : Prop :=
  let E7 := EuclideanSpace ℝ (Fin 7); let HS := EuclideanHalfSpace; let I7 := 𝓡∂ 7
  let φ (x y z : E7) := let d i j k := x i*(y j*z k-y k*z j)-x j*(y i*z k-y k*z i)+x k*(y i*z j-y j*z i); d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4
  let g2 (W : Type) [TopologicalSpace W] [ChartedSpace (HS 7) W] := let c := extChartAt I7; let t p q u := c q ((c p).symm u)
    ∃ (U : W → Set E7) (F : W → E7 → E7 →L[ℝ] E7), (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧
    (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧ (∀ p z, z ∈ U p → Bijective (F p z)) ∧
    (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → t p q z ∈ U q →
      ∃ L : E7 →ₗ[ℝ] E7, (∀ a b r, φ (L a) (L b) (L r) = φ a b r) ∧
      ∀ w, L (F p z w) = F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w))
  ∀ (K : Type) [TopologicalSpace K] [SimplyConnectedSpace K]
  (W₀ : Type) [TopologicalSpace W₀] [ChartedSpace (HS 7) W₀] [IsManifold I7 ∞ W₀]
  [CompactSpace W₀] [T2Space W₀] [SecondCountableTopology W₀] [Nonempty W₀] (F₀ : C(W₀, K)), g2 W₀ →
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (HS 7) W) (_ : IsManifold I7 ∞ W)
  (_ : CompactSpace W) (_ : T2Space W) (_ : SecondCountableTopology W) (_ : SimplyConnectedSpace W)
  (V₀ : Opens W₀) (V : Opens W) (ψ : V₀ ≃ₘ⟮I7, I7⟯ V) (F' : C(W, K)), g2 W ∧
  I7.boundary W₀ ⊆ (V₀ : Set W₀) ∧ I7.boundary W ⊆ (V : Set W) ∧
  (∀ p : V₀, (ψ p).1 ∈ I7.boundary W ↔ p.1 ∈ I7.boundary W₀) ∧ ∀ p : V₀, F' (ψ p).1 = F₀ p.1

/-- Whitney general position and G2 normal framing of 2-spheres in a compact simply connected
smooth G2 7-manifold. -/
def H3 : Prop :=
  let E7 := EuclideanSpace ℝ (Fin 7); let HS := EuclideanHalfSpace; let I7 := 𝓡∂ 7
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let φ (x y z : E7) := let d i j k := x i*(y j*z k-y k*z j)-x j*(y i*z k-y k*z i)+x k*(y i*z j-y j*z i); d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4
  let g2 (W : Type) [TopologicalSpace W] [ChartedSpace (HS 7) W] := let c := extChartAt I7; let t p q u := c q ((c p).symm u)
    ∃ (U : W → Set E7) (F : W → E7 → E7 →L[ℝ] E7), (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧
    (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧ (∀ p z, z ∈ U p → Bijective (F p z)) ∧
    (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → t p q z ∈ U q →
      ∃ L : E7 →ₗ[ℝ] E7, (∀ a b r, φ (L a) (L b) (L r) = φ a b r) ∧
      ∀ w, L (F p z w) = F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w))
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (HS 7) W] [IsManifold I7 ∞ W]
  [CompactSpace W] [T2Space W] [SecondCountableTopology W] [SimplyConnectedSpace W], g2 W →
  ∀ γ : C(S2, W), ∃ (U : Opens W) (e : (S2 × EuclideanSpace ℝ (Fin 5)) ≃ₘ⟮(𝓡 2).prod (𝓡 5), I7⟯ U),
  γ.Homotopic ⟨fun x => (e (x, 0)).1, by fun_prop⟩

/-- The associative 3-form phi0 is nondegenerate: if phi0 v b c = 0 for all b, c then v = 0. -/
lemma phi0_nondegenerate (v : EuclideanSpace ℝ (Fin 7))
    (hv : ∀ b c,
      let d3 (x y z : EuclideanSpace ℝ (Fin 7)) (i j k : Fin 7) : ℝ :=
        x i * (y j * z k - y k * z j) - x j * (y i * z k - y k * z i) +
          x k * (y i * z j - y j * z i)
      d3 v b c 0 1 6 + d3 v b c 2 3 6 + d3 v b c 4 5 6 +
        d3 v b c 0 2 4 - d3 v b c 0 3 5 - d3 v b c 1 2 5 - d3 v b c 1 3 4 = 0) :
    v = 0 := by
  let e7 (i : Fin 7) : EuclideanSpace ℝ (Fin 7) :=
    (WithLp.equiv 2 (Fin 7 → ℝ)).symm (Pi.single i 1)
  have he7 : ∀ i j : Fin 7, e7 i j = if j = i then 1 else 0 := fun i j => by
    simp [e7]
  ext i
  fin_cases i
  · simpa [he7] using hv (e7 1) (e7 6)
  · simpa [he7] using hv (e7 6) (e7 0)
  · simpa [he7] using hv (e7 3) (e7 6)
  · simpa [he7] using hv (e7 6) (e7 2)
  · simpa [he7] using hv (e7 5) (e7 6)
  · simpa [he7] using hv (e7 6) (e7 4)
  · simpa [he7] using hv (e7 0) (e7 1)

/-- Every R-linear endomorphism of R^7 preserving phi0 is injective and hence bijective. -/
lemma g2_linearMap_bijective (L : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 7))
    (hL : ∀ a b c,
      let d3 (x y z : EuclideanSpace ℝ (Fin 7)) (i j k : Fin 7) : ℝ :=
        x i * (y j * z k - y k * z j) - x j * (y i * z k - y k * z i) +
          x k * (y i * z j - y j * z i)
      let phi0 (x y z : EuclideanSpace ℝ (Fin 7)) : ℝ :=
        d3 x y z 0 1 6 + d3 x y z 2 3 6 + d3 x y z 4 5 6 +
          d3 x y z 0 2 4 - d3 x y z 0 3 5 - d3 x y z 1 2 5 - d3 x y z 1 3 4
      phi0 (L a) (L b) (L c) = phi0 a b c) :
    Bijective L := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply phi0_nondegenerate
    intro b c
    have h := hL v b c
    dsimp only at h ⊢
    rw [← h, hv]
    simp
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Helper proving the transported HS 7 atlas on M x HS 1 is a smooth manifold with boundary
diffeomorphic to the product manifold M x HS 1. -/
lemma hs7_collar_manifold
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) M]
    [IsManifold (𝓡 6) ∞ M]
    (e61 : (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 7))
    (h61 : ModelProd (EuclideanSpace ℝ (Fin 6)) (EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace 7)
    (hI7_h61 : ∀ p, (𝓡∂ 7) (h61 p) = e61 (((𝓡 6).prod (𝓡∂ 1)) p))
    (hI7_symm_e61 : ∀ y, h61.symm ((𝓡∂ 7).symm y) = ((𝓡 6).prod (𝓡∂ 1)).symm (e61.symm y))
    (hrange_e61 : e61.symm ⁻¹' range ((𝓡 6).prod (𝓡∂ 1)) = range (𝓡∂ 7)) :
    let E6 := EuclideanSpace ℝ (Fin 6); let E7 := EuclideanSpace ℝ (Fin 7)
    let HS := EuclideanHalfSpace; let MP := ModelProd E6 (HS 1)
    let I6 := (𝓡 6).prod (𝓡∂ 1); let I7 := 𝓡∂ 7
    let φ61 : OpenPartialHomeomorph MP (HS 7) := h61.toOpenPartialHomeomorph
    let ch : ChartedSpace (HS 7) (M × HS 1) :=
      { atlas := (fun f => f.trans φ61) '' atlas MP (M × HS 1)
        chartAt := fun p => (chartAt MP p).trans φ61
        mem_chart_source := fun p => by simp [φ61, mem_chart_source]
        chart_mem_atlas := fun p => ⟨chartAt MP p, chart_mem_atlas _ p, rfl⟩ }
    @IsManifold ℝ _ E7 _ _ (HS 7) _ I7 ∞ (M × HS 1) _ ch ∧
      @ContMDiff ℝ _ (E6 × EuclideanSpace ℝ (Fin 1)) _ _ MP _ I6 (M × HS 1) _ _
        E7 _ _ (HS 7) _ I7 (M × HS 1) _ ch ∞ (Equiv.refl (M × HS 1)) ∧
      @ContMDiff ℝ _ E7 _ _ (HS 7) _ I7 (M × HS 1) _ ch
        (E6 × EuclideanSpace ℝ (Fin 1)) _ _ MP _ I6 (M × HS 1) _ _ ∞ (Equiv.refl (M × HS 1)).symm := by
  intro E6 E7 HS MP I6 I7 φ61 ch
  have hMan_prod : IsManifold I6 ∞ (M × HS 1) := inferInstance
  have hGrp : @HasGroupoid (HS 7) _ (M × HS 1) _ ch (contDiffGroupoid ∞ I7) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    rcases he₁ with ⟨f₁, hf₁, rfl⟩
    rcases he₂ with ⟨f₂, hf₂, rfl⟩
    have hc := hMan_prod.compatible hf₁ hf₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc ⊢
    dsimp only at hc ⊢
    constructor
    · have hfun : (I7 ∘ (f₁.trans φ61).symm.trans (f₂.trans φ61) ∘ I7.symm) =
          fun y => e61 ((I6 ∘ f₁.symm.trans f₂ ∘ I6.symm) (e61.symm y)) := by
        funext y
        simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
          OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          φ61, Homeomorph.toOpenPartialHomeomorph_apply,
          Homeomorph.toOpenPartialHomeomorph_symm_apply, I6, I7, hI7_h61, hI7_symm_e61]
      have hset : I7.symm ⁻¹' ((f₁.trans φ61).symm.trans (f₂.trans φ61)).source ∩ range I7 =
          e61.symm ⁻¹' (I6.symm ⁻¹' (f₁.symm.trans f₂).source ∩ range I6) := by
        ext y
        simp only [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.trans_apply, φ61, Homeomorph.toOpenPartialHomeomorph_target,
          Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_symm_apply,
          mem_univ, preimage_univ, inter_univ, true_and, I6, I7, hI7_symm_e61, ← hrange_e61]
      rw [hfun, hset]
      exact e61.contDiff.comp_contDiffOn (hc.1.comp e61.symm.contDiff.contDiffOn (fun _ hx => hx))
    · have hfun : (I7 ∘ ((f₁.trans φ61).symm.trans (f₂.trans φ61)).symm ∘ I7.symm) =
          fun y => e61 ((I6 ∘ (f₁.symm.trans f₂).symm ∘ I6.symm) (e61.symm y)) := by
        funext y
        simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
          OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
          φ61, Homeomorph.toOpenPartialHomeomorph_apply,
          Homeomorph.toOpenPartialHomeomorph_symm_apply, I6, I7, hI7_h61, hI7_symm_e61]
      have hset : I7.symm ⁻¹' ((f₁.trans φ61).symm.trans (f₂.trans φ61)).target ∩ range I7 =
          e61.symm ⁻¹' (I6.symm ⁻¹' (f₁.symm.trans f₂).target ∩ range I6) := by
        ext y
        simp only [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_target,
          OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_apply, φ61,
          Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_source,
          Homeomorph.toOpenPartialHomeomorph_symm_apply, mem_univ, preimage_univ, inter_univ,
          true_and, I6, I7, hI7_symm_e61, ← hrange_e61]
      rw [hfun, hset]
      exact e61.contDiff.comp_contDiffOn (hc.2.comp e61.symm.contDiff.contDiffOn (fun _ hx => hx))
  letI : ChartedSpace (HS 7) (M × HS 1) := ch
  haveI hMan7 : IsManifold I7 ∞ (M × HS 1) := @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ ch hGrp
  have hchart : ∀ p : M × HS 1, chartAt (HS 7) p = (chartAt MP p).trans φ61 := fun _ => rfl
  refine ⟨hMan7, ?_, ?_⟩
  · rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    have hc := hMan_prod.compatible (chart_mem_atlas MP x) (chart_mem_atlas MP y)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
    dsimp only at hc
    have hfun : (extChartAt I7 y ∘ Equiv.refl (M × HS 1) ∘ (extChartAt I6 x).symm) =
        fun z => e61 ((I6 ∘ (chartAt MP x).symm.trans (chartAt MP y) ∘ I6.symm) z) := by
      funext z
      simp only [Function.comp_apply, Equiv.refl_apply, extChartAt,
        OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        hchart, OpenPartialHomeomorph.trans_apply, φ61, Homeomorph.toOpenPartialHomeomorph_apply,
        I6, I7, hI7_h61]
    have hset : ((extChartAt I6 x).target ∩
        (extChartAt I6 x).symm ⁻¹' (Equiv.refl (M × HS 1) ⁻¹' (extChartAt I7 y).source)) =
        I6.symm ⁻¹' ((chartAt MP x).symm.trans (chartAt MP y)).source ∩ range I6 := by
      ext z
      rw [mem_inter_iff, mem_preimage, mem_preimage, Equiv.refl_apply,
        extChartAt_target, extChartAt_source]
      simp only [mem_inter_iff, mem_preimage, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
        hchart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        φ61, Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
        Function.comp_apply]
      tauto
    rw [hfun, hset]
    exact e61.contDiff.comp_contDiffOn hc.1
  · rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    have hc := hMan_prod.compatible (chart_mem_atlas MP x) (chart_mem_atlas MP y)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
    dsimp only at hc
    have hfun : (extChartAt I6 y ∘ (Equiv.refl (M × HS 1)).symm ∘ (extChartAt I7 x).symm) =
        fun z => (I6 ∘ (chartAt MP x).symm.trans (chartAt MP y) ∘ I6.symm) (e61.symm z) := by
      funext z
      simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, extChartAt,
        OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, hchart,
        OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        φ61, Homeomorph.toOpenPartialHomeomorph_symm_apply, I6, I7, hI7_symm_e61]
    have hset : ((extChartAt I7 x).target ∩
        (extChartAt I7 x).symm ⁻¹' ((Equiv.refl (M × HS 1)).symm ⁻¹' (extChartAt I6 y).source)) =
        e61.symm ⁻¹' (I6.symm ⁻¹' ((chartAt MP x).symm.trans (chartAt MP y)).source ∩ range I6) := by
      ext z
      rw [mem_inter_iff, mem_preimage, mem_preimage, Equiv.refl_symm, Equiv.refl_apply,
        extChartAt_target, extChartAt_source]
      simp only [mem_inter_iff, mem_preimage, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
        hchart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply, φ61,
        Homeomorph.toOpenPartialHomeomorph_target,
        Homeomorph.toOpenPartialHomeomorph_symm_apply, mem_univ,
        true_and, I6, I7, hI7_symm_e61, ← hrange_e61, Function.comp_apply]
      tauto
    rw [hfun, hset]
    exact hc.1.comp e61.symm.contDiff.contDiffOn (fun _ hx => hx)

/-- Every smooth 6-manifold with a smooth SU(3)-structure induces a smooth G2-structure on its
half-space 7-manifold collar M x HS 1 transported to HS 7. -/
lemma exists_g2_collar_of_su3
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) M]
    [IsManifold (𝓡 6) ∞ M]
    (hM : let E := EuclideanSpace ℝ (Fin 6); let c := chartAt E
      ∃ (U : M → Set E) (F : M → E → E →L[ℝ] (Fin 3 → ℂ)),
        (∀ p, IsOpen (U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧
        (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧ (∀ p z, z ∈ U p → Bijective (F p z)) ∧
        (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → c q ((c p).symm z) ∈ U q →
          ∃ L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ), L.det = 1 ∧ (∀ v, ∑ k, ‖L v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2) ∧
            ∀ w, L (F p z w) = F q (c q ((c p).symm z)) (fderiv ℝ (fun u => c q ((c p).symm u)) z w))) :
    let E7 := EuclideanSpace ℝ (Fin 7); let HS := EuclideanHalfSpace
    let I6 := (𝓡 6).prod (𝓡∂ 1); let I7 := 𝓡∂ 7
    let φ (x y z : E7) := let d i j k := x i*(y j*z k-y k*z j)-x j*(y i*z k-y k*z i)+x k*(y i*z j-y j*z i); d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4
    let g2 (W : Type) [TopologicalSpace W] [ChartedSpace (HS 7) W] := let c := extChartAt I7; let t p q u := c q ((c p).symm u)
      ∃ (U : W → Set E7) (F : W → E7 → E7 →L[ℝ] E7), (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧
      (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧ (∀ p z, z ∈ U p → Bijective (F p z)) ∧
      (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → t p q z ∈ U q →
        ∃ L : E7 →ₗ[ℝ] E7, (∀ a b r, φ (L a) (L b) (L r) = φ a b r) ∧
        ∀ w, L (F p z w) = F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w))
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace (HS 7) Q) (_ : (M × HS 1) ≃ₘ⟮I6, I7⟯ Q),
      IsManifold I7 ∞ Q ∧ g2 Q := by
  intro E7 HS I6 I7 φ g2
  let E6 := EuclideanSpace ℝ (Fin 6)
  let MP := ModelProd E6 (HS 1)
  let e61_lin : (E6 × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] E7 :=
    { toFun := fun p => (WithLp.equiv 2 (Fin 7 → ℝ)).symm
        ![p.2 0, p.1 0, p.1 1, p.1 2, p.1 3, p.1 4, p.1 5]
      invFun := fun y =>
        ((WithLp.equiv 2 (Fin 6 → ℝ)).symm ![y 1, y 2, y 3, y 4, y 5, y 6],
         (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![y 0])
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun r a => by ext i; fin_cases i <;> rfl
      left_inv := fun p => by
        ext i
        · fin_cases i <;> rfl
        · fin_cases i; rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl }
  let e61 : (E6 × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] E7 :=
    { e61_lin with
      continuous_toFun := e61_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e61_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  let h61 : MP ≃ₜ HS 7 :=
    { toFun := fun p => ⟨e61 (p.1, p.2.1), p.2.2⟩
      invFun := fun y => ((e61.symm y.1).1, ⟨(e61.symm y.1).2, y.2⟩)
      left_inv := fun p => by
        have h := e61.symm_apply_apply (p.1, p.2.1)
        exact Prod.ext (congrArg (Prod.fst : E6 × EuclideanSpace ℝ (Fin 1) → E6) h)
          (Subtype.ext (congrArg (Prod.snd : E6 × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) h))
      right_inv := fun y => Subtype.ext (e61.apply_symm_apply y.1)
      continuous_toFun := Continuous.subtype_mk
        (e61.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
      continuous_invFun := (continuous_fst.comp (e61.symm.continuous.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp (e61.symm.continuous.comp continuous_subtype_val)) _) }
  let φ61 : OpenPartialHomeomorph MP (HS 7) := h61.toOpenPartialHomeomorph
  have hI7_h61 : ∀ p : MP, I7 (h61 p) = e61 (I6 p) := fun _ => rfl
  have hI7_symm_e61 : ∀ y : E7, h61.symm (I7.symm y) = I6.symm (e61.symm y) := by
    intro y
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i
      fin_cases i
      · exact Function.update_of_ne (by decide : (1 : Fin 7) ≠ 0) (max (y 0) 0) y.ofLp
      · exact Function.update_of_ne (by decide : (2 : Fin 7) ≠ 0) (max (y 0) 0) y.ofLp
      · exact Function.update_of_ne (by decide : (3 : Fin 7) ≠ 0) (max (y 0) 0) y.ofLp
      · exact Function.update_of_ne (by decide : (4 : Fin 7) ≠ 0) (max (y 0) 0) y.ofLp
      · exact Function.update_of_ne (by decide : (5 : Fin 7) ≠ 0) (max (y 0) 0) y.ofLp
      · exact Function.update_of_ne (by decide : (6 : Fin 7) ≠ 0) (max (y 0) 0) y.ofLp
    · ext i
      fin_cases i
      exact (Function.update_self (0 : Fin 7) (max (y 0) 0) y.ofLp).trans
        (Function.update_self (0 : Fin 1) (max (y 0) 0) ![y 0]).symm
  have hrange_e61 : e61.symm ⁻¹' range I6 = range I7 := by
    ext y
    simp only [mem_preimage, I6, I7, ModelWithCorners.range_prod, mem_prod,
      modelWithCornersSelf_coe, range_id, mem_univ, true_and,
      range_modelWithCornersEuclideanHalfSpace]
    rfl
  let ch : ChartedSpace (HS 7) (M × HS 1) :=
    { atlas := (fun f => f.trans φ61) '' atlas MP (M × HS 1)
      chartAt := fun p => (chartAt MP p).trans φ61
      mem_chart_source := fun p => by simp [φ61, mem_chart_source]
      chart_mem_atlas := fun p => ⟨chartAt MP p, chart_mem_atlas _ p, rfl⟩ }
  obtain ⟨hMan7, hcd_to, hcd_inv⟩ := hs7_collar_manifold M e61 h61 hI7_h61 hI7_symm_e61 hrange_e61
  obtain ⟨U_M, F_M, hU_M, hF_M_cd, hF_M_bij, hF_M_tr⟩ := hM
  let eC3R_lin : ((Fin 3 → ℂ) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] E7 :=
    { toFun := fun p => (WithLp.equiv 2 (Fin 7 → ℝ)).symm
        ![(p.1 0).re, (p.1 0).im, (p.1 1).re, (p.1 1).im, (p.1 2).re, (p.1 2).im, p.2 0]
      invFun := fun x =>
        (![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩], (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![x 6])
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun r a => by
        ext i; fin_cases i
        · exact Complex.smul_re r (a.1 0)
        · exact Complex.smul_im r (a.1 0)
        · exact Complex.smul_re r (a.1 1)
        · exact Complex.smul_im r (a.1 1)
        · exact Complex.smul_re r (a.1 2)
        · exact Complex.smul_im r (a.1 2)
        · rfl
      left_inv := fun p => by
        refine Prod.ext ?_ ?_
        · ext i <;> fin_cases i <;> rfl
        · ext i; fin_cases i; rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  let eC3R : ((Fin 3 → ℂ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] E7 :=
    { eC3R_lin with
      continuous_toFun := eC3R_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eC3R_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  refine ⟨M × HS 1, inferInstance, ch,
    { toEquiv := Equiv.refl (M × HS 1)
      contMDiff_toFun := hcd_to
      contMDiff_invFun := hcd_inv }, hMan7, ?_⟩
  · letI : ChartedSpace (HS 7) (M × HS 1) := ch
    let U : (M × HS 1) → Set E7 := fun p => {y ∈ range I7 | (e61.symm y).1 ∈ U_M p.1}
    let F : (M × HS 1) → E7 → E7 →L[ℝ] E7 := fun p y =>
      eC3R.toContinuousLinearMap.comp
        (((F_M p.1 (e61.symm y).1).comp (ContinuousLinearMap.fst ℝ E6 (EuclideanSpace ℝ (Fin 1)))).prod
          (ContinuousLinearMap.snd ℝ E6 (EuclideanSpace ℝ (Fin 1))) |>.comp e61.symm.toContinuousLinearMap)
    refine ⟨U, F, ?_, ?_, ?_, ?_⟩
    · intro p
      refine ⟨?_, ?_, ?_⟩
      · have hpre : I7 ⁻¹' U p = {y : HS 7 | (e61.symm y.1).1 ∈ U_M p.1} := by
          ext y; exact ⟨fun h => h.2, fun h => ⟨⟨y, rfl⟩, h⟩⟩
        rw [hpre]
        exact (hU_M p.1).1.preimage (continuous_fst.comp (e61.symm.continuous.comp continuous_subtype_val))
      · refine ⟨⟨h61 (chartAt E6 p.1 p.1, p.2), rfl⟩, ?_⟩
        change (e61.symm (e61 (chartAt E6 p.1 p.1, p.2.1))).1 ∈ U_M p.1
        rw [e61.symm_apply_apply]
        exact (hU_M p.1).2.1
      · intro y hy
        rw [extChartAt_target]
        refine ⟨⟨mem_univ _, ?_⟩, hy.1⟩
        change h61.symm (I7.symm y) ∈ (chartAt MP p).target
        rw [hI7_symm_e61]
        exact ⟨(hU_M p.1).2.2 hy.2, mem_univ _⟩
    · intro p
      let post : (E6 →L[ℝ] (Fin 3 → ℂ)) →L[ℝ] (E7 →L[ℝ] E7) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A =>
              eC3R.toContinuousLinearMap.comp
                (((A.comp (ContinuousLinearMap.fst ℝ E6 (EuclideanSpace ℝ (Fin 1)))).prod
                  (0 : E6 × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))).comp
                  e61.symm.toContinuousLinearMap)
            map_add' := fun A B => ContinuousLinearMap.ext fun w => by
              change eC3R ((A + B) (e61.symm w).1, 0) =
                eC3R (A (e61.symm w).1, 0) + eC3R (B (e61.symm w).1, 0)
              rw [← map_add]; congr 1; exact Prod.ext rfl (by simp)
            map_smul' := fun r A => ContinuousLinearMap.ext fun w => by
              change eC3R ((r • A) (e61.symm w).1, 0) = r • eC3R (A (e61.symm w).1, 0)
              rw [← map_smul]; congr 1; exact Prod.ext rfl (by simp) }
      let c0 : E7 →L[ℝ] E7 :=
        eC3R.toContinuousLinearMap.comp
          (((0 : E6 × EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 3 → ℂ)).prod
            (ContinuousLinearMap.snd ℝ E6 (EuclideanSpace ℝ (Fin 1)))).comp
            e61.symm.toContinuousLinearMap)
      have hFeq : F p = fun y => post (F_M p.1 (e61.symm y).1) + c0 := by
        funext y; refine ContinuousLinearMap.ext fun w => by
          change eC3R (F_M p.1 (e61.symm y).1 (e61.symm w).1, (e61.symm w).2) =
            eC3R (F_M p.1 (e61.symm y).1 (e61.symm w).1, 0) + eC3R (0, (e61.symm w).2)
          rw [← map_add]; congr 1; exact Prod.ext (by simp) (by simp)
      rw [hFeq]
      refine (post.contDiff.comp_contDiffOn
        ((hF_M_cd p.1).comp ((ContinuousLinearMap.fst ℝ E6 _).comp e61.symm.toContinuousLinearMap).contDiff.contDiffOn
          (fun y hy => hy.2))).add contDiffOn_const
    · intro p z hz
      have hbij := hF_M_bij p.1 (e61.symm z).1 hz.2
      have hprod_bij : Bijective
          (fun v : E6 × EuclideanSpace ℝ (Fin 1) => (F_M p.1 (e61.symm z).1 v.1, v.2)) :=
        ⟨fun a b hab => Prod.ext
          (hbij.1 (congrArg (Prod.fst : (Fin 3 → ℂ) × EuclideanSpace ℝ (Fin 1) → Fin 3 → ℂ) hab))
          (congrArg (Prod.snd : (Fin 3 → ℂ) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) hab),
         fun b => by obtain ⟨a1, ha1⟩ := hbij.2 b.1; exact ⟨(a1, b.2), Prod.ext ha1 rfl⟩⟩
      exact (eC3R.bijective.comp hprod_bij).comp e61.symm.bijective
    · intro p q z hz hsrc hUq
      have hsym_fst : ∀ u : E7, ((extChartAt I7 p).symm u).1 = (chartAt E6 p.1).symm (e61.symm u).1 := by
        intro u
        change ((chartAt MP p).symm (h61.symm (I7.symm u))).1 = _
        rw [hI7_symm_e61]
        rfl
      have hsrcM : (chartAt E6 p.1).symm (e61.symm z).1 ∈ (chartAt E6 q.1).source := by
        rw [← hsym_fst z]
        exact hsrc.1.1.1
      have hUqM : chartAt E6 q.1 ((chartAt E6 p.1).symm (e61.symm z).1) ∈ U_M q.1 := by
        have h1 : (e61.symm (extChartAt I7 q ((extChartAt I7 p).symm z))).1 =
            chartAt E6 q.1 ((chartAt E6 p.1).symm (e61.symm z).1) := by
          change (e61.symm (I7 (h61 (chartAt MP q ((extChartAt I7 p).symm z))))).1 = _
          rw [hI7_h61, e61.symm_apply_apply]
          change chartAt E6 q.1 ((extChartAt I7 p).symm z).1 = _
          rw [hsym_fst z]
        rw [← h1]
        exact hUq.2
      obtain ⟨L_C, hdet, hnorm, hL_M⟩ := hF_M_tr p.1 q.1 (e61.symm z).1 hz.2 hsrcM hUqM
      let toC (x : E7) : Fin 3 → ℂ := ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩]
      let lift (x : E7) : E7 := (WithLp.equiv 2 (Fin 7 → ℝ)).symm
        ![(L_C (toC x) 0).re, (L_C (toC x) 0).im, (L_C (toC x) 1).re, (L_C (toC x) 1).im,
          (L_C (toC x) 2).re, (L_C (toC x) 2).im, x 6]
      let L : E7 →ₗ[ℝ] E7 :=
        eC3R_lin.toLinearMap.comp
          (((L_C.restrictScalars ℝ).prodMap LinearMap.id).comp eC3R_lin.symm.toLinearMap)
      have hL_eC3R : ∀ (u : Fin 3 → ℂ) (v : EuclideanSpace ℝ (Fin 1)),
          L (eC3R (u, v)) = eC3R (L_C u, v) := fun u v => by
        change eC3R_lin (((L_C.restrictScalars ℝ).prodMap LinearMap.id) (eC3R_lin.symm (eC3R_lin (u, v)))) =
          eC3R_lin (L_C u, v)
        rw [eC3R_lin.symm_apply_apply]
        rfl
      refine ⟨L, ?_, ?_⟩
      · intro a b r
        have hL_eq : ∀ x : E7, L x = lift x := fun _ => rfl
        rw [hL_eq a, hL_eq b, hL_eq r]
        exact OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1.su3_preserves_phi0 L_C hdet hnorm a b r
      · intro w
        let TM : E6 → E6 := fun u => chartAt E6 q.1 ((chartAt E6 p.1).symm u)
        let TQ_ext : E7 → E7 := fun u => e61 (TM (e61.symm u).1, (e61.symm u).2)
        have hagree : EqOn (fun u => extChartAt I7 q ((extChartAt I7 p).symm u)) TQ_ext (range I7) := by
          intro u hu
          have h1 : extChartAt I7 q ((extChartAt I7 p).symm u) =
              e61 (I6 (chartAt MP q ((chartAt MP p).symm (I6.symm (e61.symm u))))) := by
            change I7 (h61 (chartAt MP q ((chartAt MP p).symm (h61.symm (I7.symm u))))) = _
            rw [hI7_h61, hI7_symm_e61]
          dsimp only
          rw [h1]
          congr 1
          have hu_I6 : e61.symm u ∈ range I6 := by rw [← mem_preimage, hrange_e61]; exact hu
          have hI6_inv : I6 (I6.symm (e61.symm u)) = e61.symm u := I6.right_inv hu_I6
          exact Prod.ext rfl (by
            change (𝓡∂ 1) ((chartAt (HS 1) q.2) ((chartAt (HS 1) p.2).symm ((𝓡∂ 1).symm (e61.symm u).2))) =
              (e61.symm u).2
            rw [chartAt_self_eq, chartAt_self_eq]
            exact congrArg (Prod.snd : E6 × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) hI6_inv)
        have hTM_diff : DifferentiableAt ℝ TM (e61.symm z).1 := by
          have hc := (inferInstance : IsManifold (𝓡 6) ∞ M).compatible
            (chart_mem_atlas E6 p.1) (chart_mem_atlas E6 q.1)
          rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
          have hcd : ContDiffOn ℝ ∞ TM ((chartAt E6 p.1).symm.trans (chartAt E6 q.1)).source := by
            change ContDiffOn ℝ ∞ ((chartAt E6 q.1) ∘ (chartAt E6 p.1).symm) _
            simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id] using hc.1
          have hmem : (e61.symm z).1 ∈ ((chartAt E6 p.1).symm.trans (chartAt E6 q.1)).source :=
            ⟨(hU_M p.1).2.2 hz.2, hsrcM⟩
          exact (hcd.differentiableOn (by simp)).differentiableAt
            (((chartAt E6 p.1).symm.trans (chartAt E6 q.1)).open_source.mem_nhds hmem)
        have hTQ_fderiv : HasFDerivAt TQ_ext
            (e61.toContinuousLinearMap.comp
              (((fderiv ℝ TM (e61.symm z).1).comp (ContinuousLinearMap.fst ℝ E6 (EuclideanSpace ℝ (Fin 1)))).prod
                (ContinuousLinearMap.snd ℝ E6 (EuclideanSpace ℝ (Fin 1))) |>.comp e61.symm.toContinuousLinearMap)) z := by
          have h1 := HasFDerivAt.comp (e61.symm z) hTM_diff.hasFDerivAt
            ((ContinuousLinearMap.fst ℝ E6 (EuclideanSpace ℝ (Fin 1))).hasFDerivAt (x := e61.symm z))
          have h2 := (ContinuousLinearMap.snd ℝ E6 (EuclideanSpace ℝ (Fin 1))).hasFDerivAt (x := e61.symm z)
          have h12 := HasFDerivAt.comp z (h1.prodMk h2) (e61.symm.toContinuousLinearMap.hasFDerivAt (x := z))
          exact HasFDerivAt.comp z
            (e61.toContinuousLinearMap.hasFDerivAt (x := (TM (e61.symm z).1, (e61.symm z).2))) h12
        have huniq : UniqueDiffWithinAt ℝ (range I7) z := I7.uniqueDiffOn z hz.1
        have hfd_eq : fderivWithin ℝ (fun u => extChartAt I7 q ((extChartAt I7 p).symm u)) (range I7) z =
            e61.toContinuousLinearMap.comp
              (((fderiv ℝ TM (e61.symm z).1).comp (ContinuousLinearMap.fst ℝ E6 (EuclideanSpace ℝ (Fin 1)))).prod
                (ContinuousLinearMap.snd ℝ E6 (EuclideanSpace ℝ (Fin 1))) |>.comp e61.symm.toContinuousLinearMap) := by
          rw [fderivWithin_congr hagree (hagree hz.1)]
          exact hTQ_fderiv.hasFDerivWithinAt.fderivWithin huniq
        have htz : extChartAt I7 q ((extChartAt I7 p).symm z) = TQ_ext z := hagree hz.1
        dsimp only
        rw [hfd_eq, htz]
        have hLHS : L (F p z w) = eC3R (L_C (F_M p.1 (e61.symm z).1 (e61.symm w).1), (e61.symm w).2) :=
          hL_eC3R (F_M p.1 (e61.symm z).1 (e61.symm w).1) (e61.symm w).2
        have hTQ_symm : e61.symm (TQ_ext z) = (TM (e61.symm z).1, (e61.symm z).2) :=
          e61.symm_apply_apply _
        have hdw : e61.symm (e61 (fderiv ℝ TM (e61.symm z).1 (e61.symm w).1, (e61.symm w).2)) =
            (fderiv ℝ TM (e61.symm z).1 (e61.symm w).1, (e61.symm w).2) :=
          e61.symm_apply_apply _
        rw [hLHS]
        change eC3R (L_C (F_M p.1 (e61.symm z).1 (e61.symm w).1), (e61.symm w).2) =
          eC3R (F_M q.1 (e61.symm (TQ_ext z)).1
              (e61.symm (e61 (fderiv ℝ TM (e61.symm z).1 (e61.symm w).1, (e61.symm w).2))).1,
            (e61.symm (e61 (fderiv ℝ TM (e61.symm z).1 (e61.symm w).1, (e61.symm w).2))).2)
        rw [hTQ_symm, hdw]
        exact congrArg eC3R (Prod.ext (hL_M (e61.symm w).1) rfl)

/-- Shrinking an open boundary collar into a boundary neighborhood V0 using the tube lemma and
a smooth rescaling HS 1 -> [0, eps), then transporting it across a diffeomorphism V0 -> V. -/
lemma shrink_and_transport_collar {M W₀ W : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) M]
    [IsManifold (𝓡 6) ∞ M] [CompactSpace M]
    [TopologicalSpace W₀] [ChartedSpace (EuclideanHalfSpace 7) W₀] [IsManifold (𝓡∂ 7) ∞ W₀]
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 7) W] [IsManifold (𝓡∂ 7) ∞ W]
    (U₀ : Opens W₀) (c₀ : (M × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₀)
    (V₀ : Opens W₀) (V : Opens W) (ψ : V₀ ≃ₘ⟮𝓡∂ 7, 𝓡∂ 7⟯ V)
    (hsub : range (fun x => (c₀ (x, 0)).1) ⊆ (V₀ : Set W₀)) :
    ∃ (U' : Opens W) (c' : (M × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U'),
      (∀ x : M, (c' (x, 0)).1 = (ψ ⟨(c₀ (x, 0)).1, hsub ⟨x, rfl⟩⟩).1) ∧
      (∀ w ∈ (U' : Set W), ∃ p : V₀, p.1 ∈ (U₀ : Set W₀) ∧ (ψ p).1 = w) := by
  let O : Set (M × EuclideanHalfSpace 1) := (fun p => (c₀ p).1) ⁻¹' (V₀ : Set W₀)
  have hO_open : IsOpen O := V₀.isOpen.preimage (continuous_subtype_val.comp c₀.continuous)
  have hO_sub : (univ : Set M) ×ˢ {(0 : EuclideanHalfSpace 1)} ⊆ O := by
    rintro ⟨x, t⟩ ⟨_, rfl⟩
    exact hsub ⟨x, rfl⟩
  obtain ⟨U_M_open, N₀, _, hN₀_open, hU_M_sub, h0_mem, hN₀_sub'⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO_open hO_sub
  have hN₀_sub : (univ : Set M) ×ˢ N₀ ⊆ O := (prod_mono_left hU_M_sub).trans hN₀_sub'
  obtain ⟨W_open, hW_open, rfl⟩ := isOpen_induced_iff.mp hN₀_open
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hW_open 0 (h0_mem rfl)
  let Tε : Opens (EuclideanHalfSpace 1) :=
    ⟨{t : EuclideanHalfSpace 1 | t.val 0 < ε},
      isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val) continuous_const⟩
  have hTε_sub : (Tε : Set (EuclideanHalfSpace 1)) ⊆ Subtype.val ⁻¹' W_open := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, EuclideanSpace.norm_eq]
    have hnorm : √(∑ i : Fin 1, ‖t.val i‖ ^ 2) = t.val 0 := by
      simp [Real.norm_eq_abs, Real.sqrt_sq t.property]
    rw [hnorm]
    exact ht
  let mk1 (r : ℝ) (hr : 0 ≤ r) : EuclideanHalfSpace 1 :=
    ⟨(WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => r), by simpa using hr⟩
  let toFun : EuclideanHalfSpace 1 → Tε := fun t =>
    ⟨mk1 (ε * t.val 0 / (1 + t.val 0)) (div_nonneg (mul_nonneg hεpos.le t.property) (by linarith [t.property])),
      by
        change ε * t.val 0 / (1 + t.val 0) < ε
        rw [div_lt_iff₀ (by linarith [t.property])]
        nlinarith [t.property]⟩
  let invFun : Tε → EuclideanHalfSpace 1 := fun s =>
    mk1 (s.1.val 0 / (ε - s.1.val 0)) (div_nonneg s.1.property (sub_pos.mpr s.2).le)
  let e_ρ : EuclideanHalfSpace 1 ≃ Tε :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun t => by
        ext i; fin_cases i
        have ht : 0 ≤ t.val 0 := t.property
        have h1 : 0 < 1 + t.val 0 := by linarith
        change (ε * t.val 0 / (1 + t.val 0)) / (ε - ε * t.val 0 / (1 + t.val 0)) = t.val 0
        have hden : ε - ε * t.val 0 / (1 + t.val 0) = ε / (1 + t.val 0) := by field_simp; ring
        rw [hden]; field_simp
      right_inv := fun s => by
        ext i; fin_cases i
        have hs : s.1.val 0 < ε := s.2
        have h1 : 0 < ε - s.1.val 0 := sub_pos.mpr hs
        change ε * (s.1.val 0 / (ε - s.1.val 0)) / (1 + s.1.val 0 / (ε - s.1.val 0)) = s.1.val 0
        have hden : 1 + s.1.val 0 / (ε - s.1.val 0) = ε / (ε - s.1.val 0) := by field_simp; ring
        rw [hden]; field_simp }
  let toE1_clm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => r)
        map_add' := fun a b => by ext i; rfl
        map_smul' := fun c a => by ext i; rfl }
  have htoE1_cd : ContDiff ℝ ∞ toE1_clm := toE1_clm.contDiff
  have hproj0_cd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1) => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hρ_cd : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ e_ρ := by
    rw [← ContMDiff.subtypeVal_comp_iff Tε, contMDiff_iff]
    refine ⟨?_, fun x y => ?_⟩
    · refine Continuous.subtype_mk ?_ _
      exact htoE1_cd.continuous.comp
        ((continuous_const.mul ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)).div
          (continuous_const.add ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val))
          (fun t => ne_of_gt (by linarith [t.property])))
    · have hsub_r : ((extChartAt (𝓡∂ 1) x).target ∩
          (extChartAt (𝓡∂ 1) x).symm ⁻¹' ((Subtype.val ∘ e_ρ) ⁻¹' (extChartAt (𝓡∂ 1) y).source)) ⊆
          range (𝓡∂ 1) := fun z hz => ((extChartAt_target (𝓡∂ 1) x) ▸ hz.1).2
      have hfun : EqOn (extChartAt (𝓡∂ 1) y ∘ (Subtype.val ∘ e_ρ) ∘ (extChartAt (𝓡∂ 1) x).symm)
          (fun z : EuclideanSpace ℝ (Fin 1) => toE1_clm (ε * z 0 / (1 + z 0)))
          ((extChartAt (𝓡∂ 1) x).target ∩
            (extChartAt (𝓡∂ 1) x).symm ⁻¹' ((Subtype.val ∘ e_ρ) ⁻¹' (extChartAt (𝓡∂ 1) y).source)) := by
        intro z hz
        obtain ⟨u, rfl⟩ := hsub_r hz
        have hsym : ((extChartAt (𝓡∂ 1) x).symm ((𝓡∂ 1) u)).val 0 = ((𝓡∂ 1) u) 0 := by
          simp [extChartAt, chartAt_self_eq]
          exact congrArg (fun t : EuclideanHalfSpace 1 => t.val 0) ((𝓡∂ 1).left_inv u)
        ext i; fin_cases i
        change (ε * ((extChartAt (𝓡∂ 1) x).symm ((𝓡∂ 1) u)).val 0 /
          (1 + ((extChartAt (𝓡∂ 1) x).symm ((𝓡∂ 1) u)).val 0)) =
          ε * ((𝓡∂ 1) u) 0 / (1 + ((𝓡∂ 1) u) 0)
        rw [hsym]
      refine (htoE1_cd.comp_contDiffOn ?_).congr hfun
      exact (contDiffOn_const.mul hproj0_cd.contDiffOn).div
        (contDiffOn_const.add hproj0_cd.contDiffOn) (fun z hz => by
          obtain ⟨u, rfl⟩ := hsub_r hz
          have hz0 : 0 ≤ ((𝓡∂ 1) u) 0 := u.2
          linarith)
  have hρ_inv_cd : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ e_ρ.symm := by
    rw [contMDiff_iff]
    refine ⟨?_, fun x y => ?_⟩
    · refine Continuous.subtype_mk ?_ _
      exact htoE1_cd.continuous.comp
        (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).div
          (continuous_const.sub ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)))
          (fun s => ne_of_gt (sub_pos.mpr s.2)))
    · have hsub_s : ∀ z ∈ ((extChartAt (𝓡∂ 1) x).target ∩
          (extChartAt (𝓡∂ 1) x).symm ⁻¹' (e_ρ.symm ⁻¹' (extChartAt (𝓡∂ 1) y).source)),
          0 ≤ z 0 ∧ z 0 < ε ∧ ((extChartAt (𝓡∂ 1) x).symm z).1.val 0 = z 0 := by
        intro z hz
        have h1 : z ∈ range (𝓡∂ 1) := ((extChartAt_target (𝓡∂ 1) x) ▸ hz.1).2
        obtain ⟨u, rfl⟩ := h1
        have hz0 : 0 ≤ ((𝓡∂ 1) u) 0 := u.2
        have hmem_t : (𝓡∂ 1).symm ((𝓡∂ 1) u) ∈ (chartAt (EuclideanHalfSpace 1) x).target :=
          ((extChartAt_target (𝓡∂ 1) x) ▸ hz.1).1
        have hsym1 : ((extChartAt (𝓡∂ 1) x).symm ((𝓡∂ 1) u)).1 = (𝓡∂ 1).symm ((𝓡∂ 1) u) := by
          have hst : ((chartAt (EuclideanHalfSpace 1) x.1).subtypeRestr ⟨x⟩).symm ((𝓡∂ 1).symm ((𝓡∂ 1) u)) =
              (extChartAt (𝓡∂ 1) x).symm ((𝓡∂ 1) u) := by
            simp [extChartAt, Opens.chartAt_eq]
          rw [← hst]
          have hval := OpenPartialHomeomorph.subtypeRestr_symm_apply (e := chartAt (EuclideanHalfSpace 1) x.1)
            (U := Tε) ⟨x⟩ (y := (𝓡∂ 1).symm ((𝓡∂ 1) u)) (by simpa [Opens.chartAt_eq] using hmem_t)
          simpa [Function.comp_apply, chartAt_self_eq] using hval
        have hval0 : ((extChartAt (𝓡∂ 1) x).symm ((𝓡∂ 1) u)).1.val 0 = ((𝓡∂ 1) u) 0 := by
          rw [hsym1, (𝓡∂ 1).left_inv u]
          rfl
        exact ⟨hz0, hval0 ▸ ((extChartAt (𝓡∂ 1) x).symm ((𝓡∂ 1) u)).2, hval0⟩
      have hfun : EqOn (extChartAt (𝓡∂ 1) y ∘ e_ρ.symm ∘ (extChartAt (𝓡∂ 1) x).symm)
          (fun z : EuclideanSpace ℝ (Fin 1) => toE1_clm (z 0 / (ε - z 0)))
          ((extChartAt (𝓡∂ 1) x).target ∩
            (extChartAt (𝓡∂ 1) x).symm ⁻¹' (e_ρ.symm ⁻¹' (extChartAt (𝓡∂ 1) y).source)) := by
        intro z hz
        have hval0 := (hsub_s z hz).2.2
        ext i; fin_cases i
        change ((extChartAt (𝓡∂ 1) x).symm z).1.val 0 / (ε - ((extChartAt (𝓡∂ 1) x).symm z).1.val 0) =
          z 0 / (ε - z 0)
        rw [hval0]
      refine (htoE1_cd.comp_contDiffOn ?_).congr hfun
      exact hproj0_cd.contDiffOn.div (contDiffOn_const.sub hproj0_cd.contDiffOn)
        (fun z hz => ne_of_gt (sub_pos.mpr (hsub_s z hz).2.1))
  let ρ : EuclideanHalfSpace 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Tε :=
    { toEquiv := e_ρ
      contMDiff_toFun := hρ_cd
      contMDiff_invFun := hρ_inv_cd }
  let fW : M × EuclideanHalfSpace 1 → W := fun p =>
    (ψ ⟨(c₀ (p.1, (ρ p.2).1)).1, hN₀_sub ⟨mem_univ _, hTε_sub (ρ p.2).2⟩⟩).1
  have hfW_open : IsOpen (range fW) := by
    have h1 : IsOpen ((univ : Set M) ×ˢ (Tε : Set (EuclideanHalfSpace 1))) :=
      isOpen_univ.prod Tε.isOpen
    have h2 : IsOpen ((fun p => (c₀ p).1) '' ((univ : Set M) ×ˢ (Tε : Set (EuclideanHalfSpace 1)))) := by
      rw [show (fun p => (c₀ p).1) '' _ = Subtype.val '' (c₀.toHomeomorph '' ((univ : Set M) ×ˢ (Tε : Set (EuclideanHalfSpace 1)))) by
        rw [← image_comp]; rfl]
      exact U₀.isOpen.isOpenMap_subtype_val _ (c₀.toHomeomorph.isOpenMap _ h1)
    have h3 : IsOpen (Subtype.val ⁻¹' ((fun p => (c₀ p).1) '' ((univ : Set M) ×ˢ (Tε : Set (EuclideanHalfSpace 1)))) : Set V₀) :=
      h2.preimage continuous_subtype_val
    have h4 : IsOpen ((fun p : V₀ => (ψ p).1) ''
        (Subtype.val ⁻¹' ((fun p => (c₀ p).1) '' ((univ : Set M) ×ˢ (Tε : Set (EuclideanHalfSpace 1)))))) := by
      rw [show (fun p : V₀ => (ψ p).1) '' _ = Subtype.val '' (ψ.toHomeomorph '' _) by
        rw [← image_comp]; rfl]
      exact V.isOpen.isOpenMap_subtype_val _ (ψ.toHomeomorph.isOpenMap _ h3)
    convert h4 using 1
    ext w
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩
      exact ⟨⟨(c₀ (x, (ρ t).1)).1, hN₀_sub ⟨mem_univ _, hTε_sub (ρ t).2⟩⟩,
        ⟨(x, (ρ t).1), ⟨mem_univ _, (ρ t).2⟩, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨⟨x, s⟩, ⟨_, hs⟩, hp⟩, rfl⟩
      refine ⟨(x, ρ.symm ⟨s, hs⟩), ?_⟩
      change (ψ ⟨(c₀ (x, (ρ (ρ.symm ⟨s, hs⟩)).1)).1, _⟩).1 = (ψ p).1
      have hρs : (ρ (ρ.symm ⟨s, hs⟩)).1 = s := congrArg Subtype.val (ρ.apply_symm_apply ⟨s, hs⟩)
      have hc0eq : (c₀ (x, (ρ (ρ.symm ⟨s, hs⟩)).1)).1 = p.1 := by rw [hρs]; exact hp
      exact congrArg (fun q : V₀ => (ψ q).1) (Subtype.ext hc0eq)
  let U' : Opens W := ⟨range fW, hfW_open⟩
  have hfW_inj : Injective fW := by
    intro a b hab
    have h1 : (⟨(c₀ (a.1, (ρ a.2).1)).1, hN₀_sub ⟨mem_univ _, hTε_sub (ρ a.2).2⟩⟩ : V₀) =
        ⟨(c₀ (b.1, (ρ b.2).1)).1, hN₀_sub ⟨mem_univ _, hTε_sub (ρ b.2).2⟩⟩ :=
      ψ.injective (Subtype.ext hab)
    have h1v : (c₀ (a.1, (ρ a.2).1)).1 = (c₀ (b.1, (ρ b.2).1)).1 := congrArg (Subtype.val : V₀ → W₀) h1
    have h2 : c₀ (a.1, (ρ a.2).1) = c₀ (b.1, (ρ b.2).1) := Subtype.ext h1v
    have h3 : (a.1, (ρ a.2).1) = (b.1, (ρ b.2).1) := c₀.injective h2
    rcases Prod.mk.inj h3 with ⟨h3a, h3b⟩
    exact Prod.ext h3a (ρ.injective (Subtype.ext h3b))
  let e_c' : (M × EuclideanHalfSpace 1) ≃ U' := Equiv.ofBijective
    (fun p => ⟨fW p, ⟨p, rfl⟩⟩)
    ⟨fun a b hab => hfW_inj (congrArg (Subtype.val : U' → W) hab), fun ⟨w, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have hto_cd : ContMDiff ((𝓡 6).prod (𝓡∂ 1)) (𝓡∂ 7) ∞ e_c' := by
    rw [← ContMDiff.subtypeVal_comp_iff U']
    have hcomp : (Subtype.val ∘ e_c') =
        (Subtype.val : V → W) ∘ ψ ∘ (fun p : M × EuclideanHalfSpace 1 =>
          (⟨(c₀ (p.1, (ρ p.2).1)).1, hN₀_sub ⟨mem_univ _, hTε_sub (ρ p.2).2⟩⟩ : V₀)) := rfl
    rw [hcomp]
    refine contMDiff_subtype_val.comp (ψ.contMDiff.comp ?_)
    rw [← ContMDiff.subtypeVal_comp_iff V₀]
    change ContMDiff ((𝓡 6).prod (𝓡∂ 1)) (𝓡∂ 7) ∞
      ((Subtype.val : U₀ → W₀) ∘ c₀ ∘ (fun p : M × EuclideanHalfSpace 1 => (p.1, (Subtype.val ∘ ρ ∘ Prod.snd) p)))
    exact contMDiff_subtype_val.comp (c₀.contMDiff.comp
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp (ρ.contMDiff.comp contMDiff_snd))))
  have hinv_cd : ContMDiff (𝓡∂ 7) ((𝓡 6).prod (𝓡∂ 1)) ∞ e_c'.symm := by
    have hU'_sub_V : U' ≤ V := by
      rintro w ⟨p, rfl⟩
      exact (ψ _).2
    have hψ_at : ∀ p : M × EuclideanHalfSpace 1,
        ψ.symm (Opens.inclusion hU'_sub_V (e_c' p)) =
          ⟨(c₀ (p.1, (ρ p.2).1)).1, hN₀_sub ⟨mem_univ _, hTε_sub (ρ p.2).2⟩⟩ := by
      intro p
      have h := ψ.apply_symm_apply (Opens.inclusion hU'_sub_V (e_c' p))
      exact ψ.injective (h.trans (Subtype.ext rfl))
    have hψinv_sub : ∀ u : U', (ψ.symm (Opens.inclusion hU'_sub_V u)).1 ∈ (U₀ : Set W₀) := by
      intro u
      obtain ⟨p, rfl⟩ := e_c'.surjective u
      rw [hψ_at p]
      exact (c₀ (p.1, (ρ p.2).1)).2
    have hq_at : ∀ p : M × EuclideanHalfSpace 1,
        c₀.symm ⟨(ψ.symm (Opens.inclusion hU'_sub_V (e_c' p))).1, hψinv_sub (e_c' p)⟩ =
          (p.1, (ρ p.2).1) := by
      intro p
      have h := c₀.apply_symm_apply ⟨(ψ.symm (Opens.inclusion hU'_sub_V (e_c' p))).1, hψinv_sub (e_c' p)⟩
      exact c₀.injective (h.trans (Subtype.ext (congrArg (Subtype.val : V₀ → W₀) (hψ_at p))))
    have hTε_mem : ∀ u : U', (c₀.symm ⟨(ψ.symm (Opens.inclusion hU'_sub_V u)).1, hψinv_sub u⟩).2 ∈ Tε := by
      intro u
      obtain ⟨p, rfl⟩ := e_c'.surjective u
      rw [hq_at p]
      exact (ρ p.2).2
    have hinv_eq : (e_c'.symm : U' → M × EuclideanHalfSpace 1) = fun u =>
        let q := c₀.symm ⟨(ψ.symm (Opens.inclusion hU'_sub_V u)).1, hψinv_sub u⟩
        (q.1, ρ.symm ⟨q.2, hTε_mem u⟩) := by
      funext u
      obtain ⟨p, rfl⟩ := e_c'.surjective u
      rw [e_c'.symm_apply_apply]
      dsimp only
      have hq := hq_at p
      have hq1 : (c₀.symm ⟨(ψ.symm (Opens.inclusion hU'_sub_V (e_c' p))).1, hψinv_sub (e_c' p)⟩).1 = p.1 := by
        rw [hq]
      have h2 : (⟨(c₀.symm ⟨(ψ.symm (Opens.inclusion hU'_sub_V (e_c' p))).1, hψinv_sub (e_c' p)⟩).2,
          hTε_mem (e_c' p)⟩ : Tε) = ρ p.2 := Subtype.ext (congrArg Prod.snd hq)
      exact Prod.ext hq1.symm (by rw [h2, ρ.symm_apply_apply])
    rw [hinv_eq]
    have hq_cd : ContMDiff (𝓡∂ 7) ((𝓡 6).prod (𝓡∂ 1)) ∞
        (fun u : U' => c₀.symm ⟨(ψ.symm (Opens.inclusion hU'_sub_V u)).1, hψinv_sub u⟩) := by
      refine c₀.symm.contMDiff.comp ?_
      rw [← ContMDiff.subtypeVal_comp_iff U₀]
      change ContMDiff (𝓡∂ 7) (𝓡∂ 7) ∞ ((Subtype.val : V₀ → W₀) ∘ ψ.symm ∘ Opens.inclusion hU'_sub_V)
      exact contMDiff_subtype_val.comp (ψ.symm.contMDiff.comp (contMDiff_inclusion hU'_sub_V))
    refine (contMDiff_fst.comp hq_cd).prodMk (ρ.symm.contMDiff.comp ?_)
    rw [← ContMDiff.subtypeVal_comp_iff Tε]
    exact contMDiff_snd.comp hq_cd
  let c' : (M × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U' :=
    { toEquiv := e_c'
      contMDiff_toFun := hto_cd
      contMDiff_invFun := hinv_cd }
  refine ⟨U', c', ?_, ?_⟩
  · intro x
    have hρ0 : (ρ 0).1 = 0 := by
      ext i; fin_cases i
      change ε * ((0 : EuclideanHalfSpace 1).val 0) / (1 + (0 : EuclideanHalfSpace 1).val 0) = 0
      have h0 : (0 : EuclideanHalfSpace 1).val 0 = 0 := rfl
      rw [h0]; simp
    have hc0eq : (c₀ (x, (ρ 0).1)).1 = (c₀ (x, 0)).1 := by rw [hρ0]
    exact congrArg (fun q : V₀ => (ψ q).1) (Subtype.ext hc0eq)
  · rintro w ⟨p, rfl⟩
    exact ⟨⟨(c₀ (p.1, (ρ p.2).1)).1, hN₀_sub ⟨mem_univ _, hTε_sub (ρ p.2).2⟩⟩,
      (c₀ (p.1, (ρ p.2).1)).2, rfl⟩

/-- Modifying a continuous map inside a single open collar M x HS 1 -> U to realize a given
boundary homotopy strictly on M x {0}, leaving the map untouched outside U. -/
lemma single_collar_upgrade {M W K : Type} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace W] [T2Space W] [TopologicalSpace K]
    (U : Opens W) (e : (M × EuclideanHalfSpace 1) ≃ₜ U)
    (F' : C(W, K)) (f₀ : C(M, K))
    (hH : (F'.comp ⟨fun x => (e (x, 0)).1, by fun_prop⟩).Homotopic f₀) :
    ∃ F : C(W, K), (∀ x : M, F (e (x, 0)).1 = f₀ x) ∧
      (∀ w : W, w ∉ (U : Set W) → F w = F' w) := by
  classical
  obtain ⟨H⟩ := hH
  let toE1_clm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => r)
        map_add' := fun a b => by ext i; rfl
        map_smul' := fun c a => by ext i; rfl }
  let mkHS1 (r : ℝ) : EuclideanHalfSpace 1 :=
    ⟨toE1_clm (max r 0), by change 0 ≤ max r 0; exact le_max_right r 0⟩
  have mkHS1_cont : Continuous mkHS1 :=
    Continuous.subtype_mk (toE1_clm.continuous.comp (continuous_id.max continuous_const)) _
  have mkHS1_zero : mkHS1 0 = 0 := by
    ext i; fin_cases i; change max (0 : ℝ) 0 = 0; simp
  have mkHS1_of_hs : ∀ t : EuclideanHalfSpace 1, mkHS1 (t.val 0) = t := by
    intro t; ext i; fin_cases i
    change max (t.val 0) 0 = t.val 0
    exact max_eq_left t.property
  have isCompact_hs1_unit : IsCompact {t : EuclideanHalfSpace 1 | t.val 0 ≤ 1} := by
    have heq : {t : EuclideanHalfSpace 1 | t.val 0 ≤ 1} = mkHS1 '' Icc (0 : ℝ) 1 := by
      ext t
      constructor
      · intro ht; exact ⟨t.val 0, ⟨t.property, ht⟩, mkHS1_of_hs t⟩
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        change max r 0 ≤ 1
        rw [max_eq_left hr0]; exact hr1
    rw [heq]
    exact isCompact_Icc.image mkHS1_cont
  let g1 : M × EuclideanHalfSpace 1 → K :=
    fun p => H (projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * p.2.val 0), p.1)
  let g2 : M × EuclideanHalfSpace 1 → K :=
    fun p => F' (e (p.1, mkHS1 (min (2 * p.2.val 0 - 1) (p.2.val 0)))).1
  have hg1_cont : Continuous g1 := by
    have hcoord : Continuous (fun p : M × EuclideanHalfSpace 1 => p.2.val 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous (fun p : M × EuclideanHalfSpace 1 =>
        projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * p.2.val 0)) :=
      continuous_projIcc.comp (continuous_const.sub (continuous_const.mul hcoord))
    exact H.continuous.comp (ht.prodMk continuous_fst)
  have hg2_cont : Continuous g2 := by
    have hcoord : Continuous (fun p : M × EuclideanHalfSpace 1 => p.2.val 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have hmin : Continuous (fun p : M × EuclideanHalfSpace 1 =>
        min (2 * p.2.val 0 - 1) (p.2.val 0)) :=
      ((continuous_const.mul hcoord).sub continuous_const).min hcoord
    exact F'.continuous.comp
      (continuous_subtype_val.comp
        (e.continuous.comp (continuous_fst.prodMk (mkHS1_cont.comp hmin))))
  let g : M × EuclideanHalfSpace 1 → K :=
    fun p => if p.2.val 0 ≤ 1 / 2 then g1 p else g2 p
  have hg_cont : Continuous g := by
    have hcoord : Continuous (fun p : M × EuclideanHalfSpace 1 => p.2.val 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    refine Continuous.if_le hg1_cont hg2_cont hcoord continuous_const ?_
    intro p hp
    have h1 : 1 - 2 * p.2.val 0 = 0 := by linarith
    have h2 : min (2 * p.2.val 0 - 1) (p.2.val 0) = 0 := by
      rw [min_eq_left (by linarith)]; linarith
    simp only [g1, g2, h1, h2, mkHS1_zero]
    have hproj : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
    rw [hproj]
    exact H.map_zero_left p.1
  let S : Set (M × EuclideanHalfSpace 1) := univ ×ˢ {t : EuclideanHalfSpace 1 | t.val 0 ≤ 1}
  have hS_comp : IsCompact S := isCompact_univ.prod isCompact_hs1_unit
  let Kset : Set W := (fun p => (e p).1) '' S
  have hK_closed : IsClosed Kset :=
    (hS_comp.image (continuous_subtype_val.comp e.continuous)).isClosed
  let Ffun : W → K := fun w => if hw : w ∈ (U : Set W) then g (e.symm ⟨w, hw⟩) else F' w
  have hF_eq_outside : ∀ w ∈ Ksetᶜ, Ffun w = F' w := by
    intro w hwK
    by_cases hwU : w ∈ (U : Set W)
    · have hF_w : Ffun w = g (e.symm ⟨w, hwU⟩) := dif_pos hwU
      rw [hF_w]
      set p := e.symm ⟨w, hwU⟩ with hp_def
      have hp_not_S : p ∉ S := by
        intro hpS; apply hwK; refine ⟨p, hpS, ?_⟩
        exact congrArg (Subtype.val : U → W) (e.apply_symm_apply ⟨w, hwU⟩)
      have hgt : 1 < p.2.val 0 := by
        by_contra hle
        exact hp_not_S ⟨mem_univ _, not_lt.mp hle⟩
      have hnotle : ¬ p.2.val 0 ≤ 1 / 2 := by linarith
      have hmin : min (2 * p.2.val 0 - 1) (p.2.val 0) = p.2.val 0 :=
        min_eq_right (by linarith)
      change (if p.2.val 0 ≤ 1 / 2 then g1 p else g2 p) = F' w
      rw [if_neg hnotle]
      change F' (e (p.1, mkHS1 (min (2 * p.2.val 0 - 1) (p.2.val 0)))).1 = F' w
      rw [hmin, mkHS1_of_hs]
      exact congrArg F' (congrArg (Subtype.val : U → W) (e.apply_symm_apply ⟨w, hwU⟩))
    · exact dif_neg hwU
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hwU : w ∈ (U : Set W)
    · have hcontOn : ContinuousOn Ffun (U : Set W) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous (fun u : U => g (e.symm u)) := hg_cont.comp e.symm.continuous
        have heq : (U : Set W).domRestrict Ffun = fun u : U => g (e.symm u) := by
          funext u
          change Ffun u.1 = g (e.symm u)
          exact dif_pos u.2
        rw [heq]
        exact hcomp
      exact hcontOn.continuousAt (U.isOpen.mem_nhds hwU)
    · have hwK : w ∈ Ksetᶜ := by
        intro hmem; rcases hmem with ⟨p, _, rfl⟩; exact hwU (e p).2
      have hcontOn : ContinuousOn Ffun Ksetᶜ :=
        F'.continuous.continuousOn.congr hF_eq_outside
      exact hcontOn.continuousAt (hK_closed.isOpen_compl.mem_nhds hwK)
  refine ⟨⟨Ffun, hF_cont⟩, ?_, ?_⟩
  · intro x
    have hmem : (e (x, 0)).1 ∈ (U : Set W) := (e (x, 0)).2
    change Ffun (e (x, 0)).1 = f₀ x
    rw [show Ffun (e (x, 0)).1 = g (e.symm ⟨(e (x, 0)).1, hmem⟩) from dif_pos hmem]
    have hsym : e.symm ⟨(e (x, 0)).1, hmem⟩ = (x, 0) := by
      have : (⟨(e (x, 0)).1, hmem⟩ : U) = e (x, 0) := by ext; rfl
      rw [this, e.symm_apply_apply]
    rw [hsym]
    have h0 : ((0 : EuclideanHalfSpace 1).val 0) = 0 := rfl
    have hle : ((0 : EuclideanHalfSpace 1).val 0) ≤ 1 / 2 := by rw [h0]; norm_num
    change (if ((0 : EuclideanHalfSpace 1).val 0) ≤ 1 / 2 then g1 (x, 0) else g2 (x, 0)) = f₀ x
    rw [if_pos hle]
    simp only [g1, h0]
    have h1 : (1 : ℝ) - 2 * 0 = 1 := by norm_num
    rw [h1]
    have hproj : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by ext; simp
    rw [hproj]
    exact H.map_one_left x
  · intro w hwU
    exact dif_neg hwU

/-- Upgrading a continuous map F' : W -> K that matches f0 and f1 up to homotopy on two disjoint
open collars to a continuous map F : W -> K matching f0 and f1 strictly on both boundary
components. -/
lemma collar_homotopy_upgrade {M N W K : Type}
    [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace K]
    (U₀ U₁ : Opens W) (hdisj : Disjoint (U₀ : Set W) (U₁ : Set W))
    (e₀ : (M × EuclideanHalfSpace 1) ≃ₜ U₀)
    (e₁ : (N × EuclideanHalfSpace 1) ≃ₜ U₁)
    (F' : C(W, K)) (f₀ : C(M, K)) (f₁ : C(N, K))
    (h₀ : (F'.comp ⟨fun x => (e₀ (x, 0)).1, by fun_prop⟩).Homotopic f₀)
    (h₁ : (F'.comp ⟨fun y => (e₁ (y, 0)).1, by fun_prop⟩).Homotopic f₁) :
    ∃ F : C(W, K), (∀ x : M, F (e₀ (x, 0)).1 = f₀ x) ∧ (∀ y : N, F (e₁ (y, 0)).1 = f₁ y) := by
  obtain ⟨F₁, hF₁_M, hF₁_out⟩ := single_collar_upgrade U₀ e₀ F' f₀ h₀
  have hF₁_eq_N : F₁.comp ⟨fun y => (e₁ (y, 0)).1, by fun_prop⟩ =
      F'.comp ⟨fun y => (e₁ (y, 0)).1, by fun_prop⟩ := by
    ext y
    exact hF₁_out (e₁ (y, 0)).1 (disjoint_right.mp hdisj (e₁ (y, 0)).2)
  have h₁' : (F₁.comp ⟨fun y => (e₁ (y, 0)).1, by fun_prop⟩).Homotopic f₁ := by
    rw [hF₁_eq_N]; exact h₁
  obtain ⟨F, hF_N, hF_out⟩ := single_collar_upgrade U₁ e₁ F₁ f₁ h₁'
  refine ⟨F, ?_, hF_N⟩
  intro x
  rw [hF_out (e₀ (x, 0)).1 (disjoint_left.mp hdisj (e₀ (x, 0)).2)]
  exact hF₁_M x

theorem main : H1 → H2 → H3 → OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ h K _ _ f hM hN hK3
  dsimp only [H1, H2, H3] at h1 h2 h3
  have hM6 := exists_g2_collar_of_su3 M hM
  have hN6 := exists_g2_collar_of_su3 N hN
  obtain ⟨W₀, tW₀, cW₀, U₀, U₁, c₀, c₁, F₀, mW₀, kW₀, hW₀, sW₀, hG2₀, hdisj₀, hbd₀, hhom₀M, hhom₀N⟩ :=
    h1 M N h K f ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hM6⟩
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hN6⟩ hK3
  have hneW₀ : Nonempty W₀ := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    exact ⟨(c₀ (x₀, 0)).1⟩
  obtain ⟨W, tW, cW, mW, kW, hW, sW, scW, V₀, V, ψ, F', hG2, hV₀_bd, hV_bd, hψ_bd, hF'_eq⟩ :=
    h2 K W₀ F₀ hG2₀
  have hsubM : range (fun x => (c₀ (x, 0)).1) ⊆ (V₀ : Set W₀) :=
    (subset_union_left.trans hbd₀.subset).trans hV₀_bd
  have hsubN : range (fun y => (c₁ (y, 0)).1) ⊆ (V₀ : Set W₀) :=
    (subset_union_right.trans hbd₀.subset).trans hV₀_bd
  obtain ⟨U₀', c₀', hc₀_bd, hU₀'_sub⟩ := shrink_and_transport_collar U₀ c₀ V₀ V ψ hsubM
  obtain ⟨U₁', c₁', hc₁_bd, hU₁'_sub⟩ := shrink_and_transport_collar U₁ c₁ V₀ V ψ hsubN
  have hdisj : Disjoint (U₀' : Set W) (U₁' : Set W) := by
    rw [disjoint_left]
    intro w hw0 hw1
    obtain ⟨p0, hp0U, hp0eq⟩ := hU₀'_sub w hw0
    obtain ⟨p1, hp1U, hp1eq⟩ := hU₁'_sub w hw1
    have hp_eq : p0 = p1 := ψ.injective (Subtype.ext (hp0eq.trans hp1eq.symm))
    subst hp_eq
    exact disjoint_left.mp hdisj₀ hp0U hp1U
  have hbd : (range fun x => (c₀' (x, 0)).1) ∪ (range fun y => (c₁' (y, 0)).1) =
      (𝓡∂ 7).boundary W := by
    ext w
    constructor
    · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · dsimp only; rw [hc₀_bd x, hψ_bd, ← hbd₀]; exact Or.inl ⟨x, rfl⟩
      · dsimp only; rw [hc₁_bd y, hψ_bd, ← hbd₀]; exact Or.inr ⟨y, rfl⟩
    · intro hw
      have hwV : w ∈ (V : Set W) := hV_bd hw
      let p0 : V₀ := ψ.symm ⟨w, hwV⟩
      have hp0_eq : (ψ p0).1 = w := congrArg (Subtype.val : V → W) (ψ.apply_symm_apply ⟨w, hwV⟩)
      have hp0_bd : p0.1 ∈ (𝓡∂ 7).boundary W₀ :=
        (hψ_bd p0).mp (hp0_eq.symm ▸ hw)
      rw [← hbd₀] at hp0_bd
      rcases hp0_bd with ⟨x, hx⟩ | ⟨y, hy⟩
      · left; refine ⟨x, ?_⟩
        dsimp only; rw [hc₀_bd x, ← hp0_eq]
        exact congrArg (fun q : V₀ => (ψ q).1) (Subtype.ext hx)
      · right; refine ⟨y, ?_⟩
        dsimp only; rw [hc₁_bd y, ← hp0_eq]
        exact congrArg (fun q : V₀ => (ψ q).1) (Subtype.ext hy)
  have hF'M_eq : F'.comp ⟨fun x => (c₀' (x, 0)).1, by fun_prop⟩ =
      F₀.comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩ := by
    ext x; change F' (c₀' (x, 0)).1 = F₀ (c₀ (x, 0)).1; rw [hc₀_bd x, hF'_eq]
  have hF'N_eq : F'.comp ⟨fun y => (c₁' (y, 0)).1, by fun_prop⟩ =
      F₀.comp ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩ := by
    ext y; change F' (c₁' (y, 0)).1 = F₀ (c₁ (y, 0)).1; rw [hc₁_bd y, hF'_eq]
  have hhomM : (F'.comp ⟨fun x => (c₀' (x, 0)).1, by fun_prop⟩).Homotopic f := by
    rw [hF'M_eq]; exact hhom₀M
  have hhomN : (F'.comp ⟨fun y => (c₁' (y, 0)).1, by fun_prop⟩).Homotopic
      (f.comp ⟨h.symm, h.symm.continuous⟩) := by
    rw [hF'N_eq]; exact hhom₀N
  obtain ⟨F, hFM, hFN⟩ :=
    collar_homotopy_upgrade U₀' U₁' hdisj c₀'.toHomeomorph c₁'.toHomeomorph
      F' f (f.comp ⟨h.symm, h.symm.continuous⟩) hhomM hhomN
  have hSph := h3 W hG2
  exact ⟨W, tW, cW, mW, kW, hW, sW, scW, U₀', U₁', c₀', c₁', F, hdisj, hbd, hFM, hFN, hSph⟩

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1
