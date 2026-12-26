import OMAReductions.R_mo_373281_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
# Complex-to-real transport, canonical trivialization, and h-cobordism reduction for `mo-373281.R1.H3`

We reduce the Calabi-Yau 3-fold diffeomorphism problem (`OMA.R_mo_373281_R1.H3`) to three
independent, mathematically standard theorems in complex analysis and differential topology:

* Proved directly in this file:
  1. Complex-to-real model transport: an explicit real linear equivalence between `ℂ³` and
     `EuclideanSpace ℝ (Fin 6)` equips any simply connected `ClosedComplexManifold.{0} 3`
     with a diffeomorphic closed simply connected smooth `𝓡 6`-manifold structure.
  2. Canonical bundle trivialization: evaluating a nowhere-vanishing holomorphic 3-form on the
     standard basis of `ℂ³` produces nowhere-vanishing holomorphic chart functions satisfying
     the complex Jacobian determinant cocycle identity
     `coeff e' (T z) * det (fderiv ℂ T z) = coeff e z`.
* Remaining hypotheses:
  * `H1`: Local holomorphic volume-form rectification from a canonical trivialization to a
    real-diffeomorphic `SL(3, ℂ)`-atlas (transition differentials of complex determinant `1`).
  * `H2`: Zhubr spin-bordism injectivity and Kreck modified surgery in dimension 6/7:
    homeomorphic simply connected `SL(3, ℂ)`-manifolds (transported to `𝓡 6`) admit a
    compact simply connected smooth 7-dimensional h-cobordism.
  * `H3`: Smale smooth h-cobordism theorem in real dimension 6: two closed simply connected
    smooth 6-manifolds connected by a smooth simply connected h-cobordism are diffeomorphic.
-/

namespace OMA.R_mo_373281_R1_H3_R1

open scoped ContDiff Manifold
open TopologicalSpace ContinuousMap
open OMA.S_mo_373281
open OMA.R_mo_373281_R1 (realManifold)

/-- `H1`: Local holomorphic volume-form rectification to an `SL(3, ℂ)`-atlas. -/
def H1 : Prop :=
  ∀ (X : ClosedComplexManifold.{0} 3),
    (∃ coeff : ComplexChart X → ComplexCoordinates 3 → ℂ,
      (∀ e, AnalyticOnNhd ℂ (coeff e) e.val.target) ∧
      (∀ e z, z ∈ e.val.target → coeff e z ≠ 0) ∧
      (∀ (e e' : ComplexChart X) (z : ComplexCoordinates 3),
        z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
        let T := fun w : ComplexCoordinates 3 => e'.val (e.val.symm w)
        coeff e' (T z) * (fderiv ℂ T z).toLinearMap.det = coeff e z)) →
    ∃ (X' : ClosedComplexManifold.{0} 3),
      (∀ (e e' : ComplexChart X') (z : ComplexCoordinates 3),
        z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
        let T := fun w : ComplexCoordinates 3 => e'.val (e.val.symm w)
        (fderiv ℂ T z).toLinearMap.det = 1) ∧
      Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 3), 𝓘(ℝ, ComplexCoordinates 3)⟯ X'.carrier)

/-- `H2`: Zhubr spin-bordism injectivity and Kreck modified surgery in dimension 6/7:
homeomorphic simply connected `SL(3, ℂ)`-manifolds admit a smooth simply connected h-cobordism. -/
def H2 : Prop :=
  ∀ (X Y : ClosedComplexManifold.{0} 3)
    (M N : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) M]
    [IsManifold (𝓡 6) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [SimplyConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) N]
    [IsManifold (𝓡 6) ∞ N] [CompactSpace N] [T2Space N] [SecondCountableTopology N]
    [SimplyConnectedSpace N],
    Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 3), 𝓡 6⟯ M) →
    Nonempty (Y.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 3), 𝓡 6⟯ N) →
    (∀ (e e' : ComplexChart X) (z : ComplexCoordinates 3),
      z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
      (fderiv ℂ (fun w => e'.val (e.val.symm w)) z).toLinearMap.det = 1) →
    (∀ (e e' : ComplexChart Y) (z : ComplexCoordinates 3),
      z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
      (fderiv ℂ (fun w => e'.val (e.val.symm w)) z).toLinearMap.det = 1) →
    Nonempty (M ≃ₜ N) →
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 7) W)
      (_ : IsManifold (𝓡∂ 7) ∞ W) (_ : CompactSpace W) (_ : T2Space W)
      (_ : SecondCountableTopology W) (_ : SimplyConnectedSpace W)
      (U₀ U₁ : Opens W)
      (c₀ : (M × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₀)
      (c₁ : (N × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₁),
      Disjoint (U₀ : Set W) (U₁ : Set W) ∧
      Set.range (fun x => (c₀ (x, 0)).1) ∪ Set.range (fun y => (c₁ (y, 0)).1) =
        ModelWithCorners.boundary (I := 𝓡∂ 7) W ∧
      (∃ e₀ : M ≃ₕ W, ∀ x, e₀ x = (c₀ (x, 0)).1) ∧
      (∃ e₁ : N ≃ₕ W, ∀ y, e₁ y = (c₁ (y, 0)).1)

/-- `H3`: Smale smooth h-cobordism theorem in real dimension 6. -/
def H3 : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) M]
    [IsManifold (𝓡 6) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [SimplyConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) N]
    [IsManifold (𝓡 6) ∞ N] [CompactSpace N] [T2Space N] [SecondCountableTopology N]
    [SimplyConnectedSpace N],
    (∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 7) W)
      (_ : IsManifold (𝓡∂ 7) ∞ W) (_ : CompactSpace W) (_ : T2Space W)
      (_ : SecondCountableTopology W) (_ : SimplyConnectedSpace W)
      (U₀ U₁ : Opens W)
      (c₀ : (M × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₀)
      (c₁ : (N × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₁),
      Disjoint (U₀ : Set W) (U₁ : Set W) ∧
      Set.range (fun x => (c₀ (x, 0)).1) ∪ Set.range (fun y => (c₁ (y, 0)).1) =
        ModelWithCorners.boundary (I := 𝓡∂ 7) W ∧
      (∃ e₀ : M ≃ₕ W, ∀ x, e₀ x = (c₀ (x, 0)).1) ∧
      (∃ e₁ : N ≃ₕ W, ∀ y, e₁ y = (c₁ (y, 0)).1)) →
    Nonempty (M ≃ₘ⟮𝓡 6, 𝓡 6⟯ N)

lemma exists_realSixModel (X : ClosedComplexManifold.{0} 3)
    [SimplyConnectedSpace X.carrier] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 6)) M)
      (_ : IsManifold (𝓡 6) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : SimplyConnectedSpace M),
      Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 3), 𝓡 6⟯ M) := by
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 3) ∞ X.carrier := realManifold X
  let e36 : ComplexCoordinates 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z =>
          WithLp.toLp 2 fun i : Fin 6 =>
            if i.val % 2 = 0 then (z ⟨i.val / 2, by omega⟩).re
            else (z ⟨i.val / 2, by omega⟩).im
        invFun := fun x j =>
          ⟨x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩⟩
        map_add' := fun z w => by
          ext i
          by_cases h : i.val % 2 = 0 <;> simp [h]
        map_smul' := fun r z => by
          ext i
          by_cases h : i.val % 2 = 0 <;> simp [h]
        left_inv := fun z => by
          funext j
          apply Complex.ext
          · simp [Nat.mul_mod_right]
          · have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
            simp [hdiv]
        right_inv := fun x => by
          ext i
          by_cases h : i.val % 2 = 0
          · have h2 : 2 * (i.val / 2) = i.val := by omega
            simp [h, h2]
          · have h2 : 2 * (i.val / 2) + 1 = i.val := by omega
            simp [h, h2] }
  let φ : OpenPartialHomeomorph (ComplexCoordinates 3) (EuclideanSpace ℝ (Fin 6)) :=
    e36.toHomeomorph.toOpenPartialHomeomorph
  let ch : ChartedSpace (EuclideanSpace ℝ (Fin 6)) X.carrier :=
    { atlas := { e' | ∃ e ∈ atlas (ComplexCoordinates 3) X.carrier, e' = e.trans φ }
      chartAt := fun x => (chartAt (ComplexCoordinates 3) x).trans φ
      mem_chart_source := fun x => by
        simp [φ, mem_chart_source]
      chart_mem_atlas := fun x =>
        ⟨chartAt (ComplexCoordinates 3) x, chart_mem_atlas (ComplexCoordinates 3) x, rfl⟩ }
  let : ChartedSpace (EuclideanSpace ℝ (Fin 6)) X.carrier := ch
  have hGrp : HasGroupoid X.carrier (contDiffGroupoid ∞ (𝓡 6)) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    obtain ⟨f₁, hf₁, rfl⟩ := he₁
    obtain ⟨f₂, hf₂, rfl⟩ := he₂
    have hc := (realManifold X).compatible hf₁ hf₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc ⊢
    dsimp only at hc ⊢
    have hcd1 : ContDiffOn ℝ ∞ (f₁.symm.trans f₂) (f₁.symm.trans f₂).source := by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hc.1
    have hcd2 : ContDiffOn ℝ ∞ (f₂.symm.trans f₁) (f₂.symm.trans f₁).source := by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hc.2
    refine ⟨?_, ?_⟩
    · have hfun : ((f₁.trans φ).symm.trans (f₂.trans φ) :
          EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)) =
          (fun x => e36 ((f₁.symm.trans f₂) (e36.symm x))) := by
        funext x
        simp [φ]
      have hsrc : ((f₁.trans φ).symm.trans (f₂.trans φ)).source =
          e36.symm ⁻¹' (f₁.symm.trans f₂).source := by
        ext x
        simp [φ]
      rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
        Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id, hfun, hsrc]
      exact e36.contDiff.comp_contDiffOn
        (hcd1.comp e36.symm.contDiff.contDiffOn (fun x hx => hx))
    · have hfun : (((f₁.trans φ).symm.trans (f₂.trans φ)).symm :
          EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)) =
          (fun x => e36 ((f₂.symm.trans f₁) (e36.symm x))) := by
        funext x
        simp [φ]
      have htgt : ((f₁.trans φ).symm.trans (f₂.trans φ)).target =
          e36.symm ⁻¹' (f₂.symm.trans f₁).source := by
        ext x
        simp [φ]
      rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
        Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id, hfun, htgt]
      exact e36.contDiff.comp_contDiffOn
        (hcd2.comp e36.symm.contDiff.contDiffOn (fun x hx => hx))
  have hMan : IsManifold (𝓡 6) ∞ X.carrier := ⟨⟩
  have hchart : ∀ w : X.carrier,
      chartAt (EuclideanSpace ℝ (Fin 6)) w = (chartAt (ComplexCoordinates 3) w).trans φ :=
    fun _ => rfl
  refine ⟨X.carrier, X.topology, ch, hMan, X.compact, X.hausdorff, X.secondCountable,
    inferInstance, ⟨{
      toEquiv := Equiv.refl X.carrier
      contMDiff_toFun := by
        rw [contMDiff_iff]
        refine ⟨continuous_id, fun x y => ?_⟩
        have hc := (realManifold X).compatible
          (chart_mem_atlas (ComplexCoordinates 3) x)
          (chart_mem_atlas (ComplexCoordinates 3) y)
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
        dsimp only at hc
        have hcd : ContDiffOn ℝ ∞
            ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y))
            ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)).source := by
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hc.1
        have hfun : (extChartAt (𝓡 6) y ∘
            (Equiv.refl X.carrier) ∘ (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm) =
            (fun z => e36
              (((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)) z)) := by
          funext z
          simp [extChartAt, hchart, φ]
        have hset : ((extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm ⁻¹'
              ((Equiv.refl X.carrier) ⁻¹' (extChartAt (𝓡 6) y).source)) =
            ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)).source := by
          ext z
          simp [extChartAt, hchart, φ]
        change ContDiffOn ℝ ∞
          (extChartAt (𝓡 6) y ∘
            (Equiv.refl X.carrier) ∘ (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm)
          ((extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm ⁻¹'
              ((Equiv.refl X.carrier) ⁻¹' (extChartAt (𝓡 6) y).source))
        rw [hfun, hset]
        exact e36.contDiff.comp_contDiffOn hcd
      contMDiff_invFun := by
        rw [contMDiff_iff]
        refine ⟨continuous_id, fun x y => ?_⟩
        have hc := (realManifold X).compatible
          (chart_mem_atlas (ComplexCoordinates 3) x)
          (chart_mem_atlas (ComplexCoordinates 3) y)
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
        dsimp only at hc
        have hcd : ContDiffOn ℝ ∞
            ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y))
            ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)).source := by
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hc.1
        have hfun : (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y ∘
            (Equiv.refl X.carrier).symm ∘ (extChartAt (𝓡 6) x).symm) =
            (fun z =>
              ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y))
                (e36.symm z)) := by
          funext z
          simp [extChartAt, hchart, φ]
        have hset : ((extChartAt (𝓡 6) x).target ∩
            (extChartAt (𝓡 6) x).symm ⁻¹'
              ((Equiv.refl X.carrier).symm ⁻¹'
                (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y).source)) =
            e36.symm ⁻¹'
              ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)).source := by
          ext z
          simp [extChartAt, hchart, φ]
        change ContDiffOn ℝ ∞
          (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y ∘
            (Equiv.refl X.carrier).symm ∘ (extChartAt (𝓡 6) x).symm)
          ((extChartAt (𝓡 6) x).target ∩
            (extChartAt (𝓡 6) x).symm ⁻¹'
              ((Equiv.refl X.carrier).symm ⁻¹'
                (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y).source))
        rw [hfun, hset]
        exact hcd.comp e36.symm.contDiff.contDiffOn (fun z hz => hz) }⟩⟩

lemma exists_canonicalTrivialization (X : ClosedComplexManifold.{0} 3)
    (hX : IsCalabiYau X) :
    ∃ coeff : ComplexChart X → ComplexCoordinates 3 → ℂ,
      (∀ e, AnalyticOnNhd ℂ (coeff e) e.val.target) ∧
      (∀ e z, z ∈ e.val.target → coeff e z ≠ 0) ∧
      (∀ (e e' : ComplexChart X) (z : ComplexCoordinates 3),
        z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
        let T := fun w : ComplexCoordinates 3 => e'.val (e.val.symm w)
        coeff e' (T z) * (fderiv ℂ T z).toLinearMap.det = coeff e z) := by
  obtain ⟨_, _, ⟨vol, hvol⟩, _⟩ := hX
  let b : Module.Basis (Fin 3) ℂ (ComplexCoordinates 3) := Pi.basisFun ℂ (Fin 3)
  let evalCLM : (ComplexCoordinates 3 [⋀^Fin 3]→L[ℂ] ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun α => α b
        map_add' := fun α β => rfl
        map_smul' := fun c α => rfl }
      (∏ i : Fin 3, ‖b i‖)
      (fun α => by simpa [mul_comm] using α.le_opNorm b)
  refine ⟨fun e z => vol.form e z b, ?_, ?_, ?_⟩
  · intro e z hz
    exact (evalCLM.analyticAt (vol.form e z)).comp (vol.holomorphic e z hz)
  · intro e z hz hzero
    have h0 : (vol.form e z).toAlternatingMap = 0 :=
      (AlternatingMap.map_basis_eq_zero_iff b (vol.form e z).toAlternatingMap).mp hzero
    apply hvol e z hz
    ext v
    exact congrArg (fun f => f v) h0
  · intro e e' z hz hz'
    have hcomp := vol.compatible e e' z hz hz'
    dsimp only at hcomp ⊢
    have happ := congrArg (fun α => α b) hcomp
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at happ
    let α : ComplexCoordinates 3 [⋀^Fin 3]→ₗ[ℂ] ℂ :=
      (vol.form e' (e'.val (e.val.symm z))).toAlternatingMap
    let L : ComplexCoordinates 3 →ₗ[ℂ] ComplexCoordinates 3 :=
      (fderiv ℂ (fun w => e'.val (e.val.symm w)) z).toLinearMap
    have hdet : α (L ∘ b) = α b * L.det := by
      have heq := α.eq_smul_basis_det b
      have h1 := congrArg (fun f => f (L ∘ b)) heq
      have h2 : b.det (L ∘ b) = L.det := by
        rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
      simpa [h2, smul_eq_mul] using h1
    exact hdet.symm.trans happ

theorem main : H1 → H2 → H3 → OMA.R_mo_373281_R1.H3 := by
  intro h1 h2 h3 X Y hX hY ⟨hHomeo⟩
  dsimp only [H1, H2, H3] at h1 h2 h3
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 3) ∞ X.carrier := realManifold X
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 3) ∞ Y.carrier := realManifold Y
  obtain ⟨X', hSLX, ⟨dX⟩⟩ := h1 X (exists_canonicalTrivialization X hX)
  obtain ⟨Y', hSLY, ⟨dY⟩⟩ := h1 Y (exists_canonicalTrivialization Y hY)
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 3) ∞ X'.carrier := realManifold X'
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 3) ∞ Y'.carrier := realManifold Y'
  have : SimplyConnectedSpace X.carrier := hX.1
  have : SimplyConnectedSpace Y.carrier := hY.1
  have : SimplyConnectedSpace X'.carrier :=
    dX.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace Y'.carrier :=
    dY.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨M, _, _, _, _, _, _, _, ⟨eX⟩⟩ := exists_realSixModel X'
  obtain ⟨N, _, _, _, _, _, _, _, ⟨eY⟩⟩ := exists_realSixModel Y'
  let hHomeoMN : M ≃ₜ N :=
    (((eX.symm.toHomeomorph.trans dX.symm.toHomeomorph).trans hHomeo).trans
      dY.toHomeomorph).trans eY.toHomeomorph
  have hHCob := h2 X' Y' M N ⟨eX⟩ ⟨eY⟩ hSLX hSLY ⟨hHomeoMN⟩
  obtain ⟨dR⟩ := h3 M N hHCob
  exact ⟨(((dX.trans eX).trans dR).trans eY.symm).trans dY.symm⟩

end OMA.R_mo_373281_R1_H3_R1
