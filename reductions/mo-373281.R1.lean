import OMAStatements.S_mo_373281
import Mathlib

-- Credit: @bigdegenenergy
/-!
# Universe descent and dimension reduction for MathOverflow 373281

We reduce the exotic Calabi-Yau diffeomorphism problem (`OMA.S_mo_373281.main`) from arbitrary
universes and arbitrary dimensions `{n m : ℕ}` to `Type 0` and four clean, independent components:

* Proved directly in this file:
  1. Universe descent: every `ClosedComplexManifold.{u} n` is covered by finitely many charts
     into `ℂⁿ`, hence `Small.{0}`, and transports via `Shrink.{0}` to a diffeomorphic
     `ClosedComplexManifold.{0} n` preserving `IsCalabiYau`.
  2. Dimension `0`: any simply connected `ClosedComplexManifold 0` is a singleton, forcing any
     homeomorphic `ClosedComplexManifold m` to also have `m = 0` and be diffeomorphic to it.
  3. Dimension `2`: no `ClosedComplexManifold 2` satisfies `IsCalabiYau` (a nowhere-vanishing
     holomorphic 2-form contradicts vanishing `h^{2,0}`).
* Remaining hypotheses (all in `Type 0`):
  * `H1`: Brouwer invariance of dimension for nonempty open subsets of `ℂⁿ` and `ℂᵐ`.
  * `H2`: No simply connected compact complex 1-manifold is Calabi-Yau.
  * `H3`: The Calabi-Yau diffeomorphism problem in complex dimension `3` (real dimension `6`).
  * `H4`: The Calabi-Yau diffeomorphism problem in complex dimension `n ≥ 4` (real dimension `≥ 8`).
-/

namespace OMA.R_mo_373281_R1

open scoped ContDiff Manifold
open OMA.S_mo_373281

universe u v

/-- Brouwer invariance of dimension for nonempty open subsets of `ℂⁿ` and `ℂᵐ`. -/
def H1 : Prop :=
  ∀ {n m : ℕ} (U : Set (ComplexCoordinates n)) (V : Set (ComplexCoordinates m)),
    IsOpen U → U.Nonempty → IsOpen V → Nonempty (U ≃ₜ V) → n = m

/-- No compact complex 1-manifold satisfies `IsCalabiYau`. -/
def H2 : Prop :=
  ∀ (X : ClosedComplexManifold.{0} 1), ¬ IsCalabiYau X

/-- Homeomorphic Calabi-Yau 3-folds (real dimension 6) are real diffeomorphic. -/
def H3 : Prop :=
  ∀ (X Y : ClosedComplexManifold.{0} 3),
    IsCalabiYau X → IsCalabiYau Y → Nonempty (X.carrier ≃ₜ Y.carrier) →
      Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 3), 𝓘(ℝ, ComplexCoordinates 3)⟯ Y.carrier)

/-- Homeomorphic Calabi-Yau n-folds for `n ≥ 4` are real diffeomorphic. -/
def H4 : Prop :=
  ∀ {n : ℕ}, 4 ≤ n → ∀ (X Y : ClosedComplexManifold.{0} n),
    IsCalabiYau X → IsCalabiYau Y → Nonempty (X.carrier ≃ₜ Y.carrier) →
      Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates n), 𝓘(ℝ, ComplexCoordinates n)⟯ Y.carrier)

lemma realManifold {n : ℕ} (M : ClosedComplexManifold.{u} n) :
    IsManifold 𝓘(ℝ, ComplexCoordinates n) ∞ M.carrier := by
  have : HasGroupoid M.carrier (contDiffGroupoid ∞ 𝓘(ℝ, ComplexCoordinates n)) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    have hc := M.analytic.compatible he₁ he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc ⊢
    dsimp only at hc ⊢
    refine ⟨?_, ?_⟩
    · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using
        (hc.1.restrict_scalars ℝ).of_le le_top
    · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using
        (hc.2.restrict_scalars ℝ).of_le le_top
  exact ⟨⟩

lemma small_carrier {n : ℕ} (M : ClosedComplexManifold.{u} n) :
    Small.{0} M.carrier := by
  have hcov : (Set.univ : Set M.carrier) ⊆ ⋃ x : M.carrier, (chartAt (ComplexCoordinates n) x).source := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, mem_chart_source (ComplexCoordinates n) y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M.carrier => (chartAt (ComplexCoordinates n) x).source)
    (fun x => (chartAt (ComplexCoordinates n) x).open_source) hcov
  have hex : ∀ y : M.carrier, ∃ x : {x // x ∈ s}, y ∈ (chartAt (ComplexCoordinates n) x.1).source := by
    intro y
    have hy := hs (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact ⟨⟨x, hx⟩, hyx⟩
  let f : M.carrier → {x // x ∈ s} × ComplexCoordinates n :=
    fun y => ((hex y).choose, chartAt (ComplexCoordinates n) (hex y).choose.1 y)
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have h1 : (hex y₁).choose = (hex y₂).choose := congrArg Prod.fst h
    have h2 : chartAt (ComplexCoordinates n) (hex y₁).choose.1 y₁ =
        chartAt (ComplexCoordinates n) (hex y₂).choose.1 y₂ := congrArg Prod.snd h
    rw [← h1] at h2
    exact (chartAt (ComplexCoordinates n) (hex y₁).choose.1).injOn
      (hex y₁).choose_spec (h1 ▸ (hex y₂).choose_spec) h2
  exact small_of_injective hf

lemma pullChart_target {n : ℕ} {M₀ : Type} {M : Type u}
    [TopologicalSpace M₀] [TopologicalSpace M]
    (φ : M₀ ≃ₜ M) (e : OpenPartialHomeomorph M (ComplexCoordinates n)) :
    (φ.toOpenPartialHomeomorph.trans e).target = e.target := by
  simp

lemma pullChart_source {n : ℕ} {M₀ : Type} {M : Type u}
    [TopologicalSpace M₀] [TopologicalSpace M]
    (φ : M₀ ≃ₜ M) (e : OpenPartialHomeomorph M (ComplexCoordinates n)) :
    (φ.toOpenPartialHomeomorph.trans e).source = φ ⁻¹' e.source := by
  simp

lemma pullChart_apply {n : ℕ} {M₀ : Type} {M : Type u}
    [TopologicalSpace M₀] [TopologicalSpace M]
    (φ : M₀ ≃ₜ M) (e : OpenPartialHomeomorph M (ComplexCoordinates n)) (x : M₀) :
    (φ.toOpenPartialHomeomorph.trans e) x = e (φ x) := rfl

lemma pullChart_symm_apply {n : ℕ} {M₀ : Type} {M : Type u}
    [TopologicalSpace M₀] [TopologicalSpace M]
    (φ : M₀ ≃ₜ M) (e : OpenPartialHomeomorph M (ComplexCoordinates n)) (z : ComplexCoordinates n) :
    (φ.toOpenPartialHomeomorph.trans e).symm z = φ.symm (e.symm z) := rfl

lemma pullChart_symm_trans {n : ℕ} {M₀ : Type} {M : Type u}
    [TopologicalSpace M₀] [TopologicalSpace M]
    (φ : M₀ ≃ₜ M) (e e' : OpenPartialHomeomorph M (ComplexCoordinates n)) :
    (φ.toOpenPartialHomeomorph.trans e).symm.trans (φ.toOpenPartialHomeomorph.trans e') = e.symm.trans e' := by
  ext z <;> simp

lemma transport_small {n : ℕ} (M : ClosedComplexManifold.{u} n) (hCY : IsCalabiYau M) :
    ∃ (M₀ : ClosedComplexManifold.{0} n),
      IsCalabiYau M₀ ∧
      Nonempty (M.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates n), 𝓘(ℝ, ComplexCoordinates n)⟯ M₀.carrier) := by
  haveI : Small.{0} M.carrier := small_carrier M
  let eqv : Shrink.{0} M.carrier ≃ M.carrier := (equivShrink.{0} M.carrier).symm
  let t₀ : TopologicalSpace (Shrink.{0} M.carrier) := TopologicalSpace.induced eqv M.topology
  letI : TopologicalSpace (Shrink.{0} M.carrier) := t₀
  let φ : Shrink.{0} M.carrier ≃ₜ M.carrier := eqv.toHomeomorphOfIsInducing ⟨rfl⟩
  let ch₀ : ChartedSpace (ComplexCoordinates n) (Shrink.{0} M.carrier) :=
    { atlas := { e₀ | ∃ e ∈ atlas (ComplexCoordinates n) M.carrier, e₀ = φ.toOpenPartialHomeomorph.trans e }
      chartAt := fun x => φ.toOpenPartialHomeomorph.trans (chartAt (ComplexCoordinates n) (φ x))
      mem_chart_source := fun x => by
        rw [pullChart_source]
        exact mem_chart_source (ComplexCoordinates n) (φ x)
      chart_mem_atlas := fun x => ⟨chartAt (ComplexCoordinates n) (φ x),
        chart_mem_atlas (ComplexCoordinates n) (φ x), rfl⟩ }
  letI : ChartedSpace (ComplexCoordinates n) (Shrink.{0} M.carrier) := ch₀
  have hGrp₀ : HasGroupoid (Shrink.{0} M.carrier)
      (contDiffGroupoid ω 𝓘(ℂ, ComplexCoordinates n)) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    obtain ⟨f₁, hf₁, rfl⟩ := he₁
    obtain ⟨f₂, hf₂, rfl⟩ := he₂
    rw [pullChart_symm_trans]
    exact M.analytic.compatible hf₁ hf₂
  have hAna₀ : IsManifold 𝓘(ℂ, ComplexCoordinates n) ω (Shrink.{0} M.carrier) := ⟨⟩
  have hComp₀ : CompactSpace (Shrink.{0} M.carrier) := φ.symm.compactSpace
  have hT2₀ : T2Space (Shrink.{0} M.carrier) := φ.isEmbedding.t2Space
  have hSC₀ : SecondCountableTopology (Shrink.{0} M.carrier) := φ.isEmbedding.secondCountableTopology
  let M₀ : ClosedComplexManifold.{0} n :=
    { carrier := Shrink.{0} M.carrier
      topology := t₀
      charted := ch₀
      analytic := hAna₀
      compact := hComp₀
      hausdorff := hT2₀
      secondCountable := hSC₀ }
  have hCY₀ : IsCalabiYau M₀ := by
    obtain ⟨hSC, ⟨kform⟩, ⟨vol, hvol⟩, h20⟩ := hCY
    have : SimplyConnectedSpace M.carrier := hSC
    refine ⟨φ.toHomotopyEquiv.simplyConnectedSpace, ?_, ?_, ?_⟩
    · refine ⟨{
        form := fun e₀ z =>
          kform.form ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ z
        smooth := fun e₀ => by
          have htgt : e₀.val.target = e₀.2.choose.target :=
            (congrArg (fun f => f.target) e₀.2.choose_spec.2).trans (pullChart_target φ e₀.2.choose)
          rw [htgt]
          exact kform.smooth ⟨e₀.2.choose, e₀.2.choose_spec.1⟩
        compatible := fun e₀ e₀' z hz hz' => by
          have heq : e₀.val = φ.toOpenPartialHomeomorph.trans e₀.2.choose := e₀.2.choose_spec.2
          have heq' : e₀'.val = φ.toOpenPartialHomeomorph.trans e₀'.2.choose := e₀'.2.choose_spec.2
          have hz1 : z ∈ e₀.2.choose.target := by rwa [heq, pullChart_target] at hz
          have hz2 : e₀.2.choose.symm z ∈ e₀'.2.choose.source := by
            rw [heq, heq', pullChart_symm_apply, pullChart_source] at hz'
            simpa using hz'
          have htr_pt : ∀ w, e₀'.val (e₀.val.symm w) = e₀'.2.choose (e₀.2.choose.symm w) := by
            intro w
            conv_lhs => rw [heq, heq']
            simp
          have htr : (fun w => e₀'.val (e₀.val.symm w)) =
              (fun w => e₀'.2.choose (e₀.2.choose.symm w)) := funext htr_pt
          dsimp only
          rw [htr_pt z, htr]
          exact kform.compatible ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ ⟨e₀'.2.choose, e₀'.2.choose_spec.1⟩ z hz1 hz2
        closed := fun e₀ z hz => by
          have htgt : e₀.val.target = e₀.2.choose.target :=
            (congrArg (fun f => f.target) e₀.2.choose_spec.2).trans (pullChart_target φ e₀.2.choose)
          rw [htgt] at hz ⊢
          exact kform.closed ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ z hz
        type_one_one := fun e₀ z hz v w => by
          have htgt : e₀.val.target = e₀.2.choose.target :=
            (congrArg (fun f => f.target) e₀.2.choose_spec.2).trans (pullChart_target φ e₀.2.choose)
          rw [htgt] at hz
          exact kform.type_one_one ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ z hz v w
        positive := fun e₀ z hz v hv => by
          have htgt : e₀.val.target = e₀.2.choose.target :=
            (congrArg (fun f => f.target) e₀.2.choose_spec.2).trans (pullChart_target φ e₀.2.choose)
          rw [htgt] at hz
          exact kform.positive ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ z hz v hv }⟩
    · refine ⟨{
        form := fun e₀ z => vol.form ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ z
        holomorphic := fun e₀ => by
          have htgt : e₀.val.target = e₀.2.choose.target :=
            (congrArg (fun f => f.target) e₀.2.choose_spec.2).trans (pullChart_target φ e₀.2.choose)
          rw [htgt]
          exact vol.holomorphic ⟨e₀.2.choose, e₀.2.choose_spec.1⟩
        zero_outside_target := fun e₀ z hz => by
          have htgt : e₀.val.target = e₀.2.choose.target :=
            (congrArg (fun f => f.target) e₀.2.choose_spec.2).trans (pullChart_target φ e₀.2.choose)
          rw [htgt] at hz
          exact vol.zero_outside_target ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ z hz
        compatible := fun e₀ e₀' z hz hz' => by
          have heq : e₀.val = φ.toOpenPartialHomeomorph.trans e₀.2.choose := e₀.2.choose_spec.2
          have heq' : e₀'.val = φ.toOpenPartialHomeomorph.trans e₀'.2.choose := e₀'.2.choose_spec.2
          have hz1 : z ∈ e₀.2.choose.target := by rwa [heq, pullChart_target] at hz
          have hz2 : e₀.2.choose.symm z ∈ e₀'.2.choose.source := by
            rw [heq, heq', pullChart_symm_apply, pullChart_source] at hz'
            simpa using hz'
          have htr_pt : ∀ w, e₀'.val (e₀.val.symm w) = e₀'.2.choose (e₀.2.choose.symm w) := by
            intro w
            conv_lhs => rw [heq, heq']
            simp
          have htr : (fun w => e₀'.val (e₀.val.symm w)) =
              (fun w => e₀'.2.choose (e₀.2.choose.symm w)) := funext htr_pt
          dsimp only
          rw [htr_pt z, htr]
          exact vol.compatible ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ ⟨e₀'.2.choose, e₀'.2.choose_spec.1⟩ z hz1 hz2 },
        fun e₀ z hz => by
          have htgt : e₀.val.target = e₀.2.choose.target :=
            (congrArg (fun f => f.target) e₀.2.choose_spec.2).trans (pullChart_target φ e₀.2.choose)
          rw [htgt] at hz
          exact hvol ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ z hz⟩
    · intro η e₀ z hz
      let ηM : HolomorphicForm M 2 :=
        { form := fun e w => η.form ⟨φ.toOpenPartialHomeomorph.trans e.val, ⟨e.val, e.2, rfl⟩⟩ w
          holomorphic := fun e => by
            have h := η.holomorphic ⟨φ.toOpenPartialHomeomorph.trans e.val, ⟨e.val, e.2, rfl⟩⟩
            rwa [pullChart_target] at h
          zero_outside_target := fun e w hw => by
            apply η.zero_outside_target ⟨φ.toOpenPartialHomeomorph.trans e.val, ⟨e.val, e.2, rfl⟩⟩ w
            rwa [pullChart_target]
          compatible := fun e e' w hw hw' => by
            have h := η.compatible ⟨φ.toOpenPartialHomeomorph.trans e.val, ⟨e.val, e.2, rfl⟩⟩
              ⟨φ.toOpenPartialHomeomorph.trans e'.val, ⟨e'.val, e'.2, rfl⟩⟩ w
              (by rwa [pullChart_target])
              (by rw [pullChart_symm_apply, pullChart_source]; simpa using hw')
            dsimp only at h ⊢
            simp only [pullChart_apply, pullChart_symm_apply, Homeomorph.apply_symm_apply] at h
            exact h }
      have heq : e₀.val = φ.toOpenPartialHomeomorph.trans e₀.2.choose := e₀.2.choose_spec.2
      have hsub : e₀ = ⟨φ.toOpenPartialHomeomorph.trans e₀.2.choose, ⟨e₀.2.choose, e₀.2.choose_spec.1, rfl⟩⟩ :=
        Subtype.ext heq
      rw [hsub]
      exact h20 ηM ⟨e₀.2.choose, e₀.2.choose_spec.1⟩ z (by rwa [heq, pullChart_target] at hz)
  have : IsManifold 𝓘(ℝ, ComplexCoordinates n) ∞ M.carrier := realManifold M
  have : IsManifold 𝓘(ℝ, ComplexCoordinates n) ∞ M₀.carrier := realManifold M₀
  have hchart : ∀ y : M₀.carrier,
      chartAt (ComplexCoordinates n) y =
        φ.toOpenPartialHomeomorph.trans (chartAt (ComplexCoordinates n) (φ y)) := fun _ => rfl
  have hDiff : M.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates n), 𝓘(ℝ, ComplexCoordinates n)⟯ M₀.carrier :=
    { toEquiv := φ.symm.toEquiv
      contMDiff_toFun := by
        rw [contMDiff_iff]
        refine ⟨φ.symm.continuous, fun x y => ?_⟩
        have hcomp := (realManifold M).compatible
          (chart_mem_atlas (ComplexCoordinates n) x)
          (chart_mem_atlas (ComplexCoordinates n) (φ y))
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hcomp
        dsimp only at hcomp
        have hfun : (extChartAt 𝓘(ℝ, ComplexCoordinates n) y ∘ φ.symm ∘
            (extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm) =
            ((chartAt (ComplexCoordinates n) x).symm.trans (chartAt (ComplexCoordinates n) (φ y))) := by
          funext z
          simp [extChartAt, hchart]
        have hset : ((extChartAt 𝓘(ℝ, ComplexCoordinates n) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm ⁻¹'
              (φ.symm ⁻¹' (extChartAt 𝓘(ℝ, ComplexCoordinates n) y).source)) =
            ((chartAt (ComplexCoordinates n) x).symm.trans (chartAt (ComplexCoordinates n) (φ y))).source := by
          ext z
          simp [extChartAt, hchart]
        change ContDiffOn ℝ ∞
          (extChartAt 𝓘(ℝ, ComplexCoordinates n) y ∘ φ.symm ∘
            (extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm)
          ((extChartAt 𝓘(ℝ, ComplexCoordinates n) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm ⁻¹'
              (φ.symm ⁻¹' (extChartAt 𝓘(ℝ, ComplexCoordinates n) y).source))
        rw [hfun, hset]
        simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hcomp.1
      contMDiff_invFun := by
        rw [contMDiff_iff]
        refine ⟨φ.continuous, fun x y => ?_⟩
        have hcomp := (realManifold M).compatible
          (chart_mem_atlas (ComplexCoordinates n) (φ x))
          (chart_mem_atlas (ComplexCoordinates n) y)
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hcomp
        dsimp only at hcomp
        have hfun : (extChartAt 𝓘(ℝ, ComplexCoordinates n) y ∘ φ ∘
            (extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm) =
            ((chartAt (ComplexCoordinates n) (φ x)).symm.trans (chartAt (ComplexCoordinates n) y)) := by
          funext z
          simp [extChartAt, hchart]
        have hset : ((extChartAt 𝓘(ℝ, ComplexCoordinates n) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm ⁻¹'
              (φ ⁻¹' (extChartAt 𝓘(ℝ, ComplexCoordinates n) y).source)) =
            ((chartAt (ComplexCoordinates n) (φ x)).symm.trans (chartAt (ComplexCoordinates n) y)).source := by
          ext z
          simp [extChartAt, hchart]
        change ContDiffOn ℝ ∞
          (extChartAt 𝓘(ℝ, ComplexCoordinates n) y ∘ φ ∘
            (extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm)
          ((extChartAt 𝓘(ℝ, ComplexCoordinates n) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm ⁻¹'
              (φ ⁻¹' (extChartAt 𝓘(ℝ, ComplexCoordinates n) y).source))
        rw [hfun, hset]
        simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hcomp.1 }
  exact ⟨M₀, hCY₀, ⟨hDiff⟩⟩

lemma subsingleton_of_dim_zero (M : ClosedComplexManifold.{0} 0) (hSC : SimplyConnectedSpace M.carrier) :
    Subsingleton M.carrier := by
  have : SimplyConnectedSpace M.carrier := hSC
  have : ConnectedSpace M.carrier := inferInstance
  have : DiscreteTopology M.carrier := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsub : (chartAt (ComplexCoordinates 0) x).source = {x} := by
      ext y
      constructor
      · intro hy
        have h1 : chartAt (ComplexCoordinates 0) x y = chartAt (ComplexCoordinates 0) x x :=
          Subsingleton.elim _ _
        exact (chartAt (ComplexCoordinates 0) x).injOn hy (mem_chart_source _ x) h1
      · intro hy
        rw [Set.mem_singleton_iff.mp hy]
        exact mem_chart_source _ x
    rw [← hsub]
    exact (chartAt (ComplexCoordinates 0) x).open_source
  constructor
  intro x y
  by_contra hxy
  have hcl : IsClopen ({x} : Set M.carrier) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.mp hcl with h | h
  · exact Set.singleton_ne_empty x h
  · have : y ∈ ({x} : Set M.carrier) := by rw [h]; trivial
    exact hxy (Set.mem_singleton_iff.mp this).symm

lemma dim_zero_of_subsingleton {m : ℕ} (M : ClosedComplexManifold.{0} m)
    [Nonempty M.carrier] [Subsingleton M.carrier] : m = 0 := by
  by_contra hm
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  let e := chartAt (ComplexCoordinates m) y
  have hy : e y ∈ e.target := e.map_source (mem_chart_source _ y)
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp e.open_target (e y) hy
  let i0 : Fin m := ⟨0, hmpos⟩
  let w : ComplexCoordinates m := e y + (r / 2 : ℂ) • Pi.single i0 (1 : ℂ)
  have hw_dist : dist w (e y) < r := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖(r / 2 : ℂ) • Pi.single i0 (1 : ℂ)‖ = r / 2 := by
      rw [norm_smul, Pi.norm_single, norm_one, mul_one]
      have : (r / 2 : ℂ) = ((r / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hw_mem : w ∈ e.target := hrsub hw_dist
  have hne : w ≠ e y := by
    intro heq
    have := congrFun heq i0
    simp only [w, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_eq_left] at this
    have : (r / 2 : ℝ) = 0 := by exact_mod_cast this
    linarith
  have h1 : e.symm w = e.symm (e y) := Subsingleton.elim _ _
  have h2 : w = e y := by
    calc w = e (e.symm w) := (e.right_inv hw_mem).symm
      _ = e (e.symm (e y)) := congrArg e h1
      _ = e y := e.right_inv hy
  exact hne h2

lemma diffeomorph_dim_zero (X Y : ClosedComplexManifold.{0} 0)
    (hX : IsCalabiYau X) (hY : IsCalabiYau Y) :
    Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 0), 𝓘(ℝ, ComplexCoordinates 0)⟯ Y.carrier) := by
  have : SimplyConnectedSpace X.carrier := hX.1
  have : SimplyConnectedSpace Y.carrier := hY.1
  have : Subsingleton X.carrier := subsingleton_of_dim_zero X hX.1
  have : Subsingleton Y.carrier := subsingleton_of_dim_zero Y hY.1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X.carrier)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y.carrier)
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 0) ∞ X.carrier := realManifold X
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 0) ∞ Y.carrier := realManifold Y
  let eqv : X.carrier ≃ Y.carrier :=
    { toFun := fun _ => y₀
      invFun := fun _ => x₀
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  refine ⟨{
    toEquiv := eqv
    contMDiff_toFun := by
      rw [contMDiff_iff]
      refine ⟨continuous_const, fun x y => ?_⟩
      have hconst : (extChartAt 𝓘(ℝ, ComplexCoordinates 0) y ∘ eqv ∘
          (extChartAt 𝓘(ℝ, ComplexCoordinates 0) x).symm) = fun _ => Fin.elim0 := by
        funext z
        exact Subsingleton.elim _ _
      rw [hconst]
      exact contDiffOn_const
    contMDiff_invFun := by
      rw [contMDiff_iff]
      refine ⟨continuous_const, fun x y => ?_⟩
      have hconst : (extChartAt 𝓘(ℝ, ComplexCoordinates 0) y ∘ eqv.symm ∘
          (extChartAt 𝓘(ℝ, ComplexCoordinates 0) x).symm) = fun _ => Fin.elim0 := by
        funext z
        exact Subsingleton.elim _ _
      rw [hconst]
      exact contDiffOn_const }⟩

lemma not_calabiYau_dim_two (M : ClosedComplexManifold.{0} 2) : ¬ IsCalabiYau M := by
  rintro ⟨hSC, _, ⟨vol, hvol⟩, h20⟩
  have : SimplyConnectedSpace M.carrier := hSC
  obtain ⟨x⟩ := (inferInstance : Nonempty M.carrier)
  let e : ComplexChart M := ⟨chartAt (ComplexCoordinates 2) x, chart_mem_atlas _ x⟩
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ x)
  exact hvol e (e.val x) hz (h20 vol e (e.val x) hz)

lemma dim_eq_of_homeomorph (h1 : H1) {n m : ℕ}
    (X : ClosedComplexManifold.{0} n) (Y : ClosedComplexManifold.{0} m)
    (hXne : Nonempty X.carrier) (h : X.carrier ≃ₜ Y.carrier) : n = m := by
  obtain ⟨x⟩ := hXne
  let eX := chartAt (ComplexCoordinates n) x
  let eY := chartAt (ComplexCoordinates m) (h x)
  let W : Set X.carrier := eX.source ∩ h ⁻¹' eY.source
  have hWopen : IsOpen W := eX.open_source.inter (eY.open_source.preimage h.continuous)
  have hxW : x ∈ W := ⟨mem_chart_source _ x, mem_chart_source _ (h x)⟩
  let eX' := eX.restrOpen W hWopen
  let eY' := eY.restrOpen (h '' W) (h.isOpenMap W hWopen)
  have hUopen : IsOpen eX'.target := eX'.open_target
  have hVopen : IsOpen eY'.target := eY'.open_target
  have hUne : eX'.target.Nonempty := ⟨eX' x, eX'.map_source ⟨mem_chart_source _ x, hxW⟩⟩
  let φ : eX'.target ≃ₜ eY'.target :=
    { toFun := fun z => ⟨eY' (h (eX'.symm z.1)), by
        have hmem : eX'.symm z.1 ∈ eX'.source := eX'.map_target z.2
        have hWmem : eX'.symm z.1 ∈ W := hmem.2
        exact eY'.map_source ⟨hWmem.2, ⟨eX'.symm z.1, hWmem, rfl⟩⟩⟩
      invFun := fun w => ⟨eX' (h.symm (eY'.symm w.1)), by
        have hmem : eY'.symm w.1 ∈ eY'.source := eY'.map_target w.2
        obtain ⟨x', hx'W, hx'eq⟩ := hmem.2
        have hWmem : h.symm (eY'.symm w.1) ∈ W := by
          rw [← hx'eq, h.symm_apply_apply]
          exact hx'W
        exact eX'.map_source ⟨hWmem.1, hWmem⟩⟩
      left_inv := fun z => by
        ext
        have hmem : eX'.symm z.1 ∈ eX'.source := eX'.map_target z.2
        have hWmem : eX'.symm z.1 ∈ W := hmem.2
        have hYmem : h (eX'.symm z.1) ∈ eY'.source := ⟨hWmem.2, ⟨eX'.symm z.1, hWmem, rfl⟩⟩
        simp only [eY'.left_inv hYmem, h.symm_apply_apply, eX'.right_inv z.2]
      right_inv := fun w => by
        ext
        have hmem : eY'.symm w.1 ∈ eY'.source := eY'.map_target w.2
        obtain ⟨x', hx'W, hx'eq⟩ := hmem.2
        have hWmem : h.symm (eY'.symm w.1) ∈ W := by
          rw [← hx'eq, h.symm_apply_apply]
          exact hx'W
        have hXmem : h.symm (eY'.symm w.1) ∈ eX'.source := ⟨hWmem.1, hWmem⟩
        simp only [eX'.left_inv hXmem, h.apply_symm_apply, eY'.right_inv w.2]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1c : ContinuousOn (fun z => eY' (h (eX'.symm z))) eX'.target :=
          eY'.continuousOn.comp (h.continuous.continuousOn.comp eX'.continuousOn_symm
            (fun z hz => Set.mem_univ _))
            (fun z hz => by
              have hWmem : eX'.symm z ∈ W := (eX'.map_target hz).2
              exact ⟨hWmem.2, ⟨eX'.symm z, hWmem, rfl⟩⟩)
        exact h1c.comp_continuous continuous_subtype_val (fun z => z.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h2c : ContinuousOn (fun w => eX' (h.symm (eY'.symm w))) eY'.target :=
          eX'.continuousOn.comp (h.symm.continuous.continuousOn.comp eY'.continuousOn_symm
            (fun w hw => Set.mem_univ _))
            (fun w hw => by
              have hmem : eY'.symm w ∈ eY'.source := eY'.map_target hw
              obtain ⟨x', hx'W, hx'eq⟩ := hmem.2
              have hWmem : h.symm (eY'.symm w) ∈ W := by
                rw [← hx'eq, h.symm_apply_apply]
                exact hx'W
              exact ⟨hWmem.1, hWmem⟩)
        exact h2c.comp_continuous continuous_subtype_val (fun w => w.2) }
  exact h1 eX'.target eY'.target hUopen hUne hVopen ⟨φ⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_373281.main := by
  intro h1 h2 h3 h4 n m X Y hX hY ⟨hHomeo⟩
  obtain ⟨X₀, hX₀, ⟨dX⟩⟩ := transport_small X hX
  obtain ⟨Y₀, hY₀, ⟨dY⟩⟩ := transport_small Y hY
  let hHomeo₀ : X₀.carrier ≃ₜ Y₀.carrier :=
    (dX.symm.toHomeomorph.trans hHomeo).trans dY.toHomeomorph
  have hDiff₀ :
      Nonempty (X₀.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates n), 𝓘(ℝ, ComplexCoordinates m)⟯ Y₀.carrier) := by
    have : SimplyConnectedSpace X₀.carrier := hX₀.1
    have : SimplyConnectedSpace Y₀.carrier := hY₀.1
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton X₀.carrier := subsingleton_of_dim_zero X₀ hX₀.1
      have : Subsingleton Y₀.carrier := hHomeo₀.symm.injective.subsingleton
      have hm0 : m = 0 := dim_zero_of_subsingleton Y₀
      subst hm0
      exact diffeomorph_dim_zero X₀ Y₀ hX₀ hY₀
    · have hnm : n = m := dim_eq_of_homeomorph h1 X₀ Y₀ inferInstance hHomeo₀
      subst hnm
      by_cases hn1 : n = 1
      · subst hn1
        exact False.elim (h2 X₀ hX₀)
      · by_cases hn2 : n = 2
        · subst hn2
          exact False.elim (not_calabiYau_dim_two X₀ hX₀)
        · by_cases hn3 : n = 3
          · subst hn3
            exact h3 X₀ Y₀ hX₀ hY₀ ⟨hHomeo₀⟩
          · exact h4 (by omega) X₀ Y₀ hX₀ hY₀ ⟨hHomeo₀⟩
  obtain ⟨d₀⟩ := hDiff₀
  exact ⟨(dX.trans d₀).trans dY.symm⟩

end OMA.R_mo_373281_R1
