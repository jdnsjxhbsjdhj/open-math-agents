import OMAStatements.S_mo_372593
import Mathlib

/-!
Reduction of `mo-372593` into three modular hypotheses:
1. `H1`: Every positive `(1, 1)`-form on `ℂᵐ⁺¹` has strictly positive top exterior power on the
   standard oriented real basis.
2. `H2`: Stokes obstruction on closed complex manifolds (no smooth `(2m+1)`-form has exterior
   derivative strictly positive on the standard oriented basis in every chart).
3. `H3`: Existence of a nonempty compact complex `(m+1)`-manifold in `Type 0` admitting a smooth
   Riemannian metric of strictly negative sectional curvature whose every closed smooth 2-form
   has exact top exterior power.

The universe lift from `Type 0` to arbitrary universe `u` is proved directly inside `main`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_372593_R1

open OMA.S_mo_372593
open scoped ContDiff Manifold

noncomputable section

private def liftChart.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (e : OpenPartialHomeomorph M.carrier (ComplexCoordinates n)) :
    OpenPartialHomeomorph (ULift.{u} M.carrier) (ComplexCoordinates n) where
  toFun x := e x.down
  invFun z := ULift.up (e.symm z)
  source := ULift.down ⁻¹' e.source
  target := e.target
  map_source' _ hx := e.map_source' hx
  map_target' _ hz := e.map_target' hz
  left_inv' _ hx := by ext; exact e.left_inv' hx
  right_inv' _ hz := e.right_inv' hz
  open_source := e.open_source.preimage continuous_uliftDown
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn_toFun.comp continuous_uliftDown.continuousOn (fun _ hx => hx)
  continuousOn_invFun := continuous_uliftUp.continuousOn.comp e.continuousOn_invFun (fun _ _ => Set.mem_univ _)

private def unliftChart.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (e : OpenPartialHomeomorph (ULift.{u} M.carrier) (ComplexCoordinates n)) :
    OpenPartialHomeomorph M.carrier (ComplexCoordinates n) where
  toFun x := e (ULift.up x)
  invFun z := (e.symm z).down
  source := ULift.up ⁻¹' e.source
  target := e.target
  map_source' _ hx := e.map_source' hx
  map_target' _ hz := e.map_target' hz
  left_inv' _ hx := by simpa using congrArg ULift.down (e.left_inv' hx)
  right_inv' _ hz := by simpa using e.right_inv' hz
  open_source := e.open_source.preimage continuous_uliftUp
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn_toFun.comp continuous_uliftUp.continuousOn (fun _ hx => hx)
  continuousOn_invFun := continuous_uliftDown.continuousOn.comp e.continuousOn_invFun (fun _ _ => Set.mem_univ _)

private lemma unliftChart_liftChart.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (e : OpenPartialHomeomorph M.carrier (ComplexCoordinates n)) :
    unliftChart.{u} (liftChart.{u} e) = e := by
  ext x <;> rfl

private lemma liftChart_symm_trans.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (a₁ a₂ : OpenPartialHomeomorph M.carrier (ComplexCoordinates n)) :
    (liftChart.{u} a₁).symm.trans (liftChart.{u} a₂) = a₁.symm.trans a₂ := by
  ext z <;> rfl

private abbrev liftChartedSpace.{u} {n : ℕ} (M : ClosedComplexManifold.{0} n) :
    ChartedSpace (ComplexCoordinates n) (ULift.{u} M.carrier) where
  atlas := liftChart.{u} '' atlas (ComplexCoordinates n) M.carrier
  chartAt x := liftChart.{u} (chartAt (ComplexCoordinates n) x.down)
  mem_chart_source x := mem_chart_source (ComplexCoordinates n) x.down
  chart_mem_atlas x := ⟨chartAt (ComplexCoordinates n) x.down, chart_mem_atlas _ x.down, rfl⟩

private lemma liftIsManifold.{u} {n : ℕ} (M : ClosedComplexManifold.{0} n) :
    @IsManifold ℂ _ (ComplexCoordinates n) _ _ (ComplexCoordinates n) _
      𝓘(ℂ, ComplexCoordinates n) ω (ULift.{u} M.carrier) inferInstance (liftChartedSpace.{u} M) := by
  let _ : ChartedSpace (ComplexCoordinates n) (ULift.{u} M.carrier) := liftChartedSpace.{u} M
  have _ : HasGroupoid (ULift.{u} M.carrier) (contDiffGroupoid ω 𝓘(ℂ, ComplexCoordinates n)) :=
    ⟨fun {e₁ e₂} he₁ he₂ => by
      rcases he₁ with ⟨a₁, ha₁, rfl⟩
      rcases he₂ with ⟨a₂, ha₂, rfl⟩
      rw [liftChart_symm_trans.{u}]
      exact M.analytic.compatible ha₁ ha₂⟩
  exact ⟨⟩

private abbrev liftManifold.{u} {n : ℕ} (M : ClosedComplexManifold.{0} n) :
    ClosedComplexManifold.{u} n where
  carrier := ULift.{u} M.carrier
  topology := inferInstance
  charted := liftChartedSpace.{u} M
  analytic := liftIsManifold.{u} M
  compact := (Homeomorph.ulift.{u, 0}).symm.compactSpace
  hausdorff := inferInstance
  secondCountable := (Homeomorph.ulift.{u, 0}).secondCountableTopology

private def chartDown.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (e : ComplexChart (liftManifold.{u} M)) : ComplexChart M :=
  ⟨unliftChart.{u} e.val, by
    rcases e.property with ⟨a, ha, h⟩
    rw [← h, unliftChart_liftChart.{u}]
    exact ha⟩

private def chartUp.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (e : ComplexChart M) : ComplexChart (liftManifold.{u} M) :=
  ⟨liftChart.{u} e.val, ⟨e.val, e.property, rfl⟩⟩

private def liftRealMetric.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (g : RealMetric M) : RealMetric (liftManifold.{u} M) where
  inner e := g.inner (chartDown.{u} e)
  smooth e := g.smooth (chartDown.{u} e)
  symmetric e z hz := g.symmetric (chartDown.{u} e) z hz
  positive e z hz := g.positive (chartDown.{u} e) z hz
  compatible e e' z hz hz' := by
    have h := g.compatible (chartDown.{u} e) (chartDown.{u} e') z hz
    have hmem : (chartDown.{u} e).val.symm z ∈ (chartDown.{u} e').val.source := by
      show ULift.up ((e.val.symm z).down) ∈ e'.val.source
      exact hz'
    exact h hmem

private lemma liftNegativeSectional.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    {g : RealMetric M} (hg : NegativeSectional g) :
    NegativeSectional (liftRealMetric.{u} g) := by
  intro e x hx u v huv
  exact hg (chartDown.{u} e) x hx u v huv

private def unliftKahlerForm.{u} {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (K : KahlerForm (liftManifold.{u} M)) : KahlerForm M where
  form e := K.form (chartUp.{u} e)
  smooth e := K.smooth (chartUp.{u} e)
  compatible e e' z hz hz' := K.compatible (chartUp.{u} e) (chartUp.{u} e') z hz hz'
  closed e z hz := K.closed (chartUp.{u} e) z hz
  type_one_one e z hz := K.type_one_one (chartUp.{u} e) z hz
  positive e z hz := K.positive (chartUp.{u} e) z hz

/-- Every positive `(1, 1)`-form on `ℂᵐ⁺¹` has strictly positive top exterior power on the
standard oriented real basis. -/
def H1 : Prop :=
  ∀ (m : ℕ) (Ω : ComplexCoordinates (m + 1) [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ v w, Ω ![Complex.I • v, Complex.I • w] = Ω ![v, w]) →
    (∀ v, v ≠ 0 → 0 < Ω ![v, Complex.I • v]) →
    let b : Fin (2 * m + 2) → ComplexCoordinates (m + 1) :=
      fun i => if i.val % 2 = 0 then basisVector (.inl ⟨i.val / 2, by omega⟩)
               else basisVector (.inr ⟨i.val / 2, by omega⟩)
    0 < ∑ σ : Equiv.Perm (Fin (2 * m + 2)), (Equiv.Perm.sign σ : ℝ) *
      ∏ k : Fin (m + 1), Ω ![b (σ ⟨2 * k.val, by omega⟩), b (σ ⟨2 * k.val + 1, by omega⟩)]

/-- Stokes obstruction: a nonempty compact complex manifold admits no smooth `(2m+1)`-form
whose exterior derivative is strictly positive on the oriented basis in every chart. -/
def H2 : Prop :=
  ∀ (m : ℕ) (M : ClosedComplexManifold.{0} (m + 1)), Nonempty M.carrier →
    ∀ η : ComplexChart M → ComplexCoordinates (m + 1) →
        ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ,
      (∀ e, ContDiffOn ℝ ∞ (η e) e.val.target) →
      (∀ (e e' : ComplexChart M) (z : ComplexCoordinates (m + 1)),
        z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
        let f := fun w : ComplexCoordinates (m + 1) => e'.val (e.val.symm w)
        (η e' (f z)).compContinuousLinearMap (fderiv ℝ f z) = η e z) →
      let b : Fin (2 * m + 2) → ComplexCoordinates (m + 1) :=
        fun i => if i.val % 2 = 0 then basisVector (.inl ⟨i.val / 2, by omega⟩)
                 else basisVector (.inr ⟨i.val / 2, by omega⟩)
      ¬ ∀ (e : ComplexChart M) (z : ComplexCoordinates (m + 1)),
          z ∈ e.val.target → 0 < extDerivWithin (η e) e.val.target z b

/-- Existence of a nonempty compact complex `(m+1)`-manifold in `Type 0` admitting a smooth
Riemannian metric of strictly negative sectional curvature whose every closed smooth 2-form
has exact top exterior power. -/
def H3 : Prop :=
  ∃ (m : ℕ) (M : ClosedComplexManifold.{0} (m + 1)),
    Nonempty M.carrier ∧
    (∃ g : RealMetric M, NegativeSectional g) ∧
    ∀ (Ω : ComplexChart M → ComplexCoordinates (m + 1) →
        ComplexCoordinates (m + 1) [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ e, ContDiffOn ℝ ∞ (Ω e) e.val.target) →
      (∀ (e e' : ComplexChart M) (z : ComplexCoordinates (m + 1)),
        z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
        let f := fun w : ComplexCoordinates (m + 1) => e'.val (e.val.symm w)
        (Ω e' (f z)).compContinuousLinearMap (fderiv ℝ f z) = Ω e z) →
      (∀ e z, z ∈ e.val.target → extDerivWithin (Ω e) e.val.target z = 0) →
      ∃ η : ComplexChart M → ComplexCoordinates (m + 1) →
          ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ,
        (∀ e, ContDiffOn ℝ ∞ (η e) e.val.target) ∧
        (∀ (e e' : ComplexChart M) (z : ComplexCoordinates (m + 1)),
          z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
          let f := fun w : ComplexCoordinates (m + 1) => e'.val (e.val.symm w)
          (η e' (f z)).compContinuousLinearMap (fderiv ℝ f z) = η e z) ∧
        ∀ e z, z ∈ e.val.target → ∀ v : Fin (2 * m + 2) → ComplexCoordinates (m + 1),
          extDerivWithin (η e) e.val.target z v =
            ∑ σ : Equiv.Perm (Fin (2 * m + 2)), (Equiv.Perm.sign σ : ℝ) *
              ∏ k : Fin (m + 1),
                Ω e z ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_372593.main := by
  intro h1 h2 h3
  rcases h3 with ⟨m, M₀, hne, ⟨g₀, hg₀⟩, hexact⟩
  have hnoK₀ : ¬ Nonempty (KahlerForm M₀) := by
    rintro ⟨K⟩
    rcases hexact K.form K.smooth K.compatible K.closed with ⟨η, hηs, hηc, hηd⟩
    refine h2 m M₀ hne η hηs hηc (fun e z hz => ?_)
    rw [hηd e z hz]
    exact h1 m (K.form e z) (K.type_one_one e z hz) (K.positive e z hz)
  refine ⟨m + 1, liftManifold M₀, ⟨liftRealMetric g₀, liftNegativeSectional hg₀⟩, ?_⟩
  rintro ⟨K⟩
  exact hnoK₀ ⟨unliftKahlerForm K⟩

end

end OMA.R_mo_372593_R1
