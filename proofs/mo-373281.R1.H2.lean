-- Credit: @bigdegenenergy
-- Credit: @longvvy
import OMAReductions.R_mo_373281_R1

namespace MO373281H2

open scoped ContDiff Manifold Topology
open OMA.S_mo_373281

noncomputable section

private def toCoord (w : ℂ) : ComplexCoordinates 1 := fun _ => w

private def fromCoord (z : ComplexCoordinates 1) : ℂ := z 0

private def e0 : ComplexCoordinates 1 := toCoord 1

private lemma toCoord_fromCoord (z : ComplexCoordinates 1) : toCoord (fromCoord z) = z := by
  ext i
  fin_cases i
  rfl

private lemma fromCoord_toCoord (w : ℂ) : fromCoord (toCoord w) = w := rfl

private lemma norm_toCoord (w : ℂ) : ‖toCoord w‖ = ‖w‖ := by
  simp [toCoord, Pi.norm_def]

private lemma dist_toCoord (w₁ w₂ : ℂ) : dist (toCoord w₁) (toCoord w₂) = dist w₁ w₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : toCoord w₁ - toCoord w₂ = toCoord (w₁ - w₂) := by
    ext i
    rfl
  rw [hsub, norm_toCoord]

private lemma dist_fromCoord (z₁ z₂ : ComplexCoordinates 1) :
    dist (fromCoord z₁) (fromCoord z₂) = dist z₁ z₂ := by
  rw [← dist_toCoord, toCoord_fromCoord, toCoord_fromCoord]

private def coordEquiv : ComplexCoordinates 1 ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

private lemma coordEquiv_apply (z : ComplexCoordinates 1) : coordEquiv z = fromCoord z := rfl

private lemma coordEquiv_symm_apply (w : ℂ) : coordEquiv.symm w = toCoord w := rfl

private def evalFormCLM : (ComplexCoordinates 1 [⋀^Fin 1]→L[ℂ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun α => α ![e0]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun α => by
      have h := α.le_opNorm ![e0]
      have he0 : ‖e0‖ = 1 := by simpa [e0] using norm_toCoord 1
      simpa [he0] using h)

private lemma alt_eq_zero_of_apply_e0 (α : ComplexCoordinates 1 [⋀^Fin 1]→L[ℂ] ℂ)
    (h0 : α ![e0] = 0) : α = 0 := by
  ext v
  have hv : v = Function.update ![e0] 0 (v 0 0 • e0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [e0, toCoord]
  rw [hv, α.map_update_smul]
  have hupd : Function.update (![e0] : Fin 1 → ComplexCoordinates 1) 0 e0 = ![e0] := by
    ext i
    fin_cases i
    simp
  rw [hupd, h0, smul_zero]
  rfl

section Manif

variable (X : ClosedComplexManifold.{0} 1)

private def formScalar (vol : HolomorphicForm X 1) (e : ComplexChart X) (w : ℂ) : ℂ :=
  vol.form e (toCoord w) ![e0]

private lemma formScalar_differentiableOn (vol : HolomorphicForm X 1) (e : ComplexChart X)
    {z₀ : ComplexCoordinates 1} {r : ℝ} (hsub : Metric.ball z₀ r ⊆ e.val.target) :
    DifferentiableOn ℂ (formScalar X vol e) (Metric.ball (fromCoord z₀) r) := by
  have h1 : DifferentiableOn ℂ (vol.form e) e.val.target := (vol.holomorphic e).differentiableOn
  have h2 : DifferentiableOn ℂ (fun w : ℂ => toCoord w) (Metric.ball (fromCoord z₀) r) :=
    coordEquiv.symm.differentiable.differentiableOn
  have hmaps : Set.MapsTo toCoord (Metric.ball (fromCoord z₀) r) e.val.target := by
    intro w hw
    apply hsub
    rw [Metric.mem_ball] at hw ⊢
    rw [← toCoord_fromCoord z₀, dist_toCoord]
    exact hw
  have h3 : DifferentiableOn ℂ (fun w : ℂ => vol.form e (toCoord w))
      (Metric.ball (fromCoord z₀) r) := h1.comp h2 hmaps
  exact (evalFormCLM.differentiable.differentiableOn).comp h3 (Set.mapsTo_univ _ _)

private def chartOf (x : X.carrier) : ComplexChart X :=
  ⟨chartAt (ComplexCoordinates 1) x, chart_mem_atlas (ComplexCoordinates 1) x⟩

private lemma exists_chartBall (x : X.carrier) :
    ∃ r > 0, Metric.ball ((chartOf X x).val x) r ⊆ (chartOf X x).val.target :=
  Metric.isOpen_iff.mp (chartOf X x).val.open_target _
    ((chartOf X x).val.map_source (mem_chart_source (ComplexCoordinates 1) x))

private noncomputable def rOf (x : X.carrier) : ℝ :=
  (exists_chartBall X x).choose

private lemma rOf_pos (x : X.carrier) : 0 < rOf X x :=
  (exists_chartBall X x).choose_spec.1

private lemma ball_subset_target (x : X.carrier) :
    Metric.ball ((chartOf X x).val x) (rOf X x) ⊆ (chartOf X x).val.target :=
  (exists_chartBall X x).choose_spec.2

private def ballSet (x : X.carrier) : Set X.carrier :=
  (chartOf X x).val.source ∩ (chartOf X x).val ⁻¹' Metric.ball ((chartOf X x).val x) (rOf X x)

private lemma mem_ballSet_self (x : X.carrier) : x ∈ ballSet X x :=
  ⟨mem_chart_source (ComplexCoordinates 1) x, Metric.mem_ball_self (rOf_pos X x)⟩

private lemma isOpen_ballSet (x : X.carrier) : IsOpen (ballSet X x) :=
  (chartOf X x).val.continuousOn.isOpen_inter_preimage
    (chartOf X x).val.open_source Metric.isOpen_ball

private lemma ballSet_eq_image (x : X.carrier) :
    ballSet X x = (chartOf X x).val.symm '' Metric.ball ((chartOf X x).val x) (rOf X x) := by
  ext y
  constructor
  · rintro ⟨hy_src, hy_ball⟩
    exact ⟨(chartOf X x).val y, hy_ball, (chartOf X x).val.left_inv hy_src⟩
  · rintro ⟨z, hz_ball, rfl⟩
    have hz_tgt : z ∈ (chartOf X x).val.target := ball_subset_target X x hz_ball
    exact ⟨(chartOf X x).val.map_target hz_tgt, by
      simpa [(chartOf X x).val.right_inv hz_tgt] using hz_ball⟩

private lemma isPreconnected_ballSet (x : X.carrier) : IsPreconnected (ballSet X x) := by
  rw [ballSet_eq_image]
  exact (convex_ball _ _).isPreconnected.image _
    ((chartOf X x).val.continuousOn_symm.mono (ball_subset_target X x))

private lemma exists_primChart (vol : HolomorphicForm X 1) (x : X.carrier) :
    ∃ g : ℂ → ℂ, ∀ w ∈ Metric.ball (fromCoord ((chartOf X x).val x)) (rOf X x),
      HasDerivAt g (formScalar X vol (chartOf X x) w) w :=
  (formScalar_differentiableOn X vol (chartOf X x) (ball_subset_target X x)).isExactOn_ball

private noncomputable def primChart (vol : HolomorphicForm X 1) (x : X.carrier) : ℂ → ℂ :=
  (exists_primChart X vol x).choose

private lemma hasDerivAt_primChart (vol : HolomorphicForm X 1) (x : X.carrier)
    {w : ℂ} (hw : w ∈ Metric.ball (fromCoord ((chartOf X x).val x)) (rOf X x)) :
    HasDerivAt (primChart X vol x) (formScalar X vol (chartOf X x) w) w :=
  (exists_primChart X vol x).choose_spec w hw

private noncomputable def prim (vol : HolomorphicForm X 1) (x : X.carrier) (y : X.carrier) : ℂ :=
  primChart X vol x (fromCoord ((chartOf X x).val y))

private lemma continuousOn_prim (vol : HolomorphicForm X 1) (x : X.carrier) :
    ContinuousOn (prim X vol x) (ballSet X x) := by
  have hdiff : DifferentiableOn ℂ (primChart X vol x)
      (Metric.ball (fromCoord ((chartOf X x).val x)) (rOf X x)) :=
    fun w hw => (hasDerivAt_primChart X vol x hw).differentiableAt.differentiableWithinAt
  have h1 : ContinuousOn (fun y : X.carrier => fromCoord ((chartOf X x).val y)) (ballSet X x) :=
    coordEquiv.continuous.continuousOn.comp
      ((chartOf X x).val.continuousOn.mono Set.inter_subset_left) (Set.mapsTo_univ _ _)
  have hmaps : Set.MapsTo (fun y : X.carrier => fromCoord ((chartOf X x).val y))
      (ballSet X x) (Metric.ball (fromCoord ((chartOf X x).val x)) (rOf X x)) := by
    intro y hy
    rw [Metric.mem_ball, dist_fromCoord]
    exact hy.2
  exact hdiff.continuousOn.comp h1 hmaps

private lemma prim_sub_eq_locally (vol : HolomorphicForm X 1) (x₁ x₂ p : X.carrier)
    (hp₁ : p ∈ ballSet X x₁) (hp₂ : p ∈ ballSet X x₂) :
    ∃ W : Set X.carrier, IsOpen W ∧ p ∈ W ∧ W ⊆ ballSet X x₁ ∩ ballSet X x₂ ∧
      ∀ y ∈ W, prim X vol x₁ y - prim X vol x₁ p = prim X vol x₂ y - prim X vol x₂ p := by
  let e₁ := chartOf X x₁
  let e₂ := chartOf X x₂
  let U : Set X.carrier := ballSet X x₁ ∩ ballSet X x₂
  have hU_open : IsOpen U := (isOpen_ballSet X x₁).inter (isOpen_ballSet X x₂)
  have hpU : p ∈ U := ⟨hp₁, hp₂⟩
  let S : Set (ComplexCoordinates 1) := e₁.val.target ∩ e₁.val.symm ⁻¹' U
  have hS_open : IsOpen S :=
    e₁.val.continuousOn_symm.isOpen_inter_preimage e₁.val.open_target hU_open
  have hpS : e₁.val p ∈ S :=
    ⟨e₁.val.map_source hp₁.1, by simpa [e₁.val.left_inv hp₁.1] using hpU⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hS_open (e₁.val p) hpS
  let W : Set X.carrier := e₁.val.source ∩ e₁.val ⁻¹' Metric.ball (e₁.val p) δ
  have hW_open : IsOpen W :=
    e₁.val.continuousOn.isOpen_inter_preimage e₁.val.open_source Metric.isOpen_ball
  have hpW : p ∈ W := ⟨hp₁.1, Metric.mem_ball_self hδ_pos⟩
  have hW_sub : W ⊆ U := by
    intro y ⟨hy_src, hy_ball⟩
    have hyS : e₁.val y ∈ S := hδ_sub hy_ball
    simpa [e₁.val.left_inv hy_src] using hyS.2
  refine ⟨W, hW_open, hpW, hW_sub, ?_⟩
  let transition : ComplexCoordinates 1 → ComplexCoordinates 1 :=
    fun z => e₂.val (e₁.val.symm z)
  let φ : ℂ → ℂ := fun w => fromCoord (transition (toCoord w))
  let g : ℂ → ℂ := fun w => primChart X vol x₂ (φ w) - primChart X vol x₁ w
  let c₀ : ℂ := fromCoord (e₁.val p)
  have hcomp_chart := X.analytic.compatible e₁.2 e₂.2
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hcomp_chart
  have htr_contDiff : ContDiffOn ℂ ω transition (e₁.val.symm.trans e₂.val).source := by
    have h1 := hcomp_chart.1
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      transition, Function.comp_def] using h1
  have hg_deriv : ∀ w ∈ Metric.ball c₀ δ, HasDerivAt g 0 w := by
    intro w hw
    have hz_ball : toCoord w ∈ Metric.ball (e₁.val p) δ := by
      rw [Metric.mem_ball] at hw ⊢
      rw [← toCoord_fromCoord (e₁.val p), dist_toCoord]
      exact hw
    have hzS : toCoord w ∈ S := hδ_sub hz_ball
    have hz_tgt : toCoord w ∈ e₁.val.target := hzS.1
    have hyU : e₁.val.symm (toCoord w) ∈ U := hzS.2
    have hy₁ : e₁.val.symm (toCoord w) ∈ ballSet X x₁ := hyU.1
    have hy₂ : e₁.val.symm (toCoord w) ∈ ballSet X x₂ := hyU.2
    have hw₁ : w ∈ Metric.ball (fromCoord (e₁.val x₁)) (rOf X x₁) := by
      rw [Metric.mem_ball, ← fromCoord_toCoord w, dist_fromCoord]
      have hmem : e₁.val (e₁.val.symm (toCoord w)) ∈ Metric.ball (e₁.val x₁) (rOf X x₁) := hy₁.2
      rwa [e₁.val.right_inv hz_tgt] at hmem
    have hφw₂ : φ w ∈ Metric.ball (fromCoord (e₂.val x₂)) (rOf X x₂) := by
      rw [Metric.mem_ball, dist_fromCoord]
      exact hy₂.2
    have hderiv₁ : HasDerivAt (primChart X vol x₁) (formScalar X vol e₁ w) w :=
      hasDerivAt_primChart X vol x₁ hw₁
    have hderiv₂ : HasDerivAt (primChart X vol x₂) (formScalar X vol e₂ (φ w)) (φ w) :=
      hasDerivAt_primChart X vol x₂ hφw₂
    have hz_ov : toCoord w ∈ (e₁.val.symm.trans e₂.val).source := ⟨hz_tgt, hy₂.1⟩
    have htr_diffAt : DifferentiableAt ℂ transition (toCoord w) :=
      (htr_contDiff.differentiableOn (by simp)).differentiableAt
        ((e₁.val.symm.trans e₂.val).open_source.mem_nhds hz_ov)
    set L : ComplexCoordinates 1 →L[ℂ] ComplexCoordinates 1 := fderiv ℂ transition (toCoord w)
    have hL : HasFDerivAt transition L (toCoord w) := htr_diffAt.hasFDerivAt
    have hφ_fderiv : HasFDerivAt φ
        (coordEquiv.toContinuousLinearMap.comp (L.comp coordEquiv.symm.toContinuousLinearMap)) w :=
      coordEquiv.hasFDerivAt.comp w (hL.comp w coordEquiv.symm.hasFDerivAt)
    have hφ_deriv : HasDerivAt φ (fromCoord (L e0)) w := by
      simpa [coordEquiv_apply, coordEquiv_symm_apply, e0] using hφ_fderiv.hasDerivAt
    have hcomp_deriv : HasDerivAt (fun u => primChart X vol x₂ (φ u))
        (formScalar X vol e₂ (φ w) * fromCoord (L e0)) w :=
      hderiv₂.comp w hφ_deriv
    have hval_eq : formScalar X vol e₂ (φ w) * fromCoord (L e0) = formScalar X vol e₁ w := by
      have hcompat := vol.compatible e₁ e₂ (toCoord w) hz_tgt hy₂.1
      have hcompat_apply :
          vol.form e₂ (transition (toCoord w)) (L ∘ ![e0]) =
            vol.form e₁ (toCoord w) ![e0] := by
        have := congrArg (fun α => α ![e0]) hcompat
        simpa [transition, L] using this
      have hto : toCoord (φ w) = transition (toCoord w) := toCoord_fromCoord _
      have hLe0 : (L ∘ (![e0] : Fin 1 → ComplexCoordinates 1)) =
          Function.update ![e0] 0 (fromCoord (L e0) • e0) := by
        ext i j
        fin_cases i
        fin_cases j
        simp [fromCoord, e0, toCoord]
      have hupd : Function.update (![e0] : Fin 1 → ComplexCoordinates 1) 0 e0 = ![e0] := by
        ext i
        fin_cases i
        simp
      calc formScalar X vol e₂ (φ w) * fromCoord (L e0)
          = fromCoord (L e0) • vol.form e₂ (transition (toCoord w)) ![e0] := by
            simp [formScalar, hto, mul_comm, smul_eq_mul]
        _ = vol.form e₂ (transition (toCoord w)) (Function.update ![e0] 0 (fromCoord (L e0) • e0)) := by
            rw [(vol.form e₂ (transition (toCoord w))).map_update_smul, hupd]
        _ = vol.form e₂ (transition (toCoord w)) (L ∘ ![e0]) := by
            rw [hLe0]
        _ = vol.form e₁ (toCoord w) ![e0] := hcompat_apply
        _ = formScalar X vol e₁ w := rfl
    have hsub := hcomp_deriv.sub hderiv₁
    rw [hval_eq, sub_self] at hsub
    exact hsub
  have hg_diff : DifferentiableOn ℂ g (Metric.ball c₀ δ) :=
    fun w hw => (hg_deriv w hw).differentiableAt.differentiableWithinAt
  have hg_zero : ∀ w ∈ Metric.ball c₀ δ, fderivWithin ℂ g (Metric.ball c₀ δ) w = 0 := by
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
    exact (hg_deriv w hw).hasFDerivAt.fderiv.trans (by ext; simp)
  intro y hyW
  have hy_ball : fromCoord (e₁.val y) ∈ Metric.ball c₀ δ := by
    rw [Metric.mem_ball, dist_fromCoord]
    exact hyW.2
  have hc0_ball : c₀ ∈ Metric.ball c₀ δ := Metric.mem_ball_self hδ_pos
  have heq := (convex_ball c₀ δ).is_const_of_fderivWithin_eq_zero hg_diff hg_zero hy_ball hc0_ball
  have hφy : φ (fromCoord (e₁.val y)) = fromCoord (e₂.val y) := by
    simp [φ, transition, toCoord_fromCoord, e₁.val.left_inv hyW.1]
  have hφp : φ c₀ = fromCoord (e₂.val p) := by
    simp [φ, c₀, transition, toCoord_fromCoord, e₁.val.left_inv hp₁.1]
  change primChart X vol x₂ (φ (fromCoord (e₁.val y))) - primChart X vol x₁ (fromCoord (e₁.val y)) =
    primChart X vol x₂ (φ c₀) - primChart X vol x₁ c₀ at heq
  rw [hφy, hφp] at heq
  change primChart X vol x₁ (fromCoord (e₁.val y)) - primChart X vol x₁ c₀ =
    primChart X vol x₂ (fromCoord (e₂.val y)) - primChart X vol x₂ (fromCoord (e₂.val p))
  linear_combination -heq

private structure DiscreteC where
  val : ℂ

private instance : TopologicalSpace DiscreteC := ⊥

private instance : DiscreteTopology DiscreteC := ⟨rfl⟩

private structure Sheet (X : ClosedComplexManifold.{0} 1) (vol : HolomorphicForm X 1) where
  base : X.carrier
  val : ℂ

private instance (vol : HolomorphicForm X 1) : TopologicalSpace (Sheet X vol) where
  IsOpen S := ∀ p ∈ S, ∃ V : Set X.carrier, IsOpen V ∧ p.base ∈ V ∧ V ⊆ ballSet X p.base ∧
    ∀ y ∈ V, (⟨y, p.val + prim X vol p.base y - prim X vol p.base p.base⟩ : Sheet X vol) ∈ S
  isOpen_univ := fun p _ => ⟨ballSet X p.base, isOpen_ballSet X p.base,
    mem_ballSet_self X p.base, Set.Subset.rfl, fun _ _ => trivial⟩
  isOpen_inter S T hS hT := fun p ⟨hpS, hpT⟩ => by
    obtain ⟨V₁, hV₁_open, hpV₁, hV₁_sub, hV₁⟩ := hS p hpS
    obtain ⟨V₂, hV₂_open, hpV₂, hV₂_sub, hV₂⟩ := hT p hpT
    exact ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hpV₁, hpV₂⟩,
      Set.inter_subset_left.trans hV₁_sub,
      fun y ⟨hy₁, hy₂⟩ => ⟨hV₁ y hy₁, hV₂ y hy₂⟩⟩
  isOpen_sUnion s hs := fun p ⟨S, hSs, hpS⟩ => by
    obtain ⟨V, hV_open, hpV, hV_sub, hV⟩ := hs S hSs p hpS
    exact ⟨V, hV_open, hpV, hV_sub, fun y hy => ⟨S, hSs, hV y hy⟩⟩

private lemma isEvenlyCovered_sheetProj (vol : HolomorphicForm X 1) (x : X.carrier) :
    IsEvenlyCovered (Sheet.base : Sheet X vol → X.carrier) x DiscreteC := by
  refine ⟨inferInstance, ballSet X x, mem_ballSet_self X x, isOpen_ballSet X x, ?_, ?_⟩
  · -- IsOpen (Sheet.base ⁻¹' ballSet X x)
    intro p hp
    exact ⟨ballSet X x ∩ ballSet X p.base,
      (isOpen_ballSet X x).inter (isOpen_ballSet X p.base),
      ⟨hp, mem_ballSet_self X p.base⟩,
      Set.inter_subset_right,
      fun y hy => hy.1⟩
  · let H : (Sheet.base ⁻¹' ballSet X x : Set (Sheet X vol)) ≃ₜ (ballSet X x) × DiscreteC :=
      { toFun := fun e => (⟨e.1.base, e.2⟩, ⟨e.1.val - prim X vol x e.1.base⟩)
        invFun := fun uc => ⟨⟨uc.1.1, uc.2.val + prim X vol x uc.1.1⟩, uc.1.2⟩
        left_inv := fun ⟨⟨b, v⟩, hb⟩ => by
          ext; simp
        right_inv := fun ⟨⟨b, hb⟩, ⟨c⟩⟩ => by
          ext <;> simp
        continuous_toFun := by
          rw [continuous_def]
          intro T hT
          rw [isOpen_induced_iff]
          refine ⟨{ p : Sheet X vol | ∃ hp : p.base ∈ ballSet X x,
            (⟨p.base, hp⟩, ⟨p.val - prim X vol x p.base⟩) ∈ T }, ?_, ?_⟩
          · intro p ⟨hp, hpT⟩
            have hT_nhds : T ∈ 𝓝 (⟨p.base, hp⟩, ⟨p.val - prim X vol x p.base⟩) := hT.mem_nhds hpT
            rw [nhds_prod_eq, Filter.mem_prod_iff] at hT_nhds
            obtain ⟨A, hA, B, hB, hAB⟩ := hT_nhds
            rw [mem_nhds_iff] at hA
            obtain ⟨A₀, hA₀_sub, hA₀_open, hpA₀⟩ := hA
            rw [isOpen_induced_iff] at hA₀_open
            obtain ⟨V₀, hV₀_open, hV₀_eq⟩ := hA₀_open
            have hpV₀ : p.base ∈ V₀ := by
              have : (⟨p.base, hp⟩ : ballSet X x) ∈ Subtype.val ⁻¹' V₀ := by
                rwa [hV₀_eq]
              exact this
            obtain ⟨W, hW_open, hpW, hW_sub, hW_eq⟩ :=
              prim_sub_eq_locally X vol p.base x p.base (mem_ballSet_self X p.base) hp
            refine ⟨V₀ ∩ W, hV₀_open.inter hW_open, ⟨hpV₀, hpW⟩,
              Set.inter_subset_right.trans (hW_sub.trans Set.inter_subset_left), ?_⟩
            intro y ⟨hyV₀, hyW⟩
            have hyx : y ∈ ballSet X x := (hW_sub hyW).2
            refine ⟨hyx, ?_⟩
            have hval : (p.val + prim X vol p.base y - prim X vol p.base p.base) - prim X vol x y =
                p.val - prim X vol x p.base := by
              have hdiff := hW_eq y hyW
              linear_combination hdiff
            rw [hval]
            have hyA : (⟨y, hyx⟩ : ballSet X x) ∈ A := hA₀_sub (by rw [← hV₀_eq]; exact hyV₀)
            exact hAB ⟨hyA, mem_of_mem_nhds hB⟩
          · ext ⟨p, hp⟩
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩
        continuous_invFun := by
          rw [continuous_def]
          intro S hS
          rw [isOpen_induced_iff] at hS
          obtain ⟨S', hS'_open, rfl⟩ := hS
          rw [isOpen_iff_mem_nhds]
          rintro ⟨⟨p, hp⟩, ⟨c⟩⟩ hmem
          obtain ⟨V₁, hV₁_open, hpV₁, hV₁_sub, hV₁⟩ := hS'_open ⟨p, c + prim X vol x p⟩ hmem
          obtain ⟨W, hW_open, hpW, hW_sub, hW_eq⟩ :=
            prim_sub_eq_locally X vol p x p (mem_ballSet_self X p) hp
          let V : Set X.carrier := V₁ ∩ W
          have hV_open : IsOpen V := hV₁_open.inter hW_open
          have hpV : p ∈ V := ⟨hpV₁, hpW⟩
          have hset_open : IsOpen ((Subtype.val ⁻¹' V : Set (ballSet X x)) ×ˢ ({⟨c⟩} : Set DiscreteC)) :=
            (hV_open.preimage continuous_subtype_val).prod (isOpen_discrete _)
          refine Filter.mem_of_superset (hset_open.mem_nhds ⟨hpV, rfl⟩) ?_
          rintro ⟨⟨y, hy⟩, ⟨c'⟩⟩ ⟨hyV, hc'⟩
          have hc_eq : c' = c := congrArg DiscreteC.val hc'
          have hval : c' + prim X vol x y =
              (c + prim X vol x p) + prim X vol p y - prim X vol p p := by
            have hdiff := hW_eq y hyV.2
            rw [hc_eq]
            linear_combination -hdiff
          show (⟨y, c' + prim X vol x y⟩ : Sheet X vol) ∈ S'
          rw [hval]
          exact hV₁ y hyV.1 }
    exact ⟨H, fun _ => rfl⟩

private lemma isCoveringMap_sheetProj (vol : HolomorphicForm X 1) :
    IsCoveringMap (Sheet.base : Sheet X vol → X.carrier) := fun x =>
  (isEvenlyCovered_sheetProj X vol x).to_isEvenlyCovered_preimage

private lemma not_isCalabiYau_dim_one : ¬ IsCalabiYau X := by
  rintro ⟨hSC, _, ⟨vol, hvol⟩, _⟩
  have : SimplyConnectedSpace X.carrier := hSC
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (ComplexCoordinates 1) X.carrier
  have hcov : IsCoveringMap (Sheet.base : Sheet X vol → X.carrier) := isCoveringMap_sheetProj X vol
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X.carrier)
  obtain ⟨s, ⟨_, hs_proj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X.carrier) x₀ ⟨x₀, 0⟩ rfl
  have hs_base : ∀ y : X.carrier, (s y).base = y := fun y => congrFun hs_proj y
  let G : X.carrier → ℂ := fun y => (s y).val
  have hG_local : ∀ x : X.carrier, ∀ y ∈ ballSet X x,
      G y - prim X vol x y = G x - prim X vol x x := by
    intro x
    let ψ : ballSet X x → DiscreteC := fun y => ⟨G y.1 - prim X vol x y.1⟩
    have hψ_cont : Continuous ψ := by
      rw [continuous_def]
      intro U _
      rw [isOpen_induced_iff]
      refine ⟨⋃ c ∈ U, s ⁻¹' { p : Sheet X vol | p.base ∈ ballSet X x ∧ p.val - prim X vol x p.base = c.val },
        ?_, ?_⟩
      · refine isOpen_biUnion fun c _ => ?_
        have hS_open : IsOpen { p : Sheet X vol | p.base ∈ ballSet X x ∧ p.val - prim X vol x p.base = c.val } := by
          intro p ⟨hp, hpc⟩
          obtain ⟨W, hW_open, hpW, hW_sub, hW_eq⟩ :=
            prim_sub_eq_locally X vol p.base x p.base (mem_ballSet_self X p.base) hp
          refine ⟨W, hW_open, hpW, hW_sub.trans Set.inter_subset_left, fun y hy => ?_⟩
          refine ⟨(hW_sub hy).2, ?_⟩
          have hdiff := hW_eq y hy
          linear_combination hpc + hdiff
        exact hS_open.preimage s.continuous
      · ext ⟨y, hy⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, hs_base, G, ψ]
        constructor
        · rintro ⟨c, hcU, -, hc_eq⟩
          have hceq : (⟨(s y).val - prim X vol x y⟩ : DiscreteC) = c := by
            cases c
            simpa using hc_eq
          rwa [hceq]
        · intro hyU
          exact ⟨⟨(s y).val - prim X vol x y⟩, hyU, hy, rfl⟩
    have : PreconnectedSpace (ballSet X x) :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_ballSet X x)
    have hconst : ∀ y : ballSet X x, ψ y = ψ ⟨x, mem_ballSet_self X x⟩ := by
      have hcl : IsClopen (ψ ⁻¹' {ψ ⟨x, mem_ballSet_self X x⟩}) :=
        ⟨(isClosed_discrete _).preimage hψ_cont, (isOpen_discrete _).preimage hψ_cont⟩
      rcases isClopen_iff.mp hcl with hemp | huniv
      · exfalso
        have : (⟨x, mem_ballSet_self X x⟩ : ballSet X x) ∈ (∅ : Set (ballSet X x)) := by
          rw [← hemp]
          exact rfl
        exact this
      · intro y
        have hy : y ∈ ψ ⁻¹' {ψ ⟨x, mem_ballSet_self X x⟩} := by rw [huniv]; trivial
        exact hy
    intro y hy
    exact congrArg DiscreteC.val (hconst ⟨y, hy⟩)
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    have hcont_add : ContinuousOn (fun y => prim X vol x y + (G x - prim X vol x x)) (ballSet X x) :=
      (continuousOn_prim X vol x).add continuousOn_const
    have hcont_on : ContinuousOn G (ballSet X x) :=
      hcont_add.congr fun y hy => by
        have h := hG_local x y hy
        linear_combination h
    exact hcont_on.continuousAt ((isOpen_ballSet X x).mem_nhds (mem_ballSet_self X x))
  obtain ⟨p, -, hp_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_norm.comp hG_cont).continuousOn
  let e := chartOf X p
  let w₀ : ℂ := fromCoord (e.val p)
  let r : ℝ := rOf X p
  let h : ℂ → ℂ := fun w => G (e.val.symm (toCoord w))
  have hh_eq : ∀ w ∈ Metric.ball w₀ r,
      h w = primChart X vol p w + (G p - prim X vol p p) := by
    intro w hw
    have hz_ball : toCoord w ∈ Metric.ball (e.val p) r := by
      rw [Metric.mem_ball] at hw ⊢
      rw [← toCoord_fromCoord (e.val p), dist_toCoord]
      exact hw
    have hz_tgt : toCoord w ∈ e.val.target := ball_subset_target X p hz_ball
    have hy_mem : e.val.symm (toCoord w) ∈ ballSet X p := by
      rw [ballSet_eq_image]
      exact ⟨toCoord w, hz_ball, rfl⟩
    have hloc := hG_local p (e.val.symm (toCoord w)) hy_mem
    have hprim : prim X vol p (e.val.symm (toCoord w)) = primChart X vol p w := by
      dsimp only [prim, e]
      rw [e.val.right_inv hz_tgt, fromCoord_toCoord]
    dsimp only [h]
    linear_combination hloc + hprim
  have hh_deriv : ∀ w ∈ Metric.ball w₀ r, HasDerivAt h (formScalar X vol e w) w := by
    intro w hw
    have h1 : HasDerivAt (fun u => primChart X vol p u + (G p - prim X vol p p))
        (formScalar X vol e w) w :=
      (hasDerivAt_primChart X vol p hw).add_const _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
    exact hh_eq u hu
  have hh_diff : DifferentiableOn ℂ h (Metric.ball w₀ r) :=
    fun w hw => (hh_deriv w hw).differentiableAt.differentiableWithinAt
  have hh_max : IsMaxOn (norm ∘ h) (Metric.ball w₀ r) w₀ := by
    intro w _
    have hp_eq : h w₀ = G p := by
      simp [h, w₀, toCoord_fromCoord, e.val.left_inv (mem_chart_source (ComplexCoordinates 1) p)]
    change ‖h w‖ ≤ ‖h w₀‖
    rw [hp_eq]
    exact hp_max (Set.mem_univ _)
  have hh_const : Set.EqOn h (Function.const ℂ (h w₀)) (Metric.ball w₀ r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball w₀ r).isPreconnected Metric.isOpen_ball hh_diff
      (Metric.mem_ball_self (rOf_pos X p)) hh_max
  have hderiv_zero : HasDerivAt h 0 w₀ := by
    refine (hasDerivAt_const w₀ (h w₀)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (rOf_pos X p))] with u hu
    exact hh_const hu
  have hscal_zero : formScalar X vol e w₀ = 0 :=
    (hh_deriv w₀ (Metric.mem_ball_self (rOf_pos X p))).unique hderiv_zero
  have hform_zero : vol.form e (e.val p) = 0 := by
    apply alt_eq_zero_of_apply_e0
    simpa [formScalar, w₀, toCoord_fromCoord] using hscal_zero
  exact hvol e (e.val p) (e.val.map_source (mem_chart_source (ComplexCoordinates 1) p)) hform_zero

end Manif

end

end MO373281H2

theorem OMA.solution : OMA.R_mo_373281_R1.H2 :=
  fun X => MO373281H2.not_isCalabiYau_dim_one X
