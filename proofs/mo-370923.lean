import OMAStatements.S_mo_370923
import Mathlib

/-!
# Two flat Kähler metrics on the same compact complex torus

The torus is the quotient of ℂ² by the integral span of the four periods in
`bv`. Its two metrics are `G1` and `G2`. The identity preserves the complex
structure. The two unimodular substitutions `isoV` and `symV` preserve the
metric and the Kähler form, respectively.

A simultaneous equivalence would have a constant complex-linear differential
taking the lattice to itself. Already the image of the first period contradicts
the required equality of squared lengths. Conjugate-linear differentials
taking the lattice to itself vanish, ruling out conjugation in dimension two.
For dimension one we construct the integral class of an immersed curve. The
holomorphic volume form forces this class to vanish, contradicting positivity.
-/

open OMA.S_mo_370923 Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology BigOperators

namespace KT
noncomputable section
universe u v

abbrev V := Coordinates 2

/-! ## The torus, its charts and flat metrics -/

def Lat (β : Module.Basis (Fin 4) ℝ V) : AddSubgroup V := (Submodule.span ℤ (Set.range β)).toAddSubgroup

def Tor (β : Module.Basis (Fin 4) ℝ V) : Type u := ULift.{u} (V ⧸ Lat β)

variable (β β' : Module.Basis (Fin 4) ℝ V)

instance : TopologicalSpace (Tor.{u} β) := inferInstanceAs (TopologicalSpace (ULift.{u} (V ⧸ Lat β)))
def proj (z : V) : Tor.{u} β := ULift.up (QuotientAddGroup.mk z)

instance : DiscreteTopology (Lat β) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range β)).toAddSubgroup)

theorem mem_lat (z : V) : z ∈ Lat β ↔ ∃ n : Fin 4 → ℤ, z = ∑ i, n i • β i := by
  change z ∈ Submodule.span ℤ (Set.range β) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩

theorem proj_eq (a b : V) : proj.{u} β a = proj.{u} β b ↔ a - b ∈ Lat β := by
  have h : (proj.{u} β a = proj.{u} β b) ↔ ((a : V ⧸ Lat β) = (b : V ⧸ Lat β)) := ULift.up_inj
  rw [h, eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]

theorem proj_surj : Function.Surjective (proj.{u} β) := by
  rintro ⟨x⟩
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨z, rfl⟩

theorem proj_cov : IsCoveringMap (proj.{u} β) := by
  have hd : IsDiscrete ((Lat β : AddSubgroup V) : Set V) := ⟨inferInstanceAs (DiscreteTopology (Lat β))⟩
  exact ((AddSubgroup.isAddQuotientCoveringMap_of_comm (Lat β) hd).homeomorph_comp
    (Homeomorph.ulift.{u}).symm).isCoveringMap

theorem proj_cont : Continuous (proj.{u} β) := (proj_cov β).continuous

instance : T2Space (Tor.{u} β) := by
  have : IsClosed ((Lat β : AddSubgroup V) : Set V) := AddSubgroup.isClosed_of_discrete
  exact inferInstanceAs (T2Space (ULift.{u} (V ⧸ Lat β)))

instance : CompactSpace (Tor.{u} β) := by
  have hK : IsCompact (closure (ZSpan.fundamentalDomain β)) :=
    (ZSpan.fundamentalDomain_isBounded β).isCompact_closure
  have h : proj.{u} β '' closure (ZSpan.fundamentalDomain β) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨z, rfl⟩ := proj_surj β x
    refine ⟨ZSpan.fract β z, subset_closure (ZSpan.fract_mem_fundamentalDomain β z), ?_⟩
    rw [proj_eq, ZSpan.fract_apply, sub_sub_cancel_left]
    exact neg_mem (ZSpan.floor β z).2
  exact ⟨h ▸ hK.image (proj_cont β)⟩

instance : ConnectedSpace (Tor.{u} β) :=
  (proj_surj β).connectedSpace (proj_cont β)

instance : SecondCountableTopology (Tor.{u} β) := by
  have : SecondCountableTopology (V ⧸ Lat β) := inferInstance
  exact (Homeomorph.ulift.{u} (X := V ⧸ Lat β)).secondCountableTopology

def lft (p : Tor.{u} β) : V := Function.surjInv (proj_surj β) p
theorem proj_lft (p : Tor.{u} β) : proj β (lft β p) = p := Function.surjInv_eq (proj_surj β) p

def cht (p : Tor.{u} β) : OpenPartialHomeomorph (Tor.{u} β) V :=
  (proj_cov.{u} β).isLocalHomeomorph.localInverseAt (lft β p)

instance : ChartedSpace (Coordinates 2) (Tor.{u} β) where
  atlas := Set.range (cht β)
  chartAt := cht β
  mem_chart_source p := by
    have := (proj_cov.{u} β).isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := lft β p)
    rwa [proj_lft] at this
  chart_mem_atlas p := ⟨p, rfl⟩

theorem chartAt_def (p : Tor.{u} β) : chartAt (Coordinates 2) p = cht β p := rfl

theorem cht_symm (p : Tor.{u} β) : ((cht β p).symm : V → Tor.{u} β) = proj β :=
  (proj_cov.{u} β).isLocalHomeomorph.localInverseAt_symm _

theorem chart_symm (p : Tor.{u} β) (z : V) (_hz : z ∈ (chartAt (Coordinates 2) p).target) :
    (chartAt (Coordinates 2) p).symm z = proj β z := by
  rw [chartAt_def, cht_symm]

theorem cht_near (p : Tor.{u} β) (z : V) (hz : proj β z ∈ (cht β p).source) :
    ∃ l : V, ∀ᶠ y in 𝓝 z, cht β p (proj β y) = y + l := by
  set c := cht β p with hcdef
  have hc : ContinuousAt (fun y => c (proj β y) - y) z :=
    ((c.continuousAt hz).comp (proj_cont β).continuousAt).sub continuousAt_id
  have hS : ∀ᶠ y in 𝓝 z, proj β y ∈ c.source :=
    (proj_cont β).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz)
  have hL : ∀ y, proj β y ∈ c.source → c (proj β y) - y ∈ Lat β := by
    intro y hy
    rw [← proj_eq.{u}, ← cht_symm β p]
    have := c.left_inv hy
    rwa [cht_symm β p] at this ⊢
  have h1 : ({0} : Set (Lat β)) ∈ 𝓝 (0 : Lat β) := by simp [nhds_discrete]
  obtain ⟨U, hU, hU'⟩ := (mem_nhds_subtype _ _ _).1 h1
  refine ⟨c (proj β z) - z, ?_⟩
  have h0 : ContinuousAt (fun y => (c (proj β y) - y) - (c (proj β z) - z)) z :=
    hc.sub continuousAt_const
  have h2 : ∀ᶠ y in 𝓝 z, (c (proj β y) - y) - (c (proj β z) - z) ∈ U :=
    h0.preimage_mem_nhds (by simpa using hU)
  filter_upwards [hS, h2] with y hy hy1
  have h3 : (⟨_, sub_mem (hL y hy) (hL z hz)⟩ : Lat β) ∈ ({0} : Set (Lat β)) := hU' hy1
  have h4 := congrArg Subtype.val (Set.mem_singleton_iff.1 h3)
  have h5 : (c (proj β y) - y) - (c (proj β z) - z) = 0 := h4
  rw [sub_eq_zero] at h5
  rw [← h5]; abel

theorem cht_source_of_target (p : Tor.{u} β) (z : V) (hz : z ∈ (cht β p).target) :
    proj β z ∈ (cht β p).source := by
  rw [← cht_symm β p]; exact (cht β p).map_target hz

theorem cht_proj (p : Tor.{u} β) (z : V) (hz : z ∈ (cht β p).target) :
    cht β p (proj β z) = z := by
  have := (cht β p).right_inv hz
  rwa [cht_symm β p] at this

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]

theorem isManifold_aux (n : ℕ∞ω) : IsManifold (modelWithCornersSelf 𝕜 V) n (Tor.{u} β) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  intro z hz
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
    Set.range_id, Set.inter_univ, Function.comp_id, Function.id_comp] at hz ⊢
  rw [OpenPartialHomeomorph.trans_source] at hz
  have h2 : proj β z ∈ (cht β q).source := by
    have := hz.2
    rwa [Set.mem_preimage, cht_symm] at this
  obtain ⟨l, hl⟩ := cht_near β q z h2
  apply ContDiffAt.contDiffWithinAt
  have h3 : ContDiffAt 𝕜 n (fun y : V => y + l) z := contDiffAt_id.add contDiffAt_const
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hl] with y hy
  rw [← hy, OpenPartialHomeomorph.coe_trans, Function.comp_apply, cht_symm]

theorem proj_contMDiff (n : ℕ∞ω) : ContMDiff (modelWithCornersSelf 𝕜 V) (modelWithCornersSelf 𝕜 V) n (proj.{u} β) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨(proj_cont β).continuousAt, ?_⟩
  obtain ⟨l, hl⟩ := cht_near β (proj β z) z (mem_chart_source _ _)
  apply ContDiffAt.contDiffWithinAt
  have h3 : ContDiffAt 𝕜 n (fun y : V => y + l) z := contDiffAt_id.add contDiffAt_const
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hl] with y hy
  exact hy

theorem proj_hasMFDerivAt (z : V) : HasMFDerivAt (modelWithCornersSelf 𝕜 V) (modelWithCornersSelf 𝕜 V)
    (proj.{u} β) z (ContinuousLinearMap.id 𝕜 V) := by
  refine ⟨(proj_cont β).continuousAt, ?_⟩
  obtain ⟨l, hl⟩ := cht_near β (proj β z) z (mem_chart_source _ _)
  apply HasFDerivAt.hasFDerivWithinAt
  have h3 : HasFDerivAt (fun y : V => y + l) (ContinuousLinearMap.id 𝕜 V) z :=
    (hasFDerivAt_id z).add_const l
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hl] with y hy
  exact hy

end

instance : IsManifold (complexModel 2) ω (Tor.{u} β) := isManifold_aux β ω
instance : IsManifold (realModel 2) ∞ (Tor.{u} β) := isManifold_aux β ∞

theorem proj_mfderivR (z : V) : HasMFDerivAt (realModel 2) (realModel 2) (proj.{u} β) z
    (ContinuousLinearMap.id ℝ V) := proj_hasMFDerivAt β z

theorem proj_mfderivC (z : V) : HasMFDerivAt (complexModel 2) (complexModel 2) (proj.{u} β) z
    (ContinuousLinearMap.id ℂ V) := proj_hasMFDerivAt β z

theorem cht_hasMFDerivAt (p x : Tor.{u} β) (hx : x ∈ (cht β p).source) :
    HasMFDerivAt (realModel 2) (realModel 2) (cht β p) x (ContinuousLinearMap.id ℝ V) := by
  have h1 : ContMDiffAt (realModel 2) (realModel 2) ∞ (chartAt (Coordinates 2) p) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx
  have h2 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  set z := cht β p x with hz
  have hpz : proj β z = x := by
    rw [← cht_symm β p]; exact (cht β p).left_inv hx
  have hzt : z ∈ (cht β p).target := (cht β p).map_source hx
  rw [← hpz] at h2 ⊢
  have h3 := h2.comp z (proj_mfderivR β z)
  have h4 : HasMFDerivAt (realModel 2) (realModel 2) ((chartAt (Coordinates 2) p) ∘ proj β) z
      (ContinuousLinearMap.id ℝ V) := by
    refine (hasMFDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [(cht β p).open_target.mem_nhds hzt] with y hy
    exact cht_proj β p y hy
  have h5 := hasMFDerivAt_unique h3 h4
  have h6 : mfderiv (realModel 2) (realModel 2) (chartAt (Coordinates 2) p) (proj β z)
      = ContinuousLinearMap.id ℝ V := h5
  rw [h6] at h2
  exact h2

theorem cht_symm_mfderiv (p : Tor.{u} β) (z : V) :
    mfderiv (realModel 2) (realModel 2) (chartAt (Coordinates 2) p).symm z = ContinuousLinearMap.id ℝ V := by
  have h : ((chartAt (Coordinates 2) p).symm : V → Tor.{u} β) = proj β := cht_symm β p
  rw [h]
  exact (proj_mfderivR β z).mfderiv

theorem complexStructure_tor (x : Tor.{u} β) (a : V) :
    complexStructure (n := 2) (X := Tor.{u} β) x a = (Complex.I • a : V) := by
  unfold complexStructure
  have h1 := (cht_hasMFDerivAt β x x (mem_chart_source _ x)).mfderiv
  have h2 := cht_symm_mfderiv β x (cht β x x)
  have key : ∀ D D' : V →L[ℝ] V, D = ContinuousLinearMap.id ℝ V → D' = ContinuousLinearMap.id ℝ V →
      D' (Complex.I • D a) = Complex.I • a := by
    rintro _ _ rfl rfl
    rfl
  exact key _ _ h1 h2

theorem coordChange_tor (b₀ b : Tor.{u} β) (hb : b ∈ (chartAt (Coordinates 2) b₀).source) :
    (tangentBundleCore (realModel 2) (Tor.{u} β)).coordChange (achart (Coordinates 2) b₀) (achart (Coordinates 2) b) b
      = ContinuousLinearMap.id ℝ V := by
  rw [tangentBundleCore_coordChange_achart]
  set z := cht β b₀ b with hz
  have hpz : proj β z = b := by
    rw [← cht_symm β b₀]; exact (cht β b₀).left_inv hb
  obtain ⟨l, hl⟩ := cht_near β b z (by rw [hpz]; exact mem_chart_source _ _)
  have h3 : HasFDerivAt (fun y : V => y + l) (ContinuousLinearMap.id ℝ V) z :=
    (hasFDerivAt_id z).add_const l
  have h4 : HasFDerivAt (extChartAt (realModel 2) b ∘ (extChartAt (realModel 2) b₀).symm)
      (ContinuousLinearMap.id ℝ V) z := by
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hl] with y hy
    rw [← hy, ← cht_symm β b₀]
    rfl
  exact h4.hasFDerivWithinAt.fderivWithin (by simp [uniqueDiffWithinAt_univ])

theorem flat_vonN (G : V →L[ℝ] V →L[ℝ] ℝ) (hp : ∀ a, a ≠ 0 → 0 < G a a) :
    Bornology.IsVonNBounded ℝ {v : V | G v v < 1} := by
  have hc : Continuous fun v : V => G v v := by fun_prop
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ, 0 < m ∧ ∀ v ∈ Metric.sphere (0 : V) 1, m ≤ G v v := by
    have hK : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere _ _
    rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨w, hw, hw'⟩ := hK.exists_isMinOn h hc.continuousOn
      refine ⟨G w w, hp w ?_, fun v hv => hw' hv⟩
      rintro rfl
      simp at hw
  rw [NormedSpace.isVonNBounded_iff]
  refine (Metric.isBounded_ball (x := (0 : V)) (r := 1 / m + 1)).subset fun v hv => ?_
  rw [mem_ball_zero_iff]
  by_contra hcon
  rw [not_lt] at hcon
  have hv1 : 1 < ‖v‖ := by
    have : 0 < 1 / m := by positivity
    linarith
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv1
    linarith
  have h1 := hm' (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)])
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have hv' : G v v < 1 := hv
  have hn : 0 < ‖v‖ := by linarith
  have h2 : m * ‖v‖ ^ 2 ≤ G v v := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
    refine this.trans_eq ?_
    field_simp
  have h3 : 1 < m * ‖v‖ := by
    have : m * (1 / m + 1) ≤ m * ‖v‖ := mul_le_mul_of_nonneg_left hcon hm.le
    have h5 : m * (1 / m + 1) = 1 + m := by field_simp
    linarith
  nlinarith

def flatMetric (G : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ a b, G a b = G b a) (hp : ∀ a, a ≠ 0 → 0 < G a a) :
    SmoothMetric (n := 2) (X := Tor.{u} β) where
  inner _ := G
  symm _ v w := hs v w
  pos _ v hv := hp v hv
  isVonNBounded _ := flat_vonN G hp
  contMDiff := by
    intro x
    let s : ∀ b : Tor.{u} β, (TangentSpace (realModel 2) b →L[ℝ] TangentSpace (realModel 2) b →L[ℝ] ℝ) :=
      fun _ => G
    refine (contMDiffAt_section (s := s) x).2 ?_
    refine (contMDiffAt_const (c := G)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Coordinates 2) x).open_source.mem_nhds (mem_chart_source _ x)] with b hb
    have hc := coordChange_tor β x b hb
    have hs := TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := realModel 2) hb
    have hs' := hs.trans hc
    ext v w
    rw [hom_trivializationAt_apply]
    have h0 := inCoordinates_apply_eq₂ (𝕜 := ℝ) (x₀ := x) (x := b) (ϕ := s b) (v := v) (w := w)
      (F₁ := V) (E₁ := TangentSpace (realModel 2)) (F₂ := V) (E₂ := TangentSpace (realModel 2)) (F₃ := ℝ) (E₃ := Bundle.Trivial (Tor.{u} β) ℝ) hb hb (Set.mem_univ _)
    refine h0.trans ?_
    have e : ∀ v : V, ((trivializationAt V (TangentSpace (realModel 2)) x).symm b v : V) = v :=
      fun v => (Trivialization.symmL_apply (R := ℝ) (trivializationAt V (TangentSpace (realModel 2)) x) (b := b) hb v).symm.trans
        (congrArg (fun D : V →L[ℝ] V => D v) hs')
    have key : ∀ v' w' : V, v' = v → w' = w → G v' w' = G v w := by
      rintro _ _ rfl rfl
      rfl
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization]
    exact key _ _ (e v) (e w)

theorem flatMetric_inner (G : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ a b, G a b = G b a)
    (hp : ∀ a, a ≠ 0 → 0 < G a a) (x : Tor.{u} β) (a b : V) :
    (flatMetric β G hs hp).inner x a b = G a b := rfl

theorem metricInChart_flat (G : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ a b, G a b = G b a)
    (hp : ∀ a, a ≠ 0 → 0 < G a a) (p : Tor.{u} β) (z a b : V) :
    metricInChart (flatMetric.{u} β G hs hp) p z a b = G a b := by
  have key : ∀ D : V →L[ℝ] V, D = ContinuousLinearMap.id ℝ V → G (D a) (D b) = G a b := by
    rintro _ rfl
    rfl
  exact key _ (cht_symm_mfderiv β p z)

theorem flatMetric_kahler (G : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ a b, G a b = G b a)
    (hp : ∀ a, a ≠ 0 → 0 < G a a) (hI : ∀ a b, G (Complex.I • a) (Complex.I • b) = G a b) :
    IsKahler (flatMetric.{u} β G hs hp) := by
  constructor
  · intro p z _ a b
    rw [metricInChart_flat, metricInChart_flat, hI]
  · intro p z _ i j k
    simp only [holomorphicDerivative, hermitianCoefficients, metricInChart_flat]
    simp

theorem descend_contMDiff (L : V ≃L[ℝ] V) (e : Tor.{u} β → Tor.{v} β')
    (he : ∀ z, e (proj β z) = proj β' (L z)) : ContMDiff (realModel 2) (realModel 2) ∞ e := by
  intro x
  have h1 : ContMDiffAt (realModel 2) (realModel 2) ∞ (chartAt (Coordinates 2) x) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)
  have h2 : ContMDiff (realModel 2) (realModel 2) ∞ (L : V → V) := L.contDiff.contMDiff
  have h3 : ContMDiffAt (realModel 2) (realModel 2) ∞ (proj.{v} β' ∘ (L : V → V) ∘ (chartAt (Coordinates 2) x)) x :=
    ((proj_contMDiff β' ∞).comp h2).contMDiffAt.comp x h1
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Coordinates 2) x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
  have h4 : proj β (cht β x y) = y := by
    rw [← cht_symm β x]; exact (cht β x).left_inv hy
  have h5 := he (cht β x y)
  rw [h4] at h5
  exact h5

def coordEquiv : V ≃ₗ[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) where
  toFun a := realComponent a
  map_add' a b := by
    funext i
    rcases i with i | i <;> simp [realComponent]
  map_smul' r a := by
    funext i
    rcases i with i | i <;> simp [realComponent]
  invFun f := WithLp.toLp 2 fun k => (⟨f (Sum.inl k), f (Sum.inr k)⟩ : ℂ)
  left_inv a := by
    ext k
    simp [realComponent]
  right_inv f := by
    funext i
    rcases i with i | i <;> simp [realComponent]

def coordBasis : Module.Basis (Fin 2 ⊕ Fin 2) ℝ V := Module.Basis.ofEquivFun coordEquiv

theorem coordBasis_repr (a : V) (i : Fin 2 ⊕ Fin 2) : coordBasis.repr a i = realComponent a i := rfl

theorem coordBasis_apply (i : Fin 2 ⊕ Fin 2) : coordBasis i = realBasis i := by
  apply coordBasis.repr.injective
  ext j
  rw [Module.Basis.repr_self, coordBasis_repr]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [realBasis, realComponent, Finsupp.single_apply, eq_comm, apply_ite]

theorem linear_diffeo (L : V ≃L[ℝ] V) (hL : ∀ z, z ∈ Lat β ↔ L z ∈ Lat β') :
    ∃ e : Tor.{u} β ≃ₘ⟮realModel 2, realModel 2⟯ Tor.{v} β',
      (∀ z, e (proj β z) = proj β' (L z)) ∧
      (∀ (x : Tor.{u} β) (a : V), mfderiv (realModel 2) (realModel 2) e x a = L a) ∧
      (0 < LinearMap.det (L : V →ₗ[ℝ] V) → PreservesComplexOrientation (n := 2) e) := by
  have hL' : ∀ z, z ∈ Lat β' ↔ L.symm z ∈ Lat β := fun z => by
    rw [hL, ContinuousLinearEquiv.apply_symm_apply]
  have h1 : ∀ z, proj.{v} β' (L (lft β (proj.{u} β z))) = proj β' (L z) := fun z => by
    rw [proj_eq, ← map_sub, ← hL, ← proj_eq.{u}, proj_lft]
  have h2 : ∀ z, proj.{u} β (L.symm (lft β' (proj.{v} β' z))) = proj β (L.symm z) := fun z => by
    rw [proj_eq, ← map_sub, ← hL', ← proj_eq.{v}, proj_lft]
  let e : Tor.{u} β ≃ₘ⟮realModel 2, realModel 2⟯ Tor.{v} β' :=
    { toFun := fun x => proj β' (L (lft β x))
      invFun := fun x => proj β (L.symm (lft β' x))
      left_inv := fun x => by
        obtain ⟨z, rfl⟩ := proj_surj β x
        beta_reduce
        rw [h1, h2, ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun x => by
        obtain ⟨z, rfl⟩ := proj_surj β' x
        beta_reduce
        rw [h2, h1, ContinuousLinearEquiv.apply_symm_apply]
      contMDiff_toFun := descend_contMDiff β β' L _ h1
      contMDiff_invFun := descend_contMDiff β' β L.symm _ h2 }
  have he : ∀ z, e (proj β z) = proj β' (L z) := h1
  refine ⟨e, he, ?_, ?_⟩
  · intro x a
    obtain ⟨z, rfl⟩ := proj_surj β x
    have h3 := ((e.contMDiff.mdifferentiable (by simp)) (proj β z)).hasMFDerivAt
    have h4 := h3.comp z (proj_mfderivR β z)
    have h5 : HasMFDerivAt (realModel 2) (realModel 2) (L : V → V) z (L : V →L[ℝ] V) :=
      L.hasFDerivAt.hasMFDerivAt
    have h6 := (proj_mfderivR β' (L z)).comp z h5
    have h7 : (e ∘ proj β) = proj β' ∘ (L : V → V) := funext he
    rw [h7] at h4
    have h8 := hasMFDerivAt_unique h4 h6
    exact congrArg (fun D : V →L[ℝ] V => D a) h8
  · intro hdet x
    have hzt : cht β x x ∈ (cht β x).target := (cht β x).map_source (mem_chart_source _ x)
    have hpz : proj β (cht β x x) = x := by
      rw [← cht_symm β x]; exact (cht β x).left_inv (mem_chart_source _ x)
    obtain ⟨l, hl⟩ := cht_near β' (e x) (L (cht β x x)) (by
      rw [← he, hpz]; exact mem_chart_source _ _)
    have hD : fderiv ℝ (fun z => (chartAt (Coordinates 2) (e x)) (e ((chartAt (Coordinates 2) x).symm z)))
        (chartAt (Coordinates 2) x x) = (L : V →L[ℝ] V) := by
      have h3 : HasFDerivAt (fun y : V => L y + l) (L : V →L[ℝ] V) (cht β x x) :=
        L.hasFDerivAt.add_const l
      refine (h3.congr_of_eventuallyEq ?_).fderiv
      filter_upwards [L.continuous.continuousAt.eventually hl] with y hy
      rw [← hy, ← he, ← cht_symm β x]
      rfl
    have hA : (fun i j => realComponent (fderiv ℝ (fun z => (chartAt (Coordinates 2) (e x))
        (e ((chartAt (Coordinates 2) x).symm z))) (chartAt (Coordinates 2) x x) (realBasis j)) i :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
        = LinearMap.toMatrix coordBasis coordBasis (L : V →ₗ[ℝ] V) := by
      ext i j
      rw [hD, LinearMap.toMatrix_apply, coordBasis_apply, coordBasis_repr]
      rfl
    have h9 := LinearMap.det_toMatrix coordBasis (L : V →ₗ[ℝ] V)
    rw [← h9, ← hA] at hdet
    exact hdet

/-! ## Rigidity of holomorphic and antiholomorphic maps -/

theorem liouville_aux (H : V → V) (A : V → V →L[ℂ] V) (hH : ∀ z, HasFDerivAt H (A z) z)
    (hA : ∀ z, ∀ l ∈ Lat β, A (z + l) = A z) : ∀ z, A z = A 0 := by
  have hc : Continuous H := continuous_iff_continuousAt.2 fun z => (hH z).continuousAt
  have hper : ∀ l ∈ Lat β, ∀ z, H (z + l) - H z = H (0 + l) - H 0 := by
    intro l hl z
    have hk : ∀ z, HasFDerivAt (fun z => H (z + l) - H z) (0 : V →L[ℂ] V) z := fun z => by
      have h1 := ((hasFDerivAt_comp_add_right l).2 (hH (z + l))).sub (hH z)
      rw [hA z l hl, sub_self] at h1
      exact h1
    exact is_const_of_fderiv_eq_zero (𝕜 := ℂ) (fun z => (hk z).differentiableAt) (fun z => (hk z).fderiv) z 0
  have hbd : ∀ R : ℝ, ∃ K, ∀ z, ∀ a ∈ Metric.closedBall (0 : V) R, ‖H (z + a) - H z‖ ≤ K := by
    intro R
    have hK : IsCompact (closure (ZSpan.fundamentalDomain β) ×ˢ Metric.closedBall (0 : V) R) :=
      (ZSpan.fundamentalDomain_isBounded β).isCompact_closure.prod (isCompact_closedBall _ _)
    obtain ⟨K, hK'⟩ := hK.exists_bound_of_continuousOn
      (f := fun q : V × V => H (q.1 + q.2) - H q.1) (by fun_prop)
    refine ⟨K, fun z a ha => ?_⟩
    have hl : ((ZSpan.floor β z : V)) ∈ Lat β := (ZSpan.floor β z).2
    have hz : z = ZSpan.fract β z + (ZSpan.floor β z : V) := by
      rw [ZSpan.fract_apply, sub_add_cancel]
    have h1 := hK' (ZSpan.fract β z, a) ⟨subset_closure (ZSpan.fract_mem_fundamentalDomain β z), ha⟩
    have h2 := hper _ hl (ZSpan.fract β z + a)
    have h3 := hper _ hl (ZSpan.fract β z)
    rw [← hz] at h3
    rw [add_right_comm, ← hz] at h2
    have h4 : H (z + a) - H z = H (ZSpan.fract β z + a) - H (ZSpan.fract β z) := by
      rw [← h3] at h2
      rw [sub_eq_sub_iff_sub_eq_sub]
      exact h2
    rw [h4]
    exact h1
  have hlin : ∀ w, H w = H 0 + A 0 w := by
    intro w
    obtain ⟨K, hK⟩ := hbd ‖w‖
    have hg : ∀ t : ℂ, HasDerivAt (fun t : ℂ => H (t • w)) (A (t • w) w) t := fun t => by
      have h1 : HasDerivAt (fun t : ℂ => t • w) w t := by
        simpa using (hasDerivAt_id t).smul_const w
      exact (hH (t • w)).comp_hasDerivAt t h1
    have hgd : Differentiable ℂ (fun t : ℂ => H (t • w)) := fun t => (hg t).differentiableAt
    have hb : ∀ t : ℂ, ‖deriv (fun t : ℂ => H (t • w)) t‖ ≤ K := by
      intro t
      have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := t) (R := 1) (C := K)
        (f := fun s : ℂ => H (s • w) - H (t • w)) one_pos
        (hgd.sub_const _).diffContOnCl (fun s hs => by
          have h2 := hK (t • w) ((s - t) • w) (by
            rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_iff_norm.1 hs, one_mul])
          rwa [← add_smul, add_sub_cancel] at h2)
      rwa [deriv_sub_const, div_one] at h1
    have hdd : Differentiable ℂ (deriv (fun t : ℂ => H (t • w))) :=
      differentiableOn_univ.1 (hgd.differentiableOn.deriv isOpen_univ)
    have hconst : ∀ t : ℂ, A (t • w) w = A 0 w := fun t => by
      have h1 := hdd.apply_eq_apply_of_bounded
        ((Metric.isBounded_closedBall (x := (0 : V)) (r := K)).subset (by
          rintro _ ⟨t, rfl⟩
          rw [mem_closedBall_zero_iff]
          exact hb t)) t 0
      rwa [(hg t).deriv, (hg 0).deriv, zero_smul] at h1
    have h5 : ∀ t : ℂ, HasDerivAt (fun t : ℂ => H (t • w) - t • A 0 w) 0 t := fun t => by
      have h1 : HasDerivAt (fun t : ℂ => t • A 0 w) (A 0 w) t := by
        simpa using (hasDerivAt_id t).smul_const (A 0 w)
      have h2 := (hg t).sub h1
      rwa [hconst t, sub_self] at h2
    have h6 := is_const_of_deriv_eq_zero (fun t => (h5 t).differentiableAt) (fun t => (h5 t).deriv) 1 0
    simp only [one_smul, zero_smul, sub_zero] at h6
    rw [← h6, sub_add_cancel]
  intro z
  have h7 : HasFDerivAt H (A 0) z := by
    have h8 : H = fun w => H 0 + A 0 w := funext hlin
    rw [h8]
    exact (A 0).hasFDerivAt.const_add _
  exact (hH z).unique h7

theorem smul_split (c : ℂ) (a : V) : c • a = c.re • a + c.im • (Complex.I • a) := by
  ext k
  apply Complex.ext <;> simp [sub_eq_add_neg]

def cplx (D : V →L[ℝ] V) (h : ∀ a, D (Complex.I • a) = Complex.I • D a) : V →L[ℂ] V where
  toFun := D
  map_add' := map_add D
  map_smul' c a := by
    rw [smul_split, map_add, map_smul, map_smul, h, ← smul_split]
    rfl
  cont := D.continuous

theorem exists_twist (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ M : V ≃L[ℝ] V, ∀ a, M (Complex.I • a) = ε • Complex.I • M a := by
  rcases hε with rfl | rfl
  · exact ⟨ContinuousLinearEquiv.refl ℝ V, fun a => by simp⟩
  · refine ⟨(LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 2 => Complex.conjLIE)).toContinuousLinearEquiv, fun a => ?_⟩
    ext k
    simp

/-- the derivative of `f`, with its type written on the model space -/
abbrev dR (f : Tor.{u} β → Tor.{v} β') (x : Tor.{u} β) : V →L[ℝ] V := mfderiv (realModel 2) (realModel 2) f x

theorem rigid (f : Tor.{u} β → Tor.{v} β') (hd : MDifferentiable (realModel 2) (realModel 2) f) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (h : ∀ (x : Tor.{u} β) (a : V), dR β β' f x (Complex.I • a) = ε • Complex.I • dR β β' f x a) :
    ∃ L : V →L[ℝ] V, (∀ a, L (Complex.I • a) = ε • Complex.I • L a) ∧ (∀ (x : Tor.{u} β) (a : V), (mfderiv (realModel 2) (realModel 2) f x a : V) = L a) ∧ ∀ z ∈ Lat β, L z ∈ Lat β' := by
  let D : Tor.{u} β → V →L[ℝ] V := fun x => mfderiv (realModel 2) (realModel 2) f x
  have hD : ∀ x a, D x (Complex.I • a) = ε • Complex.I • D x a := h
  obtain ⟨e₀, he₀⟩ := proj_surj β' (f (proj β 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (proj_cov.{v} β').existsUnique_continuousMap_lifts
    ⟨f ∘ proj β, hd.continuous.comp (proj_cont β)⟩ (0 : V) e₀ he₀
  have hF' : ∀ z, proj β' (F z) = f (proj β z) := fun z => congrFun hF z
  have hFD : ∀ z, HasFDerivAt F (D (proj β z)) z := by
    intro z
    obtain ⟨l, hl⟩ := cht_near β' (proj β' (F z)) (F z) (mem_chart_source _ _)
    have h1 := cht_hasMFDerivAt β' (proj β' (F z)) (f (proj β z)) (by
      rw [hF']; exact mem_chart_source _ _)
    have h2 := (h1.comp (proj β z) (hd (proj β z)).hasMFDerivAt).comp z (proj_mfderivR β z)
    have h3 : HasFDerivAt (fun y => cht β' (proj β' (F z)) (f (proj β y))) (D (proj β z)) z :=
      h2.hasFDerivAt
    refine (h3.sub_const l).congr_of_eventuallyEq ?_
    filter_upwards [F.continuous.continuousAt.eventually hl] with y hy
    rw [← hF', hy, add_sub_cancel_right]
  obtain ⟨M, hM⟩ := exists_twist ε hε
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hMD : ∀ x a, ((M : V →L[ℝ] V).comp (D x)) (Complex.I • a) = Complex.I • ((M : V →L[ℝ] V).comp (D x)) a := by
    intro x a
    change M (D x (Complex.I • a)) = Complex.I • M (D x a)
    rw [hD, map_smul, hM, smul_smul, hεε, one_smul]
  have h1 := liouville_aux β (fun z => M (F z)) (fun z => cplx _ (hMD (proj β z)))
    (fun z => by
      have h2 : HasFDerivAt (fun z => M (F z)) ((M : V →L[ℝ] V).comp (D (proj β z))) z :=
        M.hasFDerivAt.comp z (hFD z)
      exact hasFDerivAt_of_restrictScalars ℝ (f' := cplx _ (hMD (proj β z))) h2 rfl)
    (fun z l hl => by
      have h2 : proj β (z + l) = proj β z := by
        rw [proj_eq, add_sub_cancel_left]; exact hl
      ext a : 1
      change M (D (proj β (z + l)) a) = M (D (proj β z) a)
      rw [h2])
  have h3 : ∀ x, D x = D (proj β 0) := by
    intro x
    obtain ⟨z, rfl⟩ := proj_surj β x
    ext a : 1
    exact M.injective (congrArg (fun B : V →L[ℂ] V => B a) (h1 z))
  refine ⟨D (proj β 0), hD _, fun x a => congrArg (fun B : V →L[ℝ] V => B a) (h3 x), fun z hz => ?_⟩
  have h4 : ∀ y, HasFDerivAt (fun y => F y - D (proj β 0) y) (0 : V →L[ℝ] V) y := fun y => by
    have h5 := (hFD y).sub (D (proj β 0)).hasFDerivAt
    rw [h3 (proj β y), sub_self] at h5
    exact h5
  have h6 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun z => (h4 z).differentiableAt) (fun z => (h4 z).fderiv) z 0
  have h7 : D (proj β 0) z = F z - F 0 := by
    simp only [map_zero, sub_zero] at h6
    rw [← h6, sub_sub_cancel]
  rw [h7, ← proj_eq.{v}, hF', hF']
  congr 1
  rw [proj_eq, sub_zero]
  exact hz

/-! ## Compact curves in a flat complex torus -/

/-- A compact Riemann surface with a holomorphic immersion into `V/Lat β`, written without the torus:
`s` is a set-theoretic lift, `D p` the derivative of local holomorphic lifts in the chart `ψ p`. -/
structure CurveData (W : Type u) [TopologicalSpace W] (β : Module.Basis (Fin 4) ℝ V) where
  ψ : W → OpenPartialHomeomorph W ℂ
  mem : ∀ p, p ∈ (ψ p).source
  trans : ∀ p q, DifferentiableOn ℂ ((ψ p).symm.trans (ψ q)) ((ψ p).symm.trans (ψ q)).source
  D : W → ℂ → V
  D_diff : ∀ p, DifferentiableOn ℂ (D p) (ψ p).target
  D_ne : ∀ p, ∀ z ∈ (ψ p).target, D p z ≠ 0
  D_trans : ∀ p q, ∀ z ∈ ((ψ p).symm.trans (ψ q)).source,
    D p z = deriv ((ψ p).symm.trans (ψ q)) z • D q (((ψ p).symm.trans (ψ q)) z)
  s : W → V
  lift : ∀ p, ∀ z ∈ (ψ p).target, ∃ F : ℂ → V, ∀ᶠ y in 𝓝 z,
    HasDerivAt F (D p y) y ∧ ∃ n : Fin 4 → ℤ, F y = s ((ψ p).symm y) + ∑ i, n i • β i

namespace CurveData
variable {β} {W : Type u} [TopologicalSpace W] (C : CurveData W β)

/-- unit tangent vector, well defined up to a phase -/
def unit (w : W) : V := ((‖C.D w (C.ψ w w)‖⁻¹ : ℝ) : ℂ) • C.D w (C.ψ w w)

/-- `σ` is the area measure of the immersion -/
def IsArea [MeasurableSpace W] (σ : Measure W) : Prop :=
  ∀ p, ∀ A : Set W, MeasurableSet A → A ⊆ (C.ψ p).source →
    σ A = ∫⁻ z in C.ψ p '' A, ENNReal.ofReal (‖C.D p z‖ ^ 2)

/-! ### Chart changes -/

theorem image_meas [MeasurableSpace W] [BorelSpace W] (e : OpenPartialHomeomorph W ℂ) {A : Set W}
    (hA : MeasurableSet A) (hs : A ⊆ e.source) : MeasurableSet (e '' A) := by
  have hc : Continuous (fun x : e.target => e.symm x) :=
    e.continuousOn_symm.comp_continuous continuous_subtype_val (fun x => x.2)
  have h2 := e.open_target.measurableSet.subtype_image (hc.measurable hA)
  convert h2 using 1
  rw [e.image_eq_target_inter_inv_preimage hs]
  ext z
  simp [and_comm]

theorem det_c (f : ℂ →L[ℂ] ℂ) : (f.restrictScalars ℝ).det = ‖f 1‖ ^ 2 := by
  change LinearMap.det ((f : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, LinearMap.det_ring, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]
  rfl

theorem tau_src (p q : W) {w : W} (hp : w ∈ (C.ψ p).source) (hq : w ∈ (C.ψ q).source) :
    C.ψ p w ∈ ((C.ψ p).symm.trans (C.ψ q)).source := by
  simp [hp, hq]

theorem tau_app (p q : W) {w : W} (hp : w ∈ (C.ψ p).source) :
    ((C.ψ p).symm.trans (C.ψ q)) (C.ψ p w) = C.ψ q w := by
  simp [hp]

theorem tau_deriv (p q : W) {z : ℂ} (hz : z ∈ ((C.ψ p).symm.trans (C.ψ q)).source) :
    HasFDerivAt ((C.ψ p).symm.trans (C.ψ q))
      ((fderiv ℂ ((C.ψ p).symm.trans (C.ψ q)) z).restrictScalars ℝ) z :=
  (((C.trans p q).differentiableAt
    (((C.ψ p).symm.trans (C.ψ q)).open_source.mem_nhds hz)).hasFDerivAt).restrictScalars ℝ

theorem chart_change [MeasurableSpace W] [BorelSpace W] (p q : W) {A : Set W} (hA : MeasurableSet A)
    (hp : A ⊆ (C.ψ p).source) (hq : A ⊆ (C.ψ q).source) :
    ∫⁻ z in C.ψ q '' A, ENNReal.ofReal (‖C.D q z‖ ^ 2)
      = ∫⁻ z in C.ψ p '' A, ENNReal.ofReal (‖C.D p z‖ ^ 2) := by
  have h1 : C.ψ q '' A = ((C.ψ p).symm.trans (C.ψ q)) '' (C.ψ p '' A) := by
    rw [Set.image_image]
    exact Set.image_congr (fun w hw => (C.tau_app p q (hp hw)).symm)
  have hsub : C.ψ p '' A ⊆ ((C.ψ p).symm.trans (C.ψ q)).source := by
    rintro _ ⟨w, hw, rfl⟩
    exact C.tau_src p q (hp hw) (hq hw)
  have hm := image_meas (C.ψ p) hA hp
  rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun z hz => (C.tau_deriv p q (hsub hz)).hasFDerivWithinAt)
    (((C.ψ p).symm.trans (C.ψ q)).injOn.mono hsub)]
  apply setLIntegral_congr_fun hm
  intro z hz
  have h2 := C.D_trans p q z (hsub hz)
  simp only
  rw [det_c, h2, ← ENNReal.ofReal_mul (abs_nonneg _), norm_smul, mul_pow, abs_of_nonneg (by positivity)]
  rfl

/-! ### The area measure -/

/-- area measure of one chart -/
def nu [MeasurableSpace W] (p : W) : Measure W :=
  Measure.map (C.ψ p).symm ((volume.restrict (C.ψ p).target).withDensity
    (fun z => ENNReal.ofReal (‖C.D p z‖ ^ 2)))

theorem symm_aem [MeasurableSpace W] [BorelSpace W] (p : W) :
    AEMeasurable (C.ψ p).symm ((volume.restrict (C.ψ p).target).withDensity
    (fun z => ENNReal.ofReal (‖C.D p z‖ ^ 2))) :=
  ((C.ψ p).continuousOn_symm.aemeasurable (C.ψ p).open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem nu_apply [MeasurableSpace W] [BorelSpace W] (p : W) {A : Set W} (hA : MeasurableSet A) :
    C.nu p A = ∫⁻ z in C.ψ p '' (A ∩ (C.ψ p).source), ENNReal.ofReal (‖C.D p z‖ ^ 2) := by
  rw [nu, Measure.map_apply_of_aemeasurable (C.symm_aem p) hA, withDensity_apply',
    Measure.restrict_restrict' (C.ψ p).open_target.measurableSet,
    (C.ψ p).image_eq_target_inter_inv_preimage Set.inter_subset_right]
  congr 2
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1, (C.ψ p).map_target h2⟩
  · rintro ⟨h1, h2, _⟩
    exact ⟨h2, h1⟩

theorem nu_local [MeasurableSpace W] [BorelSpace W] (p : W) :
    ∃ U : Set W, IsOpen U ∧ p ∈ U ∧ U ⊆ (C.ψ p).source ∧ C.nu p U < ⊤ := by
  have hz : C.ψ p p ∈ (C.ψ p).target := (C.ψ p).map_source (C.mem p)
  have hT := (C.ψ p).open_target.mem_nhds hz
  have hc : ContinuousAt (fun z => ‖C.D p z‖) (C.ψ p p) :=
    ((C.D_diff p).continuousOn.continuousAt hT).norm
  have hev : ∀ᶠ z in 𝓝 (C.ψ p p), ‖C.D p z‖ < ‖C.D p (C.ψ p p)‖ + 1 :=
    hc.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hU : IsOpen ((C.ψ p).source ∩ C.ψ p ⁻¹' Metric.ball (C.ψ p p) r) :=
    (C.ψ p).isOpen_inter_preimage Metric.isOpen_ball
  refine ⟨_, hU, ⟨C.mem p, Metric.mem_ball_self hr⟩, Set.inter_subset_left, ?_⟩
  rw [C.nu_apply p hU.measurableSet]
  calc _ ≤ ∫⁻ z in Metric.ball (C.ψ p p) r, ENNReal.ofReal (‖C.D p z‖ ^ 2) := by
        apply lintegral_mono_set
        rintro _ ⟨w, hw, rfl⟩
        exact hw.1.2
    _ ≤ ∫⁻ z in Metric.ball (C.ψ p p) r, ENNReal.ofReal ((‖C.D p (C.ψ p p)‖ + 1) ^ 2) := by
        apply setLIntegral_mono measurable_const
        intro z hz
        apply ENNReal.ofReal_le_ofReal
        have := hball z hz
        gcongr
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem exists_area [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W] :
    ∃ σ : Measure W, IsFiniteMeasure σ ∧ C.IsArea σ := by
  have key : ∃ S' : Set W, MeasurableSet S' ∧ Set.univ ⊆ S' ∧ ∃ σ : Measure W, IsFiniteMeasure σ ∧
      ∀ q, ∀ A : Set W, MeasurableSet A → A ⊆ S' → A ⊆ (C.ψ q).source →
        σ A = ∫⁻ z in C.ψ q '' A, ENNReal.ofReal (‖C.D q z‖ ^ 2) := by
    refine IsCompact.induction_on (p := fun S => ∃ S' : Set W, MeasurableSet S' ∧ S ⊆ S' ∧
      ∃ σ : Measure W, IsFiniteMeasure σ ∧
      ∀ q, ∀ A : Set W, MeasurableSet A → A ⊆ S' → A ⊆ (C.ψ q).source →
        σ A = ∫⁻ z in C.ψ q '' A, ENNReal.ofReal (‖C.D q z‖ ^ 2)) isCompact_univ ?_ ?_ ?_ ?_
    · refine ⟨∅, MeasurableSet.empty, subset_rfl, 0, inferInstance, ?_⟩
      intro q A _ hA _
      have : A = ∅ := Set.subset_empty_iff.1 hA
      subst this
      simp
    · rintro S T hST ⟨S', h1, h2, h3⟩
      exact ⟨S', h1, hST.trans h2, h3⟩
    · rintro S T ⟨S', hS1, hS2, σ, hσ, hS3⟩ ⟨T', hT1, hT2, ρ, hρ, hT3⟩
      refine ⟨S' ∪ T', hS1.union hT1, Set.union_subset_union hS2 hT2,
        σ.restrict S' + ρ.restrict S'ᶜ, inferInstance, ?_⟩
      intro q A hA hAS hAq
      have hi : Set.InjOn (C.ψ q) A := (C.ψ q).injOn.mono hAq
      have e1 : C.ψ q '' A = C.ψ q '' (A ∩ S') ∪ C.ψ q '' (A ∩ S'ᶜ) := by
        rw [← Set.image_union, Set.inter_union_compl]
      have hd : Disjoint (C.ψ q '' (A ∩ S')) (C.ψ q '' (A ∩ S'ᶜ)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        have := hi hb.1 ha.1 hab
        subst this
        exact hb.2 ha.2
      rw [Measure.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
        hS3 q _ (hA.inter hS1) Set.inter_subset_right (Set.inter_subset_left.trans hAq),
        hT3 q _ (hA.inter hS1.compl) ?_ (Set.inter_subset_left.trans hAq), e1,
        lintegral_union (image_meas _ (hA.inter hS1.compl) (Set.inter_subset_left.trans hAq)) hd]
      rintro w ⟨h1, h2⟩
      exact (hAS h1).resolve_left h2
    · intro p _
      obtain ⟨U, hU, hpU, hUs, hfin⟩ := C.nu_local p
      refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU), U, hU.measurableSet, subset_rfl,
        (C.nu p).restrict U, ⟨by simpa using hfin⟩, ?_⟩
      intro q A hA hAU hAq
      rw [Measure.restrict_apply hA, Set.inter_eq_left.2 hAU, C.nu_apply p hA,
        Set.inter_eq_left.2 (hAU.trans hUs)]
      exact C.chart_change q p hA hAq (hAU.trans hUs)
  obtain ⟨S', _, hS', σ, hσ, h⟩ := key
  exact ⟨σ, hσ, fun p A hA hAp => h p A hA ((Set.subset_univ A).trans hS') hAp⟩

theorem dens_aem (p : W) : AEMeasurable (fun z => ENNReal.ofReal (‖C.D p z‖ ^ 2))
    (volume.restrict (C.ψ p).target) :=
  (((C.D_diff p).continuousOn.norm.pow 2).aemeasurable (C.ψ p).open_target.measurableSet).ennreal_ofReal

theorem area_ne_zero [Nonempty W] [MeasurableSpace W] [BorelSpace W] (σ : Measure W) (h : C.IsArea σ) :
    σ ≠ 0 := by
  rintro rfl
  obtain ⟨p⟩ := ‹Nonempty W›
  have h1 := h p (C.ψ p).source (C.ψ p).open_source.measurableSet subset_rfl
  rw [(C.ψ p).image_source_eq_target] at h1
  have h2 := (lintegral_eq_zero_iff' (C.dens_aem p)).1 (by simpa using h1.symm)
  rw [Filter.EventuallyEq, ae_restrict_iff' (C.ψ p).open_target.measurableSet] at h2
  have h3 : volume (C.ψ p).target = 0 := by
    apply measure_mono_null _ (ae_iff.1 h2)
    intro z hz
    have : 0 < ‖C.D p z‖ := norm_pos_iff.2 (C.D_ne p z hz)
    intro h4
    have h5 := ENNReal.ofReal_eq_zero.1 (h4 hz)
    have : 0 < ‖C.D p z‖ ^ 2 := by positivity
    linarith
  exact ((C.ψ p).open_target.measure_pos volume ⟨_, (C.ψ p).map_source (C.mem p)⟩).ne' h3

theorem area_restrict [MeasurableSpace W] [BorelSpace W] (σ : Measure W) (h : C.IsArea σ) (p : W) :
    σ.restrict (C.ψ p).source = C.nu p := by
  ext A hA
  rw [Measure.restrict_apply hA, C.nu_apply p hA]
  exact h p _ (hA.inter (C.ψ p).open_source.measurableSet) Set.inter_subset_right

/-! ### The plane -/

theorem int_fderiv_zero (g : ℂ → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : ℂ) :
    ∫ z, fderiv ℝ g z v = 0 := by
  have hi : Integrable (fun z => fderiv ℝ g z v) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ => (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hi)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => (hg.differentiable one_ne_zero) z)
  simpa using h

theorem flat_stokes (ξ : V →L[ℝ] ℝ) {U K : Set ℂ} (hU : IsOpen U) (D : ℂ → V)
    (hD : DifferentiableOn ℂ D U) (k : ℂ → ℝ) (hk : ContDiff ℝ 1 k) (hK : IsCompact K) (hKU : K ⊆ U)
    (hz : ∀ z, z ∉ K → k z = 0) :
    ∫ z, (fderiv ℝ k z 1 * ξ (Complex.I • D z) - fderiv ℝ k z Complex.I * ξ (D z)) = 0 := by
  have hev : ∀ z, z ∉ K → k =ᶠ[𝓝 z] fun _ => 0 := fun z hzK => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy using hz y hy
  have hc : ∀ η : V →L[ℝ] ℝ, ContDiff ℝ 1 (fun z => k z * η (D z)) := by
    intro η
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U
    · have h1 : ContDiffAt ℝ 1 D z :=
        ((hD.contDiffOn hU (n := 1)).contDiffAt (hU.mem_nhds hzU)).restrict_scalars ℝ
      exact hk.contDiffAt.mul (η.contDiff.contDiffAt.comp z h1)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev z (fun h => hzU (hKU h))] with y hy
      simp [hy]
  have hs : ∀ η : V →L[ℝ] ℝ, HasCompactSupport (fun z => k z * η (D z)) := by
    intro η
    exact HasCompactSupport.intro hK (fun z hzK => by simp [hz z hzK])
  have hd : ∀ (η : V →L[ℝ] ℝ) (z v : ℂ), z ∈ U → fderiv ℝ (fun z => k z * η (D z)) z v
      = fderiv ℝ k z v * η (D z) + k z * η (v • deriv D z) := by
    intro η z v hzU
    have h1 : HasFDerivAt D ((fderiv ℂ D z).restrictScalars ℝ) z :=
      ((hD.differentiableAt (hU.mem_nhds hzU)).hasFDerivAt).restrictScalars ℝ
    have h2 : HasFDerivAt (fun z => η (D z)) (η.comp ((fderiv ℂ D z).restrictScalars ℝ)) z :=
      η.hasFDerivAt.comp z h1
    have h3 := ((hk.differentiable one_ne_zero) z).hasFDerivAt.mul h2
    have h4 : fderiv ℂ D z v = v • deriv D z := fderiv_eq_smul_deriv _
    have h5 := congrArg (fun L => L v) h3.fderiv
    refine Eq.trans h5 ?_
    simp [h4]
    ring
  let η : V →L[ℝ] ℝ := ξ.comp ((Complex.I • (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ)
  have hη : ∀ a, η a = ξ (Complex.I • a) := fun a => rfl
  have hi : ∀ (η : V →L[ℝ] ℝ) (v : ℂ), Integrable (fun z => fderiv ℝ (fun z => k z * η (D z)) z v) :=
    fun η v => (((hc η).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hs η).fderiv_apply (𝕜 := ℝ) v)
  have h0 : (fun z => fderiv ℝ k z 1 * ξ (Complex.I • D z) - fderiv ℝ k z Complex.I * ξ (D z))
      = fun z => fderiv ℝ (fun z => k z * η (D z)) z 1 - fderiv ℝ (fun z => k z * ξ (D z)) z Complex.I := by
    funext z
    by_cases hzU : z ∈ U
    · rw [hd _ _ _ hzU, hd _ _ _ hzU, hη, hη, one_smul]
      ring
    · have hzK := hev z (fun h => hzU (hKU h))
      have e : ∀ η : V →L[ℝ] ℝ, (fun z => k z * η (D z)) =ᶠ[𝓝 z] fun _ => 0 := by
        intro η
        filter_upwards [hzK] with y hy
        simp [hy]
      rw [hzK.fderiv_eq, (e η).fderiv_eq, (e ξ).fderiv_eq]
      simp
  rw [h0, integral_sub (hi _ _) (hi _ _), int_fderiv_zero _ (hc _) (hs _),
    int_fderiv_zero _ (hc _) (hs _), sub_zero]

/-! ### Functions smooth in every chart and the form `dh ∧ ξ` -/

/-- smooth in every chart -/
def Sm (h : W → ℝ) : Prop :=
  ∀ p, ContDiffOn ℝ ∞ (fun z => h ((C.ψ p).symm z)) (C.ψ p).target

/-- `dh ∧ ξ` in the chart `p` -/
def om (ξ : V →L[ℝ] ℝ) (h : W → ℝ) (p : W) (z : ℂ) : ℝ :=
  fderiv ℝ (fun z => h ((C.ψ p).symm z)) z 1 * ξ (Complex.I • C.D p z)
    - fderiv ℝ (fun z => h ((C.ψ p).symm z)) z Complex.I * ξ (C.D p z)

/-- `dh ∧ ξ` relative to the area -/
def wedge (ξ : V →L[ℝ] ℝ) (h : W → ℝ) (w : W) : ℝ :=
  C.om ξ h w (C.ψ w w) / ‖C.D w (C.ψ w w)‖ ^ 2

variable {C} in
theorem Sm.diff {h : W → ℝ} (hh : C.Sm h) (p : W) {z : ℂ} (hz : z ∈ (C.ψ p).target) :
    DifferentiableAt ℝ (fun z => h ((C.ψ p).symm z)) z :=
  ((hh p).contDiffAt ((C.ψ p).open_target.mem_nhds hz)).differentiableAt (by simp)

theorem wedge_alg (L : ℂ →L[ℝ] ℝ) (ξ : V →L[ℝ] ℝ) (a : ℂ) (d : V) :
    L a * ξ (Complex.I • a • d) - L (Complex.I * a) * ξ (a • d)
      = ‖a‖ ^ 2 * (L 1 * ξ (Complex.I • d) - L Complex.I * ξ d) := by
  obtain ⟨x, y⟩ := a
  have h1 : (⟨x, y⟩ : ℂ) = x • (1 : ℂ) + y • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : Complex.I * (⟨x, y⟩ : ℂ) = x • Complex.I + (-y) • (1 : ℂ) := by
    apply Complex.ext <;> simp
  have h3 : ∀ b : ℂ, ∀ s t : ℝ, b = s • (1 : ℂ) + t • Complex.I → b • d = s • d + t • (Complex.I • d) := by
    rintro b s t rfl
    rw [add_smul, smul_assoc, smul_assoc, one_smul]
  have h4 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  rw [h4, smul_smul, h3 _ (-y) x (by rw [h2, add_comm]), h3 _ x y h1, h2, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem wedge_eq (ξ : V →L[ℝ] ℝ) {h : W → ℝ} (hh : C.Sm h) (p : W) {w : W} (hw : w ∈ (C.ψ p).source) :
    C.wedge ξ h w = C.om ξ h p (C.ψ p w) / ‖C.D p (C.ψ p w)‖ ^ 2 := by
  have hz := C.tau_src w p (C.mem w) hw
  have hzt : C.ψ w w ∈ (C.ψ w).target := (C.ψ w).map_source (C.mem w)
  have hta := C.tau_app w p (C.mem w)
  have hDt := C.D_trans w p _ hz
  have hne := C.D_ne w _ hzt
  have hder := C.tau_deriv w p hz
  have hev : (fun y => h ((C.ψ w).symm y)) =ᶠ[𝓝 (C.ψ w w)]
      (fun y => h ((C.ψ p).symm y)) ∘ ((C.ψ w).symm.trans (C.ψ p)) := by
    filter_upwards [((C.ψ w).symm.trans (C.ψ p)).open_source.mem_nhds hz] with y hy
    have hy2 : (C.ψ w).symm y ∈ (C.ψ p).source := by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.2
    simp [hy2]
  have hL := (hh.diff p ((C.ψ p).map_source hw)).hasFDerivAt
  rw [← hta] at hL
  have hcomp := ((hL.comp _ hder).congr_of_eventuallyEq hev).fderiv
  have hv : ∀ v : ℂ, fderiv ℝ (fun y => h ((C.ψ w).symm y)) (C.ψ w w) v
      = fderiv ℝ (fun y => h ((C.ψ p).symm y)) (C.ψ p w)
        (v * deriv ((C.ψ w).symm.trans (C.ψ p)) (C.ψ w w)) := by
    intro v
    rw [hcomp, hta]
    simp
  rw [hta] at hDt
  unfold wedge om
  rw [hv, hv, one_mul, hDt, wedge_alg, norm_smul, mul_pow]
  rw [hDt] at hne
  have h5 : ‖deriv ((C.ψ w).symm.trans (C.ψ p)) (C.ψ w w)‖ ^ 2 ≠ 0 := by
    have := (smul_ne_zero_iff.1 hne).1
    positivity
  rw [mul_div_mul_left _ _ h5]

theorem om_cont (ξ : V →L[ℝ] ℝ) {h : W → ℝ} (hh : C.Sm h) (p : W) :
    ContinuousOn (C.om ξ h p) (C.ψ p).target := by
  have h1 := (hh p).continuousOn_fderiv_of_isOpen (C.ψ p).open_target (by simp)
  have h2 := (C.D_diff p).continuousOn
  have h3 : ContinuousOn (fun z => ξ (C.D p z)) (C.ψ p).target := ξ.continuous.comp_continuousOn h2
  have h4 : ContinuousOn (fun z => Complex.I • C.D p z) (C.ψ p).target :=
    (continuous_const_smul Complex.I).comp_continuousOn h2
  have h5 : ContinuousOn (fun z => ξ (Complex.I • C.D p z)) (C.ψ p).target :=
    ξ.continuous.comp_continuousOn h4
  have h6 : ∀ v : ℂ, ContinuousOn (fun z => fderiv ℝ (fun z => h ((C.ψ p).symm z)) z v)
      (C.ψ p).target := fun v => h1.clm_apply continuousOn_const
  exact ((h6 1).mul h5).sub ((h6 Complex.I).mul h3)

theorem wedge_cont (ξ : V →L[ℝ] ℝ) {h : W → ℝ} (hh : C.Sm h) : Continuous (C.wedge ξ h) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hz : C.ψ p p ∈ (C.ψ p).target := (C.ψ p).map_source (C.mem p)
  have hT := (C.ψ p).open_target.mem_nhds hz
  have h1 : ContinuousAt (fun z => C.om ξ h p z / ‖C.D p z‖ ^ 2) (C.ψ p p) :=
    ((C.om_cont ξ hh p).continuousAt hT).div
      ((((C.D_diff p).continuousOn.continuousAt hT).norm).pow 2)
      (by have := C.D_ne p _ hz; positivity)
  have h2 : ContinuousAt (fun w => C.om ξ h p (C.ψ p w) / ‖C.D p (C.ψ p w)‖ ^ 2) p :=
    ContinuousAt.comp (f := C.ψ p) h1 ((C.ψ p).continuousAt (C.mem p))
  refine h2.congr ?_
  filter_upwards [(C.ψ p).open_source.mem_nhds (C.mem p)] with w hw
  exact (C.wedge_eq ξ hh p hw).symm

theorem wedge_transfer [MeasurableSpace W] [BorelSpace W] (σ : Measure W) (hσ : C.IsArea σ)
    (ξ : V →L[ℝ] ℝ) {h : W → ℝ} (hh : C.Sm h) (p : W)
    (hz : ∀ w, w ∉ (C.ψ p).source → C.wedge ξ h w = 0) :
    ∫ w, C.wedge ξ h w ∂σ = ∫ z in (C.ψ p).target, C.om ξ h p z := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, C.area_restrict σ hσ, nu,
    integral_map (C.symm_aem p) (C.wedge_cont ξ hh).measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (C.dens_aem p) (by simp)]
  apply setIntegral_congr_fun (C.ψ p).open_target.measurableSet
  intro z hzt
  have h1 := C.wedge_eq ξ hh p ((C.ψ p).map_target hzt)
  rw [(C.ψ p).right_inv hzt] at h1
  have h2 : ‖C.D p z‖ ^ 2 ≠ 0 := by have := C.D_ne p _ hzt; positivity
  simp only
  rw [h1, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_div_cancel₀ _ h2]

theorem stokes_local [T2Space W] [MeasurableSpace W] [BorelSpace W] (σ : Measure W) (hσ : C.IsArea σ)
    (ξ : V →L[ℝ] ℝ) {h : W → ℝ} (hh : C.Sm h) (p : W) (K : Set ℂ) (hK : IsCompact K)
    (hKt : K ⊆ (C.ψ p).target) (hz : ∀ w, ¬ (w ∈ (C.ψ p).source ∧ C.ψ p w ∈ K) → h w = 0) :
    ∫ w, C.wedge ξ h w ∂σ = 0 := by
  classical
  have hcl : IsClosed ((C.ψ p).symm '' K) :=
    (hK.image_of_continuousOn ((C.ψ p).continuousOn_symm.mono hKt)).isClosed
  rw [C.wedge_transfer σ hσ ξ hh p ?_]
  · let k : ℂ → ℝ := fun z => if z ∈ (C.ψ p).target then h ((C.ψ p).symm z) else 0
    have hk0 : ∀ z, z ∉ K → k z = 0 := by
      intro z hzK
      by_cases hzt : z ∈ (C.ψ p).target
      · simp only [k, if_pos hzt]
        apply hz
        rintro ⟨_, h2⟩
        rw [(C.ψ p).right_inv hzt] at h2
        exact hzK h2
      · simp only [k, if_neg hzt]
    have hke : ∀ z ∈ (C.ψ p).target, k =ᶠ[𝓝 z] fun z => h ((C.ψ p).symm z) := by
      intro z hzt
      filter_upwards [(C.ψ p).open_target.mem_nhds hzt] with y hy
      simp only [k, if_pos hy]
    have hk : ContDiff ℝ 1 k := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzt : z ∈ (C.ψ p).target
      · exact (((hh p).contDiffAt ((C.ψ p).open_target.mem_nhds hzt)).of_le
          (by simp)).congr_of_eventuallyEq (hke z hzt)
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun h => hzt (hKt h))] with y hy
          using hk0 y hy
    refine Eq.trans ?_ (flat_stokes ξ (C.ψ p).open_target (C.D p) (C.D_diff p) k hk hK hKt hk0)
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (C.ψ p).target) ?_)
    · apply setIntegral_congr_fun (C.ψ p).open_target.measurableSet
      intro z hzt
      simp only [om]
      rw [(hke z hzt).fderiv_eq]
    · intro z hzt
      have : k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun h => hzt (hKt h))] with y hy
          using hk0 y hy
      rw [this.fderiv_eq]
      simp
  · intro w hw
    have hwK : w ∉ (C.ψ p).symm '' K := by
      rintro ⟨z, hzK, rfl⟩
      exact hw ((C.ψ p).map_target (hKt hzK))
    have hzt : C.ψ w w ∈ (C.ψ w).target := (C.ψ w).map_source (C.mem w)
    have hc : ContinuousAt (C.ψ w).symm (C.ψ w w) := (C.ψ w).continuousAt_symm hzt
    have hev : (fun z => h ((C.ψ w).symm z)) =ᶠ[𝓝 (C.ψ w w)] fun _ => 0 := by
      have : ((C.ψ p).symm '' K)ᶜ ∈ 𝓝 ((C.ψ w).symm (C.ψ w w)) := by
        rw [(C.ψ w).left_inv (C.mem w)]
        exact hcl.isOpen_compl.mem_nhds hwK
      filter_upwards [hc this] with y hy
      apply hz
      rintro ⟨h1, h2⟩
      exact hy ⟨_, h2, (C.ψ p).left_inv h1⟩
    unfold wedge om
    rw [hev.fderiv_eq]
    simp

/-! ### Bumps and the global statement -/

theorem bump [T2Space W] (p : W) : ∃ b : W → ℝ, C.Sm b ∧ (∀ w, 0 ≤ b w) ∧ {w | 0 < b w} ∈ 𝓝 p ∧
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ (C.ψ p).target ∧
      ∀ w, ¬ (w ∈ (C.ψ p).source ∧ C.ψ p w ∈ K) → b w = 0 := by
  classical
  have hz : C.ψ p p ∈ (C.ψ p).target := (C.ψ p).map_source (C.mem p)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((C.ψ p).open_target.mem_nhds hz)
  let f : ContDiffBump (C.ψ p p) := ⟨r / 2, r, by positivity, by linarith⟩
  have hK : IsCompact (Metric.closedBall (C.ψ p p) r) := isCompact_closedBall _ _
  have hcl : IsClosed ((C.ψ p).symm '' (Metric.closedBall (C.ψ p p) r)) :=
    (hK.image_of_continuousOn ((C.ψ p).continuousOn_symm.mono hball)).isClosed
  have hf0 : ∀ z, z ∉ Metric.closedBall (C.ψ p p) r → f z = 0 := by
    intro z hz
    apply f.zero_of_le_dist
    rw [Metric.mem_closedBall, not_le] at hz
    exact hz.le
  let b : W → ℝ := fun w => if w ∈ (C.ψ p).source then f (C.ψ p w) else 0
  have hb0 : ∀ w, ¬ (w ∈ (C.ψ p).source ∧ C.ψ p w ∈ Metric.closedBall (C.ψ p p) r) → b w = 0 := by
    intro w hw
    by_cases h1 : w ∈ (C.ψ p).source
    · simp only [b, if_pos h1]
      exact hf0 _ (fun h2 => hw ⟨h1, h2⟩)
    · simp only [b, if_neg h1]
  refine ⟨b, ?_, ?_, ?_, _, hK, hball, hb0⟩
  · intro q z hzq
    apply ContDiffAt.contDiffWithinAt
    by_cases h1 : (C.ψ q).symm z ∈ (C.ψ p).source
    · have hsrc : z ∈ ((C.ψ q).symm.trans (C.ψ p)).source := by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨hzq, h1⟩
      have hO := ((C.ψ q).symm.trans (C.ψ p)).open_source
      have h2 : ContDiffAt ℝ ∞ ((C.ψ q).symm.trans (C.ψ p)) z :=
        (((C.trans q p).contDiffOn hO (n := ∞)).contDiffAt (hO.mem_nhds hsrc)).restrict_scalars ℝ
      have h3 : ContDiffAt ℝ ∞ (f ∘ ((C.ψ q).symm.trans (C.ψ p))) z :=
        (f.contDiff.contDiffAt).comp z h2
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hsrc] with y hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      have hy2 : (C.ψ q).symm y ∈ (C.ψ p).source := hy.2
      simp only [b, if_pos hy2]
      rfl
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h2 : ((C.ψ p).symm '' (Metric.closedBall (C.ψ p p) r))ᶜ ∈ 𝓝 ((C.ψ q).symm z) := by
        apply hcl.isOpen_compl.mem_nhds
        rintro ⟨y, hy, hyz⟩
        exact h1 (hyz ▸ (C.ψ p).map_target (hball hy))
      filter_upwards [((C.ψ q).continuousAt_symm hzq) h2] with y hy
      apply hb0
      rintro ⟨h3, h4⟩
      exact hy ⟨_, h4, (C.ψ p).left_inv h3⟩
  · intro w
    by_cases h1 : w ∈ (C.ψ p).source
    · simp only [b, if_pos h1]
      exact f.nonneg
    · simp only [b, if_neg h1, le_refl]
  · have h1 : (C.ψ p).source ∩ C.ψ p ⁻¹' Metric.ball (C.ψ p p) r ∈ 𝓝 p :=
      ((C.ψ p).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨C.mem p, Metric.mem_ball_self hr⟩
    filter_upwards [h1] with w hw
    simp only [b, if_pos hw.1]
    exact f.pos_of_mem_ball hw.2

theorem stokes_sm [CompactSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
    (σ : Measure W) [IsFiniteMeasure σ] (hσ : C.IsArea σ) (ξ : V →L[ℝ] ℝ) {h : W → ℝ} (hh : C.Sm h) :
    ∫ w, C.wedge ξ h w ∂σ = 0 := by
  choose b hb hb0 hbn K hK hKt hbK using C.bump
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p => {w | 0 < b p w}) (fun p _ => hbn p)
  have hS : ∀ w, 0 < ∑ p ∈ t, b p w := by
    intro w
    obtain ⟨p, hp, hw⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
    exact Finset.sum_pos' (fun p _ => hb0 p w) ⟨p, hp, hw⟩
  have hsm : ∀ p, C.Sm (fun w => b p w * (h w / ∑ p ∈ t, b p w)) := by
    intro p q
    exact (hb p q).mul ((hh q).div (ContDiffOn.sum (fun p _ => hb p q)) (fun z _ => (hS _).ne'))
  have hsum : ∀ w, h w = ∑ p ∈ t, b p w * (h w / ∑ p ∈ t, b p w) := by
    intro w
    rw [← Finset.sum_mul, mul_div_cancel₀ _ (hS w).ne']
  have hw : ∀ w, C.wedge ξ h w = ∑ p ∈ t, C.wedge ξ (fun w => b p w * (h w / ∑ p ∈ t, b p w)) w := by
    intro w
    have hzt : C.ψ w w ∈ (C.ψ w).target := (C.ψ w).map_source (C.mem w)
    have h1 : fderiv ℝ (fun z => h ((C.ψ w).symm z)) (C.ψ w w)
        = ∑ p ∈ t, fderiv ℝ (fun z => b p ((C.ψ w).symm z) * (h ((C.ψ w).symm z) /
          ∑ p ∈ t, b p ((C.ψ w).symm z))) (C.ψ w w) := by
      rw [← fderiv_fun_sum (fun p _ => (hsm p).diff w hzt)]
      congr 1
      funext z
      exact hsum _
    unfold wedge om
    rw [h1, sum_apply, sum_apply, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
  simp_rw [hw]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro p _
    refine C.stokes_local σ hσ ξ (hsm p) p (K p) (hK p) (hKt p) ?_
    intro w hw
    rw [hbK p w hw, zero_mul]
  · intro p _
    exact integrableOn_univ.1 ((C.wedge_cont ξ (hsm p)).continuousOn.integrableOn_compact isCompact_univ)

theorem stokes [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (σ : Measure W) [IsFiniteMeasure σ] (h : C.IsArea σ) (G : V → ℝ) (hG : ContDiff ℝ ∞ G)
    (hper : ∀ (z : V) (n : Fin 4 → ℤ), G (z + ∑ i, n i • β i) = G z) (ξ : V →L[ℝ] ℝ) :
    ∫ w, (fderiv ℝ G (C.s w) (C.unit w) * ξ (Complex.I • C.unit w)
      - fderiv ℝ G (C.s w) (Complex.I • C.unit w) * ξ (C.unit w)) ∂σ = 0 := by
  have hdG : Differentiable ℝ G := hG.differentiable (by simp)
  have hper' : ∀ (z : V) (n : Fin 4 → ℤ), fderiv ℝ G (z + ∑ i, n i • β i) = fderiv ℝ G z := by
    intro z n
    rw [← fderiv_comp_add_right]
    congr 1
    funext y
    exact hper y n
  have hsm : C.Sm (fun w => G (C.s w)) := by
    intro p z hz
    obtain ⟨F, hF⟩ := C.lift p z hz
    apply ContDiffAt.contDiffWithinAt
    have h1 : ContDiffAt ℂ ∞ F z := by
      obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 hF
      have : DifferentiableOn ℂ F U := fun y hy => (hU y hy).1.differentiableAt.differentiableWithinAt
      exact (this.contDiffOn hUo).contDiffAt (hUo.mem_nhds hzU)
    refine (hG.contDiffAt.comp z (h1.restrict_scalars ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hF] with y hy
    obtain ⟨n, hn⟩ := hy.2
    simp only [Function.comp, hn, hper]
  rw [← C.stokes_sm σ h ξ hsm]
  congr 1
  funext w
  have hz : C.ψ w w ∈ (C.ψ w).target := (C.ψ w).map_source (C.mem w)
  obtain ⟨F, hF⟩ := C.lift w _ hz
  have hev : (fun z => G (C.s ((C.ψ w).symm z))) =ᶠ[𝓝 (C.ψ w w)] G ∘ F := by
    filter_upwards [hF] with y hy
    obtain ⟨n, hn⟩ := hy.2
    simp only [Function.comp, hn, hper]
  obtain ⟨hF1, n, hn⟩ := hF.self_of_nhds
  rw [(C.ψ w).left_inv (C.mem w)] at hn
  have hv : ∀ v : ℂ, fderiv ℝ (fun z => G (C.s ((C.ψ w).symm z))) (C.ψ w w) v
      = fderiv ℝ G (C.s w) (v • C.D w (C.ψ w w)) := by
    intro v
    rw [hev.fderiv_eq, ((hdG _).hasFDerivAt.comp _ (hF1.hasFDerivAt.restrictScalars ℝ)).fderiv, hn, hper']
    simp
  have hne : ‖C.D w (C.ψ w w)‖ ≠ 0 := norm_ne_zero_iff.2 (C.D_ne w _ hz)
  unfold wedge om unit
  rw [hv, hv, one_smul, smul_comm Complex.I, Complex.coe_smul, Complex.coe_smul]
  simp only [map_smul, smul_eq_mul]
  field_simp

/-!
### Integrality by projection to the real two-torus

For each pair of dual lattice coordinates, project the curve to the real
two-torus and integrate its signed Jacobian. The change of variables formula
counts the positive and negative sheets separately. By Stokes, every nonzero
Fourier coefficient of the signed pushforward vanishes. Thus its density is
constant almost everywhere, and that constant is a difference of two integers.
-/

/-- the k-th coordinate as a continuous functional -/
def proj_th (β : Module.Basis (Fin 4) ℝ V) (k : Fin 4) : V →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ V := Module.Finite.of_basis β
  LinearMap.toContinuousLinearMap (β.coord k)

theorem proj_th_apply (β : Module.Basis (Fin 4) ℝ V) (k : Fin 4) (a : V) : proj_th β k a = β.repr a k := rfl

theorem proj_th_lat (β : Module.Basis (Fin 4) ℝ V) (k : Fin 4) (n : Fin 4 → ℤ) :
    proj_th β k (∑ i, n i • β i) = n k := by
  rw [proj_th_apply, map_sum]
  simp [Finsupp.single_apply]

def proj_B (θ φ : V →L[ℝ] ℝ) (a : V) : ℝ := θ a * φ (Complex.I • a) - θ (Complex.I • a) * φ a

theorem proj_smul (θ : V →L[ℝ] ℝ) (t : ℂ) (a : V) :
    θ (t • a) = t.re * θ a + t.im * θ (Complex.I • a) := by
  have : t • a = t.re • a + t.im • (Complex.I • a) := by
    conv_lhs => rw [← Complex.re_add_im t]
    rw [add_smul, mul_smul]
    rfl
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem proj_B_smul (θ φ : V →L[ℝ] ℝ) (t : ℂ) (a : V) : proj_B θ φ (t • a) = ‖t‖ ^ 2 * proj_B θ φ a := by
  unfold proj_B
  rw [smul_smul, proj_smul θ t, proj_smul φ t, proj_smul θ (Complex.I * t), proj_smul φ (Complex.I * t),
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem proj_J_chart (θ φ : V →L[ℝ] ℝ) (p w : W) (hw : w ∈ (C.ψ p).source) :
    proj_B θ φ (C.unit w) * ‖C.D p (C.ψ p w)‖ ^ 2 = proj_B θ φ (C.D p (C.ψ p w)) := by
  have hz : C.ψ p w ∈ ((C.ψ p).symm.trans (C.ψ w)).source := by
    simp [(C.ψ p).map_source hw, (C.ψ p).left_inv hw, C.mem w]
  have h := C.D_trans p w _ hz
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, (C.ψ p).left_inv hw] at h
  have hne := C.D_ne w _ ((C.ψ w).map_source (C.mem w))
  have hn : ‖C.D w (C.ψ w w)‖ ≠ 0 := norm_ne_zero_iff.2 hne
  rw [h, proj_B_smul, norm_smul, unit, proj_B_smul, Complex.norm_real, norm_inv, norm_norm]
  field_simp

theorem proj_J_cont (θ φ : V →L[ℝ] ℝ) : Continuous fun w => proj_B θ φ (C.unit w) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hp := (C.ψ p).map_source (C.mem p)
  have hD : ContinuousAt (fun w => C.D p (C.ψ p w)) p :=
    ContinuousAt.comp (f := C.ψ p) (g := C.D p)
      ((C.D_diff p).continuousOn.continuousAt ((C.ψ p).open_target.mem_nhds hp))
      ((C.ψ p).continuousAt (C.mem p))
  have h1 : ContinuousAt (fun w => proj_B θ φ (C.D p (C.ψ p w)) / ‖C.D p (C.ψ p w)‖ ^ 2) p := by
    unfold proj_B
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (C.D_ne p _ hp))
  refine h1.congr ?_
  filter_upwards [(C.ψ p).open_source.mem_nhds (C.mem p)] with w hw
  rw [← C.proj_J_chart θ φ p w hw, mul_div_cancel_right₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.2 (C.D_ne p _ ((C.ψ p).map_source hw)))

theorem proj_J_int [CompactSpace W] [MeasurableSpace W] [BorelSpace W] (σ : Measure W) [IsFiniteMeasure σ]
    (θ φ : V →L[ℝ] ℝ) : Integrable (fun w => proj_B θ φ (C.unit w)) σ :=
  (C.proj_J_cont θ φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem proj_unit_ne (w : W) : C.unit w ≠ 0 := by
  have hne := C.D_ne w _ ((C.ψ w).map_source (C.mem w))
  unfold unit
  refine smul_ne_zero ?_ hne
  exact_mod_cast inv_ne_zero (norm_ne_zero_iff.2 hne)

theorem proj_eta (η : V →L[ℝ] V →L[ℝ] ℝ) (hη : ∀ a, η a a = 0) (a : V) :
    ∑ k, ∑ l, proj_B (proj_th β k) (proj_th β l) a * η (β k) (β l) = 2 * η a (Complex.I • a) := by
  have hs : ∀ a b, η a b = ∑ k, ∑ l, proj_th β k a * proj_th β l b * η (β k) (β l) := by
    intro a b
    conv_lhs => rw [← β.sum_repr a, ← β.sum_repr b]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, Finset.mul_sum, proj_th_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have ha : η (Complex.I • a) a = - η a (Complex.I • a) := by
    have := hη (a + Complex.I • a)
    simp only [map_add, _root_.add_apply, hη] at this
    linarith
  have : 2 * η a (Complex.I • a) = η a (Complex.I • a) - η (Complex.I • a) a := by rw [ha]; ring
  rw [this, hs a, hs (Complex.I • a), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold proj_B
  ring

theorem proj_dens {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (Φ : X → Y)
    (hΦ : Measurable Φ) (P : Set X) (hP : IsOpen P) (h0 : μ Pᶜ = 0)
    (hloc : ∀ x ∈ P, ∃ U ∈ 𝓝 x, ∀ A ⊆ U ∩ P, MeasurableSet A →
      ∃ E, MeasurableSet E ∧ (μ.restrict A).map Φ = ν.restrict E) :
    ∃ N : Y → ENNReal, Measurable N ∧ (∀ y, ∃ n : ℕ∞, N y = n) ∧ μ.map Φ = ν.withDensity N := by
  classical
  choose! U hU hUA using hloc
  obtain ⟨t, htP, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => interior (U x) ∩ P) (s := P) (fun x hx => mem_nhdsWithin_of_mem_nhds
      (Filter.inter_mem (interior_mem_nhds.2 (hU x hx)) (hP.mem_nhds hx)))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have h1 : P = ∅ := by simpa using hcov
    have h2 : μ = 0 := by subst h1; simpa using h0
    exact ⟨0, measurable_zero, fun y => ⟨0, by simp⟩, by simp [h2]⟩
  obtain ⟨f, rfl⟩ := htc.exists_eq_range hne
  let S : ℕ → Set X := fun n => interior (U (f n)) ∩ P
  have hAm : ∀ n, MeasurableSet (disjointed S n) :=
    MeasurableSet.disjointed (fun n => (isOpen_interior.inter hP).measurableSet)
  have hAV : ∀ n, disjointed S n ⊆ U (f n) ∩ P := fun n =>
    (disjointed_subset S n).trans (Set.inter_subset_inter_left _ interior_subset)
  have hAU : ⋃ n, disjointed S n = P := by
    rw [iUnion_disjointed]
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n => Set.inter_subset_right
    · intro x hx
      simpa [S] using hcov hx
  choose E hE hEA using fun n => hUA (f n) (htP ⟨n, rfl⟩) (disjointed S n) (hAV n) (hAm n)
  have hμ : μ = Measure.sum (fun n => μ.restrict (disjointed S n)) := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed S) hAm, hAU]
    exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h0)).symm
  have hms : ∀ n, Measurable ((E n).indicator (1 : Y → ENNReal)) := fun n => measurable_one.indicator (hE n)
  refine ⟨∑' n, (E n).indicator 1, ?_, ?_, ?_⟩
  · exact Measurable.tsum' hms
  · intro y
    refine ⟨{n | y ∈ E n}.encard, ?_⟩
    rw [← ENNReal.tsum_set_one, tsum_subtype {n | y ∈ E n} (fun _ => (1 : ENNReal)), ENNReal.tsum_apply]
    rfl
  · conv_lhs => rw [hμ, Measure.map_sum hΦ.aemeasurable]
    rw [withDensity_tsum hms]
    congr 1
    ext1 n
    rw [hEA, withDensity_indicator_one (hE n)]

abbrev proj_T := UnitAddTorus (Fin 2)

def proj_q (z : ℂ) : proj_T := fun i => ((![z.re, z.im] i : ℝ) : UnitAddCircle)

theorem proj_q_cont : Continuous proj_q := by
  refine continuous_pi fun i => ?_
  unfold proj_q
  refine (AddCircle.continuous_mk' 1).comp ?_
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

def proj_Q (a b : ℝ) : Set ℂ := {z | z.re ∈ Set.Ioc a (a + 1) ∧ z.im ∈ Set.Ioc b (b + 1)}

theorem proj_Q_meas (a b : ℝ) : MeasurableSet (proj_Q a b) :=
  (Complex.measurable_re measurableSet_Ioc).inter (Complex.measurable_im measurableSet_Ioc)

theorem proj_q_mp (a b : ℝ) : MeasurePreserving proj_q (volume.restrict (proj_Q a b)) volume := by
  have h1 := measurePreserving_pi _ _ (fun i : Fin 2 => UnitAddCircle.measurePreserving_mk (![a, b] i))
  rw [← Measure.restrict_pi_pi] at h1
  have h2 := Complex.volume_preserving_equiv_pi.restrict_preimage
    (MeasurableSet.univ_pi (fun i : Fin 2 => measurableSet_Ioc (a := ![a, b] i) (b := ![a, b] i + 1)))
  have h3 := h1.comp h2
  have hQ : proj_Q a b = Complex.measurableEquivPi ⁻¹'
      (Set.univ.pi fun i : Fin 2 => Set.Ioc (![a, b] i) (![a, b] i + 1)) := by
    ext z
    simp [proj_Q, Set.mem_pi, Fin.forall_fin_two]
  rw [hQ]
  exact h3

theorem proj_mk_inj (a x y : ℝ) (hx : x ∈ Set.Ioc a (a + 1)) (hy : y ∈ Set.Ioc a (a + 1))
    (h : (x : UnitAddCircle) = y) : x = y := by
  have h1 : ((x - y : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
  have h2 : (n : ℝ) = x - y := by simpa using hn
  have h3 : (n : ℝ) < 1 := by rw [h2]; linarith [hx.2, hy.1]
  have h4 : (-1 : ℝ) < n := by rw [h2]; linarith [hx.1, hy.2]
  have h5 : n < 1 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  have h7 : n = 0 := by omega
  rw [h7] at h2
  simp at h2
  linarith

theorem proj_q_inj (a b : ℝ) : Set.InjOn proj_q (proj_Q a b) := by
  intro z hz w hw h
  apply Complex.ext
  · exact proj_mk_inj a _ _ hz.1 hw.1 (congrFun h 0)
  · exact proj_mk_inj b _ _ hz.2 hw.2 (congrFun h 1)

theorem proj_q_restrict (a b : ℝ) (S : Set ℂ) (hS : S ⊆ proj_Q a b) (hm : MeasurableSet S) :
    MeasurableSet (proj_q '' S) ∧ (volume.restrict S).map proj_q = volume.restrict (proj_q '' S) := by
  have h1 : MeasurableSet (proj_q '' S) :=
    hm.image_of_measurable_injOn proj_q_cont.measurable ((proj_q_inj a b).mono hS)
  refine ⟨h1, ?_⟩
  ext B hB
  rw [Measure.map_apply proj_q_cont.measurable hB, Measure.restrict_apply (proj_q_cont.measurable hB),
    Measure.restrict_apply hB, ← (proj_q_mp a b).measure_preimage (hB.inter h1).nullMeasurableSet,
    Measure.restrict_apply (proj_q_cont.measurable (hB.inter h1))]
  congr 1
  ext z
  constructor
  · rintro ⟨hz, hzS⟩
    exact ⟨⟨hz, z, hzS, rfl⟩, hS hzS⟩
  · rintro ⟨⟨hz, y, hy, hyz⟩, hzQ⟩
    refine ⟨hz, ?_⟩
    rwa [← proj_q_inj a b (hS hy) hzQ hyz]

theorem proj_meas_eq (μ₁ μ₂ : Measure proj_T) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ n : Fin 2 → ℤ, ∫ x, UnitAddTorus.mFourier n x ∂μ₁ = ∫ x, UnitAddTorus.mFourier n x ∂μ₂) :
    μ₁ = μ₂ := by
  have hi : ∀ (μ : Measure proj_T) [IsFiniteMeasure μ] (f : C(proj_T, ℂ)), Integrable f μ := fun μ _ f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : ∀ (μ : Measure proj_T) [IsFiniteMeasure μ], Continuous fun f : C(proj_T, ℂ) => ∫ x, f x ∂μ := by
    intro μ _
    let l : C(proj_T, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun f => ∫ x, f x ∂μ
        map_add' := fun f g => integral_add (hi μ f) (hi μ g)
        map_smul' := fun c f => integral_const_mul c f }
    refine (l.mkContinuous (μ.real Set.univ) fun f => ?_).continuous
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := ‖f‖)
      (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
    rw [mul_comm]
    exact this
  have hall : ∀ f : C(proj_T, ℂ), ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
    intro f
    have hf : f ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
    have hcl : IsClosed {f : C(proj_T, ℂ) | ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂} := isClosed_eq (hc μ₁) (hc μ₂)
    refine closure_minimal ?_ hcl hf
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h n
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at *
      rw [integral_add (hi μ₁ x) (hi μ₁ y), integral_add (hi μ₂ x) (hi μ₂ y), hx, hy]
    | smul a x _ hx =>
      simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply] at *
      rw [integral_smul, integral_smul, hx]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have := hall ⟨fun x => (f x : ℂ), by fun_prop⟩
  simp only [ContinuousMap.coe_mk] at this
  rw [integral_complex_ofReal, integral_complex_ofReal] at this
  exact_mod_cast this

theorem proj_vol_one : volume (Set.univ : Set proj_T) = 1 := by
  rw [volume_pi, Measure.pi_univ]
  simp

theorem proj_four0 (n : Fin 2 → ℤ) (hn : n ≠ 0) : ∫ x : proj_T, UnitAddTorus.mFourier n x = 0 := by
  have h1 : ∫ x : proj_T, UnitAddTorus.mFourier n x = ∏ i, ∫ x : UnitAddCircle, fourier (n i) x :=
    integral_fintype_prod_volume_eq_prod (fun i (x : UnitAddCircle) => (fourier (n i) x : ℂ))
  rw [h1]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hi one_pos)

def proj_L (θ φ : V →L[ℝ] ℝ) : V →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (θ.prod φ)

theorem proj_L_re (θ φ : V →L[ℝ] ℝ) (a : V) : (proj_L θ φ a).re = θ a := by simp [proj_L]
theorem proj_L_im (θ φ : V →L[ℝ] ℝ) (a : V) : (proj_L θ φ a).im = φ a := by simp [proj_L]

def proj_Phi (k l : Fin 4) (w : W) : proj_T := proj_q (proj_L (proj_th β k) (proj_th β l) (C.s w))

theorem proj_lift (k l : Fin 4) (p : W) (z : ℂ) (hz : z ∈ (C.ψ p).target) : ∃ F : ℂ → V, ∀ᶠ y in 𝓝 z,
    HasDerivAt F (C.D p y) y ∧
      C.proj_Phi k l ((C.ψ p).symm y) = proj_q (proj_L (proj_th β k) (proj_th β l) (F y)) := by
  obtain ⟨F, hF⟩ := C.lift p z hz
  refine ⟨F, hF.mono fun y hy => ⟨hy.1, ?_⟩⟩
  obtain ⟨n, hn⟩ := hy.2
  rw [hn]
  unfold proj_Phi proj_q
  funext i
  rw [proj_L_re, proj_L_im, proj_L_re, proj_L_im, map_add, map_add, proj_th_lat, proj_th_lat]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, AddCircle.coe_add]
    have : ((n k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n k, by simp⟩
    rw [this, add_zero]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, AddCircle.coe_add]
    have : ((n l : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n l, by simp⟩
    rw [this, add_zero]

theorem proj_Phi_cont (k l : Fin 4) : Continuous (C.proj_Phi k l) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hp := (C.ψ p).map_source (C.mem p)
  obtain ⟨F, hF⟩ := C.proj_lift k l p _ hp
  have hψ := (C.ψ p).continuousAt (C.mem p)
  have h1 : ContinuousAt (fun w => proj_q (proj_L (proj_th β k) (proj_th β l) (F (C.ψ p w)))) p := by
    refine (proj_q_cont.comp (proj_L (proj_th β k) (proj_th β l)).continuous).continuousAt.comp ?_
    exact ContinuousAt.comp (f := C.ψ p) (g := F) hF.self_of_nhds.1.continuousAt hψ
  refine h1.congr ?_
  filter_upwards [hψ.eventually hF, (C.ψ p).open_source.mem_nhds (C.mem p)] with w hw hs
  rw [← hw.2, (C.ψ p).left_inv hs]

theorem proj_stokes_g [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W]
    [BorelSpace W] (σ : Measure W) [IsFiniteMeasure σ] (h : C.IsArea σ) (k l : Fin 4) (m : Fin 2 → ℤ)
    (hm : m ≠ 0) (g g' : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, HasDerivAt g (g' t) t)
    (hp : ∀ t (n : ℤ), g (t + n) = g t) :
    ∫ w, g' (m 0 * proj_th β k (C.s w) + m 1 * proj_th β l (C.s w)) *
      proj_B (proj_th β k) (proj_th β l) (C.unit w) ∂σ = 0 := by
  set θ := proj_th β k with hθ
  set φ := proj_th β l with hφ
  let L : V →L[ℝ] ℝ := (m 0 : ℝ) • θ + (m 1 : ℝ) • φ
  have hL : ∀ a, L a = m 0 * θ a + m 1 * φ a := fun a => by simp [L]
  have hd : ∀ a b, fderiv ℝ (fun a => g (L a)) a b = g' (L a) * L b := by
    intro a b
    have := (hg' (L a)).comp_hasFDerivAt a L.hasFDerivAt
    have h2 := this.fderiv
    simp only [Function.comp_def] at h2
    rw [h2]
    simp
  have hper : ∀ (z : V) (n : Fin 4 → ℤ), g (L (z + ∑ i, n i • β i)) = g (L z) := by
    intro z n
    rw [map_add, hL (∑ i, n i • β i), hθ, hφ, proj_th_lat, proj_th_lat]
    have := hp (L z) (m 0 * n k + m 1 * n l)
    push_cast at this
    exact this
  have hst := fun ξ => C.stokes σ h (fun a => g (L a)) (hg.comp L.contDiff) hper ξ
  by_cases h0 : m 0 = 0
  · have h1 : m 1 ≠ 0 := by
      intro h1
      apply hm
      funext i
      fin_cases i
      · exact h0
      · exact h1
    have h2 := hst θ
    have h3 : ∀ w, fderiv ℝ (fun a => g (L a)) (C.s w) (C.unit w) * θ (Complex.I • C.unit w)
      - fderiv ℝ (fun a => g (L a)) (C.s w) (Complex.I • C.unit w) * θ (C.unit w)
      = (- (m 1 : ℝ)) * (g' (m 0 * θ (C.s w) + m 1 * φ (C.s w)) * proj_B θ φ (C.unit w)) := by
      intro w
      rw [hd, hd, hL, hL, hL]
      unfold proj_B
      ring
    simp_rw [h3] at h2
    rw [integral_const_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 (by exact_mod_cast h1))
  · have h2 := hst φ
    have h3 : ∀ w, fderiv ℝ (fun a => g (L a)) (C.s w) (C.unit w) * φ (Complex.I • C.unit w)
      - fderiv ℝ (fun a => g (L a)) (C.s w) (Complex.I • C.unit w) * φ (C.unit w)
      = (m 0 : ℝ) * (g' (m 0 * θ (C.s w) + m 1 * φ (C.s w)) * proj_B θ φ (C.unit w)) := by
      intro w
      rw [hd, hd, hL, hL, hL]
      unfold proj_B
      ring
    simp_rw [h3] at h2
    rw [integral_const_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast h0)

theorem proj_mF (m : Fin 2 → ℤ) (z : ℂ) : UnitAddTorus.mFourier m (proj_q z) =
    Complex.exp ((2 * Real.pi * (m 0 * z.re + m 1 * z.im) : ℝ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, proj_q, ContinuousMap.coe_mk, Fin.prod_univ_two, fourier_coe_apply,
    ← Complex.exp_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 1
  push_cast
  ring

theorem proj_char [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W]
    [BorelSpace W] (σ : Measure W) [IsFiniteMeasure σ] (h : C.IsArea σ) (k l : Fin 4) (m : Fin 2 → ℤ)
    (hm : m ≠ 0) : ∫ w, UnitAddTorus.mFourier m (C.proj_Phi k l w) *
      (proj_B (proj_th β k) (proj_th β l) (C.unit w) : ℂ) ∂σ = 0 := by
  have hc : Continuous fun w => UnitAddTorus.mFourier m (C.proj_Phi k l w) *
      (proj_B (proj_th β k) (proj_th β l) (C.unit w) : ℂ) :=
    ((UnitAddTorus.mFourier m).continuous.comp (C.proj_Phi_cont k l)).mul
      (Complex.continuous_ofReal.comp (C.proj_J_cont _ _))
  have hi : Integrable _ σ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    simpa [mul_comm] using h1.sin
  have hcos : ∀ t : ℝ, HasDerivAt (fun t : ℝ => - Real.cos (2 * Real.pi * t))
      (2 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact (show HasDerivAt (fun t : ℝ => - Real.cos (2 * Real.pi * t)) _ t from h1.cos.neg).congr_deriv (by ring)
  have h1 := C.proj_stokes_g σ h k l m hm _ _ (by fun_prop) hsin (fun t n => by
    rw [mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.sin_add_int_mul_two_pi])
  have h2 := C.proj_stokes_g σ h k l m hm _ _ (by fun_prop) hcos (fun t n => by
    rw [mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_add_int_mul_two_pi])
  simp_rw [mul_assoc (2 * Real.pi)] at h1 h2
  rw [integral_const_mul] at h1 h2
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  replace h1 := (mul_eq_zero.1 h1).resolve_left hpi
  replace h2 := (mul_eq_zero.1 h2).resolve_left hpi
  apply Complex.ext
  · have h3 := Complex.reCLM.integral_comp_comm hi
    simp only [Complex.reCLM_apply] at h3
    rw [← h3, Complex.zero_re, ← h1]
    congr 1
    funext w
    rw [Complex.re_mul_ofReal, proj_Phi, proj_mF, Complex.exp_ofReal_mul_I_re, proj_L_re, proj_L_im]
  · have h3 := Complex.imCLM.integral_comp_comm hi
    simp only [Complex.imCLM_apply] at h3
    rw [← h3, Complex.zero_im, ← h2]
    congr 1
    funext w
    rw [Complex.im_mul_ofReal, proj_Phi, proj_mF, Complex.exp_ofReal_mul_I_im, proj_L_re, proj_L_im]

def proj_M (θ φ : V →L[ℝ] ℝ) (d : V) : ℂ →L[ℝ] ℂ :=
  (proj_L θ φ).comp ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ)

theorem proj_M_apply (θ φ : V →L[ℝ] ℝ) (d : V) (t : ℂ) : proj_M θ φ d t = proj_L θ φ (t • d) := rfl

theorem proj_det (θ φ : V →L[ℝ] ℝ) (d : V) : (proj_M θ φ d).det = proj_B θ φ d := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ContinuousLinearMap.coe_coe,
    proj_M_apply, proj_L_re, proj_L_im, one_smul]
  unfold proj_B
  ring

theorem proj_polish (W : Type*) [TopologicalSpace W] [CompactSpace W] [T2Space W] [SecondCountableTopology W] :
    PolishSpace W := by
  let := TopologicalSpace.metrizableSpaceMetric W
  infer_instance

theorem proj_img [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (p : W) (A : Set W) (hA : MeasurableSet A) (hs : A ⊆ (C.ψ p).source) : MeasurableSet (C.ψ p '' A) := by
  have := proj_polish W
  exact hA.image_of_continuousOn_injOn ((C.ψ p).continuousOn.mono hs) ((C.ψ p).injOn.mono hs)

theorem proj_sigma [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (σ : Measure W) (h : C.IsArea σ) (p : W) (A : Set W) (hA : MeasurableSet A)
    (hs : A ⊆ (C.ψ p).source) (g : W → ENNReal) (hg : Measurable g) :
    ∫⁻ w in A, g w ∂σ = ∫⁻ z in C.ψ p '' A, ENNReal.ofReal (‖C.D p z‖ ^ 2) * g ((C.ψ p).symm z) := by
  have hm := C.proj_img p A hA hs
  have hst : C.ψ p '' A ⊆ (C.ψ p).target := by
    rintro _ ⟨w, hw, rfl⟩
    exact (C.ψ p).map_source (hs hw)
  have hρ : AEMeasurable (fun z => ENNReal.ofReal (‖C.D p z‖ ^ 2)) (volume.restrict (C.ψ p '' A)) := by
    refine (ContinuousOn.aemeasurable ?_ hm).ennreal_ofReal
    exact ((C.D_diff p).continuousOn.mono hst).norm.pow 2
  have hsy : AEMeasurable (C.ψ p).symm (volume.restrict (C.ψ p '' A)) :=
    ((C.ψ p).continuousOn_symm.mono hst).aemeasurable hm
  have hsy' : AEMeasurable (C.ψ p).symm
      ((volume.restrict (C.ψ p '' A)).withDensity fun z => ENNReal.ofReal (‖C.D p z‖ ^ 2)) :=
    hsy.mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 : σ.restrict A = Measure.map (C.ψ p).symm
      ((volume.restrict (C.ψ p '' A)).withDensity fun z => ENNReal.ofReal (‖C.D p z‖ ^ 2)) := by
    ext E hE
    rw [Measure.restrict_apply hE, Measure.map_apply_of_aemeasurable hsy' hE, withDensity_apply',
      Measure.restrict_restrict' hm, h p _ (hE.inter hA) (Set.inter_subset_right.trans hs)]
    congr 2
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwA⟩, rfl⟩
      refine ⟨?_, w, hwA, rfl⟩
      rw [Set.mem_preimage, (C.ψ p).left_inv (hs hwA)]
      exact hw
    · rintro ⟨hz, w, hwA, rfl⟩
      rw [Set.mem_preimage, (C.ψ p).left_inv (hs hwA)] at hz
      exact ⟨w, ⟨hz, hwA⟩, rfl⟩
  rw [h1, lintegral_map' hg.aemeasurable hsy']
  exact lintegral_withDensity_eq_lintegral_mul₀' hρ (hg.comp_aemeasurable hsy')

theorem proj_local [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (σ : Measure W) (h : C.IsArea σ) (k l : Fin 4) (p : W)
    (hp : proj_B (proj_th β k) (proj_th β l) (C.unit p) ≠ 0) : ∃ U ∈ 𝓝 p, ∀ A ⊆ U, MeasurableSet A →
      ∃ E, MeasurableSet E ∧ ((σ.withDensity fun w => ENNReal.ofReal
        |proj_B (proj_th β k) (proj_th β l) (C.unit w)|).restrict A).map (C.proj_Phi k l) = volume.restrict E := by
  set θ := proj_th β k with hθ
  set φ := proj_th β l with hφ
  have hz := (C.ψ p).map_source (C.mem p)
  obtain ⟨F, hF⟩ := C.proj_lift k l p _ hz
  let f : ℂ → ℂ := fun z => proj_L θ φ (F z)
  have hf : ∀ᶠ y in 𝓝 (C.ψ p p), HasFDerivAt f (proj_M θ φ (C.D p y)) y := by
    filter_upwards [hF] with y hy
    exact (proj_L θ φ).hasFDerivAt.comp y (hy.1.hasFDerivAt.restrictScalars ℝ)
  have hFs : HasStrictDerivAt F (C.D p (C.ψ p p)) (C.ψ p p) := by
    have h1 : AnalyticAt ℂ F (C.ψ p p) := Complex.analyticAt_iff_eventually_differentiableAt.2
      (hF.mono fun y hy => hy.1.differentiableAt)
    have h2 := h1.hasStrictDerivAt
    rwa [hF.self_of_nhds.1.deriv] at h2
  have hstr : HasStrictFDerivAt f (proj_M θ φ (C.D p (C.ψ p p))) (C.ψ p p) :=
    (proj_L θ φ).hasStrictFDerivAt.comp _ (hFs.hasStrictFDerivAt.restrictScalars ℝ)
  have hdet : (proj_M θ φ (C.D p (C.ψ p p))).det ≠ 0 := by
    rw [proj_det, ← C.proj_J_chart θ φ p p (C.mem p)]
    exact mul_ne_zero hp (pow_ne_zero _ (norm_ne_zero_iff.2 (C.D_ne p _ hz)))
  have hstr' : HasStrictFDerivAt f
      ((proj_M θ φ (C.D p (C.ψ p p))).toContinuousLinearEquivOfDetNeZero hdet : ℂ →L[ℝ] ℂ) (C.ψ p p) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hstr
  obtain ⟨R, hR, hRi⟩ : ∃ R ∈ 𝓝 (C.ψ p p), Set.InjOn f R := by
    refine ⟨(hstr'.toOpenPartialHomeomorph f).source,
      (hstr'.toOpenPartialHomeomorph f).open_source.mem_nhds hstr'.mem_toOpenPartialHomeomorph_source, ?_⟩
    have := (hstr'.toOpenPartialHomeomorph f).injOn
    rwa [hstr'.toOpenPartialHomeomorph_coe] at this
  have hfc : ContinuousAt f (C.ψ p p) := hstr.hasFDerivAt.continuousAt
  let a : ℝ := (f (C.ψ p p)).re - 1 / 2
  let b : ℝ := (f (C.ψ p p)).im - 1 / 2
  have hQ : ∀ᶠ y in 𝓝 (C.ψ p p), f y ∈ proj_Q a b := by
    have h1 : ∀ᶠ y in 𝓝 (C.ψ p p), (f y).re ∈ Set.Ioc a (a + 1) :=
      (Complex.continuous_re.continuousAt.comp hfc).eventually_mem
        (Ioc_mem_nhds (by simp only [a, Function.comp_apply]; linarith)
          (by simp only [a, Function.comp_apply]; linarith))
    have h2 : ∀ᶠ y in 𝓝 (C.ψ p p), (f y).im ∈ Set.Ioc b (b + 1) :=
      (Complex.continuous_im.continuousAt.comp hfc).eventually_mem
        (Ioc_mem_nhds (by simp only [b, Function.comp_apply]; linarith)
          (by simp only [b, Function.comp_apply]; linarith))
    exact h1.and h2
  have hall := (hF.and hf).and ((Filter.eventually_mem_set.2 hR).and hQ)
  refine ⟨_, Filter.inter_mem ((C.ψ p).open_source.mem_nhds (C.mem p))
    (((C.ψ p).continuousAt (C.mem p)).eventually hall), fun A hAU hA => ?_⟩
  have hAs : A ⊆ (C.ψ p).source := fun w hw => (hAU hw).1
  have hAp : ∀ w ∈ A, C.proj_Phi k l w = proj_q (f (C.ψ p w)) := by
    intro w hw
    have := (hAU hw).2.1.1.2
    rwa [(C.ψ p).left_inv (hAs hw)] at this
  have hAf : ∀ z ∈ C.ψ p '' A, HasFDerivAt f (proj_M θ φ (C.D p z)) z := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hAU hw).2.1.2
  have hAR : C.ψ p '' A ⊆ R := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hAU hw).2.2.1
  have hAQ : f '' (C.ψ p '' A) ⊆ proj_Q a b := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (hAU hw).2.2.2
  have hψA := C.proj_img p A hA hAs
  have hSm : MeasurableSet (f '' (C.ψ p '' A)) :=
    hψA.image_of_continuousOn_injOn (fun z hz => (hAf z hz).continuousAt.continuousWithinAt) (hRi.mono hAR)
  obtain ⟨hm, hr⟩ := proj_q_restrict a b _ hAQ hSm
  refine ⟨_, hm, ?_⟩
  rw [← hr]
  have hΦ := (C.proj_Phi_cont k l).measurable
  have hJm : Measurable fun w => ENNReal.ofReal |proj_B θ φ (C.unit w)| :=
    (C.proj_J_cont θ φ).abs.measurable.ennreal_ofReal
  ext B hB
  have hBA : MeasurableSet (C.proj_Phi k l ⁻¹' B ∩ A) := (hΦ hB).inter hA
  have hBs : C.proj_Phi k l ⁻¹' B ∩ A ⊆ (C.ψ p).source := Set.inter_subset_right.trans hAs
  have hBi : C.ψ p '' (C.proj_Phi k l ⁻¹' B ∩ A) ⊆ C.ψ p '' A := Set.image_mono Set.inter_subset_right
  rw [Measure.map_apply hΦ hB, Measure.restrict_apply (hΦ hB), withDensity_apply _ hBA,
    C.proj_sigma σ h p _ hBA hBs _ hJm, Measure.map_apply proj_q_cont.measurable hB,
    Measure.restrict_apply (proj_q_cont.measurable hB)]
  have h1 : ∫⁻ z in C.ψ p '' (C.proj_Phi k l ⁻¹' B ∩ A), ENNReal.ofReal (‖C.D p z‖ ^ 2) *
      ENNReal.ofReal |proj_B θ φ (C.unit ((C.ψ p).symm z))| =
      ∫⁻ z in C.ψ p '' (C.proj_Phi k l ⁻¹' B ∩ A), ENNReal.ofReal |(proj_M θ φ (C.D p z)).det| := by
    refine setLIntegral_congr_fun (C.proj_img p _ hBA hBs) ?_
    rintro _ ⟨w, hw, rfl⟩
    beta_reduce
    rw [(C.ψ p).left_inv (hBs hw), proj_det, ← C.proj_J_chart θ φ p w (hBs hw),
      ← ENNReal.ofReal_mul (by positivity), abs_mul, abs_of_nonneg (sq_nonneg ‖C.D p (C.ψ p w)‖), mul_comm]
  rw [h1, lintegral_abs_det_fderiv_eq_addHaar_image volume (C.proj_img p _ hBA hBs)
    (fun z hz => (hAf z (hBi hz)).hasFDerivWithinAt) (hRi.mono (hBi.trans hAR))]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨w, ⟨hw, hwA⟩, rfl⟩, rfl⟩
    refine ⟨?_, _, ⟨w, hwA, rfl⟩, rfl⟩
    rw [Set.mem_preimage, ← hAp w hwA]
    exact hw
  · rintro ⟨hz, _, ⟨w, hwA, rfl⟩, rfl⟩
    rw [Set.mem_preimage, ← hAp w hwA] at hz
    exact ⟨_, ⟨w, ⟨hz, hwA⟩, rfl⟩, rfl⟩

theorem proj_densJ [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (σ : Measure W) (h : C.IsArea σ) (k l : Fin 4) (ε : ℝ) (hε : |ε| = 1) :
    ∃ N : proj_T → ENNReal, Measurable N ∧ (∀ y, ∃ n : ℕ∞, N y = n) ∧
      (σ.withDensity fun w => ENNReal.ofReal (ε * proj_B (proj_th β k) (proj_th β l) (C.unit w))).map
        (C.proj_Phi k l) = volume.withDensity N := by
  have hJ : Continuous fun w => ε * proj_B (proj_th β k) (proj_th β l) (C.unit w) :=
    continuous_const.mul (C.proj_J_cont _ _)
  have hP : IsOpen {w | 0 < ε * proj_B (proj_th β k) (proj_th β l) (C.unit w)} := isOpen_lt continuous_const hJ
  refine proj_dens _ volume _ (C.proj_Phi_cont k l).measurable _ hP ?_ ?_
  · rw [withDensity_apply _ hP.measurableSet.compl, setLIntegral_congr_fun hP.measurableSet.compl
      (g := fun _ => 0), lintegral_zero]
    intro w hw
    exact ENNReal.ofReal_of_nonpos (not_lt.1 hw)
  · intro x hx
    have hx' : proj_B (proj_th β k) (proj_th β l) (C.unit x) ≠ 0 := by
      intro h0
      have : 0 < ε * proj_B (proj_th β k) (proj_th β l) (C.unit x) := hx
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    obtain ⟨U, hU, hUA⟩ := C.proj_local σ h k l x hx'
    refine ⟨U, hU, fun A hA hAm => ?_⟩
    obtain ⟨E, hE, hEA⟩ := hUA A (hA.trans Set.inter_subset_left) hAm
    refine ⟨E, hE, ?_⟩
    rw [← hEA, restrict_withDensity hAm, restrict_withDensity hAm]
    congr 1
    refine withDensity_congr_ae ((ae_restrict_iff' hAm).2 (Filter.Eventually.of_forall fun w hw => ?_))
    have h1 : 0 < ε * proj_B (proj_th β k) (proj_th β l) (C.unit w) := (hA hw).2
    beta_reduce
    rw [← abs_of_pos h1, abs_mul, hε, one_mul]

theorem proj_int_pos [CompactSpace W] [MeasurableSpace W] [BorelSpace W] (σ : Measure W) [IsFiniteMeasure σ]
    (k l : Fin 4) (ε : ℝ) (g : C(proj_T, ℂ)) :
    ∫ x, g x ∂((σ.withDensity fun w => ENNReal.ofReal (ε * proj_B (proj_th β k) (proj_th β l) (C.unit w))).map
        (C.proj_Phi k l)) =
      ∫ w, ((max (ε * proj_B (proj_th β k) (proj_th β l) (C.unit w)) 0 : ℝ) : ℂ) * g (C.proj_Phi k l w) ∂σ := by
  have hJ : Continuous fun w => ε * proj_B (proj_th β k) (proj_th β l) (C.unit w) :=
    continuous_const.mul (C.proj_J_cont _ _)
  rw [integral_map (C.proj_Phi_cont k l).measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hJ.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal', Complex.real_smul]

theorem proj_int_sub [CompactSpace W] [MeasurableSpace W] [BorelSpace W] (σ : Measure W) [IsFiniteMeasure σ]
    (k l : Fin 4) (g : C(proj_T, ℂ)) :
    ∫ x, g x ∂((σ.withDensity fun w => ENNReal.ofReal (1 * proj_B (proj_th β k) (proj_th β l) (C.unit w))).map
        (C.proj_Phi k l)) -
    ∫ x, g x ∂((σ.withDensity fun w => ENNReal.ofReal ((-1) * proj_B (proj_th β k) (proj_th β l) (C.unit w))).map
        (C.proj_Phi k l)) =
      ∫ w, g (C.proj_Phi k l w) * (proj_B (proj_th β k) (proj_th β l) (C.unit w) : ℂ) ∂σ := by
  have hc : ∀ ε : ℝ, Integrable (fun w => ((max (ε * proj_B (proj_th β k) (proj_th β l) (C.unit w)) 0 : ℝ) : ℂ) *
      g (C.proj_Phi k l w)) σ := by
    intro ε
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (Complex.continuous_ofReal.comp ((continuous_const.mul (C.proj_J_cont _ _)).max continuous_const)).mul
      (g.continuous.comp (C.proj_Phi_cont k l))
  rw [C.proj_int_pos, C.proj_int_pos, ← integral_sub (hc _) (hc _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [← sub_mul, ← Complex.ofReal_sub, mul_comm]
  congr 2
  rcases le_total 0 (proj_B (proj_th β k) (proj_th β l) (C.unit w)) with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem proj_fin [CompactSpace W] [MeasurableSpace W] [BorelSpace W] (σ : Measure W) [IsFiniteMeasure σ]
    (k l : Fin 4) (ε : ℝ) : IsFiniteMeasure ((σ.withDensity fun w =>
      ENNReal.ofReal (ε * proj_B (proj_th β k) (proj_th β l) (C.unit w))).map (C.proj_Phi k l)) := by
  have := isFiniteMeasure_withDensity_ofReal ((C.proj_J_int σ (proj_th β k) (proj_th β l)).const_mul ε).2
  infer_instance

theorem integral_int [CompactSpace W] [T2Space W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (σ : Measure W) [IsFiniteMeasure σ] (h : C.IsArea σ) (k l : Fin 4) :
    ∃ c : ℤ, ∫ w, (β.repr (C.unit w) k * β.repr (Complex.I • C.unit w) l
      - β.repr (Complex.I • C.unit w) k * β.repr (C.unit w) l) ∂σ = c := by
  change ∃ c : ℤ, ∫ w, proj_B (proj_th β k) (proj_th β l) (C.unit w) ∂σ = c
  set c : ℝ := ∫ w, proj_B (proj_th β k) (proj_th β l) (C.unit w) ∂σ with hc
  obtain ⟨N₁, hN₁, hn₁, hμ₁⟩ := C.proj_densJ σ h k l 1 (by simp)
  obtain ⟨N₂, hN₂, hn₂, hμ₂⟩ := C.proj_densJ σ h k l (-1) (by simp)
  have hf₁ := C.proj_fin σ k l 1
  have hf₂ := C.proj_fin σ k l (-1)
  have hsub := C.proj_int_sub σ k l
  rw [hμ₁] at hf₁
  rw [hμ₂] at hf₂
  simp_rw [hμ₁, hμ₂] at hsub
  have hi : ∀ (μ : Measure proj_T) [IsFiniteMeasure μ] (f : C(proj_T, ℂ)), Integrable f μ := fun μ _ f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfs : ∀ r : ℝ, IsFiniteMeasure (ENNReal.ofReal r • (volume : Measure proj_T)) := fun r =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hs := hfs c
  have hs' := hfs (-c)
  have heq : volume.withDensity N₁ + ENNReal.ofReal (-c) • (volume : Measure proj_T) =
      volume.withDensity N₂ + ENNReal.ofReal c • (volume : Measure proj_T) := by
    refine proj_meas_eq _ _ fun n => ?_
    rw [integral_add_measure (hi _ _) (hi _ _), integral_add_measure (hi _ _) (hi _ _),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    have h1 := hsub (UnitAddTorus.mFourier n)
    by_cases hn : n = 0
    · subst hn
      simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_mul] at h1 ⊢
      rw [integral_complex_ofReal, ← hc] at h1
      have h2 : ∫ _ : proj_T, (1 : ℂ) = 1 := by simp [Measure.real, proj_vol_one]
      rw [h2, Complex.real_smul, Complex.real_smul, mul_one, mul_one]
      have h3 : ((max c 0 : ℝ) : ℂ) - ((max (-c) 0 : ℝ) : ℂ) = c := by
        rw [← Complex.ofReal_sub]
        congr 1
        rcases le_total 0 c with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      linear_combination h1 - h3
    · rw [C.proj_char σ h k l n hn] at h1
      rw [proj_four0 n hn, smul_zero, smul_zero, add_zero, add_zero]
      exact sub_eq_zero.1 h1
  have hm₁ : ∫⁻ x, N₁ x ≠ ⊤ := by
    have := measure_ne_top (volume.withDensity N₁) Set.univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hm₂ : ∫⁻ x, N₂ x ≠ ⊤ := by
    have := measure_ne_top (volume.withDensity N₂) Set.univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  rw [← withDensity_const, ← withDensity_const, ← withDensity_add_left hN₁, ← withDensity_add_left hN₂,
    withDensity_eq_iff (hN₁.add measurable_const).aemeasurable (hN₂.add measurable_const).aemeasurable
      (by
        simp only [Pi.add_apply]
        rw [lintegral_add_left hN₁]
        simp [hm₁, proj_vol_one])] at heq
  obtain ⟨x, ⟨hx, hx₁⟩, hx₂⟩ := ((heq.and (ae_lt_top hN₁ hm₁)).and (ae_lt_top hN₂ hm₂)).exists
  obtain ⟨n₁, h₁⟩ := hn₁ x
  obtain ⟨n₂, h₂⟩ := hn₂ x
  simp only [Pi.add_apply] at hx
  rw [h₁] at hx hx₁
  rw [h₂] at hx hx₂
  induction n₁ using ENat.recTopCoe with
  | top => simp at hx₁
  | coe a =>
  induction n₂ using ENat.recTopCoe with
  | top => simp at hx₂
  | coe b =>
  have h3 := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_add hx₁.ne ENNReal.ofReal_ne_top, ENNReal.toReal_add hx₂.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h3
  simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast] at h3
  refine ⟨(a : ℤ) - b, ?_⟩
  push_cast
  rcases le_total 0 c with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)] at h3; linarith
  · rw [max_eq_right h, max_eq_left (by linarith)] at h3; linarith

theorem curve_class (C : CurveData W β) [Nonempty W] [CompactSpace W] [T2Space W] [SecondCountableTopology W] :
    ∃ c : Fin 4 → Fin 4 → ℤ, (∀ k l, c l k = - c k l) ∧
      ∀ η : V →L[ℝ] V →L[ℝ] ℝ, (∀ a, η a a = 0) →
        ((∀ a, η a (Complex.I • a) = 0) → ∑ k, ∑ l, (c k l : ℝ) * η (β k) (β l) = 0) ∧
        ((∀ a, a ≠ 0 → 0 < η a (Complex.I • a)) → 0 < ∑ k, ∑ l, (c k l : ℝ) * η (β k) (β l)) := by
  let : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  obtain ⟨σ, hfin, hσ⟩ := C.exists_area
  have h0 := C.area_ne_zero σ hσ
  choose c hc using fun k l => C.integral_int σ hσ k l
  have hc' : ∀ k l, ∫ w, proj_B (proj_th β k) (proj_th β l) (C.unit w) ∂σ = c k l := hc
  refine ⟨c, fun k l => ?_, fun η hη => ?_⟩
  · have : (c l k : ℝ) = ((- c k l : ℤ) : ℝ) := by
      push_cast
      rw [← hc', ← hc', ← integral_neg]
      congr 1; ext w; unfold proj_B; ring
    exact_mod_cast this
  have hint : ∀ k l, Integrable (fun w => proj_B (proj_th β k) (proj_th β l) (C.unit w) * η (β k) (β l)) σ :=
    fun k l => (C.proj_J_int σ _ _).mul_const _
  have key : ∑ k, ∑ l, (c k l : ℝ) * η (β k) (β l) = ∫ w, 2 * η (C.unit w) (Complex.I • C.unit w) ∂σ := by
    simp_rw [← proj_eta (β := β) η hη]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint k l))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ (fun l _ => hint k l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_mul_const, hc']
  have hI : Integrable (fun w => 2 * η (C.unit w) (Complex.I • C.unit w)) σ := by
    simp_rw [← proj_eta (β := β) η hη]
    exact integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint k l))
  constructor
  · intro h
    rw [key]
    simp [h]
  · intro h
    have hpos : ∀ w, 0 < 2 * η (C.unit w) (Complex.I • C.unit w) := fun w =>
      mul_pos two_pos (h _ (C.proj_unit_ne w))
    rw [key, integral_pos_iff_support_of_nonneg (fun w => (hpos w).le) hI]
    have : Function.support (fun w => 2 * η (C.unit w) (Complex.I • C.unit w)) = Set.univ :=
      Set.eq_univ_of_forall fun w => (hpos w).ne'
    rw [this]
    exact Measure.measure_univ_pos.2 h0

end CurveData
/-! ## Consequences for embedded complex submanifolds -/

def ClassOf (c : Fin 4 → Fin 4 → ℤ) : Prop := (∀ k l, c l k = - c k l) ∧
      ∀ η : V →L[ℝ] V →L[ℝ] ℝ, (∀ a, η a a = 0) →
        ((∀ a, η a (Complex.I • a) = 0) → ∑ k, ∑ l, (c k l : ℝ) * η (β k) (β l) = 0) ∧
        ((∀ a, a ≠ 0 → 0 < η a (Complex.I • a)) → 0 < ∑ k, ∑ l, (c k l : ℝ) * η (β k) (β l))

/-! ### A holomorphic immersion of a compact curve gives curve data -/

/-- the coordinate isomorphism -/
def curve_iota : Coordinates 1 ≃L[ℂ] ℂ :=
  (EuclideanSpace.equiv (Fin 1) ℂ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)

/-- the velocity of a parametrized curve in the torus -/
def curve_dv (f : ℂ → Tor.{u} β) (y : ℂ) : V :=
  (show ℂ →L[ℂ] V from mfderiv 𝓘(ℂ, ℂ) (complexModel 2) f y) 1

theorem curve_local (f : ℂ → Tor.{u} β) (z : ℂ) (hf : ContMDiffAt 𝓘(ℂ, ℂ) (complexModel 2) ω f z) :
    ∃ F : ℂ → V, AnalyticAt ℂ F z ∧ (∀ᶠ y in 𝓝 z, proj β (F y) = f y) ∧
      ∀ᶠ y in 𝓝 z, HasDerivAt F (curve_dv β f y) y := by
  set c := chartAt (Coordinates 2) (f z) with hc
  have h1 : ContMDiffAt (complexModel 2) (complexModel 2) ω c (f z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) (complexModel 2) ω (fun y => c (f y)) z := h1.comp z hf
  have h3 : AnalyticAt ℂ (fun y => c (f y)) z := (contMDiffAt_iff_contDiffAt.1 h2).analyticAt
  have h4 : ∀ᶠ y in 𝓝 z, proj β (c (f y)) = f y := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (mem_chart_source _ _))] with y hy
    rw [← chart_symm β (f z) _ (c.map_source hy)]
    exact c.left_inv hy
  refine ⟨fun y => c (f y), h3, h4, ?_⟩
  filter_upwards [h3.eventually_analyticAt, h4.eventually_nhds] with y hy hy'
  have h5 : HasMFDerivAt 𝓘(ℂ, ℂ) (complexModel 2) (fun y => c (f y)) y
      (fderiv ℂ (fun y => c (f y)) y) := hy.differentiableAt.hasFDerivAt.hasMFDerivAt
  have h6 := (proj_mfderivC β (c (f y))).comp y h5
  have h7 := (h6.congr_of_eventuallyEq (hy'.mono fun _ h => h.symm)).mfderiv
  have h8 : curve_dv β f y = fderiv ℂ (fun y => c (f y)) y 1 :=
    congrArg (fun A : ℂ →L[ℂ] V => A 1) h7
  rw [h8]
  exact hy.differentiableAt.hasFDerivAt.hasDerivAt

section
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (Coordinates 1) W]

def curve_psi (p : W) : OpenPartialHomeomorph W ℂ :=
  (chartAt (Coordinates 1) p).transHomeomorph curve_iota.toHomeomorph

variable [IsManifold (complexModel 1) ω W]

theorem curve_psi_smooth (p w : W) (hw : w ∈ (curve_psi p).source) :
    ContMDiffAt (complexModel 1) 𝓘(ℂ, ℂ) ω (curve_psi p) w :=
  (curve_iota.contDiff.contMDiff (n := ω)).contMDiffAt.comp w
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hw)

theorem curve_psi_symm_smooth (p : W) (z : ℂ) (hz : z ∈ (curve_psi p).target) :
    ContMDiffAt 𝓘(ℂ, ℂ) (complexModel 1) ω (curve_psi p).symm z :=
  (contMDiffAt_symm_of_mem_maximalAtlas (I := complexModel 1) (n := ω)
    (IsManifold.chart_mem_maximalAtlas p) hz).comp z
    (curve_iota.symm.contDiff.contMDiff (n := ω)).contMDiffAt

theorem curve_trans_smooth (p q : W) (z : ℂ) (hz : z ∈ ((curve_psi p).symm.trans (curve_psi q)).source) :
    ContDiffAt ℂ ω ((curve_psi p).symm.trans (curve_psi q)) z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  exact contMDiffAt_iff_contDiffAt.1
    ((curve_psi_smooth q _ hz.2).comp z (curve_psi_symm_smooth p z hz.1))

variable (j : W → Tor.{u} β) (hj : ContMDiff (complexModel 1) (complexModel 2) ω j)
include hj

theorem curve_curve_smooth (p : W) (z : ℂ) (hz : z ∈ (curve_psi p).target) :
    ContMDiffAt 𝓘(ℂ, ℂ) (complexModel 2) ω (fun y => j ((curve_psi p).symm y)) z :=
  hj.contMDiffAt.comp z (curve_psi_symm_smooth p z hz)

theorem curve_ne (hi : ∀ x : W, Function.Injective (mfderiv (complexModel 1) (complexModel 2) j x))
    (p : W) (z : ℂ) (hz : z ∈ (curve_psi p).target) :
    curve_dv β (fun y => j ((curve_psi p).symm y)) z ≠ 0 := by
  intro h0
  set w := (curve_psi p).symm z with hw
  have hws : w ∈ (curve_psi p).source := (curve_psi p).map_target hz
  have h1 := ((curve_psi_symm_smooth p z hz).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((curve_psi_smooth p w hws).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (hj.contMDiffAt (x := w)).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have h4 := (h3.comp z h1).mfderiv
  have h5 := h2.comp z h1
  have h6 : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ((curve_psi p) ∘ (curve_psi p).symm) z
      (ContinuousLinearMap.id ℂ ℂ) := by
    refine (hasMFDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [(curve_psi p).open_target.mem_nhds hz] with y hy
    exact (curve_psi p).right_inv hy
  have h7 := hasMFDerivAt_unique h5 h6
  let A : ℂ →L[ℂ] Coordinates 1 := mfderiv 𝓘(ℂ, ℂ) (complexModel 1) (curve_psi p).symm z
  let B : Coordinates 1 →L[ℂ] ℂ := mfderiv (complexModel 1) 𝓘(ℂ, ℂ) (curve_psi p) w
  let J : Coordinates 1 →L[ℂ] V := mfderiv (complexModel 1) (complexModel 2) j w
  have h8 : J (A 1) = 0 :=
    (congrArg (fun T : ℂ →L[ℂ] V => T 1) h4).symm.trans h0
  have h9 : A 1 = 0 := hi w (h8.trans (map_zero J).symm)
  have h10 : B (A 1) = 1 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h7
  rw [h9, map_zero] at h10
  exact zero_ne_one h10

theorem curve_dtrans (p q : W) (z : ℂ) (hz : z ∈ ((curve_psi p).symm.trans (curve_psi q)).source) :
    curve_dv β (fun y => j ((curve_psi p).symm y)) z =
      deriv ((curve_psi p).symm.trans (curve_psi q)) z •
        curve_dv β (fun y => j ((curve_psi q).symm y)) (((curve_psi p).symm.trans (curve_psi q)) z) := by
  set τ := (curve_psi p).symm.trans (curve_psi q) with hτ
  have h1 : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) τ z (fderiv ℂ τ z) :=
    ((curve_trans_smooth p q z hz).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hs := hz
  rw [hτ, OpenPartialHomeomorph.trans_source] at hs
  have h2 : τ z ∈ (curve_psi q).target := (curve_psi q).map_source hs.2
  have h3 := ((curve_curve_smooth β j hj q _ h2).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : (fun y => j ((curve_psi p).symm y)) =ᶠ[𝓝 z] (fun y => j ((curve_psi q).symm y)) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hz] with y hy
    rw [hτ, OpenPartialHomeomorph.trans_source] at hy
    exact congrArg j ((curve_psi q).left_inv hy.2).symm
  have h5 := ((h3.comp z h1).congr_of_eventuallyEq h4).mfderiv
  let A : ℂ →L[ℂ] V := mfderiv 𝓘(ℂ, ℂ) (complexModel 2) (fun y => j ((curve_psi q).symm y)) (τ z)
  have h6 : curve_dv β (fun y => j ((curve_psi p).symm y)) z = A (fderiv ℂ τ z 1) :=
    congrArg (fun T : ℂ →L[ℂ] V => T 1) h5
  have h7 : A (fderiv ℂ τ z 1) = deriv τ z • A 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    rfl
  exact h6.trans h7

def curve_data (hi : ∀ x : W, Function.Injective (mfderiv (complexModel 1) (complexModel 2) j x)) :
    CurveData W β where
  ψ := curve_psi
  mem p := mem_chart_source _ p
  trans p q z hz := ((curve_trans_smooth p q z hz).differentiableAt (by simp)).differentiableWithinAt
  D p := curve_dv β (fun y => j ((curve_psi p).symm y))
  D_diff p z hz := by
    obtain ⟨F, hF, -, hF'⟩ := curve_local β _ z (curve_curve_smooth β j hj p z hz)
    exact (hF.deriv.differentiableAt.congr_of_eventuallyEq
      (hF'.mono fun y hy => hy.deriv.symm)).differentiableWithinAt
  D_ne p z hz := curve_ne β j hj hi p z hz
  D_trans p q z hz := curve_dtrans β j hj p q z hz
  s w := Function.surjInv (proj_surj.{u} β) (j w)
  lift p z hz := by
    obtain ⟨F, -, hF, hF'⟩ := curve_local β _ z (curve_curve_smooth β j hj p z hz)
    refine ⟨F, ?_⟩
    filter_upwards [hF, hF'] with y hy hy'
    refine ⟨hy', ?_⟩
    have h1 := (proj_eq.{u} β (F y) (Function.surjInv (proj_surj.{u} β) (j ((curve_psi p).symm y)))).1
      (hy.trans (Function.surjInv_eq (proj_surj.{u} β) _).symm)
    obtain ⟨n, hn⟩ := (mem_lat β _).1 h1
    exact ⟨n, sub_eq_iff_eq_add'.1 hn⟩

end

theorem sub_curve {W : Type u} [TopologicalSpace W] [Nonempty W] [T2Space W] [CompactSpace W]
    [SecondCountableTopology W] [ChartedSpace (Coordinates 1) W] [IsManifold (complexModel 1) ω W]
    (j : W → Tor.{u} β) (hj : ContMDiff (complexModel 1) (complexModel 2) ω j)
    (hi : ∀ x : W, Function.Injective (mfderiv (complexModel 1) (complexModel 2) j x)) :
    ∃ c, ClassOf β c :=
  (curve_data β j hj hi).curve_class
/-! ### Full-dimensional embeddings -/

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V] {n : ℕ}
  {X : Type u} [TopologicalSpace X] [ChartedSpace V X]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace V Y]

theorem chart_deriv_iff (f : X → Y) (x : X) (D : V →L[𝕜] V) :
    HasMFDerivAt (modelWithCornersSelf 𝕜 V) (modelWithCornersSelf 𝕜 V) f x D ↔
      ContinuousAt f x ∧ HasFDerivAt (chartAt V (f x) ∘ f ∘ (chartAt V x).symm) D (chartAt V x x) := by
  unfold HasMFDerivAt
  refine and_congr Iff.rfl ?_
  rw [← hasFDerivWithinAt_univ]
  simp only [writtenInExtChartAt, extChartAt, mfld_simps]
  rfl

theorem map_nhds_of_equiv (f : X → Y) (x : X) (D : V ≃L[ℂ] V)
    (hf : ContMDiffAt (complexModel 2) (complexModel 2) ω f x)
    (hD : HasMFDerivAt (complexModel 2) (complexModel 2) f x (D : V →L[ℂ] V)) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  have h1 := ((chart_deriv_iff f x _).1 hD).2
  have h2 : ContDiffAt ℂ ω (chartAt V (f x) ∘ f ∘ (chartAt V x).symm) (chartAt V x x) := by
    have := (contMDiffAt_iff.1 hf).2
    simpa [extChartAt, contDiffWithinAt_univ] using this
  have h3 := (h2.hasStrictFDerivAt' h1 (by simp)).map_nhds_eq_of_equiv
  have h4 := (chartAt V x).symm_map_nhds_eq (mem_chart_source V x)
  rw [← Filter.map_map, ← Filter.map_map, h4] at h3
  simp only [Function.comp_apply, (chartAt V x).left_inv (mem_chart_source V x)] at h3
  have h5 := (chartAt V (f x)).symm_map_nhds_eq (mem_chart_source V (f x))
  rw [← h3, Filter.map_map] at h5
  rw [← h5]
  have h6 : ((chartAt V (f x)).symm ∘ chartAt V (f x)) =ᶠ[Filter.map f (𝓝 x)] id :=
    Filter.Eventually.filter_mono hf.continuousAt
      ((chartAt V (f x)).eventually_left_inverse (mem_chart_source V (f x)))
  rw [Filter.map_congr h6, Filter.map_id]

theorem real_deriv (f : X → Y) (x : X) (D : V →L[ℂ] V)
    (hD : HasMFDerivAt (complexModel 2) (complexModel 2) f x D) :
    HasMFDerivAt (realModel 2) (realModel 2) f x (D.restrictScalars ℝ) := by
  have h1 := (chart_deriv_iff f x _).1 hD
  exact (chart_deriv_iff f x _).2 ⟨h1.1, h1.2.restrictScalars ℝ⟩

theorem inverse_deriv (f : X → Y) (g : Y → X) (x : X) (D : V ≃L[ℝ] V) (hgx : g (f x) = x)
    (hfg : ∀ y, f (g y) = y) (hg : Continuous g)
    (hD : HasMFDerivAt (realModel 2) (realModel 2) f x (D : V →L[ℝ] V)) :
    HasMFDerivAt (realModel 2) (realModel 2) g (f x) (D.symm : V →L[ℝ] V) := by
  have h1 := ((chart_deriv_iff f x _).1 hD).2
  refine (chart_deriv_iff g (f x) _).2 ⟨hg.continuousAt, ?_⟩
  rw [hgx]
  set c := chartAt V x with hc
  set c' := chartAt V (f x) with hc'
  have hx : x ∈ c.source := mem_chart_source V x
  have hy : f x ∈ c'.source := mem_chart_source V (f x)
  have hs : c'.symm (c' (f x)) = f x := c'.left_inv hy
  have h2 : (c ∘ g ∘ c'.symm) (c' (f x)) = c x := by simp only [Function.comp_apply, hs, hgx]
  have h3 : ContinuousAt (g ∘ c'.symm) (c' (f x)) :=
    hg.continuousAt.comp (c'.continuousAt_symm (c'.map_source hy))
  have h4 : (g ∘ c'.symm) (c' (f x)) = x := by simp only [Function.comp_apply, hs, hgx]
  refine HasFDerivAt.of_local_left_inverse (f := c' ∘ f ∘ c.symm) ?_ (by rw [h2]; exact h1) ?_
  · exact ContinuousAt.comp (by rw [h4]; exact c.continuousAt hx) h3
  · have h5 : ∀ᶠ z in 𝓝 (c' (f x)), (g ∘ c'.symm) z ∈ c.source :=
      h3.preimage_mem_nhds (by rw [h4]; exact c.open_source.mem_nhds hx)
    filter_upwards [h5, c'.open_target.mem_nhds (c'.map_source hy)] with z hz hz'
    have h6 : c.symm (c (g (c'.symm z))) = g (c'.symm z) := c.left_inv hz
    simp only [Function.comp_apply, h6, hfg]
    exact c'.right_inv hz'

theorem complexStructure_local [IsManifold (realModel 2) ∞ X] (x : X) (a : V) :
    complexStructure (n := 2) (X := X) x a = (Complex.I • a : V) := by
  unfold complexStructure
  have : IsManifold (realModel 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hx := mem_chart_source V x
  have h1 : mfderiv (realModel 2) (realModel 2) (chartAt V x) x = ContinuousLinearMap.id ℝ V := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hx]
    ext v : 1
    exact tangentCoordChange_self (by simp)
  have h2 : HasMFDerivAt (realModel 2) (realModel 2) (chartAt V x) x (ContinuousLinearMap.id ℝ V) := by
    rw [← h1]
    exact (mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas x) hx).hasMFDerivAt
  have h3 := (mdifferentiableAt_atlas_symm (I := realModel 2) (ChartedSpace.chart_mem_atlas x)
    ((chartAt V x).map_source hx)).hasMFDerivAt
  have h4 := h3.comp x h2
  have h5 : HasMFDerivAt (realModel 2) (realModel 2) ((chartAt V x).symm ∘ chartAt V x) x
      (ContinuousLinearMap.id ℝ V) :=
    (hasMFDerivAt_id x).congr_of_eventuallyEq ((chartAt V x).eventually_left_inverse hx)
  have h6 := hasMFDerivAt_unique h4 h5
  have key : ∀ D D' : V →L[ℝ] V, D = ContinuousLinearMap.id ℝ V →
      D'.comp (ContinuousLinearMap.id ℝ V) = ContinuousLinearMap.id ℝ V →
      D' (Complex.I • D a) = Complex.I • a := by
    rintro _ D' rfl h
    rw [ContinuousLinearMap.comp_id] at h
    rw [h]
    rfl
  exact key _ _ h1 h6

end

/-- A full-dimensional embedding is open and closed. Transporting the
antiholomorphic diffeomorphism to the torus gives a nonzero conjugate-linear
map preserving the lattice. -/
theorem sub_big (d : ℕ) (hd : 2 ≤ d) {W : Type u} [TopologicalSpace W] [Nonempty W] [T2Space W]
    [CompactSpace W] [SecondCountableTopology W] [ChartedSpace (Coordinates d) W]
    [IsManifold (complexModel d) ω W] [IsManifold (realModel d) ∞ W]
    (j : W → Tor.{u} β) (e : W ≃ₘ⟮realModel d, realModel d⟯ W) (hemb : Topology.IsEmbedding j)
    (hj : ContMDiff (complexModel d) (complexModel 2) ω j)
    (hi : ∀ x : W, Function.Injective (mfderiv (complexModel d) (complexModel 2) j x))
    (he : AnticommutesWithComplexStructure e) :
    ∃ L : V →L[ℝ] V, (∀ a, L (Complex.I • a) = -(Complex.I • L a)) ∧ L ≠ 0 ∧
      ∀ z ∈ Lat β, L z ∈ Lat β := by
  obtain ⟨x0⟩ := ‹Nonempty W›
  have hd2 : d ≤ 2 := by
    let D : Coordinates d →L[ℂ] V := mfderiv (complexModel d) (complexModel 2) j x0
    have h := LinearMap.finrank_le_finrank_of_injective (f := (D : Coordinates d →ₗ[ℂ] V)) (hi x0)
    simpa using h
  obtain rfl : d = 2 := le_antisymm hd2 hd
  have hD : ∀ x : W, ∃ D : V ≃L[ℂ] V,
      HasMFDerivAt (complexModel 2) (complexModel 2) j x (D : V →L[ℂ] V) := by
    intro x
    let D : V →L[ℂ] V := mfderiv (complexModel 2) (complexModel 2) j x
    have hDi : Function.Injective (D : V →ₗ[ℂ] V) := hi x
    refine ⟨((D : V →ₗ[ℂ] V).linearEquivOfInjective hDi rfl).toContinuousLinearEquiv, ?_⟩
    have h : (((D : V →ₗ[ℂ] V).linearEquivOfInjective hDi rfl).toContinuousLinearEquiv : V →L[ℂ] V) = D := by
      ext v : 1
      rfl
    rw [h]
    exact ((hj x).mdifferentiableAt (by simp)).hasMFDerivAt
  choose D hD using hD
  have hopen : IsOpenMap j :=
    isOpenMap_iff_nhds_le.2 fun x => (map_nhds_of_equiv j x (D x) (hj x) (hD x)).ge
  have hsurj : Function.Surjective j := by
    rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨(isCompact_range hemb.continuous).isClosed, hopen.isOpen_range⟩ ⟨_, x0, rfl⟩
  let J : W ≃ₜ Tor.{u} β :=
    (Equiv.ofBijective j ⟨hemb.injective, hsurj⟩).toHomeomorphOfIsInducing hemb.isInducing
  let g : Tor.{u} β → W := J.symm
  have hgj : ∀ x, g (j x) = x := J.symm_apply_apply
  have hjg : ∀ y, j (g y) = y := J.apply_symm_apply
  let DR : W → V ≃L[ℝ] V := fun x => (D x).restrictScalars ℝ
  have hJ : ∀ x, HasMFDerivAt (realModel 2) (realModel 2) j x (DR x : V →L[ℝ] V) := fun x =>
    real_deriv j x _ (hD x)
  have hG : ∀ x, HasMFDerivAt (realModel 2) (realModel 2) g (j x) ((DR x).symm : V →L[ℝ] V) := fun x =>
    inverse_deriv j g x (DR x) (hgj x) hjg J.symm.continuous (hJ x)
  let dE : W → V →L[ℝ] V := fun x => mfderiv (realModel 2) (realModel 2) e x
  have hE : ∀ x, HasMFDerivAt (realModel 2) (realModel 2) e x (dE x) := fun x =>
    ((e.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hEi : ∀ x, Function.Injective (dE x) := fun x =>
    (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hEa : ∀ x a, dE x (Complex.I • a) = -(Complex.I • dE x a) := by
    intro x a
    have h := he x a
    exact (congrArg (dE x) (complexStructure_local x a)).symm.trans
      (h.trans (congrArg (fun v : V => -v) (complexStructure_local (e x) (dE x a))))
  let f : Tor.{u} β → Tor.{u} β := fun y => j (e (g y))
  have hF : ∀ x, HasMFDerivAt (realModel 2) (realModel 2) f (j x)
      ((DR (e x) : V →L[ℝ] V).comp ((dE x).comp ((DR x).symm : V →L[ℝ] V))) := by
    intro x
    have key : ∀ x', x' = x → HasMFDerivAt (realModel 2) (realModel 2) f (j x)
        ((DR (e x') : V →L[ℝ] V).comp ((dE x').comp ((DR x).symm : V →L[ℝ] V))) →
        HasMFDerivAt (realModel 2) (realModel 2) f (j x)
        ((DR (e x) : V →L[ℝ] V).comp ((dE x).comp ((DR x).symm : V →L[ℝ] V))) := by
      intro x' hx' h
      rw [hx'] at h
      exact h
    exact key _ (hgj x) ((hJ (e (g (j x)))).comp (j x) ((hE (g (j x))).comp (j x) (hG x)))
  have hdF : ∀ x a, dR β β f (j x) a = DR (e x) (dE x ((DR x).symm a)) := fun x a =>
    congrArg (fun T : V →L[ℝ] V => T a) (hF x).mfderiv
  have hfd : MDifferentiable (realModel 2) (realModel 2) f := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact (hF x).mdifferentiableAt
  obtain ⟨L, hL1, hL2, hL3⟩ := rigid β β f hfd (-1) (Or.inr rfl) (by
    intro y a
    obtain ⟨x, rfl⟩ := hsurj y
    have h1 : (DR x).symm (Complex.I • a) = Complex.I • (DR x).symm a := (D x).symm.map_smul _ _
    have h2 : ∀ b, DR (e x) (Complex.I • b) = Complex.I • DR (e x) b := (D (e x)).map_smul _
    rw [hdF, hdF, h1, hEa, map_neg, h2, neg_one_smul])
  refine ⟨L, fun a => by rw [hL1, neg_one_smul], ?_, hL3⟩
  rintro rfl
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  have h1 := (hdF x0 a).symm.trans (hL2 (j x0) a)
  have h2 : DR (e x0) (dE x0 ((DR x0).symm a)) = DR (e x0) (dE x0 ((DR x0).symm 0)) := by
    rw [h1]; simp
  exact ha ((DR x0).symm.injective (hEi x0 ((DR (e x0)).injective h2)))
/-! ## The periods and the two Hermitian metrics -/

def zv (a b c d : ℝ) : V := !₂[(⟨a, b⟩ : ℂ), (⟨c, d⟩ : ℂ)]
def bv : Fin 4 → V := ![zv 0 0 (√2) (-1 - 2 * √2), zv (-√2) (1 + 2 * √2) 0 0,
  zv (1 + √2) (-√2) (1 + √2) (-√3), zv (√3) (-1 - √2) (-√2) (1 + √2)]

theorem radical_bounds : 1.414 < √2 ∧ √2 < 1.4143 ∧ 1.732 < √3 ∧ √3 < 1.7321 ∧
    2.449 < √2 * √3 ∧ √2 * √3 < 2.4498 ∧ √2 ^ 2 = 2 ∧ √3 ^ 2 = 3 := by
  have h1 : (1.414 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : (1.732 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h4 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨h1, h2, h3, h4, ?_, ?_, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩
  · nlinarith
  · nlinarith

theorem periods_independent : LinearIndependent ℝ bv := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨b1, b2, b3, b4, b5, b6, ha, hb⟩ := radical_bounds
  have e0 : (0) * g 0 + (-√2) * g 1 + (√2 + 1) * g 2 + (√3) * g 3 = 0 := by
    have := congrArg (fun v : V => (v 0).re) hg
    simp [Fin.sum_univ_four, bv, zv] at this; linarith
  have e1 : (0) * g 0 + (2*√2 + 1) * g 1 + (-√2) * g 2 + (-√2 - 1) * g 3 = 0 := by
    have := congrArg (fun v : V => (v 0).im) hg
    simp [Fin.sum_univ_four, bv, zv] at this; linarith
  have e2 : (√2) * g 0 + (0) * g 1 + (√2 + 1) * g 2 + (-√2) * g 3 = 0 := by
    have := congrArg (fun v : V => (v 1).re) hg
    simp [Fin.sum_univ_four, bv, zv] at this; linarith
  have e3 : (-2*√2 - 1) * g 0 + (0) * g 1 + (-√3) * g 2 + (√2 + 1) * g 3 = 0 := by
    have := congrArg (fun v : V => (v 1).im) hg
    simp [Fin.sum_univ_four, bv, zv] at this; linarith
  have hD : (-√2^4 + 5*√2^3*√3 - 2*√2^3 - 2*√2^2*√3^2 + 9*√2^2*√3 - 3*√2^2 - √2*√3^2 + 5*√2*√3 - √2 + √3)
      = 15*√2*√3 - 8*√2 + 19*√3 - 22 := by
    linear_combination (-√2^2 + 5*√2*√3 - 2*√2 - 2*√3^2 + 9*√3 - 5) * ha + (-√2 - 4) * hb
  have hD0 : (-√2^4 + 5*√2^3*√3 - 2*√2^3 - 2*√2^2*√3^2 + 9*√2^2*√3 - 3*√2^2 - √2*√3^2 + 5*√2*√3 - √2 + √3)
      ≠ 0 := by
    rw [hD]; have : 0 < 15*√2*√3 - 8*√2 + 19*√3 - 22 := by nlinarith
    exact this.ne'
  intro i
  fin_cases i
  · have : (-√2^4 + 5*√2^3*√3 - 2*√2^3 - 2*√2^2*√3^2 + 9*√2^2*√3 - 3*√2^2 - √2*√3^2 + 5*√2*√3 - √2 + √3)
        * g 0 = 0 := by
      linear_combination (2*√2^3 - 2*√2^2*√3 + 5*√2^2 - √2*√3 + 4*√2 + 1) * e0 + (√2^3 - √2^2*√3 + 2*√2^2 + √2) * e1 + (-√2^3 + √2^2*√3 - 4*√2^2 - 2*√2*√3^2 + √2*√3 - 4*√2 - √3^2 - 1) * e2 + (-2*√2^2*√3 - √2^2 - 3*√2*√3 - √3) * e3
    exact (mul_eq_zero.1 this).resolve_left hD0
  · have : (-√2^4 + 5*√2^3*√3 - 2*√2^3 - 2*√2^2*√3^2 + 9*√2^2*√3 - 3*√2^2 - √2*√3^2 + 5*√2*√3 - √2 + √3)
        * g 1 = 0 := by
      linear_combination (3*√2^3 - √2^2*√3 + 5*√2^2 - √2*√3 + 4*√2 + 1) * e0 + (√2^3 + 2*√2^2*√3 + √2^2 - √2*√3^2 + 3*√2*√3 + √3) * e1 + (-2*√2^3 + 2*√2^2*√3 - 5*√2^2 + √2*√3 - 4*√2 - 1) * e2 + (-√2^3 + √2^2*√3 - 2*√2^2 - √2) * e3
    exact (mul_eq_zero.1 this).resolve_left hD0
  · have : (-√2^4 + 5*√2^3*√3 - 2*√2^3 - 2*√2^2*√3^2 + 9*√2^2*√3 - 3*√2^2 - √2*√3^2 + 5*√2*√3 - √2 + √3)
        * g 2 = 0 := by
      linear_combination (2*√2^3 + √2^2) * e0 + (√2^3) * e1 + (-2*√2^3 + 4*√2^2*√3 - 3*√2^2 + 4*√2*√3 - √2 + √3) * e2 + (-√2^3 + 2*√2^2*√3 - √2^2 + √2*√3) * e3
    exact (mul_eq_zero.1 this).resolve_left hD0
  · have : (-√2^4 + 5*√2^3*√3 - 2*√2^3 - 2*√2^2*√3^2 + 9*√2^2*√3 - 3*√2^2 - √2*√3^2 + 5*√2*√3 - √2 + √3)
        * g 3 = 0 := by
      linear_combination (4*√2^3 - 2*√2^2*√3 + 8*√2^2 - √2*√3 + 5*√2 + 1) * e0 + (2*√2^3 - √2^2*√3 + 3*√2^2 + √2) * e1 + (-2*√2^3 - 7*√2^2 - 5*√2 - 1) * e2 + (-√2^3 - 3*√2^2 - √2) * e3
    exact (mul_eq_zero.1 this).resolve_left hD0

def β0 : Module.Basis (Fin 4) ℝ V := basisOfLinearIndependentOfCardEqFinrank periods_independent
  (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; rfl)
theorem β0_apply (k : Fin 4) : β0 k = bv k := by simp [β0]

/-- the real part of a Hermitian form -/
def hform (h1 h2 r s : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
    (fun u v : V => h1 * ((u 0).re * (v 0).re + (u 0).im * (v 0).im) + h2 * ((u 1).re * (v 1).re + (u 1).im * (v 1).im)
    + r * ((u 0).re * (v 1).re + (u 1).re * (v 0).re + (u 0).im * (v 1).im + (u 1).im * (v 0).im)
    + s * ((u 0).re * (v 1).im + (u 1).im * (v 0).re - (u 0).im * (v 1).re - (u 1).re * (v 0).im))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring))
theorem hform_apply (h1 h2 r s : ℝ) (u v : V) : hform h1 h2 r s u v =
    h1 * ((u 0).re * (v 0).re + (u 0).im * (v 0).im) + h2 * ((u 1).re * (v 1).re + (u 1).im * (v 1).im)
    + r * ((u 0).re * (v 1).re + (u 1).re * (v 0).re + (u 0).im * (v 1).im + (u 1).im * (v 0).im)
    + s * ((u 0).re * (v 1).im + (u 1).im * (v 0).re - (u 0).im * (v 1).re - (u 1).re * (v 0).im) := rfl
def G1 : V →L[ℝ] V →L[ℝ] ℝ := hform (-4 + 6 * √2) (2 + 2 * √3) (-6 + 2 * √2 + 3 * √3 - √2 * √3)
  (4 - 4 * √2 + 4 * √3 - √2 * √3)
def G2 : V →L[ℝ] V →L[ℝ] ℝ := hform (2 + 4 * √2 - 4 * √3 + 2 * (√2 * √3))
  (6 - 2 * √2 + 6 * √3 - 2 * (√2 * √3)) (-6 + 2 * √3 - √2 * √3) (3 * √3 - √2 * √3)

theorem hform_symm (h1 h2 r s : ℝ) (a b : V) : hform h1 h2 r s a b = hform h1 h2 r s b a := by
  rw [hform_apply, hform_apply]; ring
theorem hform_I (h1 h2 r s : ℝ) (a b : V) :
    hform h1 h2 r s (Complex.I • a) (Complex.I • b) = hform h1 h2 r s a b := by
  rw [hform_apply, hform_apply]; simp; ring

theorem components_ne (a : V) (h : a ≠ 0) : (a 0).re ≠ 0 ∨ (a 0).im ≠ 0 ∨ (a 1).re ≠ 0 ∨ (a 1).im ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  ext i
  fin_cases i <;> apply Complex.ext <;> simp [hc]

theorem hform_pos (h1 h2 r s : ℝ) (hh : 0 < h1) (hd : r ^ 2 + s ^ 2 < h1 * h2) (a : V) (h : a ≠ 0) :
    0 < hform h1 h2 r s a a := by
  have hne := components_ne a h
  rw [hform_apply]
  set x0 := (a 0).re; set y0 := (a 0).im; set x1 := (a 1).re; set y1 := (a 1).im
  by_cases h1z : x1 ^ 2 + y1 ^ 2 = 0
  · have hx : x1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg y1]
    have hy : y1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg y1]
    have hp0 : 0 < x0 ^ 2 + y0 ^ 2 := by
      rcases hne with h0 | h0 | h0 | h0
      · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg y0]
      · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg x0]
      · exact absurd hx h0
      · exact absurd hy h0
    rw [hx, hy]; nlinarith [mul_pos hh hp0]
  · have key : h1 * (h1 * (x0 * x0 + y0 * y0) + h2 * (x1 * x1 + y1 * y1) +
        r * (x0 * x1 + x1 * x0 + y0 * y1 + y1 * y0) + s * (x0 * y1 + y1 * x0 - y0 * x1 - x1 * y0)) =
        (h1 * x0 + r * x1 + s * y1) ^ 2 + (h1 * y0 + r * y1 - s * x1) ^ 2 +
        (h1 * h2 - r ^ 2 - s ^ 2) * (x1 ^ 2 + y1 ^ 2) := by ring
    have hp : 0 < x1 ^ 2 + y1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h1z)
    have : 0 < h1 * (h1 * (x0 * x0 + y0 * y0) + h2 * (x1 * x1 + y1 * y1) +
      r * (x0 * x1 + x1 * x0 + y0 * y1 + y1 * y0) + s * (x0 * y1 + y1 * x0 - y0 * x1 - x1 * y0)) := by
      rw [key]; have := mul_pos (by linarith : 0 < h1 * h2 - r ^ 2 - s ^ 2) hp
      nlinarith [sq_nonneg (h1 * x0 + r * x1 + s * y1), sq_nonneg (h1 * y0 + r * y1 - s * x1)]
    exact pos_of_mul_pos_right this hh.le

theorem G1_symm (a b : V) : G1 a b = G1 b a := hform_symm _ _ _ _ a b
theorem G2_symm (a b : V) : G2 a b = G2 b a := hform_symm _ _ _ _ a b
theorem G1_I (a b : V) : G1 (Complex.I • a) (Complex.I • b) = G1 a b := hform_I _ _ _ _ a b
theorem G2_I (a b : V) : G2 (Complex.I • a) (Complex.I • b) = G2 a b := hform_I _ _ _ _ a b
theorem G1_pos (a : V) (h : a ≠ 0) : 0 < G1 a a := by
  obtain ⟨b1, b2, b3, b4, b5, b6, ha, hb⟩ := radical_bounds
  apply hform_pos _ _ _ _ _ _ a h
  · linarith
  · have : (-4 + 6 * √2) * (2 + 2 * √3) - (-6 + 2 * √2 + 3 * √3 - √2 * √3) ^ 2 - (4 - 4 * √2 + 4 * √3 - √2 * √3) ^ 2
        = 28 * (√2 * √3) + 110 * √2 - 12 * √3 - 187 := by
      linear_combination (-2 * √3 ^ 2 - 4 * √3 - 20) * ha + (14 * √2 - 29) * hb
    linarith
theorem G2_pos (a : V) (h : a ≠ 0) : 0 < G2 a a := by
  obtain ⟨b1, b2, b3, b4, b5, b6, ha, hb⟩ := radical_bounds
  apply hform_pos _ _ _ _ _ _ a h
  · linarith
  · have : (2 + 4 * √2 - 4 * √3 + 2 * (√2 * √3)) * (6 - 2 * √2 + 6 * √3 - 2 * (√2 * √3)) -
        (-6 + 2 * √3 - √2 * √3) ^ 2 - (3 * √3 - √2 * √3) ^ 2
        = 28 * (√2 * √3) + 110 * √2 - 12 * √3 - 187 := by
      linear_combination (-6 * √3 ^ 2 - 12 * √3 - 8) * ha + (30 * √2 - 49) * hb
    linarith
/-! ## Arithmetic of the periods -/

theorem rad_two (a b : ℤ) (x : ℝ) (hx : Irrational x)
    (h : (a : ℝ) + b * x = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    exact (hx.intCast_mul hn).ne_int (-a) (by push_cast; linarith)
  exact ⟨by simpa [hb] using h, hb⟩

theorem rad_three (a b c : ℤ) (h : (a : ℝ) + b * √2 + c * √3 = 0) : c = 0 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh := (rad_two (a^2 + 2 * b^2 - 3 * c^2) (2*a*b) _ irrational_sqrt_two (by
    push_cast
    linear_combination ((a : ℝ) + b * √2 - c * √3) * h - (b : ℝ)^2 * h2 + (c : ℝ)^2 * h3)).2
  rcases mul_eq_zero.mp hh with ha|hb
  · have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_left (by decide)
    have h6 : Irrational (√6) := by
      rw [irrational_sqrt_ofNat_iff]
      rintro ⟨k, hk⟩
      rcases Nat.lt_or_ge k 3 with hlt|hge
      · interval_cases k <;> contradiction
      · nlinarith
    apply (rad_two (2*b) c _ h6 ?_).2
    rw [show (√(6 : ℝ)) = √2 * √3 by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
    rw [ha'] at h
    push_cast at *
    linear_combination √2 * h - (b : ℝ) * h2
  · have h3' : Irrational (√3) := by simpa using Nat.prime_three.irrational_sqrt
    exact (rad_two a c _ h3' (by simpa [hb] using h)).2

theorem rad_split (a b c d : ℤ)
    (h : (a : ℝ) + b * √2 + c * √3 + d * (√2 * √3) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hh : c^2 - 2*d^2 = 0 := rad_three (a*c-2*b*d) (b*c-a*d) (c^2-2*d^2) (by
    push_cast
    linear_combination ((c : ℝ) - d * √2) * h + ((b : ℝ)*d + (d : ℝ)^2 * √3) * h2)
  have hz : ((c : ℝ) + d * √2) * ((c : ℝ) + (-d : ℤ) * √2) = 0 := by
    have hz' : (c : ℝ)^2 - 2*(d : ℝ)^2 = 0 := by exact_mod_cast hh
    push_cast
    linear_combination hz' - (d : ℝ)^2 * h2
  have hcd : c = 0 ∧ d = 0 := by
    rcases mul_eq_zero.mp hz with h'|h'
    · exact rad_two c d _ irrational_sqrt_two h'
    · simpa using rad_two c (-d) _ irrational_sqrt_two h'
  have hab := rad_two a b _ irrational_sqrt_two (by simpa [hcd.1, hcd.2] using h)
  exact ⟨hab.1, hab.2, hcd⟩

/-! ## The holomorphic volume form obstructs curves -/

def periodForm (f : ℂ →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
    (fun a b : V => f (a 0 * b 1 - a 1 * b 0))
    (by intros; rw [← map_add]; congr 1; simp; ring)
    (by intros; rw [← map_smul]; congr 1; simp; ring)
    (by intros; rw [← map_add]; congr 1; simp; ring)
    (by intros; rw [← map_smul]; congr 1; simp; ring))

theorem periodForm_apply (f : ℂ →L[ℝ] ℝ) (a b : V) :
    periodForm f a b = f (a 0 * b 1 - a 1 * b 0) := rfl

def pairing (c : Fin 4 → Fin 4 → ℤ) (η : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  c 0 1 * η (β0 0) (β0 1) + c 0 2 * η (β0 0) (β0 2) + c 0 3 * η (β0 0) (β0 3) +
    c 1 2 * η (β0 1) (β0 2) + c 1 3 * η (β0 1) (β0 3) + c 2 3 * η (β0 2) (β0 3)

theorem pairing_eq {c : Fin 4 → Fin 4 → ℤ} (hc : ClassOf β0 c)
    (η : V →L[ℝ] V →L[ℝ] ℝ) (hη : ∀ a, η a a = 0) :
    ∑ k, ∑ l, (c k l : ℝ) * η (β0 k) (β0 l) = 2 * pairing c η := by
  have hs : ∀ i j, η (β0 j) (β0 i) = -η (β0 i) (β0 j) := by
    intro i j
    have h := hη (β0 i + β0 j)
    simp only [map_add, _root_.add_apply, hη] at h
    linarith
  simp only [Fin.sum_univ_four, hη, pairing]
  rw [hc.1 0 1, hc.1 0 2, hc.1 0 3, hc.1 1 2, hc.1 1 3, hc.1 2 3,
    hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  push_cast
  ring

theorem period_zero {c : Fin 4 → Fin 4 → ℤ} (hc : ClassOf β0 c) (f : ℂ →L[ℝ] ℝ) :
    pairing c (periodForm f) = 0 := by
  have hη : ∀ a, periodForm f a a = 0 := by
    intro a
    rw [periodForm_apply, mul_comm, sub_self, map_zero]
  have hz := (hc.2 _ hη).1 (by
    intro a
    rw [periodForm_apply, show a 0 * (Complex.I • a) 1 - a 1 * (Complex.I • a) 0 = 0 by
      simp; ring, map_zero])
  rw [pairing_eq hc _ hη] at hz
  linarith

set_option maxHeartbeats 1500000 in
theorem period_vanish {c : Fin 4 → Fin 4 → ℤ} (hc : ClassOf β0 c) :
    c 0 1 = 0 ∧ c 0 2 = 0 ∧ c 0 3 = 0 ∧ c 1 2 = 0 ∧ c 1 3 = 0 ∧ c 2 3 = 0 := by
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨u0,u1,u2,u3⟩ := rad_split
    (-7*c 0 1 + 2*c 0 2 + 5*c 0 3 - 2*c 1 2 - 3*c 1 3)
    (-4*c 0 1 + 3*c 0 3 - c 1 2 - 3*c 1 3)
    (c 1 2) (-c 0 3 + 2*c 1 2) (by
      have h := period_zero hc Complex.reCLM
      simp [pairing, periodForm_apply, β0_apply, bv, zv] at h
      ring_nf at h
      simp only [ha] at h
      push_cast
      linear_combination h)
  obtain ⟨v0,v1,v2,v3⟩ := rad_split
    (-8*c 0 1 + 7*c 0 2 + 2*c 0 3 + 5*c 1 2 - 6*c 1 3 + 11*c 2 3)
    (-2*c 0 1 + 3*c 0 2 + c 0 3 + 3*c 1 2 - 2*c 1 3 + 4*c 2 3)
    (c 0 3) (2*c 0 3 + c 1 2) (by
      have h := period_zero hc Complex.imCLM
      simp [pairing, periodForm_apply, β0_apply, bv, zv] at h
      ring_nf at h
      simp only [ha] at h
      push_cast
      linear_combination h)
  refine ⟨?_, ?_, v2, u2, ?_, ?_⟩ <;> linarith

theorem no_class : ¬ ∃ c, ClassOf β0 c := by
  rintro ⟨c, hc⟩
  let η := G1.comp ((Complex.I • (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ)
  have hη : ∀ a, η a a = 0 := by
    intro a
    change G1 (Complex.I • a) a = 0
    have h := G1_I a (Complex.I • a)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, G1_symm a] at h
    linarith
  have hp := (hc.2 η hη).2 (by
    intro a ha
    change 0 < G1 (Complex.I • a) (Complex.I • a)
    rw [G1_I]
    exact G1_pos a ha)
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := period_vanish hc
  rw [pairing_eq hc η hη] at hp
  simp [pairing, e1, e2, e3, e4, e5, e6] at hp

/-! ## Linear and conjugate-linear maps on the lattice -/

theorem period_mem (i : Fin 4) : β0 i ∈ Lat β0 :=
  Submodule.subset_span (Set.mem_range_self i)

def column (m : Fin 4 → Fin 4 → ℤ) (i : Fin 4) : V :=
  ∑ j, (m i j : ℝ) • β0 j

theorem lat_columns (L : V →L[ℝ] V) (hL : ∀ z ∈ Lat β0, L z ∈ Lat β0) :
    ∃ m : Fin 4 → Fin 4 → ℤ, ∀ i, L (β0 i) = column m i := by
  choose m hm using fun i => (mem_lat β0 _).1 (hL _ (period_mem i))
  refine ⟨m, fun i => ?_⟩
  simpa [column, Int.cast_smul_eq_zsmul] using hm i

/-- The first two periods are a complex basis with a common scale factor.
Applying a map to this relation at the third period gives the equations below. -/
theorem period_relation (v : V) :
    (β0 1 0) • v = v 0 • β0 1 - v 1 • β0 0 := by
  ext i : 1
  fin_cases i <;> simp [β0_apply, bv, zv] <;> apply Complex.ext <;> simp <;> ring

theorem period_nonzero : β0 1 0 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [β0_apply, bv, zv] at this

theorem scalar_rule (L : V →L[ℝ] V) (h : ∀ a, L (Complex.I • a) = Complex.I • L a)
    (z : ℂ) (a : V) : L (z • a) = z • L a := by
  rw [smul_split, map_add, map_smul, map_smul, h, ← smul_split]

theorem conjugate_rule (L : V →L[ℝ] V) (h : ∀ a, L (Complex.I • a) = -(Complex.I • L a))
    (z : ℂ) (a : V) : L (z • a) = star z • L a := by
  rw [smul_split, map_add, map_smul, map_smul, h, smul_split (star z)]
  simp

/-! Each row compares one real component of a vector relation, separating
the coefficients of 1, √2, √3 and √2 √3 using `rad_split`. -/

set_option maxHeartbeats 800000 in
theorem linear_row0 (m : Fin 4 → Fin 4 → ℤ)
    (hr : (β0 1 0) • column m 2 =
      (β0 2 0) • column m 1 - (β0 2 1) • column m 0) :
    -2*m 0 1 + 3*m 0 2 - 2*m 1 1 - m 1 2 + 2*m 1 3 - 7*m 2 1 + 2*m 2 2 + 5*m 2 3 = 0 ∧
    -m 0 1 + 2*m 0 2 - 2*m 1 2 + m 1 3 - 4*m 2 1 + 3*m 2 3 = 0 ∧
    m 0 1 - m 1 3 = 0 ∧
    2*m 0 1 - m 0 2 - m 1 3 - m 2 3 = 0 := by
  apply rad_split
    (-2*m 0 1 + 3*m 0 2 - 2*m 1 1 - m 1 2 + 2*m 1 3 - 7*m 2 1 + 2*m 2 2 + 5*m 2 3)
    (-m 0 1 + 2*m 0 2 - 2*m 1 2 + m 1 3 - 4*m 2 1 + 3*m 2 3)
    (m 0 1 - m 1 3)
    (2*m 0 1 - m 0 2 - m 1 3 - m 2 3)
  have h := congrArg (fun v : V => (v 0).re) hr
  simp [column, Fin.sum_univ_four, β0_apply, bv, zv] at h
  ring_nf at h
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ha] at h
  push_cast
  linear_combination h

set_option maxHeartbeats 800000 in
theorem linear_row1 (m : Fin 4 → Fin 4 → ℤ)
    (hr : (β0 1 0) • column m 2 =
      (β0 2 0) • column m 1 - (β0 2 1) • column m 0) :
    5*m 0 1 - 2*m 0 2 - 6*m 0 3 - 7*m 1 1 + 4*m 1 2 + 3*m 1 3 - 8*m 2 1 + 7*m 2 2 + 2*m 2 3 = 0 ∧
    3*m 0 1 - m 0 2 - 2*m 0 3 - 3*m 1 1 + 2*m 1 2 + 2*m 1 3 - 2*m 2 1 + 3*m 2 2 + m 2 3 = 0 ∧
    -m 0 2 + m 2 3 = 0 ∧
    m 0 1 - m 0 2 + m 1 3 + 2*m 2 3 = 0 := by
  apply rad_split
    (5*m 0 1 - 2*m 0 2 - 6*m 0 3 - 7*m 1 1 + 4*m 1 2 + 3*m 1 3 - 8*m 2 1 + 7*m 2 2 + 2*m 2 3)
    (3*m 0 1 - m 0 2 - 2*m 0 3 - 3*m 1 1 + 2*m 1 2 + 2*m 1 3 - 2*m 2 1 + 3*m 2 2 + m 2 3)
    (-m 0 2 + m 2 3)
    (m 0 1 - m 0 2 + m 1 3 + 2*m 2 3)
  have h := congrArg (fun v : V => (v 0).im) hr
  simp [column, Fin.sum_univ_four, β0_apply, bv, zv] at h
  ring_nf at h
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [ha, hb] at h
  push_cast
  linear_combination h

theorem period_multiple (L : V →L[ℝ] V) (h : ∀ a, L (Complex.I • a) = Complex.I • L a)
    (hL : ∀ z ∈ Lat β0, L z ∈ Lat β0) :
    ∃ n : ℤ, L (β0 0) = (n : ℝ) • β0 0 := by
  obtain ⟨m, hm⟩ := lat_columns L hL
  have hr := congrArg L (period_relation (β0 2))
  rw [map_sub, scalar_rule L h, scalar_rule L h, scalar_rule L h, hm, hm, hm] at hr
  obtain ⟨r0,r1,r2,r3⟩ := linear_row0 m hr
  obtain ⟨r4,r5,r6,r7⟩ := linear_row1 m hr
  have v1 : m 0 1 = 0 := by linarith only [r2,r3,r6,r7]
  have v2 : m 0 2 = 0 := by linarith only [r2,r3,r6,r7]
  have v3 : m 0 3 = 0 := by linarith only [r0,r1,r2,r3,r4,r5]
  exact ⟨m 0 0, by rw [hm]; simp [column, Fin.sum_univ_four, v1, v2, v3]⟩

/-- A holomorphic equivalence preserving the form would preserve the squared
length of the first period. Comparing its rational and √2 coefficients gives
incompatible conditions on the square of the integer multiplier. -/
theorem no_lin : ¬ ∃ L : V →L[ℝ] V, (∀ a, L (Complex.I • a) = Complex.I • L a) ∧
      (∀ z ∈ Lat β0, L z ∈ Lat β0) ∧
      ∀ a b, G2 (Complex.I • L a) (L b) = G1 (Complex.I • a) b := by
  rintro ⟨L,h,hL,he⟩
  obtain ⟨n,hn⟩ := period_multiple L h hL
  have e := he (β0 0) (Complex.I • β0 0)
  rw [h, G2_I, G1_I, hn, map_smul, map_smul, _root_.smul_apply] at e
  simp [G1, G2, hform_apply, β0_apply, bv, zv] at e
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha3 : √2 ^ 3 = 2 * √2 := by linear_combination √2 * ha
  ring_nf at e
  simp only [ha, ha3] at e
  obtain ⟨h1,h2,-,-⟩ := rad_split (50*n^2-22) (2*n^2-8) (50*n^2-22) (2*n^2-8) (by
    push_cast
    linear_combination e)
  linarith

set_option maxHeartbeats 800000 in
theorem anti_row0 (m : Fin 4 → Fin 4 → ℤ)
    (hr : star (β0 1 0) • column m 2 =
      star (β0 2 0) • column m 1 - star (β0 2 1) • column m 0) :
    -2*m 0 1 + 3*m 0 2 + 6*m 1 1 - 5*m 1 2 - 2*m 1 3 + 11*m 2 1 - 6*m 2 2 - 5*m 2 3 = 0 ∧
    -m 0 1 + 2*m 0 2 + 2*m 1 1 - 2*m 1 2 - m 1 3 + 4*m 2 1 - 2*m 2 2 - 3*m 2 3 = 0 ∧
    -m 0 1 + 2*m 0 3 - m 1 3 = 0 ∧
    -2*m 0 1 + m 0 2 + 2*m 0 3 - m 1 3 - m 2 3 = 0 := by
  apply rad_split
    (-2*m 0 1 + 3*m 0 2 + 6*m 1 1 - 5*m 1 2 - 2*m 1 3 + 11*m 2 1 - 6*m 2 2 - 5*m 2 3)
    (-m 0 1 + 2*m 0 2 + 2*m 1 1 - 2*m 1 2 - m 1 3 + 4*m 2 1 - 2*m 2 2 - 3*m 2 3)
    (-m 0 1 + 2*m 0 3 - m 1 3)
    (-2*m 0 1 + m 0 2 + 2*m 0 3 - m 1 3 - m 2 3)
  have h := congrArg (fun v : V => (v 0).re) hr
  simp [column, Fin.sum_univ_four, β0_apply, bv, zv] at h
  ring_nf at h
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ha] at h
  push_cast
  linear_combination h

set_option maxHeartbeats 800000 in
theorem anti_row1 (m : Fin 4 → Fin 4 → ℤ)
    (hr : star (β0 1 0) • column m 2 =
      star (β0 2 0) • column m 1 - star (β0 2 1) • column m 0) :
    5*m 0 1 - 2*m 0 2 - 3*m 1 1 + 3*m 1 3 - 3*m 2 2 + 2*m 2 3 = 0 ∧
    3*m 0 1 - m 0 2 - 2*m 0 3 - 3*m 1 1 + 2*m 1 3 - 3*m 2 2 + m 2 3 = 0 ∧
    m 0 2 - m 2 3 = 0 ∧
    -m 0 1 + m 0 2 - m 1 3 - 2*m 2 3 = 0 := by
  apply rad_split
    (5*m 0 1 - 2*m 0 2 - 3*m 1 1 + 3*m 1 3 - 3*m 2 2 + 2*m 2 3)
    (3*m 0 1 - m 0 2 - 2*m 0 3 - 3*m 1 1 + 2*m 1 3 - 3*m 2 2 + m 2 3)
    (m 0 2 - m 2 3)
    (-m 0 1 + m 0 2 - m 1 3 - 2*m 2 3)
  have h := congrArg (fun v : V => (v 0).im) hr
  simp [column, Fin.sum_univ_four, β0_apply, bv, zv] at h
  ring_nf at h
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [ha, hb] at h
  push_cast
  linear_combination h

set_option maxHeartbeats 800000 in
theorem anti_row2 (m : Fin 4 → Fin 4 → ℤ)
    (hr : star (β0 1 0) • column m 2 =
      star (β0 2 0) • column m 1 - star (β0 2 1) • column m 0) :
    2*m 0 0 + 6*m 0 2 - 2*m 0 3 - 6*m 1 0 - 3*m 1 2 + 4*m 1 3 - 11*m 2 0 - 2*m 2 2 + 7*m 2 3 = 0 ∧
    m 0 0 + 2*m 0 2 - m 0 3 - 2*m 1 0 - 2*m 1 2 + 2*m 1 3 - 4*m 2 0 - m 2 2 + 3*m 2 3 = 0 ∧
    m 0 0 - m 0 3 - m 2 2 = 0 ∧
    2*m 0 0 - m 0 3 - m 1 2 - 2*m 2 2 = 0 := by
  apply rad_split
    (2*m 0 0 + 6*m 0 2 - 2*m 0 3 - 6*m 1 0 - 3*m 1 2 + 4*m 1 3 - 11*m 2 0 - 2*m 2 2 + 7*m 2 3)
    (m 0 0 + 2*m 0 2 - m 0 3 - 2*m 1 0 - 2*m 1 2 + 2*m 1 3 - 4*m 2 0 - m 2 2 + 3*m 2 3)
    (m 0 0 - m 0 3 - m 2 2)
    (2*m 0 0 - m 0 3 - m 1 2 - 2*m 2 2)
  have h := congrArg (fun v : V => (v 1).re) hr
  simp [column, Fin.sum_univ_four, β0_apply, bv, zv] at h
  ring_nf at h
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [ha, hb] at h
  push_cast
  linear_combination h

set_option maxHeartbeats 800000 in
theorem anti_row3 (m : Fin 4 → Fin 4 → ℤ)
    (hr : star (β0 1 0) • column m 2 =
      star (β0 2 0) • column m 1 - star (β0 2 1) • column m 0) :
    -5*m 0 0 + 3*m 0 3 + 3*m 1 0 - 2*m 1 2 - m 1 3 - 5*m 2 2 + 2*m 2 3 = 0 ∧
    -3*m 0 0 + 2*m 0 3 + 3*m 1 0 - m 1 2 - 2*m 1 3 - 3*m 2 2 = 0 ∧
    m 1 2 = 0 ∧
    m 0 0 - m 0 3 + m 1 2 + m 2 2 = 0 := by
  apply rad_split
    (-5*m 0 0 + 3*m 0 3 + 3*m 1 0 - 2*m 1 2 - m 1 3 - 5*m 2 2 + 2*m 2 3)
    (-3*m 0 0 + 2*m 0 3 + 3*m 1 0 - m 1 2 - 2*m 1 3 - 3*m 2 2)
    (m 1 2)
    (m 0 0 - m 0 3 + m 1 2 + m 2 2)
  have h := congrArg (fun v : V => (v 1).im) hr
  simp [column, Fin.sum_univ_four, β0_apply, bv, zv] at h
  ring_nf at h
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ha] at h
  push_cast
  linear_combination h

/-- The conjugated period relation forces both complex basis vectors into
the kernel. -/
theorem no_anti : ¬ ∃ L : V →L[ℝ] V, (∀ a, L (Complex.I • a) = -(Complex.I • L a)) ∧ L ≠ 0 ∧
      ∀ z ∈ Lat β0, L z ∈ Lat β0 := by
  rintro ⟨L,h,hne,hL⟩
  obtain ⟨m, hm⟩ := lat_columns L hL
  have hr := congrArg L (period_relation (β0 2))
  rw [map_sub, conjugate_rule L h, conjugate_rule L h, conjugate_rule L h, hm, hm, hm] at hr
  obtain ⟨r0,r1,r2,r3⟩ := anti_row0 m hr
  obtain ⟨r4,r5,r6,r7⟩ := anti_row1 m hr
  obtain ⟨r8,r9,r10,r11⟩ := anti_row2 m hr
  obtain ⟨r12,r13,r14,r15⟩ := anti_row3 m hr
  have z01 : m 0 1 = 0 := by linarith only [r2,r3,r6]
  have z03 : m 0 3 = 0 := by linarith only [r10,r11,r14]
  have z00 : m 0 0 = 0 := by linarith only [r10,r11,r14,r15]
  have z13 : m 1 3 = 0 := by linarith only [z01,z03,r2]
  have z02 : m 0 2 = 0 := by linarith only [z01,z13,r6,r7]
  have z11 : m 1 1 = 0 := by linarith only [z01,z02,z03,z00,z13,r4,r6,r10]
  have z10 : m 1 0 = 0 := by linarith only [z00,z03,z13,r10,r13,r14]
  have hv0 : L (β0 0) = 0 := by rw [hm]; simp [column, Fin.sum_univ_four, z00,z01,z02,z03]
  have hv1 : L (β0 1) = 0 := by rw [hm]; simp [column, Fin.sum_univ_four, z10,z11,r14,z13]
  apply hne
  ext v : 1
  have hv := congrArg L (period_relation v)
  rw [map_sub, conjugate_rule L h, conjugate_rule L h, conjugate_rule L h,
    hv0, hv1, smul_zero, smul_zero, sub_zero] at hv
  exact (smul_eq_zero.mp hv).resolve_left (by simpa using period_nonzero)

/-! ## The two lattice equivalences -/

def byColumns (f : Fin 4 → V) : V →ₗ[ℝ] V := β0.constr ℝ f

theorem byColumns_apply (f : Fin 4 → V) (i : Fin 4) :
    byColumns f (β0 i) = f i := β0.constr_basis ℝ f i

theorem byColumns_mem (f : Fin 4 → V) (hf : ∀ i, f i ∈ Lat β0)
    (z : V) (hz : z ∈ Lat β0) : byColumns f z ∈ Lat β0 := by
  obtain ⟨n, rfl⟩ := (mem_lat β0 z).1 hz
  rw [map_sum]
  refine (Lat β0).sum_mem (fun i _ => ?_)
  rw [map_zsmul, byColumns_apply]
  exact (Lat β0).zsmul_mem (hf i) (n i)

theorem byColumns_inv (f g : Fin 4 → V)
    (hfg : ∀ i, byColumns f (g i) = β0 i) :
    Function.LeftInverse (byColumns f) (byColumns g) := by
  have h : (byColumns f).comp (byColumns g) = LinearMap.id := by
    apply β0.ext
    intro i
    rw [LinearMap.comp_apply, byColumns_apply, hfg, LinearMap.id_apply]
  exact fun z => DFunLike.congr_fun h z

theorem lattice_equiv (f g : Fin 4 → V)
    (hf : ∀ i, f i ∈ Lat β0) (hg : ∀ i, g i ∈ Lat β0)
    (hfg : ∀ i, byColumns f (g i) = β0 i) (hgf : ∀ i, byColumns g (f i) = β0 i) :
    ∃ L : V ≃L[ℝ] V, (∀ z, z ∈ Lat β0 ↔ L z ∈ Lat β0) ∧ ∀ i, L (β0 i) = f i := by
  let e : V ≃ₗ[ℝ] V :=
    { byColumns f with
      invFun := byColumns g
      left_inv := byColumns_inv g f hgf
      right_inv := byColumns_inv f g hfg }
  refine ⟨e.toContinuousLinearEquiv, ?_, byColumns_apply f⟩
  intro z
  refine ⟨byColumns_mem f hf z, fun hz => ?_⟩
  have h := byColumns_mem g hg (byColumns f z) hz
  rwa [byColumns_inv g f hgf z] at h

def isoV : Fin 4 → V := ![β0 1 + β0 2, -β0 0 - β0 2 - β0 3, β0 0 - β0 1, -β0 1]
def isoInv : Fin 4 → V := ![β0 2 - β0 3, -β0 3, β0 0 + β0 3, -β0 0 - β0 1 - β0 2]

def symV : Fin 4 → V := ![-β0 1 - β0 3, β0 0, β0 3, -β0 0 - β0 2]
def symInv : Fin 4 → V := ![β0 1, -β0 0 - β0 2, -β0 1 - β0 3, β0 2]

theorem iso_equiv :
    ∃ L : V ≃L[ℝ] V, (∀ z, z ∈ Lat β0 ↔ L z ∈ Lat β0) ∧ ∀ i, L (β0 i) = isoV i := by
  apply lattice_equiv isoV isoInv
  · intro i
    fin_cases i <;> simp [isoV] <;>
      repeat' first | exact period_mem _ | apply (Lat β0).add_mem | apply (Lat β0).neg_mem | apply (Lat β0).sub_mem
  · intro i
    fin_cases i <;> simp [isoInv] <;>
      repeat' first | exact period_mem _ | apply (Lat β0).add_mem | apply (Lat β0).neg_mem | apply (Lat β0).sub_mem
  · intro i
    fin_cases i <;> simp [isoInv, byColumns_apply, isoV]
    abel
  · intro i
    fin_cases i <;> simp [isoV, byColumns_apply, isoInv]
    abel

theorem sym_equiv :
    ∃ L : V ≃L[ℝ] V, (∀ z, z ∈ Lat β0 ↔ L z ∈ Lat β0) ∧ ∀ i, L (β0 i) = symV i := by
  apply lattice_equiv symV symInv
  · intro i
    fin_cases i <;> simp [symV] <;>
      repeat' first | exact period_mem _ | apply (Lat β0).add_mem | apply (Lat β0).neg_mem | apply (Lat β0).sub_mem
  · intro i
    fin_cases i <;> simp [symInv] <;>
      repeat' first | exact period_mem _ | apply (Lat β0).add_mem | apply (Lat β0).neg_mem | apply (Lat β0).sub_mem
  · intro i
    fin_cases i <;> simp [symInv, byColumns_apply, symV]
  · intro i
    fin_cases i <;> simp [symV, byColumns_apply, symInv]

set_option maxHeartbeats 800000 in
theorem iso_det (L : V ≃L[ℝ] V) (hL : ∀ i, L (β0 i) = isoV i) :
    0 < LinearMap.det (L : V →ₗ[ℝ] V) := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![0,-1,1,0; 1,0,-1,-1; 1,-1,0,0; 0,-1,0,0]
  have hM : LinearMap.toMatrix β0 β0 (L : V →ₗ[ℝ] V) = M.map (fun x => (x : ℝ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change β0.repr (L (β0 j)) i = _
    rw [hL]
    fin_cases i <;> fin_cases j <;> simp [isoV, M]
  have hD : M.det = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three]
    rfl
  rw [← LinearMap.det_toMatrix β0, hM, ← Int.cast_det, hD]
  norm_num

/-! ## Verification on the period basis -/

set_option maxHeartbeats 6000000 in
theorem iso_gram (i j : Fin 4) : G2 (isoV i) (isoV j) = G1 (β0 i) (β0 j) := by
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha3 : √2 ^ 3 = 2 * √2 := by linear_combination √2 * ha
  have hb3 : √3 ^ 3 = 3 * √3 := by linear_combination √3 * hb
  rw [G2, G1, hform_apply, hform_apply]
  fin_cases i <;> fin_cases j <;>
    simp [isoV, β0_apply, bv, zv] <;>
    ring_nf <;> simp only [ha, hb, ha3, hb3] <;> ring

set_option maxHeartbeats 6000000 in
theorem sym_gram (i j : Fin 4) :
    G2 (Complex.I • symV i) (symV j) = G1 (Complex.I • β0 i) (β0 j) := by
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha3 : √2 ^ 3 = 2 * √2 := by linear_combination √2 * ha
  have hb3 : √3 ^ 3 = 3 * √3 := by linear_combination √3 * hb
  rw [G2, G1, hform_apply, hform_apply]
  fin_cases i <;> fin_cases j <;>
    simp [symV, β0_apply, bv, zv] <;>
    ring_nf <;> simp only [ha, hb, ha3, hb3] <;> ring

theorem equal_on_basis (L : V ≃L[ℝ] V) (G H : V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ i j, H (L (β0 i)) (L (β0 j)) = G (β0 i) (β0 j)) (a b : V) :
    H (L a) (L b) = G a b := by
  rw [← β0.sum_repr a, ← β0.sum_repr b]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, h]

theorem ex_isom : ∃ L : V ≃L[ℝ] V, (∀ z, z ∈ Lat β0 ↔ L z ∈ Lat β0) ∧
    0 < LinearMap.det (L : V →ₗ[ℝ] V) ∧ ∀ a b, G2 (L a) (L b) = G1 a b := by
  obtain ⟨L, hl, hv⟩ := iso_equiv
  refine ⟨L, hl, iso_det L hv, equal_on_basis L G1 G2 ?_⟩
  intro i j
  rw [hv, hv, iso_gram]

theorem ex_symp : ∃ L : V ≃L[ℝ] V, (∀ z, z ∈ Lat β0 ↔ L z ∈ Lat β0) ∧
    ∀ a b, G2 (Complex.I • L a) (L b) = G1 (Complex.I • a) b := by
  obtain ⟨L, hl, hv⟩ := sym_equiv
  let J := (Complex.I • (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ
  refine ⟨L, hl, equal_on_basis L (G1.comp J) (G2.comp J) ?_⟩
  intro i j
  change G2 (Complex.I • L (β0 i)) (L (β0 j)) = G1 (Complex.I • β0 i) (β0 j)
  rw [hv, hv, sym_gram]

/-! ## Assembly -/

theorem no_conj : ¬ HasConjugateSubmanifold (n := 2) (Tor.{u} β0) := by
  rintro ⟨d, hd, W, i1, i2, i3, i4, i5, i6, i7, i8, j, e, hemb, hj, hi, he⟩
  rcases Nat.lt_or_ge d 2 with h | h
  · obtain rfl : d = 1 := by omega
    exact no_class (sub_curve β0 j hj hi)
  · exact no_anti (sub_big β0 d h j e hemb hj hi he)

theorem final : ∃ (g : SmoothMetric (n := 2) (X := Tor.{u} β0)) (h : SmoothMetric (n := 2) (X := Tor.{v} β0)),
    IsKahler g ∧ IsKahler h ∧ ¬ HasConjugateSubmanifold (n := 2) (Tor.{u} β0) ∧
    (∃ e, PreservesKahlerForm g h e) ∧
    (∃ e : Tor.{u} β0 ≃ₘ⟮realModel 2, realModel 2⟯ Tor.{v} β0, CommutesWithComplexStructure e) ∧
    (∃ e, PreservesComplexOrientation e ∧ PreservesMetric g h e) ∧
    ¬ ∃ e, PreservesKahlerForm g h e ∧ CommutesWithComplexStructure e := by
  refine ⟨flatMetric β0 G1 G1_symm G1_pos, flatMetric β0 G2 G2_symm G2_pos,
    flatMetric_kahler β0 _ _ _ G1_I, flatMetric_kahler β0 _ _ _ G2_I, no_conj, ?_, ?_, ?_, ?_⟩
  · obtain ⟨L, hL, hG⟩ := ex_symp
    obtain ⟨e, -, he, -⟩ := linear_diffeo.{u, v} β0 β0 L hL
    refine ⟨e, fun x a b => ?_⟩
    intro D
    erw [complexStructure_tor, complexStructure_tor, he, he]
    exact hG a b
  · obtain ⟨e, -, he, -⟩ := linear_diffeo.{u, v} β0 β0 (ContinuousLinearEquiv.refl ℝ V) (fun z => Iff.rfl)
    refine ⟨e, fun x a => ?_⟩
    intro D
    erw [complexStructure_tor, complexStructure_tor, he, he]
    rfl
  · obtain ⟨L, hL, hd, hG⟩ := ex_isom
    obtain ⟨e, -, he, ho⟩ := linear_diffeo.{u, v} β0 β0 L hL
    refine ⟨e, ho hd, fun x a b => ?_⟩
    intro D
    erw [he, he]
    exact hG a b
  · rintro ⟨e, hK, hC⟩
    have h1 : ∀ (x : Tor.{u} β0) (a : V), dR β0 β0 e x (Complex.I • a) = (1 : ℝ) • Complex.I • dR β0 β0 e x a := by
      intro x a
      have := hC x a
      dsimp only at this
      erw [complexStructure_tor, complexStructure_tor] at this
      rw [one_smul]
      exact this
    obtain ⟨L, hL1, hL2, hL3⟩ := rigid β0 β0 e (e.contMDiff.mdifferentiable (by simp)) 1 (Or.inl rfl) h1
    refine no_lin ⟨L, fun a => by simpa using hL1 a, hL3, fun a b => ?_⟩
    have := hK (proj β0 0) a b
    dsimp only at this
    erw [complexStructure_tor, complexStructure_tor, hL2, hL2] at this
    exact this

end
end KT

open OMA.S_mo_370923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370923.main) := by
  intro H
  obtain ⟨g, h, h1, h2, h3, h4, h5, h6, h7⟩ := KT.final
  exact h7 (H 2 (KT.Tor KT.β0) (KT.Tor KT.β0) g h h1 h2 h3 h4 h5 h6)
