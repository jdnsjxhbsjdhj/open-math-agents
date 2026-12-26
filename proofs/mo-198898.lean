import OMAStatements.S_mo_198898
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Covering.AddCircle

noncomputable section

namespace MO198898Disproof

open Filter MeasureTheory Set Topology
open OMA.S_mo_198898

/-! ### Section 1: The compact smooth 2-torus and its smooth universal cover -/

abbrev E2 : Type := Euclid 2

abbrev I2 : ModelWithCorners ℝ E2 E2 := modelWithCornersSelf ℝ E2

abbrev T1 : Type := AddCircle (1 : ℝ)

abbrev T2 : Type := T1 × T1

def mkE2 (x y : ℝ) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

lemma mkE2_apply_zero (x y : ℝ) : mkE2 x y 0 = x := rfl

lemma mkE2_apply_one (x y : ℝ) : mkE2 x y 1 = y := rfl

lemma e2_eq_mkE2 (u : E2) : u = mkE2 (u 0) (u 1) := by
  ext i; fin_cases i <;> rfl

def e2Basis0 : E2 := mkE2 1 0

def e2Basis1 : E2 := mkE2 0 1

lemma e2_decomp (u : E2) : u = u 0 • e2Basis0 + u 1 • e2Basis1 := by
  ext i; fin_cases i <;> simp [e2Basis0, e2Basis1, mkE2]

lemma coord_le_norm (u : E2) (i : Fin 2) : |u i| ≤ ‖u‖ := by
  rw [EuclideanSpace.norm_eq u, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : E2 => u i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_mkE2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => mkE2 (f x) (g x)) := by
  have h : (fun x => mkE2 (f x) (g x)) = fun x => f x • e2Basis0 + g x • e2Basis1 := by
    funext x; ext i; fin_cases i <;> simp [mkE2, e2Basis0, e2Basis1]
  rw [h]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

def latVec (z : ℤ × ℤ) : E2 := mkE2 (z.1 : ℝ) (z.2 : ℝ)

lemma latVec_zero : latVec (0, 0) = 0 := by
  ext i; fin_cases i <;> simp [latVec, mkE2]

lemma latVec_add (z₁ z₂ : ℤ × ℤ) : latVec (z₁ + z₂) = latVec z₁ + latVec z₂ := by
  ext i; fin_cases i <;> simp [latVec, mkE2]

lemma latVec_neg (z : ℤ × ℤ) : latVec (-z) = -latVec z := by
  ext i; fin_cases i <;> simp [latVec, mkE2]

lemma latVec_eq_zero_of_norm_lt {z : ℤ × ℤ} (h : ‖latVec z‖ < 1) : z = (0, 0) := by
  have h0 : |(z.1 : ℝ)| < 1 := lt_of_le_of_lt (coord_le_norm (latVec z) 0) h
  have h1 : |(z.2 : ℝ)| < 1 := lt_of_le_of_lt (coord_le_norm (latVec z) 1) h
  exact Prod.ext (Int.abs_lt_one_iff.mp (by exact_mod_cast h0))
    (Int.abs_lt_one_iff.mp (by exact_mod_cast h1))

def torusProj (u : E2) : T2 :=
  ((u 0 : T1), (u 1 : T1))

lemma torusProj_zero : torusProj 0 = (0, 0) := by
  simp [torusProj]

lemma torusProj_add (u v : E2) : torusProj (u + v) = torusProj u + torusProj v := by
  simp [torusProj, QuotientAddGroup.mk_add]

lemma torusProj_add_latVec (u : E2) (z : ℤ × ℤ) : torusProj (u + latVec z) = torusProj u := by
  have h1 : ∀ k : ℤ, ((k : ℝ) : T1) = 0 := fun k =>
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩)
  rw [torusProj_add]
  simp [torusProj, latVec, mkE2, h1]

lemma torusProj_eq_iff {u v : E2} :
    torusProj u = torusProj v ↔ ∃ z : ℤ × ℤ, u = v + latVec z := by
  constructor
  · intro h
    have h0 : ((u 0 : ℝ) : T1) = (v 0 : T1) := (Prod.ext_iff.mp h).1
    have h1 : ((u 1 : ℝ) : T1) = (v 1 : T1) := (Prod.ext_iff.mp h).2
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h0 h1
    rcases h0 with ⟨k0, hk0⟩
    rcases h1 with ⟨k1, hk1⟩
    refine ⟨(-k0, -k1), ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk0 hk1
    ext i; fin_cases i <;> simp [latVec, mkE2] <;> linarith
  · rintro ⟨z, rfl⟩
    exact torusProj_add_latVec v z

lemma continuous_torusProj : Continuous torusProj :=
  (continuous_quot_mk.comp (contDiff_coord 0).continuous).prodMk
    (continuous_quot_mk.comp (contDiff_coord 1).continuous)

lemma surjective_torusProj : Function.Surjective torusProj := by
  rintro ⟨x, y⟩
  rcases QuotientAddGroup.mk_surjective x with ⟨a, rfl⟩
  rcases QuotientAddGroup.mk_surjective y with ⟨b, rfl⟩
  exact ⟨mkE2 a b, rfl⟩

lemma isOpenMap_torusProj : IsOpenMap torusProj := by
  have heq : torusProj =
      (Prod.map (QuotientAddGroup.mk : ℝ → T1) (QuotientAddGroup.mk : ℝ → T1)) ∘
        (fun u : E2 => (u 0, u 1)) := rfl
  rw [heq]
  have h1 : IsOpenMap (QuotientAddGroup.mk : ℝ → T1) := QuotientAddGroup.isOpenMap_coe
  let hhomeo : E2 ≃ₜ (ℝ × ℝ) :=
    { toFun := fun u => (u 0, u 1)
      invFun := fun p => mkE2 p.1 p.2
      left_inv := fun u => (e2_eq_mkE2 u).symm
      right_inv := fun p => Prod.ext rfl rfl
      continuous_toFun := (contDiff_coord 0).continuous.prodMk (contDiff_coord 1).continuous
      continuous_invFun := (contDiff_mkE2 contDiff_fst contDiff_snd).continuous }
  exact (h1.prodMap h1).comp hhomeo.isOpenMap

lemma injOn_torusProj_ball (c : E2) : InjOn torusProj (Metric.ball c (1 / 4 : ℝ)) := by
  intro u hu v hv huv
  rcases torusProj_eq_iff.mp huv with ⟨z, rfl⟩
  have hnorm : ‖latVec z‖ < 1 := by
    have hu' : ‖v + latVec z - c‖ < 1 / 4 := by simpa [dist_eq_norm] using hu
    have hv' : ‖v - c‖ < 1 / 4 := by simpa [dist_eq_norm] using hv
    have htri : ‖latVec z‖ ≤ ‖v + latVec z - c‖ + ‖v - c‖ := by
      simpa using norm_sub_le (v + latVec z - c) (v - c)
    linarith
  rw [latVec_eq_zero_of_norm_lt hnorm, latVec_zero, add_zero]

def torusProjLocal (c : E2) : OpenPartialHomeomorph E2 T2 :=
  let B : Set E2 := Metric.ball c (1 / 4 : ℝ)
  let e : PartialEquiv E2 T2 := Set.InjOn.toPartialEquiv torusProj B (injOn_torusProj_ball c)
  { toPartialEquiv := e
    open_source := Metric.isOpen_ball
    open_target := isOpenMap_torusProj B Metric.isOpen_ball
    continuousOn_toFun := continuous_torusProj.continuousOn
    continuousOn_invFun := by
      change ContinuousOn e.symm (torusProj '' B)
      rw [continuousOn_open_iff (isOpenMap_torusProj B Metric.isOpen_ball)]
      intro U hU
      have himg : torusProj '' B ∩ e.symm ⁻¹' U = torusProj '' (B ∩ U) := by
        ext x; constructor
        · rintro ⟨hx, hxu⟩
          exact ⟨e.symm x, ⟨e.map_target hx, hxu⟩, e.right_inv hx⟩
        · rintro ⟨w, ⟨hwB, hwU⟩, rfl⟩
          refine ⟨⟨w, hwB, rfl⟩, ?_⟩
          have hw : e.symm (torusProj w) = w := e.left_inv hwB
          simpa [hw] using hwU
      rw [himg]
      exact isOpenMap_torusProj _ (Metric.isOpen_ball.inter hU) }

def torusChart (c : E2) : OpenPartialHomeomorph T2 E2 :=
  (torusProjLocal c).symm

lemma torusProj_torusChart {c : E2} {x : T2} (hx : x ∈ (torusChart c).source) :
    torusProj (torusChart c x) = x :=
  (torusProjLocal c).right_inv hx

lemma torusChart_torusProj {c u : E2} (hu : u ∈ Metric.ball c (1 / 4 : ℝ)) :
    torusChart c (torusProj u) = u :=
  (torusProjLocal c).left_inv hu

lemma torusChart_transition_eq {c₁ c₂ w : E2}
    (hw : w ∈ ((torusChart c₁).symm.trans (torusChart c₂)).source) :
    ∃ z : ℤ × ℤ, ∀ᶠ w' in 𝓝 w, torusChart c₂ (torusProj w') = w' + latVec z := by
  have hw2 : torusProj w ∈ (torusChart c₂).source := hw.2
  rcases torusProj_eq_iff.mp (torusProj_torusChart hw2) with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hmem : Metric.ball c₂ (1 / 4 : ℝ) ∈ 𝓝 (w + latVec z) := by
    rw [← hz]
    exact Metric.isOpen_ball.mem_nhds ((torusChart c₂).map_source hw2)
  have hcont : Continuous (fun w' : E2 => w' + latVec z) := continuous_id.add continuous_const
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hmem] with w' hw'
  rw [← torusProj_add_latVec w' z]
  exact torusChart_torusProj hw'

instance instChartedSpaceT2 : ChartedSpace E2 T2 where
  atlas := range torusChart
  chartAt x := torusChart (Classical.choose (surjective_torusProj x))
  mem_chart_source x :=
    ⟨Classical.choose (surjective_torusProj x), Metric.mem_ball_self (by norm_num),
      Classical.choose_spec (surjective_torusProj x)⟩
  chart_mem_atlas _ := ⟨_, rfl⟩

instance instIsManifoldT2 : IsManifold I2 ((⊤ : ℕ∞) : WithTop ℕ∞) T2 where
  compatible := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases torusChart_transition_eq (c₁ := c₁) (c₂ := c₂) hw.1 with ⟨z, hz⟩
      have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' : E2 => w' + latVec z) w :=
        contDiffAt_id.add contDiffAt_const
      exact (hcd.congr_of_eventuallyEq hz).contDiffWithinAt
    · intro w hw
      rcases torusChart_transition_eq (c₁ := c₂) (c₂ := c₁) hw.1 with ⟨z, hz⟩
      have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' : E2 => w' + latVec z) w :=
        contDiffAt_id.add contDiffAt_const
      exact (hcd.congr_of_eventuallyEq hz).contDiffWithinAt

instance instSecondCountableT2 : SecondCountableTopology T2 := by
  let B := TopologicalSpace.countableBasis E2
  have hB : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis E2
  have hcnt : B.Countable := TopologicalSpace.countable_countableBasis E2
  refine ⟨⟨(fun U => torusProj '' U) '' B, hcnt.image _,
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom⟩⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact isOpenMap_torusProj U (hB.isOpen hU)
  · intro x V hxV hV
    rcases surjective_torusProj x with ⟨u, rfl⟩
    rcases hB.mem_nhds_iff.mp ((hV.preimage continuous_torusProj).mem_nhds hxV) with
      ⟨U, hU, huU, hUV⟩
    exact ⟨torusProj '' U, ⟨U, hU, rfl⟩, ⟨u, huU, rfl⟩, image_subset_iff.mpr hUV⟩

instance instConnectedT2 : ConnectedSpace T2 where
  isPreconnected_univ := by
    rw [← surjective_torusProj.range_eq, ← image_univ]
    exact isPreconnected_univ.image torusProj continuous_torusProj.continuousOn
  toNonempty := ⟨(0, 0)⟩

lemma isCoveringMap_torusProj : IsCoveringMap torusProj := by
  have h1 : IsCoveringMap (QuotientAddGroup.mk : ℝ → T1) := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hprod : IsCoveringMap
      (Prod.map (QuotientAddGroup.mk : ℝ → T1) (QuotientAddGroup.mk : ℝ → T1)) := by
    rintro ⟨x₁, x₂⟩
    rcases QuotientAddGroup.mk_surjective x₁ with ⟨r₁, rfl⟩
    rcases QuotientAddGroup.mk_surjective x₂ with ⟨r₂, rfl⟩
    have he1 := h1 (r₁ : T1)
    have he2 := h1 (r₂ : T1)
    let d1 := he1.1
    let d2 := he2.1
    have hne1 : Nonempty ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₁ : T1)}) := ⟨⟨r₁, rfl⟩⟩
    have hne2 : Nonempty ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₂ : T1)}) := ⟨⟨r₂, rfl⟩⟩
    let eF : ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₁ : T1)}) ×
        ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₂ : T1)}) ≃ₜ
        ↥(Prod.map (QuotientAddGroup.mk : ℝ → T1) (QuotientAddGroup.mk : ℝ → T1) ⁻¹'
          {((r₁ : T1), (r₂ : T1))}) :=
      ((Homeomorph.Set.prod ((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₁ : T1)})
        ((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₂ : T1)})).symm).trans
        (Homeomorph.setCongr (by ext ⟨a, b⟩; simp [Prod.map]))
    let _ : Nonempty ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₁ : T1)}) := hne1
    let _ : Nonempty ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₂ : T1)}) := hne2
    let tr1 := he1.toTrivialization
    let tr2 := he2.toTrivialization
    have hmem1 : (r₁ : T1) ∈ tr1.baseSet := he1.mem_toTrivialization_baseSet
    have hmem2 : (r₂ : T1) ∈ tr2.baseSet := he2.mem_toTrivialization_baseSet
    have _ : DiscreteTopology
        (↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₁ : T1)}) ×
          ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₂ : T1)})) :=
      @instDiscreteTopologyProd _ _ _ _ d1 d2
    have _ : DiscreteTopology
        ↥(Prod.map (QuotientAddGroup.mk : ℝ → T1) (QuotientAddGroup.mk : ℝ → T1) ⁻¹'
          {((r₁ : T1), (r₂ : T1))}) := eF.discreteTopology
    let tr12 : Bundle.Trivialization
        (↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₁ : T1)}) ×
          ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₂ : T1)}))
        (Prod.map (QuotientAddGroup.mk : ℝ → T1) (QuotientAddGroup.mk : ℝ → T1)) :=
      { toPartialEquiv :=
          { toFun := fun p => (((tr1 p.1).1, (tr2 p.2).1), ((tr1 p.1).2, (tr2 p.2).2))
            invFun := fun q => (tr1.invFun (q.1.1, q.2.1), tr2.invFun (q.1.2, q.2.2))
            source := tr1.source ×ˢ tr2.source
            target := (tr1.baseSet ×ˢ tr2.baseSet) ×ˢ univ
            map_source' := fun p hp =>
              ⟨⟨(tr1.map_source hp.1).1, (tr2.map_source hp.2).1⟩, mem_univ _⟩
            map_target' := fun q hq =>
              ⟨tr1.map_target (tr1.target_eq.symm ▸ ⟨hq.1.1, mem_univ q.2.1⟩),
                tr2.map_target (tr2.target_eq.symm ▸ ⟨hq.1.2, mem_univ q.2.2⟩)⟩
            left_inv' := fun p hp =>
              Prod.ext (tr1.left_inv hp.1) (tr2.left_inv hp.2)
            right_inv' := fun q hq => by
              have hm1 : (q.1.1, q.2.1) ∈ tr1.target := by
                rw [tr1.target_eq]; exact ⟨hq.1.1, mem_univ q.2.1⟩
              have hm2 : (q.1.2, q.2.2) ∈ tr2.target := by
                rw [tr2.target_eq]; exact ⟨hq.1.2, mem_univ q.2.2⟩
              have h1' : tr1 (tr1.invFun (q.1.1, q.2.1)) = (q.1.1, q.2.1) := tr1.right_inv hm1
              have h2' : tr2 (tr2.invFun (q.1.2, q.2.2)) = (q.1.2, q.2.2) := tr2.right_inv hm2
              dsimp only; rw [h1', h2'] }
        open_source := tr1.open_source.prod tr2.open_source
        open_target := (tr1.open_baseSet.prod tr2.open_baseSet).prod isOpen_univ
        continuousOn_toFun := by
          have hc1 : ContinuousOn (fun p : ℝ × ℝ => tr1 p.1) (tr1.source ×ˢ tr2.source) :=
            tr1.continuousOn_toFun.comp continuous_fst.continuousOn (fun _ h => h.1)
          have hc2 : ContinuousOn (fun p : ℝ × ℝ => tr2 p.2) (tr1.source ×ˢ tr2.source) :=
            tr2.continuousOn_toFun.comp continuous_snd.continuousOn (fun _ h => h.2)
          exact ((continuous_fst.comp_continuousOn hc1).prodMk
            (continuous_fst.comp_continuousOn hc2)).prodMk
            ((continuous_snd.comp_continuousOn hc1).prodMk (continuous_snd.comp_continuousOn hc2))
        continuousOn_invFun := by
          let F1 := ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₁ : T1)})
          let F2 := ↥((QuotientAddGroup.mk : ℝ → T1) ⁻¹' {(r₂ : T1)})
          have ha1 : Continuous (fun q : (T1 × T1) × (F1 × F2) => (q.1.1, q.2.1)) :=
            (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
          have ha2 : Continuous (fun q : (T1 × T1) × (F1 × F2) => (q.1.2, q.2.2)) :=
            (continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
          exact (tr1.continuousOn_invFun.comp ha1.continuousOn
              (fun q h => tr1.target_eq.symm ▸ ⟨h.1.1, mem_univ q.2.1⟩)).prodMk
            (tr2.continuousOn_invFun.comp ha2.continuousOn
              (fun q h => tr2.target_eq.symm ▸ ⟨h.1.2, mem_univ q.2.2⟩))
        baseSet := tr1.baseSet ×ˢ tr2.baseSet
        open_baseSet := tr1.open_baseSet.prod tr2.open_baseSet
        source_eq := by ext p; simp [tr1.source_eq, tr2.source_eq, Prod.map]
        target_eq := rfl
        proj_toFun := fun p hp =>
          Prod.ext (tr1.proj_toFun p.1 hp.1) (tr2.proj_toFun p.2 hp.2) }
    let trP := tr12.transFiberHomeomorph eF
    have hmemP : ((r₁ : T1), (r₂ : T1)) ∈ trP.baseSet := ⟨hmem1, hmem2⟩
    exact IsEvenlyCovered.of_trivialization (t := trP) hmemP
  let hhomeo : E2 ≃ₜ (ℝ × ℝ) :=
    { toFun := fun u => (u 0, u 1)
      invFun := fun p => mkE2 p.1 p.2
      left_inv := fun u => (e2_eq_mkE2 u).symm
      right_inv := fun _ => Prod.ext rfl rfl
      continuous_toFun := (contDiff_coord 0).continuous.prodMk (contDiff_coord 1).continuous
      continuous_invFun := (contDiff_mkE2 contDiff_fst contDiff_snd).continuous }
  exact hprod.comp_homeomorph hhomeo

lemma chart_comp_torusProj_eventuallyEq (u : E2) :
    ∃ z : ℤ × ℤ, ∀ᶠ w in 𝓝 u, chartAt E2 (torusProj u) (torusProj w) = w + latVec z := by
  let c := Classical.choose (surjective_torusProj (torusProj u))
  have hch : chartAt E2 (torusProj u) = torusChart c := rfl
  rw [hch]
  refine torusChart_transition_eq ⟨Metric.mem_ball_self (by norm_num), ?_⟩
  rw [← hch]; exact mem_chart_source E2 (torusProj u)

lemma smooth_torusProj : ContMDiff I2 I2 ((⊤ : ℕ∞) : WithTop ℕ∞) torusProj := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨continuous_torusProj.continuousAt, ?_⟩
  rcases chart_comp_torusProj_eventuallyEq u with ⟨z, hz⟩
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : E2 => w + latVec z) u :=
    contDiffAt_id.add contDiffAt_const
  have hz' : (extChartAt I2 (torusProj u) ∘ torusProj ∘ (extChartAt I2 u).symm) =ᶠ[𝓝 u]
      fun w : E2 => w + latVec z := hz
  exact (hcd.congr_of_eventuallyEq hz').contDiffWithinAt

lemma local_diffeo_torusProj (u : E2) : Function.Bijective (mfderiv I2 I2 torusProj u) := by
  rcases chart_comp_torusProj_eventuallyEq u with ⟨z, hz⟩
  have hmd : MDifferentiableAt I2 I2 torusProj u :=
    (smooth_torusProj u).mdifferentiableAt (by norm_cast)
  simp only [mfderiv, hmd, ↓reduceIte]
  have hfd : HasFDerivAt (chartAt E2 (torusProj u) ∘ torusProj)
      (ContinuousLinearMap.id ℝ E2) u :=
    ((hasFDerivAt_id u).add_const (latVec z)).congr_of_eventuallyEq hz
  have hchart : chartAt E2 u = OpenPartialHomeomorph.refl E2 := rfl
  have heq : fderivWithin ℝ (writtenInExtChartAt I2 I2 u torusProj) (range I2)
      (extChartAt I2 u u) = ContinuousLinearMap.id ℝ E2 := by
    simpa [writtenInExtChartAt, extChartAt, hchart, Function.comp_def] using hfd.fderiv
  rw [heq]
  exact Function.bijective_id

lemma exists_lift_continuous (f : ℝ → T2) (hf : Continuous f) (u₀ : E2)
    (hu₀ : torusProj u₀ = f 0) :
    ∃ g : Icc (0 : ℝ) 1 → E2, Continuous g ∧ g ⟨0, by norm_num⟩ = u₀ ∧
      ∀ t : Icc (0 : ℝ) 1, torusProj (g t) = f t.1 := by
  have hopen : ∀ t : Icc (0 : ℝ) 1, ∃ c : E2, f t.1 ∈ (torusChart c).source := fun t => by
    rcases surjective_torusProj (f t.1) with ⟨c, hc⟩
    exact ⟨c, c, Metric.mem_ball_self (by norm_num), hc⟩
  choose cOf hcOf using hopen
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ t : Icc (0 : ℝ) 1, f ⁻¹' (torusChart (cOf t)).source :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hcOf ⟨x, hx⟩⟩
  rcases lebesgue_number_lemma_of_metric isCompact_Icc
      (fun t : Icc (0 : ℝ) 1 => (torusChart (cOf t)).open_source.preimage hf) hcov with
    ⟨δ, hδ, hleb⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hseg : ∀ k : ℕ, k < M →
      ∃ c : E2, ∀ x ∈ Icc ((k : ℝ) / M) (((k + 1 : ℕ) : ℝ) / M),
        f x ∈ (torusChart c).source := by
    intro k hk
    have hk1 : (k : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hk.le)
    rcases hleb ((k : ℝ) / M) ⟨by positivity, hk1⟩ with ⟨t, ht⟩
    refine ⟨cOf t, fun x hx => ht ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : |x - (k : ℝ) / M| ≤ 1 / (M : ℝ) := by
      rw [abs_le]
      have htop : ((k + 1 : ℕ) : ℝ) / M = (k : ℝ) / M + 1 / M := by push_cast; ring
      constructor <;> linarith [hx.1, hx.2]
    exact lt_of_le_of_lt hdiff (by simpa [M] using hN)
  have hind : ∀ k : ℕ, k ≤ M →
      ∃ g : Icc (0 : ℝ) ((k : ℝ) / M) → E2,
        Continuous g ∧ g ⟨0, le_rfl, by positivity⟩ = u₀ ∧
          ∀ t, torusProj (g t) = f t.1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => u₀, continuous_const, rfl, fun t => ?_⟩
      have ht : t.1 = 0 := le_antisymm (by simpa using t.2.2) t.2.1
      rw [ht, hu₀]
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨g₀, hg₀_cont, hg₀_0, hg₀_proj⟩
      rcases hseg k (Nat.lt_of_succ_le hk) with ⟨c, hc⟩
      let a : ℝ := (k : ℝ) / M
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / M
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast k.le_succ) hM_pos.le
      have hend : torusProj (g₀ ⟨a, ha0, le_rfl⟩) = torusProj (torusChart c (f a)) := by
        rw [hg₀_proj, torusProj_torusChart (hc a ⟨le_rfl, hab⟩)]
      rcases torusProj_eq_iff.mp hend with ⟨z, hz⟩
      let g : Icc (0 : ℝ) b → E2 := fun t =>
        if h : t.1 ≤ a then g₀ ⟨t.1, t.2.1, h⟩ else torusChart c (f t.1) + latVec z
      refine ⟨g, ?_, ?_, ?_⟩
      · have hcl0 : IsClosed {s : Icc (0 : ℝ) b | s.1 ≤ a} :=
          isClosed_le continuous_subtype_val continuous_const
        have hcl1 : IsClosed {s : Icc (0 : ℝ) b | a ≤ s.1} :=
          isClosed_le continuous_const continuous_subtype_val
        refine continuous_iff_isClosed.mpr fun K hK => ?_
        have h0c : Continuous (fun t : {s : Icc (0 : ℝ) b | s.1 ≤ a} => g t.1) := by
          have heq : (fun t : {s : Icc (0 : ℝ) b | s.1 ≤ a} => g t.1) =
              fun t => g₀ ⟨t.1.1, t.1.2.1, t.2⟩ := funext fun t => dif_pos t.2
          rw [heq]
          exact hg₀_cont.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        have h1c : Continuous (fun t : {s : Icc (0 : ℝ) b | a ≤ s.1} => g t.1) := by
          have heq : (fun t : {s : Icc (0 : ℝ) b | a ≤ s.1} => g t.1) =
              fun t => torusChart c (f t.1.1) + latVec z := funext fun t => by
            dsimp only [g]
            split_ifs with h
            · have hta : t.1.1 = a := le_antisymm h t.2
              have hsub : (⟨t.1.1, t.1.2.1, h⟩ : Icc (0 : ℝ) a) = ⟨a, ha0, le_rfl⟩ :=
                Subtype.ext hta
              rw [hsub, hz, hta]
            · rfl
          rw [heq]
          exact ((torusChart c).continuousOn.comp_continuous
            (hf.comp (continuous_subtype_val.comp continuous_subtype_val))
            (fun t => hc t.1.1 ⟨t.2, t.1.2.2⟩)).add continuous_const
        rcases isClosed_induced_iff.mp (hK.preimage h0c) with ⟨C₀, hC₀, hC₀_eq⟩
        rcases isClosed_induced_iff.mp (hK.preimage h1c) with ⟨C₁, hC₁, hC₁_eq⟩
        have hsplit : g ⁻¹' K =
            ({s | s.1 ≤ a} ∩ C₀) ∪ ({s | a ≤ s.1} ∩ C₁) := by
          ext s; constructor
          · intro hs
            rcases le_total s.1 a with hle | hge
            · have hm : (⟨s, hle⟩ : {r : Icc (0 : ℝ) b | r.1 ≤ a}) ∈ Subtype.val ⁻¹' C₀ := by
                rw [hC₀_eq]; exact hs
              exact Or.inl ⟨hle, hm⟩
            · have hm : (⟨s, hge⟩ : {r : Icc (0 : ℝ) b | a ≤ r.1}) ∈ Subtype.val ⁻¹' C₁ := by
                rw [hC₁_eq]; exact hs
              exact Or.inr ⟨hge, hm⟩
          · rintro (⟨hle, hs⟩ | ⟨hge, hs⟩)
            · have hm : (⟨s, hle⟩ : {r : Icc (0 : ℝ) b | r.1 ≤ a}) ∈ Subtype.val ⁻¹' C₀ := hs
              rw [hC₀_eq] at hm; exact hm
            · have hm : (⟨s, hge⟩ : {r : Icc (0 : ℝ) b | a ≤ r.1}) ∈ Subtype.val ⁻¹' C₁ := hs
              rw [hC₁_eq] at hm; exact hm
        rw [hsplit]
        exact (hcl0.inter hC₀).union (hcl1.inter hC₁)
      · simp [g, ha0, hg₀_0]
      · intro t
        dsimp [g]
        split_ifs with h
        · exact hg₀_proj ⟨t.1, t.2.1, h⟩
        · rw [torusProj_add_latVec, torusProj_torusChart (hc t.1 ⟨le_of_not_ge h, t.2.2⟩)]
  rcases hind M le_rfl with ⟨g, hg_cont, hg_0, hg_proj⟩
  have hMM : (M : ℝ) / M = 1 := div_self hM_pos.ne'
  let emb : Icc (0 : ℝ) 1 → Icc (0 : ℝ) ((M : ℝ) / M) :=
    fun t => ⟨t.1, t.2.1, by rw [hMM]; exact t.2.2⟩
  exact ⟨g ∘ emb, hg_cont.comp (continuous_subtype_val.subtype_mk _), hg_0,
    fun t => hg_proj (emb t)⟩

lemma lift_loop_unique_endpoint (p : Path ((0, 0) : T2) (0, 0)) :
    ∃! z : ℤ × ℤ, ∃ g : Path (0 : E2) (latVec z),
      ∀ t : unitInterval, torusProj (g t) = p t := by
  let f : ℝ → T2 := fun s => p (projIcc 0 1 zero_le_one s)
  have hf : Continuous f := p.continuous.comp continuous_projIcc
  rcases exists_lift_continuous f hf 0 (by simp [f, torusProj_zero]) with
    ⟨g, hg_cont, hg0, hg_proj⟩
  have hg1 : torusProj (g ⟨1, by norm_num⟩) = torusProj 0 := by
    rw [hg_proj, torusProj_zero]; simp [f]
  rcases torusProj_eq_iff.mp hg1 with ⟨z, hz⟩
  rw [zero_add] at hz
  let gp : Path (0 : E2) (latVec z) :=
    { toFun := g, continuous_toFun := hg_cont, source' := hg0, target' := hz }
  have hgp : ∀ t : unitInterval, torusProj (gp t) = p t := fun t => by
    simpa [f, gp, projIcc_of_mem zero_le_one t.2] using hg_proj t
  refine ⟨z, ⟨gp, hgp⟩, ?_⟩
  rintro z' ⟨gp', hgp'⟩
  have heq : (gp' : unitInterval → E2) = gp :=
    isCoveringMap_torusProj.eq_of_comp_eq gp'.continuous gp.continuous
      (funext fun t => by simp [hgp' t, hgp t]) (0 : unitInterval) (by simp)
  have h1 : latVec z' = latVec z := by simpa using congrFun heq 1
  have hdiff : latVec (z' - z) = 0 := by
    rw [sub_eq_add_neg, latVec_add, latVec_neg, h1, add_neg_cancel]
  exact sub_eq_zero.mp (latVec_eq_zero_of_norm_lt (by rw [hdiff, norm_zero]; norm_num))

def pathWind (p : Path ((0, 0) : T2) (0, 0)) : ℤ × ℤ :=
  Classical.choose (lift_loop_unique_endpoint p).exists

lemma pathWind_spec (p : Path ((0, 0) : T2) (0, 0)) :
    ∃ g : Path (0 : E2) (latVec (pathWind p)), ∀ t, torusProj (g t) = p t :=
  Classical.choose_spec (lift_loop_unique_endpoint p).exists

lemma pathWind_eq_of_lift {p : Path ((0, 0) : T2) (0, 0)} {z : ℤ × ℤ}
    (g : Path (0 : E2) (latVec z)) (hg : ∀ t, torusProj (g t) = p t) :
    pathWind p = z :=
  (lift_loop_unique_endpoint p).unique (pathWind_spec p) ⟨g, hg⟩

lemma pathWind_refl : pathWind (Path.refl (0, 0)) = (0, 0) :=
  pathWind_eq_of_lift ((Path.refl (0 : E2)).cast rfl latVec_zero)
    (fun _ => torusProj_zero)

lemma pathWind_trans (p q : Path ((0, 0) : T2) (0, 0)) :
    pathWind (p.trans q) = pathWind p + pathWind q := by
  rcases pathWind_spec p with ⟨gp, hgp⟩
  rcases pathWind_spec q with ⟨gq, hgq⟩
  let gq' : Path (latVec (pathWind p)) (latVec (pathWind p + pathWind q)) :=
    { toFun := fun t => gq t + latVec (pathWind p)
      continuous_toFun := gq.continuous.add continuous_const
      source' := by simp
      target' := by simp [latVec_add, add_comm] }
  refine pathWind_eq_of_lift (gp.trans gq') (fun t => ?_)
  simp only [Path.trans_apply]
  split_ifs
  · exact hgp _
  · change torusProj (gq _ + latVec (pathWind p)) = q _
    rw [torusProj_add_latVec]; exact hgq _

lemma pathWind_homotopic {p q : Path ((0, 0) : T2) (0, 0)} (h : p.Homotopic q) :
    pathWind p = pathWind q := by
  let F := h.some
  have hloc : ∀ s₀ : unitInterval, ∀ᶠ s in 𝓝 s₀,
      pathWind (F.eval s) = pathWind (F.eval s₀) := by
    intro s₀
    rcases pathWind_spec (F.eval s₀) with ⟨g₀, hg₀⟩
    let d : unitInterval × unitInterval → T2 := fun st => F st - F (s₀, st.2)
    have hd_cont : Continuous d :=
      F.continuous.sub (F.continuous.comp (continuous_const.prodMk continuous_snd))
    let V : Set T2 := (torusChart 0).source
    have h0V : ((0, 0) : T2) ∈ V :=
      ⟨0, Metric.mem_ball_self (by norm_num), torusProj_zero⟩
    have hsub : ({s₀} : Set unitInterval) ×ˢ (univ : Set unitInterval) ⊆ d ⁻¹' V := by
      rintro ⟨s, t⟩ ⟨hs, _⟩
      have hss : s = s₀ := mem_singleton_iff.mp hs
      subst hss
      change (0 : T2) ∈ V at h0V
      simpa [d] using h0V
    rcases generalized_tube_lemma isCompact_singleton isCompact_univ
        ((torusChart 0).open_source.preimage hd_cont) hsub with
      ⟨U, W, hU, _, hs₀U, hW, hUW⟩
    filter_upwards [hU.mem_nhds (hs₀U rfl)] with s hs
    have hmemV : ∀ t : unitInterval, F (s, t) - F (s₀, t) ∈ V :=
      fun t => hUW ⟨hs, hW (mem_univ t)⟩
    let δf : unitInterval → E2 := fun t => torusChart 0 (F (s, t) - F (s₀, t))
    have hδ_cont : Continuous δf :=
      (torusChart 0).continuousOn.comp_continuous
        ((F.continuous.comp (continuous_const.prodMk continuous_id)).sub
          (F.continuous.comp (continuous_const.prodMk continuous_id)))
        hmemV
    have hδ0 : δf 0 = 0 := by
      have hF0 : F (s, 0) = (0, 0) := by simp
      have hF0' : F (s₀, 0) = (0, 0) := by simp
      simp only [δf, hF0, hF0', sub_self, ← torusProj_zero]
      exact torusChart_torusProj (Metric.mem_ball_self (by norm_num))
    have hδ1 : δf 1 = 0 := by
      have hF1 : F (s, 1) = (0, 0) := by simp
      have hF1' : F (s₀, 1) = (0, 0) := by simp
      simp only [δf, hF1, hF1', sub_self, ← torusProj_zero]
      exact torusChart_torusProj (Metric.mem_ball_self (by norm_num))
    let gs : Path (0 : E2) (latVec (pathWind (F.eval s₀))) :=
      { toFun := fun t => g₀ t + δf t
        continuous_toFun := g₀.continuous.add hδ_cont
        source' := by simp [hδ0]
        target' := by simp [hδ1] }
    refine pathWind_eq_of_lift gs (fun t => ?_)
    change torusProj (g₀ t + δf t) = F (s, t)
    rw [torusProj_add, hg₀ t, torusProj_torusChart (hmemV t)]
    change F (s₀, t) + (F (s, t) - F (s₀, t)) = F (s, t)
    abel
  have hconst : ∀ s : unitInterval, pathWind (F.eval s) = pathWind (F.eval 0) := by
    intro s
    let S : Set unitInterval := {r | pathWind (F.eval r) = pathWind (F.eval 0)}
    have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun r hr =>
      (hloc r).mono fun r' hr' => hr'.trans hr
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro r hr
      exact (hloc r).mono fun r' hr' h => hr (hr'.symm.trans h)
    have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, rfl⟩
    have hms : s ∈ S := by rw [hS_univ]; exact mem_univ s
    exact hms
  have he0 : F.eval 0 = p := Path.ext (funext fun t => F.apply_zero t)
  have he1 : F.eval 1 = q := Path.ext (funext fun t => F.apply_one t)
  have h1 := hconst 1
  rw [he0, he1] at h1; exact h1.symm

def deckVecHom : FundamentalGroup T2 (0, 0) →* Multiplicative (ℤ × ℤ) where
  toFun γ := Multiplicative.ofAdd
    (Quotient.liftOn (FundamentalGroup.toPath γ⁻¹) pathWind (fun _ _ h => pathWind_homotopic h))
  map_one' := by
    change Multiplicative.ofAdd (pathWind (Path.refl (0, 0))) = 1
    rw [pathWind_refl]; rfl
  map_mul' γ₁ γ₂ := by
    rw [mul_inv_rev]
    have htp : FundamentalGroup.toPath (γ₂⁻¹ * γ₁⁻¹) =
        (FundamentalGroup.toPath γ₁⁻¹).trans (FundamentalGroup.toPath γ₂⁻¹) := rfl
    rw [htp]
    generalize FundamentalGroup.toPath γ₁⁻¹ = q₁
    generalize FundamentalGroup.toPath γ₂⁻¹ = q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun p₁ p₂ => ?_
    change Multiplicative.ofAdd (pathWind (p₁.trans p₂)) =
      Multiplicative.ofAdd (pathWind p₁) * Multiplicative.ofAdd (pathWind p₂)
    rw [pathWind_trans, ofAdd_add]

def deckVec (γ : FundamentalGroup T2 (0, 0)) : ℤ × ℤ :=
  Multiplicative.toAdd (deckVecHom γ)

lemma deckVec_one : deckVec 1 = (0, 0) := by
  change Multiplicative.toAdd (deckVecHom 1) = (0, 0)
  rw [map_one]; rfl

lemma deckVec_mul (γ₁ γ₂ : FundamentalGroup T2 (0, 0)) :
    deckVec (γ₁ * γ₂) = deckVec γ₁ + deckVec γ₂ := by
  change Multiplicative.toAdd (deckVecHom (γ₁ * γ₂)) = _
  rw [map_mul, toAdd_mul]; rfl

def torusDeck (γ : FundamentalGroup T2 (0, 0)) (u : E2) : E2 :=
  u + latVec (deckVec γ)

def segPath (v : E2) : Path (0 : E2) v where
  toFun t := (t.1 : ℝ) • v
  continuous_toFun := continuous_subtype_val.smul continuous_const
  source' := by simp
  target' := by simp

lemma linear_homotopic_e2 {v : E2} (g₁ g₂ : Path (0 : E2) v) : g₁.Homotopic g₂ :=
  ⟨{ toContinuousMap :=
       { toFun := fun st => (1 - (st.1 : ℝ)) • g₁ st.2 + (st.1 : ℝ) • g₂ st.2
         continuous_toFun :=
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
             (g₁.continuous.comp continuous_snd)).add
             ((continuous_subtype_val.comp continuous_fst).smul
               (g₂.continuous.comp continuous_snd)) }
     map_zero_left := fun _ => by simp
     map_one_left := fun _ => by simp
     prop' := by
       rintro s _ (rfl | rfl)
       · simp
       · simp [sub_smul] }⟩

def loopOfLat (z : ℤ × ℤ) : FundamentalGroup T2 (0, 0) :=
  (FundamentalGroup.fromPath
    (Quotient.mk (Path.Homotopic.setoid (0, 0) (0, 0))
      (((segPath (latVec z)).map continuous_torusProj).cast torusProj_zero.symm
        (by rw [← zero_add (latVec z), torusProj_add_latVec, torusProj_zero]))))⁻¹

lemma deckVec_loopOfLat (z : ℤ × ℤ) : deckVec (loopOfLat z) = z := by
  have htf : ∀ q : Path.Homotopic.Quotient ((0, 0) : T2) (0, 0),
      FundamentalGroup.toPath (FundamentalGroup.fromPath q) = q := fun _ => by simp
  let lp : Path ((0, 0) : T2) (0, 0) :=
    ((segPath (latVec z)).map continuous_torusProj).cast torusProj_zero.symm
      (by rw [← zero_add (latVec z), torusProj_add_latVec, torusProj_zero])
  have h1 : FundamentalGroup.toPath (loopOfLat z)⁻¹ = Path.Homotopic.Quotient.mk lp := by
    change FundamentalGroup.toPath
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp))⁻¹⁻¹ =
      Path.Homotopic.Quotient.mk lp
    rw [inv_inv, htf]
  change Quotient.liftOn (FundamentalGroup.toPath (loopOfLat z)⁻¹) pathWind
    (fun _ _ h => pathWind_homotopic h) = z
  rw [h1]
  exact pathWind_eq_of_lift (segPath (latVec z)) (fun _ => rfl)

def loop10 : FundamentalGroup T2 (0, 0) := loopOfLat (1, 0)

def loop01 : FundamentalGroup T2 (0, 0) := loopOfLat (0, 1)

lemma torusDeck_loop10 (u : E2) : torusDeck loop10 u = u + e2Basis0 := by
  simp [torusDeck, loop10, deckVec_loopOfLat, latVec, e2Basis0]

lemma torusDeck_loop01 (u : E2) : torusDeck loop01 u = u + e2Basis1 := by
  simp [torusDeck, loop01, deckVec_loopOfLat, latVec, e2Basis1]

lemma torus_universal_cover :
    IsSmoothUniversalCover 2 torusProj ((0, 0) : T2) (0 : E2) torusDeck where
  simplyConnected := inferInstance
  isCovering := isCoveringMap_torusProj
  smooth_proj := smooth_torusProj
  local_diffeo := local_diffeo_torusProj
  base := torusProj_zero
  deck_one y := by rw [torusDeck, deckVec_one, latVec_zero, add_zero]
  deck_mul γ₁ γ₂ y := by
    rw [torusDeck, torusDeck, torusDeck, deckVec_mul, latVec_add, add_assoc,
      add_comm (latVec (deckVec γ₂))]
  deck_smooth γ := (contDiff_id.add (contDiff_const (c := latVec (deckVec γ)))).contMDiff
  deck_proj γ y := torusProj_add_latVec y (deckVec γ)
  deck_path γ := by
    let q := FundamentalGroup.toPath γ⁻¹
    have hq : FundamentalGroup.fromPath q = γ⁻¹ := by simp [q]
    refine Quotient.inductionOn q (fun p hp => ?_) hq
    have htp : FundamentalGroup.toPath γ⁻¹ = Quotient.mk (Path.Homotopic.setoid _ _) p := by
      simp [← hp]
    have hdv : deckVec γ = pathWind p := by
      change Quotient.liftOn (FundamentalGroup.toPath γ⁻¹) pathWind _ = pathWind p
      rw [htp]; rfl
    rcases pathWind_spec p with ⟨gp, hgp⟩
    have htgt : torusDeck γ 0 = latVec (pathWind p) := by simp [torusDeck, hdv]
    refine ⟨(segPath (latVec (pathWind p))).cast rfl htgt, ?_⟩
    rw [← hp]
    congr 1
    apply Quotient.sound
    let F := (linear_homotopic_e2
      ((segPath (latVec (pathWind p))).cast rfl htgt) (gp.cast rfl htgt)).some
    exact ⟨{
      toContinuousMap :=
        { toFun := fun st => torusProj (F st)
          continuous_toFun := continuous_torusProj.comp F.continuous }
      map_zero_left := fun _ => by simp [F]
      map_one_left := fun t => by simpa [F] using hgp t
      prop' := by
        rintro s _ (rfl | rfl)
        · have h0 : F (s, 0) = 0 := by simp [F]
          simp [h0, torusProj_zero]
        · have h1 : F (s, 1) = torusDeck γ 0 := by simp [F]
          have htr : torusProj (latVec (pathWind p)) = (0, 0) := by
            simpa [torusProj_zero] using torusProj_add_latVec 0 (pathWind p)
          simp [h1, htgt, htr] }⟩

/-! ### Section 2: The linear algebraic group `G4`, two-term complex, and curve `ρ_λ` -/

def isAllowedIdx (p : Fin 4 × Fin 4) : Prop :=
  p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (2, 3) ∨ p = (3, 3)

def IsG4Mat (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ i j : Fin 4, ¬ isAllowedIdx (i, j) → M i j = 0) ∧ M 1 1 = M 2 2

def mkG4Mat (a b c d e : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, b, 0, 0; 0, c, 0, 0; 0, 0, c, d; 0, 0, 0, e]

lemma mkG4Mat_isG4 (a b c d e : ℂ) : IsG4Mat (mkG4Mat a b c d e) := by
  refine ⟨fun i j hij => ?_, rfl⟩
  fin_cases i <;> fin_cases j <;> simp [isAllowedIdx, mkG4Mat] at hij ⊢

lemma eq_mkG4Mat_of_isG4 {M : Matrix (Fin 4) (Fin 4) ℂ} (h : IsG4Mat M) :
    M = mkG4Mat (M 0 0) (M 0 1) (M 1 1) (M 2 3) (M 3 3) := by
  ext i j
  rcases h with ⟨hz, h12⟩
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h12.symm | exact hz _ _ (by simp [isAllowedIdx])

lemma mkG4Mat_one : mkG4Mat 1 0 1 0 1 = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkG4Mat]

lemma mkG4Mat_mul (a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℂ) :
    mkG4Mat a₁ b₁ c₁ d₁ e₁ * mkG4Mat a₂ b₂ c₂ d₂ e₂ =
      mkG4Mat (a₁ * a₂) (a₁ * b₂ + b₁ * c₂) (c₁ * c₂) (c₁ * d₂ + d₁ * e₂) (e₁ * e₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkG4Mat, Matrix.mul_apply, Fin.sum_univ_four]

def G4 : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) where
  carrier := {g | IsG4Mat g.1}
  one_mem' := by
    change IsG4Mat 1
    rw [← mkG4Mat_one]; exact mkG4Mat_isG4 1 0 1 0 1
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change IsG4Mat (g₁.1 * g₂.1)
    rw [eq_mkG4Mat_of_isG4 h₁, eq_mkG4Mat_of_isG4 h₂, mkG4Mat_mul]
    exact mkG4Mat_isG4 _ _ _ _ _
  inv_mem' {g} hg := by
    change IsG4Mat g.2
    have hM := eq_mkG4Mat_of_isG4 hg
    set a := g.1 0 0
    set b := g.1 0 1
    set c := g.1 1 1
    set d := g.1 2 3
    set e := g.1 3 3
    have ha : a ≠ 0 := fun ha0 => by
      have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) g.inv_val
      rw [hM] at h0; simp [mkG4Mat, Matrix.mul_apply, Fin.sum_univ_four, ha0] at h0
    have hc : c ≠ 0 := fun hc0 => by
      have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 1) g.val_inv
      rw [hM] at h0; simp [mkG4Mat, Matrix.mul_apply, Fin.sum_univ_four, hc0] at h0
    have he : e ≠ 0 := fun he0 => by
      have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 3) g.val_inv
      rw [hM] at h0; simp [mkG4Mat, Matrix.mul_apply, Fin.sum_univ_four, he0] at h0
    let N := mkG4Mat a⁻¹ (-a⁻¹ * b * c⁻¹) c⁻¹ (-c⁻¹ * d * e⁻¹) e⁻¹
    have hNg : N * g.1 = 1 := by
      rw [hM, mkG4Mat_mul, ← mkG4Mat_one]
      have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
      have h2 : a⁻¹ * b + -a⁻¹ * b * c⁻¹ * c = 0 := by field_simp; ring
      have h3 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
      have h4 : c⁻¹ * d + -c⁻¹ * d * e⁻¹ * e = 0 := by field_simp; ring
      have h5 : e⁻¹ * e = 1 := inv_mul_cancel₀ he
      rw [h1, h2, h3, h4, h5]
    have hg2 : g.2 = N := by
      calc g.2 = N * g.1 * g.2 := by rw [hNg, Matrix.one_mul]
        _ = N * (g.1 * g.2) := by rw [Matrix.mul_assoc]
        _ = N := by rw [g.val_inv, Matrix.mul_one]
    rw [hg2]; exact mkG4Mat_isG4 _ _ _ _ _

lemma isLinearAlgebraicGroup_G4 : IsLinearAlgebraicGroup G4 := by
  let S : Set (MvPolynomial ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4)) ℂ) :=
    {P | ∃ i j : Fin 4, ¬ isAllowedIdx (i, j) ∧ P = MvPolynomial.X (Sum.inl (i, j))} ∪
      {MvPolynomial.X (Sum.inl ((1 : Fin 4), (1 : Fin 4))) -
        MvPolynomial.X (Sum.inl ((2 : Fin 4), (2 : Fin 4)))}
  refine ⟨S, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨hz, h12⟩ P (⟨i, j, hij, rfl⟩ | hP)
    · simp [glCoord, hz i j hij]
    · rw [mem_singleton_iff.mp hP]; simp [glCoord, h12]
  · intro hP
    refine ⟨fun i j hij => by simpa [glCoord] using hP _ (Or.inl ⟨i, j, hij, rfl⟩), ?_⟩
    have h12 := hP _ (Or.inr (mem_singleton _))
    simp only [map_sub, MvPolynomial.eval_X, glCoord] at h12
    exact sub_eq_zero.mp h12

def mkG4Elem (a c e : ℂˣ) (b d : ℂ) : G4 :=
  ⟨{ val := mkG4Mat (a : ℂ) b (c : ℂ) d (e : ℂ)
     inv := mkG4Mat ((a⁻¹ : ℂˣ) : ℂ) (-((a⁻¹ : ℂˣ) : ℂ) * b * ((c⁻¹ : ℂˣ) : ℂ))
       ((c⁻¹ : ℂˣ) : ℂ) (-((c⁻¹ : ℂˣ) : ℂ) * d * ((e⁻¹ : ℂˣ) : ℂ)) ((e⁻¹ : ℂˣ) : ℂ)
     val_inv := by
       rw [mkG4Mat_mul, ← mkG4Mat_one]
       have ha : (a : ℂ) * ((a⁻¹ : ℂˣ) : ℂ) = 1 := a.mul_inv
       have hc : (c : ℂ) * ((c⁻¹ : ℂˣ) : ℂ) = 1 := c.mul_inv
       have he : (e : ℂ) * ((e⁻¹ : ℂˣ) : ℂ) = 1 := e.mul_inv
       have hb' : (a : ℂ) * (-((a⁻¹ : ℂˣ) : ℂ) * b * ((c⁻¹ : ℂˣ) : ℂ)) +
           b * ((c⁻¹ : ℂˣ) : ℂ) = 0 := by linear_combination -b * ((c⁻¹ : ℂˣ) : ℂ) * ha
       have hd' : (c : ℂ) * (-((c⁻¹ : ℂˣ) : ℂ) * d * ((e⁻¹ : ℂˣ) : ℂ)) +
           d * ((e⁻¹ : ℂˣ) : ℂ) = 0 := by linear_combination -d * ((e⁻¹ : ℂˣ) : ℂ) * hc
       rw [ha, hb', hc, hd', he]
     inv_val := by
       rw [mkG4Mat_mul, ← mkG4Mat_one]
       have ha : ((a⁻¹ : ℂˣ) : ℂ) * (a : ℂ) = 1 := a.inv_mul
       have hc : ((c⁻¹ : ℂˣ) : ℂ) * (c : ℂ) = 1 := c.inv_mul
       have he : ((e⁻¹ : ℂˣ) : ℂ) * (e : ℂ) = 1 := e.inv_mul
       have hb' : ((a⁻¹ : ℂˣ) : ℂ) * b +
           (-((a⁻¹ : ℂˣ) : ℂ) * b * ((c⁻¹ : ℂˣ) : ℂ)) * (c : ℂ) = 0 := by
         linear_combination -((a⁻¹ : ℂˣ) : ℂ) * b * hc
       have hd' : ((c⁻¹ : ℂˣ) : ℂ) * d +
           (-((c⁻¹ : ℂˣ) : ℂ) * d * ((e⁻¹ : ℂˣ) : ℂ)) * (e : ℂ) = 0 := by
         linear_combination -((c⁻¹ : ℂˣ) : ℂ) * d * he
       rw [ha, hb', hc, hd', he] },
    mkG4Mat_isG4 _ _ _ _ _⟩

def dimA (q : ℤ) : ℕ := if q = 0 ∨ q = 1 then 2 else 0

abbrev Aobj (q : ℤ) : Type := Fin (dimA q) → ℂ

lemma subsingleton_aobj {q : ℤ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) : Subsingleton (Aobj q) := by
  have hd : dimA q = 0 := if_neg (not_or.mpr ⟨hq0, hq1⟩)
  exact ⟨fun _ _ => funext fun i => Fin.elim0 (hd ▸ i)⟩

lemma aobj_finiteLength :
    ∃ qMin qMax : ℤ, ∀ q : ℤ, (q < qMin ∨ qMax < q) → Subsingleton (Aobj q) :=
  ⟨0, 1, fun _ h => subsingleton_aobj (by omega) (by omega)⟩

def dA01 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

def dA4 (q : ℤ) : Aobj q →ₗ[ℂ] Aobj (q + 1) :=
  if h : q = 0 then h ▸ dA01 else 0

lemma dA4_zero (v : Aobj 0) : (dA4 0 v : Fin 2 → ℂ) = dA01 v := rfl

lemma dA4_of_ne {q : ℤ} (hq : q ≠ 0) : dA4 q = 0 := dif_neg hq

lemma dA4_sq (q : ℤ) (v : Aobj q) : dA4 (q + 1) (dA4 q v) = 0 := by
  by_cases hq : q = 0
  · subst hq; rw [dA4_of_ne (by omega)]; simp
  · rw [dA4_of_ne hq]; simp

def block0Act : G4 →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun g :=
    { toFun := fun v => ![g.1.1 0 0 * v 0 + g.1.1 0 1 * v 1, g.1.1 1 1 * v 1]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' g₁ g₂ := by
    ext v i
    have hg102 : g₁.1.1 0 2 = 0 := g₁.2.1 0 2 (by simp [isAllowedIdx])
    have hg103 : g₁.1.1 0 3 = 0 := g₁.2.1 0 3 (by simp [isAllowedIdx])
    have hg110 : g₁.1.1 1 0 = 0 := g₁.2.1 1 0 (by simp [isAllowedIdx])
    have hg112 : g₁.1.1 1 2 = 0 := g₁.2.1 1 2 (by simp [isAllowedIdx])
    have hg113 : g₁.1.1 1 3 = 0 := g₁.2.1 1 3 (by simp [isAllowedIdx])
    have hg210 : g₂.1.1 1 0 = 0 := g₂.2.1 1 0 (by simp [isAllowedIdx])
    fin_cases i <;>
      simp [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_four,
        hg102, hg103, hg110, hg112, hg113, hg210] <;> ring

def block1Act : G4 →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun g :=
    { toFun := fun v => ![g.1.1 2 2 * v 0 + g.1.1 2 3 * v 1, g.1.1 3 3 * v 1]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' g₁ g₂ := by
    ext v i
    have hg120 : g₁.1.1 2 0 = 0 := g₁.2.1 2 0 (by simp [isAllowedIdx])
    have hg121 : g₁.1.1 2 1 = 0 := g₁.2.1 2 1 (by simp [isAllowedIdx])
    have hg130 : g₁.1.1 3 0 = 0 := g₁.2.1 3 0 (by simp [isAllowedIdx])
    have hg131 : g₁.1.1 3 1 = 0 := g₁.2.1 3 1 (by simp [isAllowedIdx])
    have hg132 : g₁.1.1 3 2 = 0 := g₁.2.1 3 2 (by simp [isAllowedIdx])
    have hg232 : g₂.1.1 3 2 = 0 := g₂.2.1 3 2 (by simp [isAllowedIdx])
    fin_cases i <;>
      simp [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_four,
        hg120, hg121, hg130, hg131, hg132, hg232] <;> ring

def act4 (q : ℤ) : G4 →* (Aobj q →ₗ[ℂ] Aobj q) :=
  if h0 : q = 0 then h0 ▸ block0Act
  else if h1 : q = 1 then h1 ▸ block1Act
  else { toFun := fun _ => LinearMap.id, map_one' := rfl, map_mul' := fun _ _ => rfl }

lemma act4_zero : act4 0 = block0Act := dif_pos rfl

lemma act4_one : act4 1 = block1Act := rfl

lemma act4_algebraic (q : ℤ) : IsAlgebraicAction (act4 q) := by
  have hv : ∀ a b : ℂ, (![a, b] : Fin 2 → ℂ) = a • ![1, 0] + b • ![0, 1] := by
    intro a b; ext i; fin_cases i <;> simp
  by_cases h0 : q = 0
  · subst h0
    change IsAlgebraicAction block0Act
    intro φ v
    refine ⟨MvPolynomial.C (φ ![1, 0] * v 0) * MvPolynomial.X (Sum.inl (0, 0)) +
        MvPolynomial.C (φ ![1, 0] * v 1) * MvPolynomial.X (Sum.inl (0, 1)) +
        MvPolynomial.C (φ ![0, 1] * v 1) * MvPolynomial.X (Sum.inl (1, 1)), fun g => ?_⟩
    change φ ![g.1.1 0 0 * v 0 + g.1.1 0 1 * v 1, g.1.1 1 1 * v 1] = _
    rw [hv, map_add, map_smul, map_smul]; simp [glCoord]; ring
  · by_cases h1 : q = 1
    · subst h1
      change IsAlgebraicAction block1Act
      intro φ v
      refine ⟨MvPolynomial.C (φ ![1, 0] * v 0) * MvPolynomial.X (Sum.inl (2, 2)) +
          MvPolynomial.C (φ ![1, 0] * v 1) * MvPolynomial.X (Sum.inl (2, 3)) +
          MvPolynomial.C (φ ![0, 1] * v 1) * MvPolynomial.X (Sum.inl (3, 3)), fun g => ?_⟩
      change φ ![g.1.1 2 2 * v 0 + g.1.1 2 3 * v 1, g.1.1 3 3 * v 1] = _
      rw [hv, map_add, map_smul, map_smul]; simp [glCoord]; ring
    · intro φ v
      have hsub := subsingleton_aobj h0 h1
      exact ⟨0, fun g => by rw [hsub.elim (act4 q g v) 0, map_zero, map_zero]⟩

lemma act4_comm (q : ℤ) (g : G4) (v : Aobj q) :
    dA4 q (act4 q g v) = act4 (q + 1) g (dA4 q v) := by
  by_cases h0 : q = 0
  · subst h0
    change dA01 (block0Act g v) = block1Act g (dA01 v)
    ext i; fin_cases i <;> simp [dA01, block0Act, block1Act, g.2.2]
  · rw [dA4_of_ne h0]; simp

def mat1 (lam : ℂˣ) : G4 := mkG4Elem lam 1 1 1 0

def mat2 : G4 := mkG4Elem 1 1 1 0 1

lemma commute_mat1_mat2 (lam : ℂˣ) : Commute (mat1 lam) mat2 := by
  apply Subtype.ext; apply Units.ext
  change mkG4Mat (lam : ℂ) 1 1 0 1 * mkG4Mat 1 0 1 1 1 =
    mkG4Mat 1 0 1 1 1 * mkG4Mat (lam : ℂ) 1 1 0 1
  rw [mkG4Mat_mul, mkG4Mat_mul]; simp

def rhoFam (lam : ℂˣ) : FundamentalGroup T2 (0, 0) →* G4 where
  toFun γ := mat1 lam ^ (deckVec γ).1 * mat2 ^ (deckVec γ).2
  map_one' := by rw [deckVec_one]; simp
  map_mul' γ₁ γ₂ := by
    simp only [deckVec_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    have hc : Commute (mat1 lam ^ (deckVec γ₂).1) (mat2 ^ (deckVec γ₁).2) :=
      (commute_mat1_mat2 lam).zpow_zpow _ _
    calc mat1 lam ^ (deckVec γ₁).1 * mat1 lam ^ (deckVec γ₂).1 *
          (mat2 ^ (deckVec γ₁).2 * mat2 ^ (deckVec γ₂).2)
        = mat1 lam ^ (deckVec γ₁).1 * (mat1 lam ^ (deckVec γ₂).1 * mat2 ^ (deckVec γ₁).2) *
            mat2 ^ (deckVec γ₂).2 := by simp only [mul_assoc]
      _ = mat1 lam ^ (deckVec γ₁).1 * (mat2 ^ (deckVec γ₁).2 * mat1 lam ^ (deckVec γ₂).1) *
            mat2 ^ (deckVec γ₂).2 := by rw [hc.eq]
      _ = mat1 lam ^ (deckVec γ₁).1 * mat2 ^ (deckVec γ₁).2 *
            (mat1 lam ^ (deckVec γ₂).1 * mat2 ^ (deckVec γ₂).2) := by simp only [mul_assoc]

lemma rhoFam_loop10 (lam : ℂˣ) : rhoFam lam loop10 = mat1 lam := by
  simp [rhoFam, loop10, deckVec_loopOfLat]

lemma rhoFam_loop01 (lam : ℂˣ) : rhoFam lam loop01 = mat2 := by
  simp [rhoFam, loop01, deckVec_loopOfLat]

/-! ### Section 3: Laurent-polynomial pullback along `ρ_λ` and Zariski non-closedness -/

def IsLaurent (f : ℂˣ → ℂ) : Prop :=
  ∃ (N : ℕ) (P : Polynomial ℂ), ∀ lam : ℂˣ, (lam : ℂ) ^ N * f lam = P.eval (lam : ℂ)

lemma isLaurent_const (c : ℂ) : IsLaurent (fun _ => c) :=
  ⟨0, Polynomial.C c, fun _ => by simp⟩

lemma isLaurent_coe : IsLaurent (fun lam : ℂˣ => (lam : ℂ)) :=
  ⟨0, Polynomial.X, fun _ => by simp⟩

lemma isLaurent_inv : IsLaurent (fun lam : ℂˣ => ((lam⁻¹ : ℂˣ) : ℂ)) :=
  ⟨1, 1, fun lam => by simp⟩

lemma IsLaurent.add {f g : ℂˣ → ℂ} (hf : IsLaurent f) (hg : IsLaurent g) :
    IsLaurent (fun lam => f lam + g lam) := by
  rcases hf with ⟨N₁, P₁, h₁⟩
  rcases hg with ⟨N₂, P₂, h₂⟩
  refine ⟨N₁ + N₂, Polynomial.X ^ N₂ * P₁ + Polynomial.X ^ N₁ * P₂, fun lam => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    ← h₁, ← h₂, pow_add]; ring

lemma IsLaurent.neg {f : ℂˣ → ℂ} (hf : IsLaurent f) : IsLaurent (fun lam => -f lam) := by
  rcases hf with ⟨N, P, h⟩
  exact ⟨N, -P, fun lam => by simp [← h]⟩

lemma IsLaurent.mul {f g : ℂˣ → ℂ} (hf : IsLaurent f) (hg : IsLaurent g) :
    IsLaurent (fun lam => f lam * g lam) := by
  rcases hf with ⟨N₁, P₁, h₁⟩
  rcases hg with ⟨N₂, P₂, h₂⟩
  refine ⟨N₁ + N₂, P₁ * P₂, fun lam => ?_⟩
  simp only [Polynomial.eval_mul, ← h₁, ← h₂, pow_add]; ring

def IsLaurentG4 (g : ℂˣ → G4) : Prop :=
  (∀ i j : Fin 4, IsLaurent (fun lam => (g lam).1.1 i j)) ∧
    (∀ i j : Fin 4, IsLaurent (fun lam => (g lam).1.2 i j))

lemma isLaurentG4_mul {g₁ g₂ : ℂˣ → G4} (h₁ : IsLaurentG4 g₁) (h₂ : IsLaurentG4 g₂) :
    IsLaurentG4 (fun lam => g₁ lam * g₂ lam) := by
  have hmat : ∀ (A B : ℂˣ → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i j, IsLaurent (fun lam => A lam i j)) →
      (∀ i j, IsLaurent (fun lam => B lam i j)) →
      ∀ i j, IsLaurent (fun lam => (A lam * B lam) i j) := fun A B hA hB i j => by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    exact ((((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))).add
      ((hA i 2).mul (hB 2 j))).add ((hA i 3).mul (hB 3 j))
  exact ⟨hmat _ _ h₁.1 h₂.1, hmat _ _ h₂.2 h₁.2⟩

lemma isLaurentG4_zpow {g : ℂˣ → G4} (hg : IsLaurentG4 g) (k : ℤ) :
    IsLaurentG4 (fun lam => g lam ^ k) := by
  have hnat : ∀ n : ℕ, IsLaurentG4 (fun lam => g lam ^ n) := fun n => by
    induction n with
    | zero => exact ⟨fun _ _ => isLaurent_const _, fun _ _ => isLaurent_const _⟩
    | succ n ih => simpa [pow_succ] using isLaurentG4_mul ih hg
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have h := hnat (n + 1)
    exact ⟨h.2, h.1⟩

lemma isLaurentG4_mat1 : IsLaurentG4 mat1 := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
      | exact isLaurent_coe
      | exact isLaurent_const _
  · have h00 : IsLaurent (fun lam : ℂˣ => (mat1 lam).1.2 0 0) := isLaurent_inv
    have h01 : IsLaurent (fun lam : ℂˣ => (mat1 lam).1.2 0 1) := by
      simpa [mat1, mkG4Elem, mkG4Mat] using isLaurent_inv.neg
    fin_cases i <;> fin_cases j <;>
      first
      | exact h00
      | exact h01
      | exact isLaurent_const _

lemma isLaurentG4_rhoFam (γ : FundamentalGroup T2 (0, 0)) :
    IsLaurentG4 (fun lam => rhoFam lam γ) :=
  isLaurentG4_mul (isLaurentG4_zpow isLaurentG4_mat1 (deckVec γ).1)
    ⟨fun _ _ => isLaurent_const _, fun _ _ => isLaurent_const _⟩

lemma isLaurent_eval_repCoord
    (Q : MvPolynomial (FundamentalGroup T2 (0, 0) × ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4))) ℂ) :
    IsLaurent (fun lam => MvPolynomial.eval (repCoord (rhoFam lam)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using isLaurent_const c
  | add _ _ hp hq => simpa [map_add] using hp.add hq
  | mul_X _ x hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    rcases x with ⟨γ, ij | ij⟩
    · exact hp.mul ((isLaurentG4_rhoFam γ).1 ij.1 ij.2)
    · exact hp.mul ((isLaurentG4_rhoFam γ).2 ij.1 ij.2)

lemma not_isZariskiClosed_of_curve {N : Set (FundamentalGroup T2 (0, 0) →* G4)}
    (hmem : ∀ lam : ℂˣ, lam ≠ 1 → rhoFam lam ∈ N) (hnot : rhoFam 1 ∉ N) :
    ¬ IsZariskiClosed N := by
  intro hclosed
  let Var := FundamentalGroup T2 (0, 0) × ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4))
  let B : Set (Set (FundamentalGroup T2 (0, 0) →* G4)) :=
    {U | ∃ Q : MvPolynomial Var ℂ, U = {ρ | MvPolynomial.eval (repCoord ρ) Q ≠ 0}}
  have hopen : TopologicalSpace.GenerateOpen B Nᶜ := hclosed.isOpen_compl
  have hbasis : ∀ U : Set (FundamentalGroup T2 (0, 0) →* G4),
      TopologicalSpace.GenerateOpen B U → rhoFam 1 ∈ U →
      ∃ Q : MvPolynomial Var ℂ, MvPolynomial.eval (repCoord (rhoFam 1)) Q ≠ 0 ∧
        ∀ ρ, MvPolynomial.eval (repCoord ρ) Q ≠ 0 → ρ ∈ U := by
    intro U hU
    induction hU with
    | basic _ hUB =>
      rcases hUB with ⟨Q, rfl⟩
      exact fun h1 => ⟨Q, h1, fun _ h => h⟩
    | univ => exact fun _ => ⟨1, by simp, fun _ _ => mem_univ _⟩
    | inter _ _ _ _ ih₁ ih₂ =>
      rintro ⟨h₁, h₂⟩
      rcases ih₁ h₁ with ⟨Q₁, hQ₁, hsub₁⟩
      rcases ih₂ h₂ with ⟨Q₂, hQ₂, hsub₂⟩
      refine ⟨Q₁ * Q₂, by simp [map_mul, hQ₁, hQ₂], fun ρ hρ => ?_⟩
      rw [map_mul] at hρ
      exact ⟨hsub₁ ρ (left_ne_zero_of_mul hρ), hsub₂ ρ (right_ne_zero_of_mul hρ)⟩
    | sUnion _ _ ih =>
      rintro ⟨U, hUS, h1U⟩
      rcases ih U hUS h1U with ⟨Q, hQ, hsub⟩
      exact ⟨Q, hQ, fun ρ hρ => ⟨U, hUS, hsub ρ hρ⟩⟩
  rcases hbasis Nᶜ hopen hnot with ⟨Q, hQ1, hQsub⟩
  rcases isLaurent_eval_repCoord Q with ⟨_, P, hP⟩
  have hroot : ∀ k : ℕ, P.IsRoot ((k : ℂ) + 2) := fun k => by
    have hne0 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
    let lam : ℂˣ := Units.mk0 ((k : ℂ) + 2) hne0
    have hne1 : lam ≠ 1 := fun h1 => by
      have hc : ((k + 2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        simpa [lam, Nat.cast_add] using congrArg Units.val h1
      have hk : k + 2 = 1 := Nat.cast_injective hc
      omega
    have hvan : MvPolynomial.eval (repCoord (rhoFam lam)) Q = 0 := by
      by_contra hnz; exact hQsub (rhoFam lam) hnz (hmem lam hne1)
    have hPl := hP lam
    change (lam : ℂ) ^ _ * MvPolynomial.eval (repCoord (rhoFam lam)) Q = P.eval (lam : ℂ) at hPl
    rw [hvan, mul_zero] at hPl
    exact hPl.symm
  have hinf : (range (fun k : ℕ => (k : ℂ) + 2)).Infinite :=
    infinite_range_of_injective (fun _ _ h => Nat.cast_injective (add_right_cancel h))
  have hP0 : P = 0 :=
    P.eq_zero_of_infinite_isRoot (hinf.mono (by rintro _ ⟨k, rfl⟩; exact hroot k))
  have h1 := hP 1
  simp [hP0] at h1
  exact hQ1 h1

/-! ### Section 4: Differential forms on `ℝ²` and non-degeneration at `λ = 1` -/

def toE2Form {p : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ω : RawForm 2 E2 p V) : E2 → E2 [⋀^Fin p]→L[ℝ] V := ω

lemma chartPullback_refl {p : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ω : RawForm 2 E2 p V) :
    chartPullback 2 (OpenPartialHomeomorph.refl E2) ω = toE2Form ω := by
  funext u; ext v
  have hid : mfderiv I2 I2 (id : E2 → E2) u = ContinuousLinearMap.id ℝ E2 := mfderiv_id
  change (ω u) (fun i => mfderiv I2 I2 (id : E2 → E2) u (v i)) = ω u v
  rw [hid]; rfl

lemma isSmoothForm_e2_iff {p : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ω : RawForm 2 E2 p V) :
    IsSmoothForm 2 ω ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (toE2Form ω) := by
  have hat : atlas E2 E2 = {OpenPartialHomeomorph.refl E2} := rfl
  rw [IsSmoothForm, hat]; simp only [mem_singleton_iff, forall_eq, chartPullback_refl,
    OpenPartialHomeomorph.refl_target, contDiffOn_univ]

lemma isSmoothForm_zero_e2 (p : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsSmoothForm 2 (0 : RawForm 2 E2 p V) :=
  (isSmoothForm_e2_iff _).mpr (contDiff_const (c := (0 : E2 [⋀^Fin p]→L[ℝ] V)))

lemma deRhamRaw_e2 {p : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ω : RawForm 2 E2 p V) :
    toE2Form (deRhamRaw 2 ω) = extDeriv (toE2Form ω) := by
  funext y; ext v
  have hch : chartAt E2 y = OpenPartialHomeomorph.refl E2 := rfl
  have hid : mfderiv I2 I2 (id : E2 → E2) y = ContinuousLinearMap.id ℝ E2 := mfderiv_id
  dsimp only [toE2Form, deRhamRaw]
  rw [hch, chartPullback_refl]
  change (extDeriv (toE2Form ω) y) (fun i => mfderiv I2 I2 (id : E2 → E2) y (v i)) =
    extDeriv (toE2Form ω) y v
  rw [hid]; rfl

lemma deRhamRaw_zero_e2 (p : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    deRhamRaw 2 (0 : RawForm 2 E2 p V) = 0 := by
  funext y; apply ContinuousAlternatingMap.ext; intro v
  have h0 : toE2Form (0 : RawForm 2 E2 p V) = fun _ => (0 : E2 [⋀^Fin p]→L[ℝ] V) := rfl
  let v' : Fin (p + 1) → E2 := v
  change toE2Form (deRhamRaw 2 (0 : RawForm 2 E2 p V)) y v' = 0
  rw [deRhamRaw_e2, h0, extDeriv_apply (differentiableAt_const _)]
  simp

lemma mfderiv_torusDeck (γ : FundamentalGroup T2 (0, 0)) (y : E2) :
    mfderiv I2 I2 (torusDeck γ) y = ContinuousLinearMap.id ℝ E2 := by
  rw [mfderiv_eq_fderiv]
  exact ((hasFDerivAt_id y).add_const (latVec (deckVec γ))).fderiv

lemma isEquivariantForm_e2_iff {p : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (actV : G4 →* (V →ₗ[ℂ] V)) (lam : ℂˣ) (ω : RawForm 2 E2 p V) :
    IsEquivariantForm 2 torusDeck (actV.comp (rhoFam lam)) ω ↔
      (∀ (y : E2) (v : Fin p → E2),
        toE2Form ω (y + e2Basis0) v = actV (mat1 lam) (toE2Form ω y v)) ∧
        (∀ (y : E2) (v : Fin p → E2),
          toE2Form ω (y + e2Basis1) v = actV mat2 (toE2Form ω y v)) := by
  constructor
  · intro h
    refine ⟨fun y v => ?_, fun y v => ?_⟩
    · have h1 := h loop10 y v
      have hmd : (fun i => mfderiv I2 I2 (torusDeck loop10) y (v i)) = v := by
        funext i; rw [mfderiv_torusDeck]; rfl
      rw [hmd, torusDeck_loop10, MonoidHom.comp_apply, rhoFam_loop10] at h1
      exact h1
    · have h2 := h loop01 y v
      have hmd : (fun i => mfderiv I2 I2 (torusDeck loop01) y (v i)) = v := by
        funext i; rw [mfderiv_torusDeck]; rfl
      rw [hmd, torusDeck_loop01, MonoidHom.comp_apply, rhoFam_loop01] at h2
      exact h2
  · rintro ⟨h1, h2⟩ γ y v
    have hmd : (fun i => mfderiv I2 I2 (torusDeck γ) y (v i)) = v := by
      funext i; rw [mfderiv_torusDeck]; rfl
    rw [hmd]
    let v' : Fin p → E2 := v
    change toE2Form ω (torusDeck γ y) v' = (actV.comp (rhoFam lam)) γ (toE2Form ω y v')
    simp only [torusDeck, MonoidHom.comp_apply, rhoFam, MonoidHom.coe_mk, OneHom.coe_mk,
      map_mul, Module.End.mul_apply]
    have hstep1 : ∀ (a : ℤ) (w : E2),
        toE2Form ω (w + mkE2 (a : ℝ) 0) v' = actV (mat1 lam ^ a) (toE2Form ω w v') := by
      have h00 : mkE2 0 0 = 0 := by ext i; fin_cases i <;> rfl
      have hnat : ∀ (n : ℕ) (w : E2),
          toE2Form ω (w + mkE2 (n : ℝ) 0) v' = actV (mat1 lam ^ n) (toE2Form ω w v') := fun n => by
        induction n with
        | zero => intro w; rw [Nat.cast_zero, h00, add_zero, pow_zero, map_one]; rfl
        | succ n ih =>
          intro w
          have hadd : w + mkE2 (((n + 1 : ℕ) : ℝ)) 0 = w + mkE2 (n : ℝ) 0 + e2Basis0 := by
            ext i; fin_cases i <;> simp [mkE2, e2Basis0, add_assoc]
          refine (congrArg (fun u => toE2Form ω u v') hadd).trans ?_
          rw [h1, ih, pow_succ', map_mul, Module.End.mul_apply]
      intro a w
      cases a with
      | ofNat n => exact hnat n w
      | negSucc n =>
        have hb := hnat (n + 1) (w + mkE2 (Int.negSucc n : ℝ) 0)
        have hc : w + mkE2 (Int.negSucc n : ℝ) 0 + mkE2 (((n + 1 : ℕ) : ℝ)) 0 = w := by
          ext i; fin_cases i <;> simp [mkE2, Int.negSucc_eq]; abel
        rw [hc] at hb
        rw [hb, ← Module.End.mul_apply, ← map_mul, zpow_negSucc, inv_mul_cancel,
          map_one, Module.End.one_apply]
    have hstep2 : ∀ (b : ℤ) (w : E2),
        toE2Form ω (w + mkE2 0 (b : ℝ)) v' = actV (mat2 ^ b) (toE2Form ω w v') := by
      have h00 : mkE2 0 0 = 0 := by ext i; fin_cases i <;> rfl
      have hnat : ∀ (n : ℕ) (w : E2),
          toE2Form ω (w + mkE2 0 (n : ℝ)) v' = actV (mat2 ^ n) (toE2Form ω w v') := fun n => by
        induction n with
        | zero => intro w; rw [Nat.cast_zero, h00, add_zero, pow_zero, map_one]; rfl
        | succ n ih =>
          intro w
          have hadd : w + mkE2 0 (((n + 1 : ℕ) : ℝ)) = w + mkE2 0 (n : ℝ) + e2Basis1 := by
            ext i; fin_cases i <;> simp [mkE2, e2Basis1, add_assoc]
          refine (congrArg (fun u => toE2Form ω u v') hadd).trans ?_
          rw [h2, ih, pow_succ', map_mul, Module.End.mul_apply]
      intro b w
      cases b with
      | ofNat n => exact hnat n w
      | negSucc n =>
        have hb := hnat (n + 1) (w + mkE2 0 (Int.negSucc n : ℝ))
        have hc : w + mkE2 0 (Int.negSucc n : ℝ) + mkE2 0 (((n + 1 : ℕ) : ℝ)) = w := by
          ext i; fin_cases i <;> simp [mkE2, Int.negSucc_eq]; abel
        rw [hc] at hb
        rw [hb, ← Module.End.mul_apply, ← map_mul, zpow_negSucc, inv_mul_cancel,
          map_one, Module.End.one_apply]
    have hsp : y + latVec (deckVec γ) =
        y + mkE2 0 ((deckVec γ).2 : ℝ) + mkE2 ((deckVec γ).1 : ℝ) 0 := by
      ext i; fin_cases i <;> simp [latVec, mkE2, add_comm]
    refine (congrArg (fun u => toE2Form ω u v') hsp).trans ?_
    rw [hstep1, hstep2]

def constForm0CLM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    V →L[ℝ] (E2 [⋀^Fin 0]→L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := ContinuousAlternatingMap.constOfIsEmpty ℝ E2 (ι := Fin 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun a => by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg a) (fun _ => ?_)
      rw [Fin.prod_univ_zero, mul_one]; exact le_rfl)

def dyAlt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    V →L[ℝ] (E2 [⋀^Fin 1]→L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        ContinuousAlternatingMap.ofSubsingleton ℝ E2 V (0 : Fin 1)
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight w)
      map_add' := fun _ _ => by ext; simp [smul_add]
      map_smul' := fun c w => by ext v; change v 0 1 • c • w = c • v 0 1 • w; rw [smul_comm] }
    1 (fun w => by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg w) (fun v => ?_)
      rw [Fin.prod_univ_one]
      change ‖v 0 1 • w‖ ≤ ‖w‖ * ‖v 0‖
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (coord_le_norm (v 0) 1) (norm_nonneg w))

lemma dyAlt_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (w : V) (v : Fin 1 → E2) : dyAlt w v = v 0 1 • w := rfl

lemma extDeriv_zero_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : E2 → V} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (y : E2) (v : Fin 1 → E2) :
    extDeriv (fun z => constForm0CLM V (f z)) y v = fderiv ℝ f y (v 0) := by
  have hd : DifferentiableAt ℝ (fun z => constForm0CLM V (f z)) y :=
    ((constForm0CLM V).contDiff.comp hf).differentiable (by simp) y
  rw [extDeriv_apply hd, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  rfl

lemma extDeriv_one_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ω : E2 → E2 [⋀^Fin 1]→L[ℝ] V} (hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω)
    (y : E2) (v : Fin 2 → E2) :
    extDeriv ω y v =
      fderiv ℝ (fun z => ω z ![v 1]) y (v 0) - fderiv ℝ (fun z => ω z ![v 0]) y (v 1) := by
  rw [extDeriv_apply (hω.differentiable (by simp) y), Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth v = ![v 1] := by ext i; fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth v = ![v 0] := by ext i; fin_cases i; rfl
  rw [h0, h1]; simp [sub_eq_add_neg]

lemma extDeriv_dyAlt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : E2 → V} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (y : E2) (v : Fin 2 → E2) :
    extDeriv (fun z => dyAlt (g z)) y v =
      v 1 1 • fderiv ℝ g y (v 0) - v 0 1 • fderiv ℝ g y (v 1) := by
  have hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : E2 => dyAlt (g z)) :=
    (dyAlt (V := V)).contDiff.comp hg
  rw [extDeriv_one_apply hω y v]
  have hd : DifferentiableAt ℝ g y := hg.differentiable (by simp) y
  have h1 : fderiv ℝ (fun z => dyAlt (g z) ![v 1]) y (v 0) = v 1 1 • fderiv ℝ g y (v 0) :=
    congrArg (fun L : E2 →L[ℝ] V => L (v 0)) (hd.hasFDerivAt.const_smul (v 1 1)).fderiv
  have h2 : fderiv ℝ (fun z => dyAlt (g z) ![v 0]) y (v 1) = v 0 1 • fderiv ℝ g y (v 1) :=
    congrArg (fun L : E2 →L[ℝ] V => L (v 1)) (hd.hasFDerivAt.const_smul (v 0 1)).fderiv
  rw [h1, h2]

lemma contDiff_vec2 {f₀ f₁ : E2 → ℂ}
    (h₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : E2 => (![f₀ z, f₁ z] : Fin 2 → ℂ)) := by
  rw [contDiff_pi]; intro i; fin_cases i <;> simpa

lemma fderiv_vec2_const {g : E2 → ℂ} (c : ℂ) {z : E2} (hg : DifferentiableAt ℝ g z) (u : E2) :
    fderiv ℝ (fun y : E2 => (![g y, c] : Fin 2 → ℂ)) z u = ![fderiv ℝ g z u, 0] := by
  let f' : Fin 2 → (E2 →L[ℝ] ℂ) := ![fderiv ℝ g z, 0]
  have hL : HasFDerivAt (fun y : E2 => (![g y, c] : Fin 2 → ℂ)) (ContinuousLinearMap.pi f') z :=
    hasFDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact hg.hasFDerivAt
      · exact hasFDerivAt_const c z
  rw [hL.fderiv]; ext i; fin_cases i <;> simp [f']

lemma totalDiffRaw_one_one (γ : RawTotal 2 E2 Aobj 1) (z : E2) (w : Fin 1 → E2) :
    (totalDiffRaw 2 dA4 1 γ 1 z w : Fin 2 → ℂ) =
      extDeriv (fun y : E2 => (toE2Form (γ 0) y : E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ))) z w -
        dA01 (toE2Form (γ 1) z w) := by
  have hdr : (toE2Form (deRhamRaw 2 (γ 0)) z w : Fin 2 → ℂ) =
      extDeriv (fun y : E2 => (toE2Form (γ 0) y : E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ))) z w :=
    congrArg (fun F => F z w) (deRhamRaw_e2 (γ 0))
  have hcast : ∀ {q₁ q₂ : ℤ} (hq : q₁ = q₂) (η : RawForm 2 E2 1 (Aobj q₁))
      (h2 : dimA q₁ = 2) (h2' : dimA q₂ = 2) (i : Fin 2),
      (castForm Aobj hq η z w) (h2' ▸ i) = (η z w) (h2 ▸ i) := by
    intro _ _ hq _ _ _ _; cases hq; rfl
  ext i
  have hc1 : (castForm Aobj (q₁ := 1 - (0 : ℤ)) (q₂ := 1 + 1 - ((1 : ℕ) : ℤ)) (by omega)
      (deRhamRaw 2 (γ 0)) z w) i = (toE2Form (deRhamRaw 2 (γ 0)) z w : Fin 2 → ℂ) i :=
    hcast (q₁ := 1 - (0 : ℤ)) (q₂ := 1 + 1 - ((1 : ℕ) : ℤ)) (by omega)
      (deRhamRaw 2 (γ 0)) rfl rfl i
  have hc2 : (castForm Aobj (q₁ := 1 - ((1 : ℕ) : ℤ) + 1) (q₂ := 1 + 1 - ((1 : ℕ) : ℤ)) (by omega)
      (vertRaw 2 (dA4 (1 - ((1 : ℕ) : ℤ))) (γ 1)) z w) i =
      (dA01 (toE2Form (γ 1) z w)) i :=
    hcast (q₁ := 1 - ((1 : ℕ) : ℤ) + 1) (q₂ := 1 + 1 - ((1 : ℕ) : ℤ)) (by omega)
      (vertRaw 2 (dA4 (1 - ((1 : ℕ) : ℤ))) (γ 1)) rfl rfl i
  have hdr_i : (toE2Form (deRhamRaw 2 (γ 0)) z w : Fin 2 → ℂ) i =
      (extDeriv (fun y : E2 => (toE2Form (γ 0) y : E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ))) z w) i :=
    congrFun hdr i
  have hmid : (castForm Aobj (q₁ := 1 - (0 : ℤ)) (q₂ := 1 + 1 - ((1 : ℕ) : ℤ)) (by omega)
        (deRhamRaw 2 (γ 0)) z w) i +
      (-1 : ℂ) * (castForm Aobj (q₁ := 1 - ((1 : ℕ) : ℤ) + 1) (q₂ := 1 + 1 - ((1 : ℕ) : ℤ))
        (by omega) (vertRaw 2 (dA4 (1 - ((1 : ℕ) : ℤ))) (γ 1)) z w) i =
      (extDeriv (fun y : E2 => (toE2Form (γ 0) y : E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ))) z w) i -
        (dA01 (toE2Form (γ 1) z w)) i := by
    rw [hc1, hc2, hdr_i]; ring
  have hdef : (totalDiffRaw 2 dA4 1 γ 1 z w : Fin 2 → ℂ) i =
      (castForm Aobj (q₁ := 1 - (0 : ℤ)) (q₂ := 1 + 1 - ((1 : ℕ) : ℤ)) (by omega)
        (deRhamRaw 2 (γ 0)) z w) i +
      (-1 : ℂ) * (castForm Aobj (q₁ := 1 - ((1 : ℕ) : ℤ) + 1) (q₂ := 1 + 1 - ((1 : ℕ) : ℤ))
        (by omega) (vertRaw 2 (dA4 (1 - ((1 : ℕ) : ℤ))) (γ 1)) z w) i := by
    simp [totalDiffRaw]; rfl
  exact hdef.trans hmid

lemma totalDiffRaw_one_two (γ : RawTotal 2 E2 Aobj 1) (z : E2) (w : Fin 2 → E2) :
    (totalDiffRaw 2 dA4 1 γ 2 z w : Fin 2 → ℂ) =
      extDeriv (fun y : E2 => (toE2Form (γ 1) y : E2 [⋀^Fin 1]→L[ℝ] (Fin 2 → ℂ))) z w := by
  have hdr := congrArg (fun F => F z w) (deRhamRaw_e2 (γ 1))
  have h2 : dA4 (1 - ((2 : ℕ) : ℤ)) = 0 := dA4_of_ne (by omega)
  have hv2 : vertRaw 2 (dA4 (1 - ((2 : ℕ) : ℤ))) (γ 2) = 0 := by
    rw [h2]; funext _; apply ContinuousAlternatingMap.ext; intro _; simp [vertRaw]
  have hcast0 : ∀ {q₁ q₂ : ℤ} (hq : q₁ = q₂),
      castForm Aobj hq (0 : RawForm 2 E2 2 (Aobj q₁)) = 0 := by intro _ _ hq; cases hq; rfl
  dsimp only [totalDiffRaw]
  rw [hv2, hcast0, smul_zero, add_zero]
  exact hdr

def alphaWitness : RawTotal 2 E2 Aobj 1
  | 0 => fun z => constForm0CLM (Aobj (1 - 0)) (![(z 1 : ℂ), 1] : Fin 2 → ℂ)
  | 1 => fun z => dyAlt (![(z 0 : ℂ), 1] : Aobj (1 - 1))
  | _ + 2 => 0

lemma alphaWitness_inZ2 :
    InSpecSeqZ 2 torusDeck dA4 act4 (rhoFam 1) 2 0 1 alphaWitness := by
  have hg0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : E2 => (![(z 1 : ℂ), 1] : Fin 2 → ℂ)) :=
    contDiff_vec2 (Complex.ofRealCLM.contDiff.comp (contDiff_coord 1)) contDiff_const
  have hg1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : E2 => (![(z 0 : ℂ), 1] : Fin 2 → ℂ)) :=
    contDiff_vec2 (Complex.ofRealCLM.contDiff.comp (contDiff_coord 0)) contDiff_const
  have hα_tot : InTotalComplex 2 torusDeck act4 (rhoFam 1) 1 alphaWitness := by
    refine ⟨(({0, 1} : Finset ℕ).finite_toSet).subset (fun p hp => ?_), fun p => ?_⟩
    · rcases p with _ | _ | p <;> simp [alphaWitness] at hp ⊢
    · rcases p with _ | _ | p
      · refine ⟨(isSmoothForm_e2_iff _).mpr ((constForm0CLM (Fin 2 → ℂ)).contDiff.comp hg0), ?_⟩
        change IsEquivariantForm 2 torusDeck ((act4 1).comp (rhoFam 1)) (alphaWitness 0)
        rw [isEquivariantForm_e2_iff]
        refine ⟨fun y _ => ?_, fun y _ => ?_⟩
        · change (![((y + e2Basis0) 1 : ℂ), 1] : Fin 2 → ℂ) = block1Act (mat1 1) ![(y 1 : ℂ), 1]
          ext i; fin_cases i <;> simp [block1Act, mat1, mkG4Elem, mkG4Mat, e2Basis0, mkE2]
        · change (![((y + e2Basis1) 1 : ℂ), 1] : Fin 2 → ℂ) = block1Act mat2 ![(y 1 : ℂ), 1]
          ext i; fin_cases i <;> simp [block1Act, mat2, mkG4Elem, mkG4Mat, e2Basis1, mkE2]
      · refine ⟨(isSmoothForm_e2_iff _).mpr ((dyAlt (V := Fin 2 → ℂ)).contDiff.comp hg1), ?_⟩
        change IsEquivariantForm 2 torusDeck ((act4 0).comp (rhoFam 1)) (alphaWitness 1)
        rw [isEquivariantForm_e2_iff]
        refine ⟨fun y v => ?_, fun y v => ?_⟩
        · change (v 0 1 : ℝ) • (![((y + e2Basis0) 0 : ℂ), 1] : Fin 2 → ℂ) =
            block0Act (mat1 1) ((v 0 1 : ℝ) • ![(y 0 : ℂ), 1])
          ext i; fin_cases i <;>
            simp [block0Act, mat1, mkG4Elem, mkG4Mat, e2Basis0, mkE2, Complex.real_smul]
        · change (v 0 1 : ℝ) • (![((y + e2Basis1) 0 : ℂ), 1] : Fin 2 → ℂ) =
            block0Act mat2 ((v 0 1 : ℝ) • ![(y 0 : ℂ), 1])
          ext i; fin_cases i <;>
            simp [block0Act, mat2, mkG4Elem, mkG4Mat, e2Basis1, mkE2, Complex.real_smul]
      · exact ⟨isSmoothForm_zero_e2 _ _, fun _ _ _ => by simp [alphaWitness]⟩
  have hpr1 : ∀ y : E2,
      HasFDerivAt (fun z : E2 => (z 1 : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y :=
    fun _ => (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).hasFDerivAt
  have hpr0 : ∀ y : E2,
      HasFDerivAt (fun z : E2 => (z 0 : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) y :=
    fun _ => (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).hasFDerivAt
  have hf0 : ∀ (y u : E2), fderiv ℝ (fun z : E2 => (![(z 1 : ℂ), 1] : Fin 2 → ℂ)) y u =
      ![(u 1 : ℂ), 0] := fun y u => by
    exact fderiv_vec2_const 1 (hpr1 y).differentiableAt u |>.trans (by rw [(hpr1 y).fderiv]; rfl)
  have hf1 : ∀ (y u : E2), fderiv ℝ (fun z : E2 => (![(z 0 : ℂ), 1] : Fin 2 → ℂ)) y u =
      ![(u 0 : ℂ), 0] := fun y u => by
    exact fderiv_vec2_const 1 (hpr0 y).differentiableAt u |>.trans (by rw [(hpr0 y).fderiv]; rfl)
  have hD0 : totalDiffRaw 2 dA4 1 alphaWitness 0 = 0 := by
    have hs : Subsingleton (Aobj (1 + 1 - (0 : ℤ))) := subsingleton_aobj (by omega) (by omega)
    funext y; apply ContinuousAlternatingMap.ext; intro v; exact @Subsingleton.elim (Aobj _) hs _ _
  have hD1 : totalDiffRaw 2 dA4 1 alphaWitness 1 = 0 := by
    funext y; apply ContinuousAlternatingMap.ext; intro v
    let v' : Fin 1 → E2 := v
    change (totalDiffRaw 2 dA4 1 alphaWitness 1 y v' : Fin 2 → ℂ) = 0
    rw [totalDiffRaw_one_one]
    change extDeriv (fun z => constForm0CLM (Fin 2 → ℂ) (![(z 1 : ℂ), 1] : Fin 2 → ℂ)) y v' -
      dA01 (dyAlt (![(y 0 : ℂ), 1] : Fin 2 → ℂ) v') = 0
    rw [extDeriv_zero_apply hg0, hf0]
    ext i; fin_cases i <;> simp [dA01, dyAlt_apply]
  have hD2_val : ∀ (y : E2) (v : Fin 2 → E2),
      (totalDiffRaw 2 dA4 1 alphaWitness 2 y v : Fin 2 → ℂ) =
        ![((v 0 0 * v 1 1 - v 1 0 * v 0 1 : ℝ) : ℂ), 0] := by
    intro y v
    rw [totalDiffRaw_one_two]
    change extDeriv (fun z : E2 => dyAlt (![(z 0 : ℂ), 1] : Fin 2 → ℂ)) y v = _
    rw [extDeriv_dyAlt hg1, hf1, hf1]
    ext i; fin_cases i
    · simp [Complex.real_smul]; ring
    · simp [Complex.real_smul]
  have hD3 : ∀ p : ℕ, totalDiffRaw 2 dA4 1 alphaWitness (p + 3) = 0 := fun p => by
    have hs : Subsingleton (Aobj (1 + 1 - ((p + 3 : ℕ) : ℤ))) :=
      subsingleton_aobj (by omega) (by omega)
    funext y; apply ContinuousAlternatingMap.ext; intro v; exact @Subsingleton.elim (Aobj _) hs _ _
  refine ⟨⟨hα_tot, fun _ hi => by omega⟩, ?_⟩
  change InFiltration 2 torusDeck act4 (rhoFam 1) 2 2 (totalDiffRaw 2 dA4 1 alphaWitness)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (({2} : Finset ℕ).finite_toSet).subset (fun p hp => ?_)
    rcases p with _ | _ | _ | p
    · exact (hp hD0).elim
    · exact (hp hD1).elim
    · simp
    · exact (hp (hD3 p)).elim
  · intro p
    rcases p with _ | _ | _ | p
    · rw [hD0]; exact ⟨isSmoothForm_zero_e2 _ _, fun _ _ _ => by simp⟩
    · rw [hD1]; exact ⟨isSmoothForm_zero_e2 _ _, fun _ _ _ => by simp⟩
    · refine ⟨(isSmoothForm_e2_iff _).mpr ?_, ?_⟩
      · have hce : toE2Form (totalDiffRaw 2 dA4 1 alphaWitness 2) =
            fun _ => toE2Form (totalDiffRaw 2 dA4 1 alphaWitness 2) 0 := funext fun y => by
          ext v i
          exact congrFun ((hD2_val y v).trans (hD2_val 0 v).symm) i
        rw [hce]; exact contDiff_const
      · change IsEquivariantForm 2 torusDeck ((act4 0).comp (rhoFam 1))
          (totalDiffRaw 2 dA4 1 alphaWitness 2)
        rw [isEquivariantForm_e2_iff]
        have hfix : ∀ (g : G4), g = mat1 1 ∨ g = mat2 → ∀ (y y' : E2) (v : Fin 2 → E2),
            toE2Form (totalDiffRaw 2 dA4 1 alphaWitness 2) y' v =
              act4 0 g (toE2Form (totalDiffRaw 2 dA4 1 alphaWitness 2) y v) := by
          rintro g (rfl | rfl) y y' v
          · have hact : (block0Act (mat1 1)
                (toE2Form (totalDiffRaw 2 dA4 1 alphaWitness 2) y v : Fin 2 → ℂ)) =
                ![((v 0 0 * v 1 1 - v 1 0 * v 0 1 : ℝ) : ℂ), 0] := by
              have hy : (toE2Form (totalDiffRaw 2 dA4 1 alphaWitness 2) y v : Fin 2 → ℂ) =
                  ![((v 0 0 * v 1 1 - v 1 0 * v 0 1 : ℝ) : ℂ), 0] := hD2_val y v
              rw [hy]; ext i; fin_cases i <;> simp [block0Act, mat1, mkG4Elem, mkG4Mat]
            exact (hD2_val y' v).trans hact.symm
          · have hact : (block0Act mat2
                (toE2Form (totalDiffRaw 2 dA4 1 alphaWitness 2) y v : Fin 2 → ℂ)) =
                ![((v 0 0 * v 1 1 - v 1 0 * v 0 1 : ℝ) : ℂ), 0] := by
              have hy : (toE2Form (totalDiffRaw 2 dA4 1 alphaWitness 2) y v : Fin 2 → ℂ) =
                  ![((v 0 0 * v 1 1 - v 1 0 * v 0 1 : ℝ) : ℂ), 0] := hD2_val y v
              rw [hy]; ext i; fin_cases i <;> simp [block0Act, mat2, mkG4Elem, mkG4Mat]
            exact (hD2_val y' v).trans hact.symm
        exact ⟨fun y v => hfix (mat1 1) (Or.inl rfl) y (y + e2Basis0) v,
          fun y v => hfix mat2 (Or.inr rfl) y (y + e2Basis1) v⟩
    · rw [hD3 p]; exact ⟨isSmoothForm_zero_e2 _ _, fun _ _ _ => by simp⟩
  · intro i hi
    rcases i with _ | _ | _
    · exact hD0
    · exact hD1
    · omega

lemma no_periodic_curl_one {p₀ q₀ : E2 → ℂ}
    (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p₀)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q₀)
    (hpy : ∀ z, p₀ (z + e2Basis1) = p₀ z) (hqx : ∀ z, q₀ (z + e2Basis0) = q₀ z)
    (hcurl : ∀ z, fderiv ℝ q₀ z e2Basis0 - fderiv ℝ p₀ z e2Basis1 = 1) : False := by
  have hint_p : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, fderiv ℝ p₀ (mkE2 x y) e2Basis1 = 0 := fun x => by
    have hdg : ∀ y : ℝ, HasDerivAt (fun y' => p₀ (mkE2 x y'))
        (fderiv ℝ p₀ (mkE2 x y) e2Basis1) y := fun y => by
      have h1 : HasDerivAt (fun y' : ℝ => mkE2 x y') e2Basis1 y := by
        have hmk : (fun y' : ℝ => mkE2 x y') = fun y' => mkE2 x 0 + y' • e2Basis1 := by
          funext y'; ext i; fin_cases i <;> simp [mkE2, e2Basis1]
        rw [hmk]; simpa using ((hasDerivAt_id y).smul_const e2Basis1).const_add (mkE2 x 0)
      exact (hp.differentiable (by simp) (mkE2 x y)).hasFDerivAt.comp_hasDerivAt y h1
    have hcont : Continuous (fun y : ℝ => fderiv ℝ p₀ (mkE2 x y) e2Basis1) :=
      ((hp.continuous_fderiv (by simp)).comp
        (contDiff_mkE2 (contDiff_const (c := x)) contDiff_id).continuous).clm_apply
        (continuous_const (y := e2Basis1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hdg y)
      (hcont.intervalIntegrable 0 1)]
    have he1 : mkE2 x 1 = mkE2 x 0 + e2Basis1 := by ext i; fin_cases i <;> simp [mkE2, e2Basis1]
    rw [he1, hpy, sub_self]
  let Qint : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..1, q₀ (mkE2 x y)
  let qx : E2 → ℂ := fun z => fderiv ℝ q₀ z e2Basis0
  have hqx_cont : Continuous qx := (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hQ_deriv : ∀ x : ℝ, HasDerivAt Qint (∫ y in (0 : ℝ)..1, qx (mkE2 x y)) x := fun x => by
    let K : Set E2 := (fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Icc (x - 1) (x + 1) ×ˢ Icc (0 : ℝ) 1)
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
      (contDiff_mkE2 contDiff_fst contDiff_snd).continuous
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hqx_cont.continuousOn
    have hhas : ∀ x' ∈ Ioo (x - 1) (x + 1), ∀ y ∈ Set.uIoc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => q₀ (mkE2 t y)) (qx (mkE2 x' y)) x' := fun x' _ y _ => by
      have h1 : HasDerivAt (fun t : ℝ => mkE2 t y) e2Basis0 x' := by
        have hmk : (fun t : ℝ => mkE2 t y) = fun t => mkE2 0 y + t • e2Basis0 := by
          funext t; ext i; fin_cases i <;> simp [mkE2, e2Basis0]
        rw [hmk]; simpa using ((hasDerivAt_id x').smul_const e2Basis0).const_add (mkE2 0 y)
      exact (hq.differentiable (by simp) (mkE2 x' y)).hasFDerivAt.comp_hasDerivAt x' h1
    have hbd : ∀ x' ∈ Ioo (x - 1) (x + 1), ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖qx (mkE2 x' y)‖ ≤ C := by
      intro x' hx' y hy
      rw [uIoc_of_le zero_le_one] at hy
      exact hC (mkE2 x' y) ⟨(x', y), ⟨⟨hx'.1.le, hx'.2.le⟩, ⟨hy.1.le, hy.2⟩⟩, rfl⟩
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
    have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hdom :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
        (F := fun t y => q₀ (mkE2 t y)) (F' := fun t y => qx (mkE2 t y))
        (x₀ := x) (s := Ioo (x - 1) (x + 1)) (bound := fun _ : ℝ => C)
        (Ioo_mem_nhds (by linarith) (by linarith))
        (Eventually.of_forall fun t =>
          (hq.continuous.comp
            (contDiff_mkE2 (contDiff_const (c := t)) contDiff_id).continuous).aestronglyMeasurable)
        ((ContinuousOn.integrableOn_Icc
          (hq.continuous.comp
            (contDiff_mkE2 (contDiff_const (c := x))
              contDiff_id).continuous).continuousOn).mono_set
          Ioc_subset_Icc_self)
        (hqx_cont.comp
          (contDiff_mkE2 (contDiff_const (c := x)) contDiff_id).continuous).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy x' hx' =>
          hbd x' hx' y (by rwa [uIoc_of_le zero_le_one]))
        (integrable_const (C : ℝ))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy x' hx' =>
          hhas x' hx' y (by rwa [uIoc_of_le zero_le_one]))
    have hfn : Qint = fun t : ℝ => ∫ y, q₀ (mkE2 t y) ∂μ :=
      funext fun _ => intervalIntegral.integral_of_le zero_le_one
    rw [hfn, intervalIntegral.integral_of_le zero_le_one]
    exact hdom.2
  have hQ_eq : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, qx (mkE2 x y) = 1 := fun x => by
    have heq : ∀ y : ℝ, qx (mkE2 x y) = 1 + fderiv ℝ p₀ (mkE2 x y) e2Basis1 := fun y => by
      linear_combination hcurl (mkE2 x y)
    simp_rw [heq]
    have hi2 : IntervalIntegrable (fun y : ℝ => fderiv ℝ p₀ (mkE2 x y) e2Basis1) volume 0 1 :=
      (((hp.continuous_fderiv (by simp)).comp
        (contDiff_mkE2 (contDiff_const (c := x)) contDiff_id).continuous).clm_apply
        (continuous_const (y := e2Basis1))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hi2, hint_p x, add_zero]; simp
  have h10 : (1 : ℂ) = Qint 1 - Qint 0 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => by simpa [hQ_eq x] using hQ_deriv x)
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := (1 : ℂ)))
  have hQper : Qint 1 = Qint 0 := intervalIntegral.integral_congr fun y _ => by
    have he0 : mkE2 1 y = mkE2 0 y + e2Basis0 := by ext i; fin_cases i <;> simp [mkE2, e2Basis0]
    simpa [he0] using hqx (mkE2 0 y)
  rw [hQper, sub_self] at h10
  exact one_ne_zero h10

lemma specSeqDiffZero_iff_simple (lam : ℂˣ) :
    SpecSeqDiffZero 2 torusDeck dA4 act4 (rhoFam lam) 2 0 1 ↔
      ∀ α : RawTotal 2 E2 Aobj 1,
        InSpecSeqZ 2 torusDeck dA4 act4 (rhoFam lam) 2 0 1 α →
          ∃ (u : RawTotal 2 E2 Aobj (3 + (-1))) (v : RawTotal 2 E2 Aobj 2),
            InSpecSeqZ 2 torusDeck dA4 act4 (rhoFam lam) 1 3 (-1) u ∧
            (InFiltration 2 torusDeck act4 (rhoFam lam) 2 2 v ∧
              ∃ β : RawTotal 2 E2 Aobj 1,
                InFiltration 2 torusDeck act4 (rhoFam lam) 1 1 β ∧
                  totalDiffRaw 2 dA4 1 β = v) ∧
            totalDiffRaw 2 dA4 1 α = castTotal Aobj (by omega) u + v := by
  constructor
  · intro H α hZ
    rcases H α hZ with ⟨u, v, huZ, ⟨hvF, β, hβF, hDβ⟩, _, _, hsum⟩
    exact ⟨u, v, huZ, ⟨hvF, β, hβF, hDβ⟩, hsum⟩
  · intro H α hZ
    rcases H α hZ with ⟨u, v, huZ, ⟨hvF, β, hβF, hDβ⟩, hsum⟩
    exact ⟨u, v, huZ, ⟨hvF, β, hβF, hDβ⟩, rfl, rfl, hsum⟩

lemma rhoFam_one_not_mem :
    rhoFam 1 ∉ degenerationLocus 2 torusDeck dA4 act4 := by
  intro hdeg
  have hzero := (specSeqDiffZero_iff_simple 1).mp (hdeg 2 (by norm_num) 0 1)
  rcases hzero alphaWitness alphaWitness_inZ2 with
    ⟨u, v, huZ, ⟨hvF, β, hβF, rfl⟩, hsum⟩
  have hu2 : (castTotal Aobj (show 3 + (-1 : ℤ) = 2 by omega) u) 2 = 0 := huZ.1.2 2 (by omega)
  have hv1 : totalDiffRaw 2 dA4 1 β 1 = 0 := hvF.2 1 (by omega)
  have hD2 : totalDiffRaw 2 dA4 1 β 2 = totalDiffRaw 2 dA4 1 alphaWitness 2 := by
    have h2 := congrFun hsum 2
    rw [Pi.add_apply, hu2, zero_add] at h2
    exact h2.symm
  let ω₁ : E2 → E2 [⋀^Fin 1]→L[ℝ] (Fin 2 → ℂ) := β 1
  have hω₁_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω₁ := (isSmoothForm_e2_iff _).mp (hβF.1.2 1).1
  have hω₁_eq : (∀ y w, ω₁ (y + e2Basis0) w = block0Act (mat1 1) (ω₁ y w)) ∧
      (∀ y w, ω₁ (y + e2Basis1) w = block0Act mat2 (ω₁ y w)) := by
    have he := (hβF.1.2 1).2
    change IsEquivariantForm 2 torusDeck ((act4 0).comp (rhoFam 1)) ω₁ at he
    rw [isEquivariantForm_e2_iff] at he; exact he
  have hβ0 : β 0 = 0 := hβF.2 0 (by omega)
  have hω₁_snd : ∀ (z : E2) (w : Fin 1 → E2), ω₁ z w 1 = 0 := fun z w => by
    have h1 : (extDeriv (fun y : E2 => (toE2Form (β 0) y : E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ)))
        z w - dA01 (toE2Form (β 1) z w)) 0 = 0 := by
      rw [← totalDiffRaw_one_one]
      have hz0 : (show Fin 2 → ℂ from totalDiffRaw 2 dA4 1 β 1 z w) = 0 := by rw [hv1]; rfl
      exact congrFun hz0 0
    rw [hβ0] at h1
    have hd0 : extDeriv (fun _ : E2 => (0 : E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ))) z w = 0 := by
      rw [extDeriv_apply (differentiableAt_const _)]; simp
    have h0eq : (fun y : E2 => (toE2Form (0 : RawForm 2 E2 0 (Aobj (1 - 0))) y :
        E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ))) = fun _ => 0 := rfl
    rw [h0eq, hd0, zero_sub] at h1
    change (toE2Form (β 1) z w) (1 : Fin 2) = 0
    simpa [dA01] using h1
  have hev1_sm : ∀ w : E2,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : E2 => ω₁ z ![w] 0) := fun w => by
    let ev1 : (E2 [⋀^Fin 1]→L[ℝ] (Fin 2 → ℂ)) →L[ℝ] (Fin 2 → ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun η => η ![w], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        ‖w‖ (fun η => by rw [mul_comm]; simpa [Fin.prod_univ_one] using η.le_opNorm ![w])
    exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).contDiff.comp ev1.contDiff).comp hω₁_sm
  let p₀ : E2 → ℂ := fun z => ω₁ z ![e2Basis0] 0
  let q₀ : E2 → ℂ := fun z => ω₁ z ![e2Basis1] 0
  have hp₀_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p₀ := hev1_sm e2Basis0
  have hq₀_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q₀ := hev1_sm e2Basis1
  have hpy : ∀ z, p₀ (z + e2Basis1) = p₀ z := fun z => by
    simpa [p₀, act4_zero, block0Act, mat2, mkG4Elem, mkG4Mat] using
      congrFun (hω₁_eq.2 z ![e2Basis0]) 0
  have hqx : ∀ z, q₀ (z + e2Basis0) = q₀ z := fun z => by
    simpa [q₀, act4_zero, block0Act, mat1, mkG4Elem, mkG4Mat, hω₁_snd z ![e2Basis1]] using
      congrFun (hω₁_eq.1 z ![e2Basis1]) 0
  have hcurl : ∀ z, fderiv ℝ q₀ z e2Basis0 - fderiv ℝ p₀ z e2Basis1 = 1 := fun z => by
    let idx0 : Fin (dimA (1 + 1 - ((2 : ℕ) : ℤ))) := (0 : Fin 2)
    have h2 : totalDiffRaw 2 dA4 1 β 2 z ![e2Basis0, e2Basis1] idx0 =
        totalDiffRaw 2 dA4 1 alphaWitness 2 z ![e2Basis0, e2Basis1] idx0 :=
      congrArg (fun F => F z ![e2Basis0, e2Basis1] idx0) hD2
    have hlhs : totalDiffRaw 2 dA4 1 β 2 z ![e2Basis0, e2Basis1] idx0 =
        fderiv ℝ q₀ z e2Basis0 - fderiv ℝ p₀ z e2Basis1 := by
      refine (congrFun (totalDiffRaw_one_two β z ![e2Basis0, e2Basis1]) (0 : Fin 2)).trans ?_
      change (extDeriv ω₁ z ![e2Basis0, e2Basis1]) 0 = _
      rw [extDeriv_one_apply hω₁_sm]
      let pr0 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
      have hdq : DifferentiableAt ℝ (fun y : E2 => (ω₁ y ![e2Basis1] : Fin 2 → ℂ)) z :=
        differentiableAt_pi.mpr fun i : Fin 2 => by
          fin_cases i
          · exact hq₀_sm.differentiable (by simp) z
          · simp [hω₁_snd]
      have hdp : DifferentiableAt ℝ (fun y : E2 => (ω₁ y ![e2Basis0] : Fin 2 → ℂ)) z :=
        differentiableAt_pi.mpr fun i : Fin 2 => by
          fin_cases i
          · exact hp₀_sm.differentiable (by simp) z
          · simp [hω₁_snd]
      have hfq : (fderiv ℝ (fun y : E2 => (ω₁ y ![e2Basis1] : Fin 2 → ℂ)) z e2Basis0) 0 =
          fderiv ℝ q₀ z e2Basis0 :=
        (congrArg (fun L : E2 →L[ℝ] ℂ => L e2Basis0)
          (pr0.hasFDerivAt.comp z hdq.hasFDerivAt).fderiv).symm
      have hfp : (fderiv ℝ (fun y : E2 => (ω₁ y ![e2Basis0] : Fin 2 → ℂ)) z e2Basis1) 0 =
          fderiv ℝ p₀ z e2Basis1 :=
        (congrArg (fun L : E2 →L[ℝ] ℂ => L e2Basis1)
          (pr0.hasFDerivAt.comp z hdp.hasFDerivAt).fderiv).symm
      exact congrArg₂ Sub.sub hfq hfp
    have hrhs : totalDiffRaw 2 dA4 1 alphaWitness 2 z ![e2Basis0, e2Basis1] idx0 = 1 := by
      refine (congrFun (totalDiffRaw_one_two alphaWitness z ![e2Basis0, e2Basis1])
        (0 : Fin 2)).trans ?_
      change (extDeriv (fun y : E2 => dyAlt (![(y 0 : ℂ), 1] : Fin 2 → ℂ)) z
        ![e2Basis0, e2Basis1]) 0 = 1
      have hg1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : E2 => (![(y 0 : ℂ), 1] : Fin 2 → ℂ)) :=
        contDiff_vec2 (Complex.ofRealCLM.contDiff.comp (contDiff_coord 0)) contDiff_const
      rw [extDeriv_dyAlt hg1]
      have hpr0 : HasFDerivAt (fun y : E2 => (y 0 : ℂ))
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).hasFDerivAt
      rw [fderiv_vec2_const 1 hpr0.differentiableAt, fderiv_vec2_const 1 hpr0.differentiableAt,
        hpr0.fderiv]
      simp [e2Basis0, e2Basis1, mkE2]
    rwa [hlhs, hrhs] at h2
  exact no_periodic_curl_one hp₀_sm hq₀_sm hpy hqx hcurl

/-! ### Section 5: Smooth twisted primitive and `E₂`-degeneration for every `λ ≠ 1` -/

lemma alternating_two_e2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : E2 [⋀^Fin 2]→L[ℝ] V) (v : Fin 2 → E2) :
    η v = (v 0 0 * v 1 1 - v 1 0 * v 0 1) • η ![e2Basis0, e2Basis1] := by
  have hv : v = ![v 0 0 • e2Basis0 + v 0 1 • e2Basis1,
      v 1 0 • e2Basis0 + v 1 1 • e2Basis1] := by
    ext i j; fin_cases i <;> simp [← e2_decomp]
  have h00 : η ![e2Basis0, e2Basis0] = 0 :=
    η.map_eq_zero_of_eq (i := 0) (j := 1) _ rfl Fin.zero_ne_one
  have h11 : η ![e2Basis1, e2Basis1] = 0 :=
    η.map_eq_zero_of_eq (i := 0) (j := 1) _ rfl Fin.zero_ne_one
  have h10 : η ![e2Basis1, e2Basis0] = -η ![e2Basis0, e2Basis1] := by
    have hsw := η.map_swap ![e2Basis0, e2Basis1] Fin.zero_ne_one
    have hfn : ![e2Basis0, e2Basis1] ∘ Equiv.swap (0 : Fin 2) 1 = ![e2Basis1, e2Basis0] := by
      ext i j; fin_cases i <;> rfl
    rwa [hfn] at hsw
  have hup0 : ∀ x c : E2, Function.update ![x, c] (0 : Fin 2) = fun y => ![y, c] := by
    intro x c; funext y i; fin_cases i <;> rfl
  have hup1 : ∀ a x : E2, Function.update ![a, x] (1 : Fin 2) = fun y => ![a, y] := by
    intro a x; funext y i; fin_cases i <;> rfl
  have hadd0 : ∀ a b c : E2, η ![a + b, c] = η ![a, c] + η ![b, c] := fun a b c => by
    have h := η.map_update_add ![a, c] 0 a b; rwa [hup0 a c] at h
  have hadd1 : ∀ a b c : E2, η ![a, b + c] = η ![a, b] + η ![a, c] := fun a b c => by
    have h := η.map_update_add ![a, b] 1 b c; rwa [hup1 a b] at h
  have hsmul0 : ∀ (r : ℝ) (a b : E2), η ![r • a, b] = r • η ![a, b] := fun r a b => by
    have h := η.map_update_smul ![a, b] 0 r a; rwa [hup0 a b] at h
  have hsmul1 : ∀ (r : ℝ) (a b : E2), η ![a, r • b] = r • η ![a, b] := fun r a b => by
    have h := η.map_update_smul ![a, b] 1 r b; rwa [hup1 a b] at h
  conv_lhs => rw [hv]
  rw [hadd0, hadd1, hadd1, hsmul0, hsmul0, hsmul0, hsmul0, hsmul1, hsmul1, hsmul1, hsmul1,
    h00, h11, h10]
  simp only [smul_zero, add_zero, zero_add, smul_neg, smul_smul]
  have hmc : v 0 1 * v 1 0 = v 1 0 * v 0 1 := mul_comm _ _
  rw [sub_smul, hmc, sub_eq_add_neg]

lemma alternating_ge_three_e2 {p : ℕ} (hp : 3 ≤ p) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (η : E2 [⋀^Fin p]→L[ℝ] V) : η = 0 := by
  ext v
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  let i2 : Fin p := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hbas : ∀ w : Fin p → E2,
      (w i0 = e2Basis0 ∨ w i0 = e2Basis1) →
      (w i1 = e2Basis0 ∨ w i1 = e2Basis1) →
      (w i2 = e2Basis0 ∨ w i2 = e2Basis1) → η w = 0 := by
    rintro w (a0 | a0) (a1 | a1) (a2 | a2)
    · exact η.map_eq_zero_of_eq w (a0.trans a1.symm) h01
    · exact η.map_eq_zero_of_eq w (a0.trans a1.symm) h01
    · exact η.map_eq_zero_of_eq w (a0.trans a2.symm) h02
    · exact η.map_eq_zero_of_eq w (a1.trans a2.symm) h12
    · exact η.map_eq_zero_of_eq w (a1.trans a2.symm) h12
    · exact η.map_eq_zero_of_eq w (a0.trans a2.symm) h02
    · exact η.map_eq_zero_of_eq w (a0.trans a1.symm) h01
    · exact η.map_eq_zero_of_eq w (a0.trans a1.symm) h01
  have hexp : ∀ (w : Fin p → E2) (idx : Fin p),
      η w = w idx 0 • η (Function.update w idx e2Basis0) +
        w idx 1 • η (Function.update w idx e2Basis1) := fun w idx => by
    have hw : Function.update w idx (w idx 0 • e2Basis0 + w idx 1 • e2Basis1) = w := by
      rw [← e2_decomp, Function.update_eq_self]
    conv_lhs => rw [← hw]
    rw [η.map_update_add, η.map_update_smul, η.map_update_smul]
  have h2 : ∀ w : Fin p → E2,
      (w i0 = e2Basis0 ∨ w i0 = e2Basis1) →
      (w i1 = e2Basis0 ∨ w i1 = e2Basis1) → η w = 0 := fun w a0 a1 => by
    rw [hexp w i2,
      hbas _ (by rwa [Function.update_of_ne h02]) (by rwa [Function.update_of_ne h12])
        (by rw [Function.update_self]; exact Or.inl rfl),
      hbas _ (by rwa [Function.update_of_ne h02]) (by rwa [Function.update_of_ne h12])
        (by rw [Function.update_self]; exact Or.inr rfl),
      smul_zero, smul_zero, add_zero]
  have h1 : ∀ w : Fin p → E2, (w i0 = e2Basis0 ∨ w i0 = e2Basis1) → η w = 0 := fun w a0 => by
    rw [hexp w i1,
      h2 _ (by rwa [Function.update_of_ne h01]) (by rw [Function.update_self]; exact Or.inl rfl),
      h2 _ (by rwa [Function.update_of_ne h01]) (by rw [Function.update_self]; exact Or.inr rfl),
      smul_zero, smul_zero, add_zero]
  rw [hexp v i0,
    h1 _ (by rw [Function.update_self]; exact Or.inl rfl),
    h1 _ (by rw [Function.update_self]; exact Or.inr rfl),
    smul_zero, smul_zero, add_zero]
  rfl

lemma hasFDerivAt_unit_integral {Φ : ℝ × E2 → ℂ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (z₀ : E2) :
    HasFDerivAt (fun z : E2 => ∫ s in (0 : ℝ)..1, Φ (s, z))
      ((∫ s in (0 : ℝ)..1, fderiv ℝ (fun z => Φ (s, z)) z₀ e2Basis0) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) +
        (∫ s in (0 : ℝ)..1, fderiv ℝ (fun z => Φ (s, z)) z₀ e2Basis1) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) z₀ := by
  let F' : E2 → ℝ → E2 →L[ℝ] ℂ :=
    fun z s => (fderiv ℝ Φ (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E2)
  have hF'_eq : ∀ s z, HasFDerivAt (fun w => Φ (s, w)) (F' z s) z := fun s z =>
    (hΦ.differentiable (by simp) (s, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
  have hF'_cont : Continuous (fun p : ℝ × E2 => F' p.2 p.1) :=
    (hΦ.continuous_fderiv (by simp)).clm_comp continuous_const
  let K : Set (ℝ × E2) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ 1
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall z₀ 1)).exists_bound_of_continuousOn
    (s := K) hF'_cont.continuousOn
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hdom : HasFDerivAt (fun z : E2 => ∫ s, Φ (s, z) ∂μ) (∫ s, F' z₀ s ∂μ) z₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun _ =>
        (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ((ContinuousOn.integrableOn_Icc
        (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn).mono_set
        Ioc_subset_Icc_self)
      (hF'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs z hz =>
        hC (s, z) ⟨⟨hs.1.le, hs.2⟩, Metric.ball_subset_closedBall hz⟩)
      (integrable_const C)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ z _ => hF'_eq s z)
  have heq_fn : (fun z : E2 => ∫ s in (0 : ℝ)..1, Φ (s, z)) = fun z => ∫ s, Φ (s, z) ∂μ :=
    funext fun _ => intervalIntegral.integral_of_le zero_le_one
  rw [heq_fn]
  convert hdom using 1
  ext w
  have hint : Integrable (fun s => F' z₀ s) μ :=
    (ContinuousOn.integrableOn_Icc
      (hF'_cont.comp (continuous_id.prodMk continuous_const)).continuousOn).mono_set
      Ioc_subset_Icc_self
  have hev : ∀ v : E2, (∫ s, F' z₀ s ∂μ) v = ∫ s, F' z₀ s v ∂μ := fun v =>
    ((ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hint).symm
  have hF'v : ∀ s z v, fderiv ℝ (fun u => Φ (s, u)) z v = F' z s v := fun s z v => by
    rw [(hF'_eq s z).fderiv]
  conv_rhs => rw [e2_decomp w]
  simp only [map_add, map_smul, hev, intervalIntegral.integral_of_le zero_le_one, hF'v,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.real_smul, smul_eq_mul]
  have hi0 : Integrable (fun s => F' z₀ s e2Basis0) μ :=
    (ContinuousLinearMap.apply ℝ ℂ e2Basis0).integrable_comp hint
  have hi1 : Integrable (fun s => F' z₀ s e2Basis1) μ :=
    (ContinuousLinearMap.apply ℝ ℂ e2Basis1).integrable_comp hint
  change (∫ s, F' z₀ s e2Basis0 ∂μ) * (w 0 : ℂ) + (∫ s, F' z₀ s e2Basis1 ∂μ) * (w 1 : ℂ) =
    ∫ s, (w 0 : ℂ) * F' z₀ s e2Basis0 + (w 1 : ℂ) * F' z₀ s e2Basis1 ∂μ
  rw [integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul]
  ring

lemma contDiff_unit_integral :
    ∀ (k : ℕ) {Φ : ℝ × E2 → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ →
      ContDiff ℝ k (fun z : E2 => ∫ s in (0 : ℝ)..1, Φ (s, z))
  | 0, _, hΦ => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun z =>
      (hasFDerivAt_unit_integral hΦ z).continuousAt)
  | k + 1, Φ, hΦ => by
    rw [show (((k + 1 : ℕ) : WithTop ℕ∞)) = (k : ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hasFDerivAt_unit_integral hΦ z).differentiableAt, by simp, ?_⟩
    let Φ₀ : ℝ × E2 → ℂ := fun p =>
      fderiv ℝ Φ p (ContinuousLinearMap.inr ℝ ℝ E2 e2Basis0)
    let Φ₁ : ℝ × E2 → ℂ := fun p =>
      fderiv ℝ Φ p (ContinuousLinearMap.inr ℝ ℝ E2 e2Basis1)
    have hΦ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ₀ :=
      (hΦ.fderiv_right (by simp)).clm_apply contDiff_const
    have hΦ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ₁ :=
      (hΦ.fderiv_right (by simp)).clm_apply contDiff_const
    have hfd_eq : fderiv ℝ (fun z : E2 => ∫ s in (0 : ℝ)..1, Φ (s, z)) = fun z =>
        (∫ s in (0 : ℝ)..1, Φ₀ (s, z)) •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) +
          (∫ s in (0 : ℝ)..1, Φ₁ (s, z)) •
            (Complex.ofRealCLM.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := funext fun z => by
      rw [(hasFDerivAt_unit_integral hΦ z).fderiv]
      have h0 : ∀ s, fderiv ℝ (fun w => Φ (s, w)) z e2Basis0 = Φ₀ (s, z) := fun s => by
        have hd : HasFDerivAt (fun w => Φ (s, w))
            ((fderiv ℝ Φ (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) z :=
          (hΦ.differentiable (by simp) (s, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
        rw [hd.fderiv]; rfl
      have h1 : ∀ s, fderiv ℝ (fun w => Φ (s, w)) z e2Basis1 = Φ₁ (s, z) := fun s => by
        have hd : HasFDerivAt (fun w => Φ (s, w))
            ((fderiv ℝ Φ (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) z :=
          (hΦ.differentiable (by simp) (s, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
        rw [hd.fderiv]; rfl
      simp_rw [h0, h1]
    rw [hfd_eq]
    exact ((contDiff_unit_integral k hΦ₀).smul contDiff_const).add
      ((contDiff_unit_integral k hΦ₁).smul contDiff_const)

lemma contDiff_top_unit_integral {Φ : ℝ × E2 → ℂ} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : E2 => ∫ s in (0 : ℝ)..1, Φ (s, z)) :=
  contDiff_infty.mpr fun k => contDiff_unit_integral k hΦ

lemma exists_twisted_primitive (lam : ℂ) (hlam : lam ≠ 1) {f : E2 → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hx : ∀ z, f (z + e2Basis0) = lam * f z) (hy : ∀ z, f (z + e2Basis1) = f z) :
    ∃ Q : E2 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q ∧
      (∀ z, Q (z + e2Basis0) = lam * Q z) ∧
      (∀ z, Q (z + e2Basis1) = Q z) ∧
      (∀ z, fderiv ℝ Q z e2Basis0 = f z) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  let Q : E2 → ℂ := fun z =>
    (z 0 : ℂ) * (∫ s in (0 : ℝ)..1, f (mkE2 (s * z 0) (z 1))) +
      (lam - 1)⁻¹ * (∫ s in (0 : ℝ)..1, f (mkE2 s (z 1)))
  have hQ_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × E2 => f (mkE2 (p.1 * p.2 0) (p.2 1))) :=
      hf.comp (contDiff_mkE2 (contDiff_fst.mul ((contDiff_coord 0).comp contDiff_snd))
        ((contDiff_coord 1).comp contDiff_snd))
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × E2 => f (mkE2 p.1 (p.2 1))) :=
      hf.comp (contDiff_mkE2 contDiff_fst ((contDiff_coord 1).comp contDiff_snd))
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_coord 0)).mul
      (contDiff_top_unit_integral h1)).add
      (contDiff_const.mul (contDiff_top_unit_integral h2))
  have hQ_int : ∀ x y : ℝ, Q (mkE2 x y) =
      (∫ t in (0 : ℝ)..x, f (mkE2 t y)) + (lam - 1)⁻¹ * (∫ t in (0 : ℝ)..1, f (mkE2 t y)) := by
    intro x y; dsimp [Q, mkE2_apply_zero, mkE2_apply_one]; congr 1
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hchg := intervalIntegral.integral_comp_mul_right (fun t => f (mkE2 t y)) hx0
        (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, Complex.real_smul, Complex.ofReal_inv] at hchg
      rw [hchg, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx0), one_mul]
  have hf_int : ∀ a b y : ℝ, IntervalIntegrable (fun t => f (mkE2 t y)) volume a b :=
    fun a b y => Continuous.intervalIntegrable
      (hf.continuous.comp (contDiff_mkE2 contDiff_id (contDiff_const (c := y))).continuous) a b
  refine ⟨Q, hQ_sm, ?_, ?_, ?_⟩
  · intro z
    have hz1 : z + e2Basis0 = mkE2 (z 0 + 1) (z 1) := by
      ext i; fin_cases i <;> simp [e2Basis0, mkE2]
    conv_rhs => rw [e2_eq_mkE2 z]
    rw [hz1, hQ_int, hQ_int]
    have hsplit : (∫ t in (0 : ℝ)..(z 0 + 1), f (mkE2 t (z 1))) =
        (∫ t in (0 : ℝ)..1, f (mkE2 t (z 1))) + (∫ t in (1 : ℝ)..(z 0 + 1), f (mkE2 t (z 1))) :=
      (intervalIntegral.integral_add_adjacent_intervals (hf_int 0 1 _) (hf_int 1 _ _)).symm
    have hshift : (∫ t in (1 : ℝ)..(z 0 + 1), f (mkE2 t (z 1))) =
        lam * (∫ u in (0 : ℝ)..(z 0), f (mkE2 u (z 1))) := by
      have hc := intervalIntegral.integral_comp_add_right (fun t => f (mkE2 t (z 1))) 1
        (a := (0 : ℝ)) (b := z 0)
      rw [zero_add] at hc
      rw [← hc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hu1 : mkE2 (u + 1) (z 1) = mkE2 u (z 1) + e2Basis0 := by
        ext i; fin_cases i <;> simp [mkE2, e2Basis0]
      rw [hu1, hx]
    rw [hsplit, hshift]
    set I0 := ∫ t in (0 : ℝ)..(z 0), f (mkE2 t (z 1))
    set I1 := ∫ t in (0 : ℝ)..1, f (mkE2 t (z 1))
    have hcoef : 1 + (lam - 1)⁻¹ = lam * (lam - 1)⁻¹ := by field_simp [hsub]; ring
    calc I1 + lam * I0 + (lam - 1)⁻¹ * I1
        = lam * I0 + (1 + (lam - 1)⁻¹) * I1 := by ring
      _ = lam * (I0 + (lam - 1)⁻¹ * I1) := by rw [hcoef]; ring
  · intro z
    have hz1 : z + e2Basis1 = mkE2 (z 0) (z 1 + 1) := by
      ext i; fin_cases i <;> simp [e2Basis1, mkE2]
    have hfeq : ∀ t : ℝ, f (mkE2 t (z 1 + 1)) = f (mkE2 t (z 1)) := fun t => by
      have ht : mkE2 t (z 1 + 1) = mkE2 t (z 1) + e2Basis1 := by
        ext i; fin_cases i <;> simp [mkE2, e2Basis1]
      rw [ht, hy]
    conv_rhs => rw [e2_eq_mkE2 z]
    rw [hz1, hQ_int, hQ_int]; simp_rw [hfeq]
  · intro z
    have hcurve : HasDerivAt (fun x : ℝ => mkE2 x (z 1)) e2Basis0 (z 0) := by
      have hmk : (fun x : ℝ => mkE2 x (z 1)) = fun x => mkE2 0 (z 1) + x • e2Basis0 := by
        funext x; ext i; fin_cases i <;> simp [mkE2, e2Basis0]
      rw [hmk]; simpa using ((hasDerivAt_id (z 0)).smul_const e2Basis0).const_add (mkE2 0 (z 1))
    have hcomp : HasDerivAt (fun x : ℝ => Q (mkE2 x (z 1))) (fderiv ℝ Q z e2Basis0) (z 0) := by
      have hd : HasFDerivAt Q (fderiv ℝ Q z) (mkE2 (z 0) (z 1)) := by
        simpa [← e2_eq_mkE2 z] using (hQ_sm.differentiable (by simp) z).hasFDerivAt
      exact hd.comp_hasDerivAt (z 0) hcurve
    have hftc : HasDerivAt (fun x : ℝ => Q (mkE2 x (z 1))) (f (mkE2 (z 0) (z 1))) (z 0) := by
      have hfn : (fun x : ℝ => Q (mkE2 x (z 1))) = fun x =>
          (∫ t in (0 : ℝ)..x, f (mkE2 t (z 1))) +
            (lam - 1)⁻¹ * (∫ t in (0 : ℝ)..1, f (mkE2 t (z 1))) :=
        funext fun x => hQ_int x (z 1)
      rw [hfn]
      have hfc : Continuous (fun t : ℝ => f (mkE2 t (z 1))) :=
        hf.continuous.comp (contDiff_mkE2 contDiff_id (contDiff_const (c := z 1))).continuous
      simpa using (intervalIntegral.integral_hasStrictDerivAt_right
        (hfc.intervalIntegrable 0 (z 0)) (hfc.stronglyMeasurableAtFilter volume (𝓝 (z 0)))
        hfc.continuousAt).hasDerivAt.add_const
        ((lam - 1)⁻¹ * ∫ t in (0 : ℝ)..1, f (mkE2 t (z 1)))
    rw [← e2_eq_mkE2 z] at hftc
    exact hcomp.unique hftc

lemma totalDiffRaw_zero (k : ℤ) :
    totalDiffRaw 2 dA4 k (0 : RawTotal 2 E2 Aobj k) = 0 := by
  have hc : ∀ {i : ℕ} {q₁ q₂ : ℤ} (h : q₁ = q₂),
      castForm Aobj h (0 : RawForm 2 E2 i (Aobj q₁)) = 0 := by
    intro _ _ _ h; cases h; rfl
  funext i; rcases i with _ | i
  · dsimp [totalDiffRaw]
    have hv : vertRaw 2 (dA4 (k - 0)) (0 : RawForm 2 E2 0 (Aobj (k - 0))) = 0 := by
      funext _; ext _; simp [vertRaw]
    rw [hv, hc]
  · dsimp [totalDiffRaw]
    have h2 : ∀ q : ℤ, vertRaw 2 (dA4 q) (0 : RawForm 2 E2 (i + 1) (Aobj q)) = 0 :=
      fun _ => by funext _; ext _; simp [vertRaw]
    rw [deRhamRaw_zero_e2, h2, hc, hc, smul_zero, add_zero]

lemma zero_inFiltration (lam : ℂˣ) (p k : ℤ) :
    InFiltration 2 torusDeck act4 (rhoFam lam) p k 0 :=
  ⟨⟨by simp, fun p => ⟨isSmoothForm_zero_e2 p (Aobj (k - (p : ℤ))), fun _ _ _ => by simp⟩⟩,
    fun _ _ => rfl⟩

lemma zero_inSpecSeqZ (lam : ℂˣ) (r : ℕ) (p q : ℤ) :
    InSpecSeqZ 2 torusDeck dA4 act4 (rhoFam lam) r p q 0 :=
  ⟨zero_inFiltration lam p (p + q),
    (totalDiffRaw_zero (p + q)).symm ▸ zero_inFiltration lam (p + r) (p + q + 1)⟩

lemma diffZero_of_totalDiff_zero {lam : ℂˣ} {r : ℕ} {p q : ℤ}
    {α : RawTotal 2 E2 Aobj (p + q)} (hD : totalDiffRaw 2 dA4 (p + q) α = 0) :
    ∃ (u : RawTotal 2 E2 Aobj ((p + (r : ℤ) + 1) + (q - (r : ℤ))))
      (v : RawTotal 2 E2 Aobj ((p + (r : ℤ)) + (q - (r : ℤ) + 1))),
      InSpecSeqZ 2 torusDeck dA4 act4 (rhoFam lam) (r - 1) (p + (r : ℤ) + 1) (q - (r : ℤ)) u ∧
      InSpecSeqB 2 torusDeck dA4 act4 (rhoFam lam) (r - 1) (p + (r : ℤ)) (q - (r : ℤ) + 1) v ∧
      ∃ (hu : (p + (r : ℤ) + 1) + (q - (r : ℤ)) = p + q + 1)
        (hv : (p + (r : ℤ)) + (q - (r : ℤ) + 1) = p + q + 1),
        totalDiffRaw 2 dA4 (p + q) α = castTotal Aobj hu u + castTotal Aobj hv v := by
  have hct : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂), castTotal Aobj h (0 : RawTotal 2 E2 Aobj k₁) = 0 := by
    intro _ _ h; cases h; rfl
  refine ⟨0, 0, zero_inSpecSeqZ lam (r - 1) _ _,
    ⟨zero_inFiltration lam _ _, 0, zero_inFiltration lam _ _,
      by rw [totalDiffRaw_zero, hct]⟩, by omega, by omega, by rw [hD, hct, hct, add_zero]⟩

lemma diffZero_of_fil_succ {lam : ℂˣ} {r : ℕ} (hr : 1 ≤ r) {p q : ℤ}
    {α : RawTotal 2 E2 Aobj (p + q)}
    (hZ : InSpecSeqZ 2 torusDeck dA4 act4 (rhoFam lam) r p q α)
    (hfil : InFiltration 2 torusDeck act4 (rhoFam lam) (p + 1) (p + q) α) :
    ∃ (u : RawTotal 2 E2 Aobj ((p + (r : ℤ) + 1) + (q - (r : ℤ))))
      (v : RawTotal 2 E2 Aobj ((p + (r : ℤ)) + (q - (r : ℤ) + 1))),
      InSpecSeqZ 2 torusDeck dA4 act4 (rhoFam lam) (r - 1) (p + (r : ℤ) + 1) (q - (r : ℤ)) u ∧
      InSpecSeqB 2 torusDeck dA4 act4 (rhoFam lam) (r - 1) (p + (r : ℤ)) (q - (r : ℤ) + 1) v ∧
      ∃ (hu : (p + (r : ℤ) + 1) + (q - (r : ℤ)) = p + q + 1)
        (hv : (p + (r : ℤ)) + (q - (r : ℤ) + 1) = p + q + 1),
        totalDiffRaw 2 dA4 (p + q) α = castTotal Aobj hu u + castTotal Aobj hv v := by
  have hfil_cast : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (p' : ℤ) (γ : RawTotal 2 E2 Aobj k₁),
      InFiltration 2 torusDeck act4 (rhoFam lam) p' k₁ γ →
      InFiltration 2 torusDeck act4 (rhoFam lam) p' k₂ (castTotal Aobj hk γ) := by
    intro _ _ hk _ _; cases hk; exact id
  have hdiff_cast : ∀ {k₁ k₂ : ℤ} (h1 : k₁ = k₂ - 1) (h2 : k₂ = k₁ + 1)
      (γ : RawTotal 2 E2 Aobj k₁),
      castTotal Aobj (sub_add_cancel k₂ 1) (totalDiffRaw 2 dA4 (k₂ - 1) (castTotal Aobj h1 γ)) =
        castTotal Aobj h2.symm (totalDiffRaw 2 dA4 k₁ γ) := by
    have hgen : ∀ {a b c : ℤ} (hab : a = b) (hbc : b + 1 = c) (hac : a + 1 = c)
        (γ : RawTotal 2 E2 Aobj a),
        castTotal Aobj hbc (totalDiffRaw 2 dA4 b (castTotal Aobj hab γ)) =
          castTotal Aobj hac (totalDiffRaw 2 dA4 a γ) := by
      intro a b c hab hbc hac γ; cases hab; cases hbc; rfl
    intro _ _ h1 h2 γ; exact hgen h1 (sub_add_cancel _ 1) h2.symm γ
  have hct_symm : ∀ {k₁ k₂ : ℤ} (h : k₂ = k₁) (γ : RawTotal 2 E2 Aobj k₁),
      castTotal Aobj h (castTotal Aobj h.symm γ) = γ := by
    intro _ _ h _; cases h; rfl
  have hct_zero : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂),
      castTotal Aobj h (0 : RawTotal 2 E2 Aobj k₁) = 0 := by
    intro _ _ h; cases h; rfl
  have hu : (p + (r : ℤ) + 1) + (q - (r : ℤ)) = p + q + 1 := by omega
  have hv : (p + (r : ℤ)) + (q - (r : ℤ) + 1) = p + q + 1 := by omega
  have hβk : p + q = (p + (r : ℤ)) + (q - (r : ℤ) + 1) - 1 := by omega
  have hβp : (p + (r : ℤ)) - ((r - 1 : ℕ) : ℤ) = p + 1 := by omega
  refine ⟨0, castTotal Aobj hv.symm (totalDiffRaw 2 dA4 (p + q) α),
    zero_inSpecSeqZ lam (r - 1) _ _,
    ⟨hfil_cast hv.symm _ _ hZ.2, castTotal Aobj hβk α,
      hβp ▸ hfil_cast hβk _ _ hfil, hdiff_cast hβk hv α⟩,
    hu, hv, by rw [hct_zero, zero_add, hct_symm]⟩

lemma specSeqDiffZero_201 (lam : ℂˣ) (hlam : lam ≠ 1) :
    SpecSeqDiffZero 2 torusDeck dA4 act4 (rhoFam lam) 2 0 1 := by
  rw [specSeqDiffZero_iff_simple]
  intro α hZ
  have hlamC : (lam : ℂ) ≠ 1 := fun h => hlam (Units.ext h)
  let α₀ : E2 → E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ) := α 0
  let α₁ : E2 → E2 [⋀^Fin 1]→L[ℝ] (Fin 2 → ℂ) := α 1
  have hα₀_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α₀ := (isSmoothForm_e2_iff _).mp (hZ.1.1.2 0).1
  have hα₁_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α₁ := (isSmoothForm_e2_iff _).mp (hZ.1.1.2 1).1
  let ω : E2 → E2 [⋀^Fin 2]→L[ℝ] (Fin 2 → ℂ) := totalDiffRaw 2 dA4 1 α 2
  have hω_eq : ω = extDeriv α₁ := by
    funext z; apply ContinuousAlternatingMap.ext; intro w
    exact totalDiffRaw_one_two α z w
  have hω_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω := (isSmoothForm_e2_iff _).mp (hZ.2.1.2 2).1
  have hω_equiv : (∀ z w, ω (z + e2Basis0) w = block0Act (mat1 lam) (ω z w)) ∧
      (∀ z w, ω (z + e2Basis1) w = block0Act mat2 (ω z w)) := by
    have he := (hZ.2.1.2 2).2
    change IsEquivariantForm 2 torusDeck ((act4 0).comp (rhoFam lam)) ω at he
    rw [isEquivariantForm_e2_iff] at he; exact he
  let M : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
    (LinearMap.toContinuousLinearMap dA01).restrictScalars ℝ
  have hD1 : extDeriv α₀ = fun y => M.compContinuousAlternatingMap (α₁ y) := by
    funext z; apply ContinuousAlternatingMap.ext; intro w
    have hz1 : (totalDiffRaw 2 dA4 1 α 1 z w : Fin 2 → ℂ) = 0 := by
      have h0 : totalDiffRaw 2 dA4 1 α 1 = 0 := hZ.2.2 1 (by omega)
      rw [h0]; rfl
    rw [totalDiffRaw_one_one] at hz1
    exact sub_eq_zero.mp hz1
  have hω_snd : ∀ (z : E2) (w : Fin 2 → E2), ω z w 1 = 0 := fun z w => by
    have hdd : extDeriv (extDeriv α₀) z w 0 = 0 := by
      rw [extDeriv_extDeriv hα₀_sm (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)]; rfl
    rw [hD1] at hdd
    let pr0 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    let pr1 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
    let Mc : (E2 [⋀^Fin 1]→L[ℝ] (Fin 2 → ℂ)) →L[ℝ] (E2 [⋀^Fin 1]→L[ℝ] (Fin 2 → ℂ)) :=
      LinearMap.mkContinuous
        { toFun := M.compContinuousAlternatingMap
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp }
        ‖M‖ (fun η => by
          refine ContinuousAlternatingMap.opNorm_le_bound _
            (mul_nonneg (norm_nonneg M) (norm_nonneg η)) (fun u => ?_)
          calc ‖M (η u)‖ ≤ ‖M‖ * ‖η u‖ := M.le_opNorm _
            _ ≤ ‖M‖ * (‖η‖ * ∏ j, ‖u j‖) :=
                mul_le_mul_of_nonneg_left (η.le_opNorm u) (norm_nonneg M)
            _ = ‖M‖ * ‖η‖ * ∏ j, ‖u j‖ := by ring)
    have hev_diff : ∀ u : E2, DifferentiableAt ℝ (fun y => α₁ y ![u]) z := fun u => by
      let ev : (E2 [⋀^Fin 1]→L[ℝ] (Fin 2 → ℂ)) →L[ℝ] (Fin 2 → ℂ) :=
        LinearMap.mkContinuous
          { toFun := fun η => η ![u], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          ‖u‖ (fun η => by rw [mul_comm]; simpa [Fin.prod_univ_one] using η.le_opNorm ![u])
      exact (ev.contDiff.comp hα₁_sm).differentiable (by simp) z
    have hcomp : ∀ u v : E2,
        (fderiv ℝ (fun y => M (α₁ y ![u])) z v) 0 =
          pr1 (fderiv ℝ (fun y => α₁ y ![u]) z v) := fun u v => by
      have hMd : fderiv ℝ (fun y => M (α₁ y ![u])) z =
          M.comp (fderiv ℝ (fun y => α₁ y ![u]) z) :=
        (M.hasFDerivAt.comp z (hev_diff u).hasFDerivAt).fderiv
      exact congrFun (congrArg (fun L => L v) hMd) 0
    have hMc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => M.compContinuousAlternatingMap (α₁ y)) := Mc.contDiff.comp hα₁_sm
    rw [extDeriv_one_apply hMc] at hdd
    have hdd' : pr1 (fderiv ℝ (fun y => α₁ y ![w 1]) z (w 0)) -
        pr1 (fderiv ℝ (fun y => α₁ y ![w 0]) z (w 1)) = 0 := by
      simpa [← hcomp] using hdd
    rw [hω_eq, extDeriv_one_apply hα₁_sm]
    exact hdd'
  let f : E2 → ℂ := fun z => ω z ![e2Basis0, e2Basis1] 0
  have hf_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    let ev2 : (E2 [⋀^Fin 2]→L[ℝ] (Fin 2 → ℂ)) →L[ℝ] (Fin 2 → ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun η => η ![e2Basis0, e2Basis1]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (‖e2Basis0‖ * ‖e2Basis1‖)
        (fun η => by
          rw [mul_comm]; simpa [Fin.prod_univ_two] using η.le_opNorm ![e2Basis0, e2Basis1])
    exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).contDiff.comp ev2.contDiff).comp hω_sm
  have hfx : ∀ z, f (z + e2Basis0) = (lam : ℂ) * f z := fun z => by
    simpa [f, act4_zero, block0Act, mat1, mkG4Elem, mkG4Mat, hω_snd z ![e2Basis0, e2Basis1]] using
      congrFun (hω_equiv.1 z ![e2Basis0, e2Basis1]) 0
  have hfy : ∀ z, f (z + e2Basis1) = f z := fun z => by
    simpa [f, act4_zero, block0Act, mat2, mkG4Elem, mkG4Mat] using
      congrFun (hω_equiv.2 z ![e2Basis0, e2Basis1]) 0
  rcases exists_twisted_primitive (lam : ℂ) hlamC hf_sm hfx hfy with
    ⟨Q, hQ_sm, hQx, hQy, hQd⟩
  let β : RawTotal 2 E2 Aobj 1
    | 0 => 0
    | 1 => fun z => dyAlt (![Q z, 0] : Aobj (1 - 1))
    | _ + 2 => 0
  have hβ_fil : InFiltration 2 torusDeck act4 (rhoFam lam) 1 1 β := by
    refine ⟨⟨(({1} : Finset ℕ).finite_toSet).subset (fun p hp => ?_), fun p => ?_⟩,
      fun i hi => by rcases i with _ | _ <;> [rfl; omega]⟩
    · rcases p with _ | _ | p <;> simp [β] at hp ⊢
    · rcases p with _ | _ | p
      · exact ⟨isSmoothForm_zero_e2 _ _, fun _ _ _ => by simp [β]⟩
      · refine ⟨(isSmoothForm_e2_iff _).mpr
            ((dyAlt (V := Fin 2 → ℂ)).contDiff.comp (contDiff_vec2 hQ_sm contDiff_const)), ?_⟩
        change IsEquivariantForm 2 torusDeck ((act4 0).comp (rhoFam lam)) (β 1)
        rw [isEquivariantForm_e2_iff]
        refine ⟨fun z v => ?_, fun z v => ?_⟩
        · change ((v 0 1 : ℝ) • (![Q (z + e2Basis0), 0] : Fin 2 → ℂ)) =
            block0Act (mat1 lam) ((v 0 1 : ℝ) • ![Q z, 0])
          ext i; fin_cases i <;>
            simp [hQx, block0Act, mat1, mkG4Elem, mkG4Mat, Complex.real_smul]; ring
        · change ((v 0 1 : ℝ) • (![Q (z + e2Basis1), 0] : Fin 2 → ℂ)) =
            block0Act mat2 ((v 0 1 : ℝ) • ![Q z, 0])
          ext i; fin_cases i <;>
            simp [hQy, block0Act, mat2, mkG4Elem, mkG4Mat, Complex.real_smul]
      · exact ⟨isSmoothForm_zero_e2 _ _, fun _ _ _ => by simp [β]⟩
  have hDβ : totalDiffRaw 2 dA4 1 β = totalDiffRaw 2 dA4 1 α := by
    funext p; rcases p with _ | _ | _ | p
    · have hz0 : totalDiffRaw 2 dA4 1 α 0 = 0 := hZ.2.2 0 (by omega)
      rw [hz0]
      have hs : Subsingleton (Aobj (1 + 1 - (0 : ℤ))) := subsingleton_aobj (by omega) (by omega)
      funext z; apply ContinuousAlternatingMap.ext; intro w
      exact @Subsingleton.elim (Aobj _) hs _ _
    · have hz1 : totalDiffRaw 2 dA4 1 α 1 = 0 := hZ.2.2 1 (by omega)
      rw [hz1]
      funext z; apply ContinuousAlternatingMap.ext; intro w
      let w' : Fin 1 → E2 := w
      change (totalDiffRaw 2 dA4 1 β 1 z w' : Fin 2 → ℂ) = 0
      rw [totalDiffRaw_one_one]
      have hd0 : extDeriv (fun _ : E2 => (0 : E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ))) z w' = 0 := by
        rw [extDeriv_apply (differentiableAt_const _)]; simp
      change extDeriv (fun _ : E2 => (0 : E2 [⋀^Fin 0]→L[ℝ] (Fin 2 → ℂ))) z w' -
        dA01 (dyAlt (![Q z, 0] : Fin 2 → ℂ) w') = 0
      rw [hd0, zero_sub]; ext i; fin_cases i <;> simp [dA01, dyAlt_apply]
    · funext z; apply ContinuousAlternatingMap.ext; intro w
      let w' : Fin 2 → E2 := w
      change (totalDiffRaw 2 dA4 1 β 2 z w' : Fin 2 → ℂ) = ω z w'
      rw [totalDiffRaw_one_two]
      change extDeriv (fun y : E2 => dyAlt (![Q y, 0] : Fin 2 → ℂ)) z w' = ω z w'
      rw [extDeriv_dyAlt (contDiff_vec2 hQ_sm contDiff_const), alternating_two_e2 (ω z) w']
      have hfdQ : ∀ u : E2, fderiv ℝ (fun y : E2 => (![Q y, 0] : Fin 2 → ℂ)) z u =
          ![fderiv ℝ Q z u, 0] :=
        fderiv_vec2_const 0 (hQ_sm.differentiable (by simp) z)
      have hlin : ∀ u : E2, fderiv ℝ Q z u =
          (u 0 : ℂ) * f z + (u 1 : ℂ) * fderiv ℝ Q z e2Basis1 := fun u => by
        conv_lhs => rw [e2_decomp u]
        rw [map_add, map_smul, map_smul, hQd z]; simp [Complex.real_smul]
      rw [hfdQ, hfdQ]
      ext i; fin_cases i
      · simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, hlin (w' 0), hlin (w' 1)]
        change _ = ((w' 0 0 * w' 1 1 - w' 1 0 * w' 0 1 : ℝ) : ℂ) * f z
        push_cast; ring
      · simp [hω_snd z ![e2Basis0, e2Basis1]]
    · exact funext fun z =>
        (alternating_ge_three_e2 (by omega) _).trans (alternating_ge_three_e2 (by omega) _).symm
  exact ⟨0, totalDiffRaw 2 dA4 1 α, zero_inSpecSeqZ lam 1 3 (-1),
    ⟨hZ.2, β, hβ_fil, hDβ⟩, (zero_add (totalDiffRaw 2 dA4 1 α)).symm⟩

lemma rhoFam_mem_of_ne_one (lam : ℂˣ) (hlam : lam ≠ 1) :
    rhoFam lam ∈ degenerationLocus 2 torusDeck dA4 act4 := by
  intro r hr p q α hZ
  by_cases hp : p < 0
  · exact diffZero_of_fil_succ (by omega) hZ ⟨hZ.1.1, fun _ hi => by omega⟩
  · by_cases hpr : 3 ≤ p + (r : ℤ)
    · refine diffZero_of_totalDiff_zero (funext fun i => ?_)
      by_cases hi : (i : ℤ) < p + (r : ℤ)
      · exact hZ.2.2 i hi
      · exact funext fun _ => alternating_ge_three_e2 (by omega) _
    · have hp0 : p = 0 := by omega
      have hr2 : r = 2 := by omega
      subst hp0; subst hr2
      by_cases hq1 : q = 1
      · subst hq1; exact specSeqDiffZero_201 lam hlam α hZ
      · by_cases hq2 : q = 2
        · subst hq2
          refine diffZero_of_fil_succ (by omega) hZ ⟨hZ.1.1, fun i hi => ?_⟩
          have hi0 : i = 0 := by omega
          subst hi0
          have hs : Subsingleton (Aobj (0 + 2 - (0 : ℤ))) :=
            subsingleton_aobj (by omega) (by omega)
          funext z; apply ContinuousAlternatingMap.ext; intro w
          exact @Subsingleton.elim (Aobj _) hs _ _
        · refine diffZero_of_totalDiff_zero (funext fun i => ?_)
          rcases i with _ | _ | _ | i
          · exact hZ.2.2 0 (by omega)
          · exact hZ.2.2 1 (by omega)
          · have hs : Subsingleton (Aobj (0 + q + 1 - ((2 : ℕ) : ℤ))) :=
              subsingleton_aobj (by omega) (by omega)
            funext z; apply ContinuousAlternatingMap.ext; intro w
            exact @Subsingleton.elim (Aobj _) hs _ _
          · exact funext fun _ => alternating_ge_three_e2 (by omega) _

end MO198898Disproof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198898.main) := by
  intro hmain
  exact MO198898Disproof.not_isZariskiClosed_of_curve
    MO198898Disproof.rhoFam_mem_of_ne_one
    MO198898Disproof.rhoFam_one_not_mem
    (hmain 2 MO198898Disproof.T2 (0, 0) MO198898Disproof.E2 MO198898Disproof.torusProj 0
      MO198898Disproof.torusDeck MO198898Disproof.torus_universal_cover
      4 MO198898Disproof.G4 MO198898Disproof.isLinearAlgebraicGroup_G4
      MO198898Disproof.Aobj MO198898Disproof.aobj_finiteLength
      MO198898Disproof.dA4 MO198898Disproof.dA4_sq
      MO198898Disproof.act4 MO198898Disproof.act4_algebraic MO198898Disproof.act4_comm)
