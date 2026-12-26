import OMAStatements.S_mo_464786
import Mathlib

open OMA.S_mo_464786

namespace OMA.P_mo_464786
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

universe u v
noncomputable section

section Basic
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]

abbrev Met (H : Type u) (M : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, H) ∞ H (fun x : M => TangentSpace 𝓘(ℝ, H) x)

def nrm (g : Met H M) (x : M) (v : TangentSpace 𝓘(ℝ, H) x) : ℝ := √(g.inner x v v)

lemma nrm_nonneg (g : Met H M) (x : M) (v : TangentSpace 𝓘(ℝ, H) x) : 0 ≤ nrm g x v :=
  Real.sqrt_nonneg _

def spd (g : Met H M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  nrm g (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, H) γ t (1 : ℝ))

lemma spd_nonneg (g : Met H M) (γ : ℝ → M) (t : ℝ) : 0 ≤ spd g γ t := nrm_nonneg _ _ _

def len (g : Met H M) (γ : ℝ → M) (a b : ℝ) : ℝ := ∫ t in a..b, spd g γ t

def ed (g : Met H M) (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  riemannianEDist 𝓘(ℝ, H) x y

def d (g : Met H M) (x y : M) : ℝ := (ed g x y).toReal

abbrev C1 (γ : ℝ → M) : Prop := ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ

lemma vel_cont {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) :
    Continuous (fun t : ℝ => (⟨γ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, H) γ t (1 : ℝ)⟩ :
      TangentBundle 𝓘(ℝ, H) M)) := by
  have h1 := hγ.continuous_tangentMap le_rfl
  have h2 : Continuous (fun t : ℝ => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm (t, (1 : ℝ))) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact h1.comp h2

lemma spd_cont (g : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) :
    Continuous (spd g γ) := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle H (fun x : M => TangentSpace 𝓘(ℝ, H) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have := Continuous.inner_bundle (F := H) (E := fun x : M => TangentSpace 𝓘(ℝ, H) x)
    (vel_cont hγ) (vel_cont hγ)
  exact this.sqrt

lemma enorm_eq (g : Met H M) (x : M) (v : TangentSpace 𝓘(ℝ, H) x) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
    ‖v‖ₑ = ENNReal.ofReal (nrm g x v) := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  rw [← ofReal_norm_eq_enorm, norm_eq_sqrt_real_inner]
  rfl

lemma len_eq (g : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) {a b : ℝ}
    (hab : a ≤ b) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
    pathELength 𝓘(ℝ, H) γ a b = ENNReal.ofReal (len g γ a b) := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  rw [pathELength_eq_lintegral_mfderiv_Icc, len, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal ((spd_cont g hγ).continuousOn.integrableOn_Icc)
      (Eventually.of_forall fun t => spd_nonneg g γ t)]
  exact lintegral_congr fun t => enorm_eq g _ _

lemma len_nonneg (g : Met H M) (γ : ℝ → M) {a b : ℝ} (hab : a ≤ b) : 0 ≤ len g γ a b :=
  intervalIntegral.integral_nonneg hab fun t _ => spd_nonneg g γ t

lemma ed_le_len (g : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) {a b : ℝ}
    (hab : a ≤ b) : ed g (γ a) (γ b) ≤ ENNReal.ofReal (len g γ a b) := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  rw [← len_eq g hγ hab]
  exact riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl hab

lemma d_le_len (g : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) {a b : ℝ}
    (hab : a ≤ b) : d g (γ a) (γ b) ≤ len g γ a b :=
  ENNReal.toReal_le_of_le_ofReal (len_nonneg g γ hab) (ed_le_len g hγ hab)

lemma len_add (g : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) (a b c : ℝ) :
    len g γ a b + len g γ b c = len g γ a c :=
  intervalIntegral.integral_add_adjacent_intervals ((spd_cont g hγ).intervalIntegrable _ _)
    ((spd_cont g hγ).intervalIntegrable _ _)

lemma len_sub_le (g : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) {a b s t : ℝ}
    (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) : len g γ s t ≤ len g γ a b := by
  have e1 := len_add g hγ a s b
  have e2 := len_add g hγ s t b
  have := len_nonneg g γ h1
  have := len_nonneg g γ h3
  linarith

/-- comparison of lengths along a path -/
lemma len_le_mul (g g' : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) {a b c : ℝ}
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, ∀ v, nrm g' (γ t) v ≤ c * nrm g (γ t) v) :
    len g' γ a b ≤ c * len g γ a b := by
  unfold len
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab ((spd_cont g' hγ).intervalIntegrable _ _)
    ((continuous_const.mul (spd_cont g hγ)).intervalIntegrable _ _) fun t ht => h t ht _

lemma exists_path_of_ed (g : Met H M) {x y : M} {r : ℝ} (h : ed g x y < ENNReal.ofReal r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ ∧ len g γ 0 1 < r := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hs, hl, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓘(ℝ, H)) h (zero_lt_one (α := ℝ))
  refine ⟨γ, h0, h1, hs, ?_⟩
  rw [len_eq g hs zero_le_one] at hl
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (len_nonneg g γ zero_le_one)).1 hl

variable [T3Space M] [ConnectedSpace M]

lemma ed_nhds (g : Met H M) (x : M) {c : ℝ≥0∞} (hc : 0 < c) : ∀ᶠ y in 𝓝 x, ed g x y < c := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle H (fun x : M => TangentSpace 𝓘(ℝ, H) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact eventually_riemannianEDist_lt 𝓘(ℝ, H) x hc

lemma ed_comm (g : Met H M) (x y : M) : ed g x y = ed g y x := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  exact riemannianEDist_comm

lemma ed_self (g : Met H M) (x : M) : ed g x x = 0 := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  exact riemannianEDist_self

lemma ed_tri (g : Met H M) (x y z : M) : ed g x z ≤ ed g x y + ed g y z := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  exact riemannianEDist_triangle

lemma ed_ne_top (g : Met H M) (x y : M) : ed g x y ≠ ⊤ := by
  have hc : IsClopen {y | ed g x y < ⊤} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [ed_nhds g z ENNReal.zero_lt_top] with w hw hw'
      apply hz
      have := ed_tri g x w z
      rw [ed_comm g w z] at this
      exact this.trans_lt (ENNReal.add_lt_top.2 ⟨hw', hw⟩)
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [ed_nhds g z ENNReal.zero_lt_top] with w hw
      exact (ed_tri g x z w).trans_lt (ENNReal.add_lt_top.2 ⟨hz, hw⟩)
  have := hc.eq_univ ⟨x, by simp [ed_self]⟩
  have h : y ∈ {y | ed g x y < ⊤} := this ▸ mem_univ y
  exact h.ne

lemma ed_eq (g : Met H M) (x y : M) : ed g x y = ENNReal.ofReal (d g x y) :=
  (ENNReal.ofReal_toReal (ed_ne_top g x y)).symm

lemma d_nonneg (g : Met H M) (x y : M) : 0 ≤ d g x y := ENNReal.toReal_nonneg
lemma d_self (g : Met H M) (x : M) : d g x x = 0 := by simp [d, ed_self]
lemma d_comm (g : Met H M) (x y : M) : d g x y = d g y x := by simp [d, ed_comm g x y]
lemma d_tri (g : Met H M) (x y z : M) : d g x z ≤ d g x y + d g y z := by
  unfold d
  rw [← ENNReal.toReal_add (ed_ne_top _ _ _) (ed_ne_top _ _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ed_ne_top _ _ _, ed_ne_top _ _ _⟩) (ed_tri _ _ _ _)

lemma exists_path (g : Met H M) {x y : M} {r : ℝ} (h : d g x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ ∧ len g γ 0 1 < r := by
  apply exists_path_of_ed
  rw [ed_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (d_nonneg _ _ _)).2 h

lemma d_nhds (g : Met H M) (x : M) {r : ℝ} (hr : 0 < r) : ∀ᶠ y in 𝓝 x, d g x y < r := by
  filter_upwards [ed_nhds g x (ENNReal.ofReal_pos.2 hr)] with y hy
  rw [ed_eq] at hy
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (d_nonneg _ _ _)).1 hy

lemma nhds_d (g : Met H M) {x : M} {s : Set M} (hs : s ∈ 𝓝 x) : ∃ r > 0, ∀ y, d g x y < r → y ∈ s := by
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle H (fun x : M => TangentSpace 𝓘(ℝ, H) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨c, hc, h⟩ := setOfPred_riemannianEDist_lt_subset_nhds 𝓘(ℝ, H) hs
  refine ⟨c, hc, fun y hy => h ?_⟩
  change ed g x y < c
  rw [ed_eq, ENNReal.ofReal_lt_iff_lt_toReal (d_nonneg _ _ _) ENNReal.coe_ne_top]
  exact hy

lemma d_abs (g : Met H M) (a x y : M) : |d g a x - d g a y| ≤ d g x y := by
  rw [abs_le]
  have h1 := d_tri g a x y
  have h2 := d_tri g a y x
  rw [d_comm g y x] at h2
  constructor <;> linarith

lemma lip_cont (g : Met H M) {f : M → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ x y, |f x - f y| ≤ C * d g x y) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [d_nhds g x (div_pos hε hC)] with y hy
  rw [Real.dist_eq]
  calc |f y - f x| ≤ C * d g y x := h y x
    _ < C * (ε / C) := by rw [d_comm]; gcongr
    _ = ε := by field_simp

lemma d_cont (g : Met H M) (a : M) : Continuous (fun x => d g a x) :=
  lip_cont g zero_lt_one fun x y => by simpa using d_abs g a x y

lemma isOpen_ball (g : Met H M) (a : M) (r : ℝ) : IsOpen {x | d g a x < r} :=
  isOpen_lt (d_cont g a) continuous_const

lemma d_le_of_path (g : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : d g (γ 0) (γ t) ≤ len g γ 0 1 :=
  (d_le_len g hγ ht.1).trans (len_sub_le g hγ le_rfl ht.1 ht.2)

lemma len_cont (g : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) :
    Continuous (fun t => len g γ 0 t) :=
  intervalIntegral.continuous_primitive (fun a b => (spd_cont g hγ).intervalIntegrable a b) 0

/-- comparison on a ball -/
lemma ball_compare (g g' : Met H M) (a : M) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : ∀ x, d g a x < r → ∀ v, c * nrm g x v ≤ nrm g' x v) {y : M} (hy : d g' a y < c * r) :
    d g a y < r ∧ c * d g a y ≤ d g' a y := by
  have key : ∀ γ : ℝ → M, γ 0 = a → γ 1 = y → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ →
      len g' γ 0 1 < c * r → len g γ 0 1 < r ∧ c * len g γ 0 1 ≤ len g' γ 0 1 := by
    intro γ h0 h1 hγ hl
    have gen : ∀ t ∈ Icc (0 : ℝ) 1, len g γ 0 t < r → c * len g γ 0 t ≤ len g' γ 0 1 := by
      intro t ht hlt
      have := len_le_mul g' g hγ (c := c⁻¹) ht.1 (fun s hs v => by
        have h2 : d g a (γ s) < r := by
          rw [← h0]
          exact ((d_le_len g hγ hs.1).trans (len_sub_le g hγ le_rfl hs.1 hs.2)).trans_lt hlt
        have := h _ h2 v
        rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith)
      rw [inv_mul_eq_div, le_div_iff₀ hc] at this
      have h3 := len_sub_le g' hγ (le_refl (0 : ℝ)) ht.1 ht.2
      linarith
    have hr1 : len g γ 0 1 < r := by
      by_contra hcon
      push Not at hcon
      obtain ⟨r', h1', h2'⟩ : ∃ r', len g' γ 0 1 / c < r' ∧ r' < r :=
        exists_between (by rw [div_lt_iff₀ hc]; linarith)
      have h0' : 0 ≤ len g' γ 0 1 / c := div_nonneg (len_nonneg _ _ zero_le_one) hc.le
      have : r' ∈ (fun t => len g γ 0 t) '' Icc (0 : ℝ) 1 := by
        apply intermediate_value_Icc zero_le_one (len_cont g hγ).continuousOn
        refine ⟨?_, by linarith⟩
        simp only [len, intervalIntegral.integral_same]; linarith
      obtain ⟨t, ht, rfl⟩ := this
      have := gen t ht h2'
      rw [div_lt_iff₀ hc] at h1'
      simp only at h1'
      linarith
    exact ⟨hr1, gen 1 ⟨zero_le_one, le_rfl⟩ hr1⟩
  have bd : ∀ R, d g' a y < R → R ≤ c * r → d g a y < r ∧ c * d g a y ≤ R := by
    intro R h1 h2
    obtain ⟨γ, e0, e1, hγ, hl⟩ := exists_path g' h1
    have := key γ e0 e1 hγ (hl.trans_le h2)
    have h3 := d_le_len g hγ (zero_le_one (α := ℝ))
    rw [e0, e1] at h3
    exact ⟨h3.trans_lt this.1, (mul_le_mul_of_nonneg_left h3 hc.le).trans (this.2.trans hl.le)⟩
  refine ⟨(bd _ hy le_rfl).1, le_of_forall_gt_imp_ge_of_dense fun R hR => ?_⟩
  rcases le_total R (c * r) with h | h
  · exact (bd R hR h).2
  · exact (bd _ hy le_rfl).2.trans h

/-- upper comparison: a path in a region where g' ≤ C g -/
lemma d_le_path (g g' : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) {a b c L : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c) (h : ∀ t ∈ Icc a b, ∀ v, nrm g' (γ t) v ≤ c * nrm g (γ t) v)
    (hL : len g γ a b ≤ L) : d g' (γ a) (γ b) ≤ c * L :=
  (d_le_len g' hγ hab).trans ((len_le_mul g g' hγ hab h).trans (mul_le_mul_of_nonneg_left hL hc))

def Cpl (g : Met H M) : Prop :=
  ∀ u : ℕ → M, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d g (u m) (u n) < ε) → ∃ x, Tendsto u atTop (𝓝 x)

/-- the bridge to the statement -/
lemma finish (g : Met H M) (h1 : Cpl g) (R : ℝ) (h2 : ∀ x y, d g x y ≤ R) :
    AdmitsCompleteBoundedMetric H M := by
  refine ⟨g, ?_⟩
  letI : RiemannianBundle (fun x : M => TangentSpace (hilbertModel H) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle H (fun x : M => TangentSpace (hilbertModel H) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (hilbertModel H) M
  have he : ∀ x y : M, edist x y = ed g x y := fun x y => rfl
  refine ⟨?_, ENNReal.ofReal R, ENNReal.ofReal_lt_top, fun x y => ?_⟩
  · apply EMetric.complete_of_cauchySeq_tendsto
    intro u hu
    apply h1 u
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [he, ed_eq] at this
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (d_nonneg _ _ _)).1 this
  · rw [he, ed_eq]
    exact ENNReal.ofReal_le_ofReal (h2 x y)

end Basic
end
end OMA.P_mo_464786

namespace OMA.P_mo_464786
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

universe u v
noncomputable section
section Pou
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M] [T3Space M]

/-- a smooth bump at x inside U -/
lemma exists_bump (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝 x, f y = 1) ∧ tsupport f ⊆ U := by
  classical
  obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hU (extChartAt_source_mem_nhds (I := 𝓘(ℝ, H)) x))
  set φ := extChartAt 𝓘(ℝ, H) x with hφ
  have h1 : φ.target ∩ φ.symm ⁻¹' N ∈ 𝓝 (φ x) := by
    apply inter_mem (extChartAt_target_mem_nhds x)
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    rw [extChartAt_to_inv]; exact hN
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h1
  let b : ContDiffBump (φ x) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let f : M → ℝ := fun y => if y ∈ φ.source then b (φ y) else 0
  have hsup : ∀ y, f y ≠ 0 → y ∈ N ∩ φ ⁻¹' Metric.closedBall (φ x) (r / 2) := by
    intro y hy
    by_cases hys : y ∈ φ.source
    · have hb : b (φ y) ≠ 0 := by simpa [f, hys] using hy
      have hm : φ y ∈ Metric.ball (φ x) (r / 2) := by
        have : φ y ∈ Function.support b := hb
        rwa [b.support_eq] at this
      have h2 := hrs (Metric.ball_subset_ball (by linarith) hm)
      have h3 : φ.symm (φ y) ∈ N := h2.2
      rw [φ.left_inv hys] at h3
      exact ⟨h3, Metric.ball_subset_closedBall hm⟩
    · simp [f, hys] at hy
  have hcl : IsClosed (N ∩ φ ⁻¹' Metric.closedBall (φ x) (r / 2)) := by
    apply ContinuousOn.preimage_isClosed_of_isClosed _ hNc Metric.isClosed_closedBall
    exact (continuousOn_extChartAt x).mono fun y hy => (hNU hy).2
  have hts : tsupport f ⊆ N := (closure_minimal hsup hcl).trans inter_subset_left
  refine ⟨f, ?_, ?_, ?_, hts.trans fun y hy => (hNU hy).1⟩
  · intro y
    by_cases hy : y ∈ φ.source
    · have h4 : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (fun y => b (φ y)) y := by
        have h5 : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ φ y :=
          contMDiffAt_extChartAt' (by simpa [hφ, extChartAt_source] using hy)
        have h6 : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ b (φ y) := b.contDiffAt.contMDiffAt
        exact h6.comp y h5
      apply h4.congr_of_eventuallyEq
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, H)) x).mem_nhds hy] with z hz
      have hz' : z ∈ φ.source := hz
      simp [f, hz']
    · have h7 : y ∉ tsupport f := fun h => hy (hNU (hts h)).2
      have : f =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h7
      exact contMDiffAt_const.congr_of_eventuallyEq this
  · intro y
    by_cases hy : y ∈ φ.source
    · simp only [f, hy, if_true]; exact ⟨b.nonneg, b.le_one⟩
    · simp [f, hy]
  · have h8 : ∀ᶠ y in 𝓝 x, φ y ∈ Metric.closedBall (φ x) (r / 4) :=
      (continuousAt_extChartAt x).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (by positivity))
    filter_upwards [h8, extChartAt_source_mem_nhds (I := 𝓘(ℝ, H)) x] with y hy hys
    have hys' : y ∈ φ.source := hys
    simp only [f, hys', if_true]
    exact b.one_of_mem_closedBall hy

variable [SecondCountableTopology M] [Nonempty M]

lemma exists_pou (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (ρ : SmoothPartitionOfUnity ℕ 𝓘(ℝ, H) M univ) (c : ℕ → M), ∀ i, tsupport (ρ i) ⊆ U (c i) := by
  classical
  choose f f1 f2 f3 f4 using fun x => exists_bump (H := H) x (hU x)
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => interior_mem_nhds.2 (f3 x))
  have hsne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · subst h; simp at hs; exact absurd hs.symm (by simp)
    · exact h
  obtain ⟨c, hc⟩ := hsc.exists_eq_range hsne
  let F : ℕ → M → ℝ := fun n => f (c n)
  let P : ℕ → M → ℝ := fun n y => ∏ i ∈ Finset.range n, (1 - F i y)
  let G : ℕ → M → ℝ := fun n y => F n y * P n y
  have hF : ∀ n, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (F n) := fun n => f1 _
  have hF01 : ∀ n y, F n y ∈ Icc (0 : ℝ) 1 := fun n y => f2 _ y
  have hP : ∀ n, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (P n) := fun n =>
    contMDiff_finsetProd fun i _ => contMDiff_const.sub (hF i)
  have hG : ∀ n, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (G n) := fun n => (hF n).mul (hP n)
  have hP0 : ∀ n y, 0 ≤ P n y := fun n y =>
    Finset.prod_nonneg fun i _ => by linarith [(hF01 i y).2]
  have hG0 : ∀ n y, 0 ≤ G n y := fun n y => mul_nonneg (hF01 n y).1 (hP0 n y)
  have hcov : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, F n y = 1 := by
    intro x
    have hx := mem_univ x
    rw [← hs] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨z, hz, hxz⟩ := hx
    rw [hc] at hz
    obtain ⟨n, rfl⟩ := hz
    exact ⟨n, mem_interior_iff_mem_nhds.1 hxz⟩
  have hsumf : ∀ n y, ∑ i ∈ Finset.range n, G i y = 1 - P n y := by
    intro n y
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [G, P, Finset.prod_range_succ]; ring
  have hzero : ∀ n y, F n y = 1 → ∀ m, n < m → P m y = 0 := by
    intro n y h m hm
    exact Finset.prod_eq_zero (Finset.mem_range.2 hm) (by simp [h])
  have hlf : LocallyFinite fun i => Function.support (G i) := by
    intro x
    obtain ⟨n, hn⟩ := hcov x
    refine ⟨_, hn, (finite_Iic n).subset ?_⟩
    rintro m ⟨y, hy1, hy2⟩
    by_contra hm
    simp only [mem_Iic, not_le] at hm
    exact hy1 (by simp [G, hzero n y hy2 m hm])
  have hsum : ∀ y, ∑ᶠ i, G i y = 1 := by
    intro y
    obtain ⟨n, hn⟩ := hcov y
    have hn' := hn.self_of_nhds
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)), hsumf,
      hzero n y hn' _ (Nat.lt_succ_self n), sub_zero]
    intro m hm
    by_contra hm'
    simp only [Finset.coe_range, mem_Iio, not_lt] at hm'
    exact hm (by simp [G, hzero n y hn' m hm'])
  refine ⟨⟨fun i => ⟨G i, hG i⟩, hlf, hG0, fun x _ => hsum x, fun x => (hsum x).le⟩, c, fun i => ?_⟩
  refine Subset.trans (closure_mono ?_) (f4 (c i))
  intro y hy h
  exact hy (by change F i y * P i y = 0; simp only [F]; rw [h, zero_mul])

/-- sections with values in convex sets -/
lemma exists_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (t : ∀ x, Set (V x)) (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → V x,
      ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞ (fun x => TotalSpace.mk' F x (s x)) U ∧
        ∀ y ∈ U, s y ∈ t y) :
    ∃ s : (x : M) → V x,
      ContMDiff 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞ (fun x => TotalSpace.mk' F x (s x)) ∧
        ∀ x, s x ∈ t x := by
  choose W hW s hs hst using hloc
  obtain ⟨ρ, c, hρ⟩ := exists_pou (H := H) (fun x => interior (W x)) fun x => interior_mem_nhds.2 (hW x)
  refine ⟨fun x => ∑ᶠ j, (ρ j x) • s (c j) x, ?_, fun x => ?_⟩
  · apply ContMDiff.finsum_section_of_locallyFinite
    · apply ρ.locallyFinite.subset fun i x hx => ?_
      exact left_ne_zero_of_smul hx
    · intro j
      exact ContMDiffOn.smul_section_of_tsupport ((ρ j).contMDiff).contMDiffOn isOpen_interior (hρ j)
        ((hs (c j)).mono interior_subset)
  · apply (ht x).finsum_mem (ρ.nonneg · x) (ρ.sum_eq_one (mem_univ x))
    intro j hj
    exact hst (c j) x (interior_subset (hρ j (subset_closure hj)))

lemma exists_fun (t : M → Set ℝ) (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x : M, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ t y) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, f x ∈ t x := by
  choose c hc using hloc
  obtain ⟨ρ, a, hρ⟩ := exists_pou (H := H) (fun x => {y | c x ∈ t y}) hc
  refine ⟨fun x => ∑ᶠ j, ρ j x • c (a j), ?_, fun x => ?_⟩
  · apply contMDiff_finsum
    · exact fun j => ((ρ j).contMDiff).smul contMDiff_const
    · apply ρ.locallyFinite.subset fun i x hx => ?_
      exact left_ne_zero_of_smul hx
  · apply (ht x).finsum_mem (ρ.nonneg · x) (ρ.sum_eq_one (mem_univ x))
    intro j hj
    exact hρ j (subset_closure hj)

end Pou
end
end OMA.P_mo_464786

namespace OMA.P_mo_464786
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

universe u v
noncomputable section
section Gen
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]
  {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E : M → Type u} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, H)]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
lemma local_sec (x0 : M) : ∃ U ∈ 𝓝 x0, ∃ s : (x : M) → E x →L[ℝ] E x →L[ℝ] ℝ,
    ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (s x)) U ∧
    ∃ L : (y : M) → E y →L[ℝ] F, ∀ y ∈ U, (∀ v w, s y v w = inner ℝ (L y v) (L y w)) ∧
      ∃ S : F →L[ℝ] E y, ∀ v, S (L y v) = v := by
  let B0 : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  let e := trivializationAt F E x0
  let eh := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x : M => E x →L[ℝ] E x →L[ℝ] ℝ) x0
  refine ⟨e.baseSet ∩ eh.baseSet, inter_mem
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x0))
    (eh.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x0)),
    fun y => eh.symm y B0, ?_, fun y => e.continuousLinearMapAt ℝ y, ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
        (fun y => eh.toOpenPartialHomeomorph.symm (y, B0))
        (e.baseSet ∩ eh.baseSet) := by
      have h0 : ContMDiffOn (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ))
          (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞ eh.toOpenPartialHomeomorph.symm eh.target :=
        Bundle.Trivialization.contMDiffOn_symm (n := ∞) (IB := 𝓘(ℝ, H)) (𝕜 := ℝ)
          (F := F →L[ℝ] F →L[ℝ] ℝ) (E := fun x : M => E x →L[ℝ] E x →L[ℝ] ℝ) eh
      have h00 : ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
          (fun y : M => (y, B0)) (e.baseSet ∩ eh.baseSet) :=
        (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      exact h0.comp h00 fun y hy => eh.mem_target.2 hy.2
    apply h1.congr
    intro y hy
    exact eh.mk_symm hy.2 _
  · rintro y ⟨hy, hyh⟩
    have hS : ∀ v, e.symmL ℝ y (e.continuousLinearMapAt ℝ y v) = v :=
      fun v => e.symmL_continuousLinearMapAt hy v
    refine ⟨fun v w => ?_, e.symmL ℝ y, hS⟩
    have h2 : eh ⟨y, eh.symm y B0⟩ = (y, B0) := eh.apply_mk_symm hyh _
    have h3 := congrArg Prod.snd h2
    have h4 : ContinuousLinearMap.inCoordinates F E (F →L[ℝ] ℝ) (fun x => E x →L[ℝ] ℝ) x0 y x0 y
        (eh.symm y B0) = B0 := h3
    have h5 := inCoordinates_apply_eq₂ (𝕜 := ℝ) (E₃ := Bundle.Trivial M ℝ) (F₃ := ℝ)
      (ϕ := eh.symm y B0) (v := e.continuousLinearMapAt ℝ y v)
      (w := e.continuousLinearMapAt ℝ y w) hy hy (mem_univ y)
    have h6 : inner ℝ (e.continuousLinearMapAt ℝ y v) (e.continuousLinearMapAt ℝ y w) =
        (eh.symm y B0) (e.symmL ℝ y (e.continuousLinearMapAt ℝ y v))
          (e.symmL ℝ y (e.continuousLinearMapAt ℝ y w)) := by
      have h7 := congrArg (fun B : F →L[ℝ] F →L[ℝ] ℝ => B (e.continuousLinearMapAt ℝ y v)
        (e.continuousLinearMapAt ℝ y w)) h4
      refine h7.symm.trans (h5.trans ?_)
      have h8 : ∀ z : F, e.symmL ℝ y z = (trivializationAt F E x0).symm y z := fun z => by
        exact Trivialization.symmL_apply _ hy z
      rw [h8, h8]
      simp [e]
    rw [h6, hS, hS]

end Gen


end
end OMA.P_mo_464786

namespace OMA.P_mo_464786
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

universe u v
noncomputable section
section Conf
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]

lemma vonN (x : M) (B : TangentSpace 𝓘(ℝ, H) x →L[ℝ] TangentSpace 𝓘(ℝ, H) x →L[ℝ] ℝ) {c : ℝ}
    (hc : 0 < c) (h : ∀ v : H, c * ‖v‖ ^ 2 ≤ B v v) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace 𝓘(ℝ, H) x | B v v < 1} := by
  change Bornology.IsVonNBounded ℝ {v : H | B v v < 1}
  have h1 : {v : H | B v v < 1} ⊆ Metric.closedBall (0 : H) (√(1 / c)) := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hc]
    have := h v
    have hv' : B v v < 1 := hv
    linarith
  exact (NormedSpace.isVonNBounded_closedBall ℝ H _).subset h1

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
lemma conv_aux (x : M) : Convex ℝ {B : TangentSpace 𝓘(ℝ, H) x →L[ℝ] TangentSpace 𝓘(ℝ, H) x →L[ℝ] ℝ |
    (∀ v w, B v w = B w v) ∧ ∃ c > 0, ∀ v : H, c * ‖v‖ ^ 2 ≤ B v v} := by
  intro B1 hB1 B2 hB2 a b ha hb hab
  obtain ⟨h1, c1, hc1, h1'⟩ := hB1
  obtain ⟨h2, c2, hc2, h2'⟩ := hB2
  refine ⟨fun v w => ?_, a * c1 + b * c2, ?_, fun v => ?_⟩
  · change a * B1 v w + b * B2 v w = a * B1 w v + b * B2 w v
    rw [h1, h2]
  · rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this; simpa using hc2
    · have := mul_pos h hc1
      have := mul_nonneg hb hc2.le
      linarith
  · change _ ≤ a * B1 v v + b * B2 v v
    have e1 := mul_le_mul_of_nonneg_left (h1' v) ha
    have e2 := mul_le_mul_of_nonneg_left (h2' v) hb
    linarith

/-- multiply a metric by the square of a positive smooth function -/
def scale (g : Met H M) (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ f) (hp : ∀ x, 0 < f x) :
    Met H M where
  inner x := (f x ^ 2) • g.inner x
  symm x v w := by
    change f x ^ 2 * g.inner x v w = f x ^ 2 * g.inner x w v
    rw [g.symm x v w]
  pos x v hv := mul_pos (pow_pos (hp x) 2) (g.pos x v hv)
  isVonNBounded x := by
    have h1 := (g.isVonNBounded x).image ((f x)⁻¹ • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, H) x))
    apply h1.subset
    intro v hv
    have hv' : f x ^ 2 * g.inner x v v < 1 := hv
    refine ⟨f x • v, ?_, ?_⟩
    · change g.inner x (f x • v) (f x • v) < 1
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      nlinarith
    · change (f x)⁻¹ • (f x • v) = v
      rw [smul_smul, inv_mul_cancel₀ (hp x).ne', one_smul]
  contMDiff := ContMDiff.smul_section (hf.pow 2) g.contMDiff

lemma nrm_scale (g : Met H M) (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ f) (hp : ∀ x, 0 < f x)
    (x : M) (v : TangentSpace 𝓘(ℝ, H) x) : nrm (scale g f hf hp) x v = f x * nrm g x v := by
  change √(f x ^ 2 * g.inner x v v) = f x * √(g.inner x v v)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hp x).le]

variable [T3Space M] [SecondCountableTopology M] [Nonempty M]

lemma conf (g : Met H M) (ψ : M → ℝ) (hψ : Continuous ψ) (hp : ∀ x, 0 < ψ x) :
    ∃ g' : Met H M, ∀ x v, ψ x * nrm g x v ≤ nrm g' x v ∧ nrm g' x v ≤ 2 * ψ x * nrm g x v := by
  obtain ⟨f, hf, hft⟩ := exists_fun (H := H) (fun x => Icc (ψ x) (2 * ψ x)) (fun x => convex_Icc _ _)
    (fun x => ⟨3 / 2 * ψ x, by
      have h1 : ∀ᶠ y in 𝓝 x, ψ y < 3 / 2 * ψ x :=
        hψ.continuousAt.eventually_lt_const (by linarith [hp x])
      have h2 : ∀ᶠ y in 𝓝 x, 3 / 4 * ψ x < ψ y :=
        hψ.continuousAt.eventually_const_lt (by linarith [hp x])
      filter_upwards [h1, h2] with y h1 h2
      exact ⟨h1.le, by linarith⟩⟩)
  have hfp : ∀ x, 0 < f x := fun x => (hp x).trans_le (hft x).1
  refine ⟨scale g f hf hfp, fun x v => ?_⟩
  rw [nrm_scale]
  exact ⟨mul_le_mul_of_nonneg_right (hft x).1 (nrm_nonneg _ _ _),
    mul_le_mul_of_nonneg_right (hft x).2 (nrm_nonneg _ _ _)⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
lemma exists_met : Nonempty (Met H M) := by
  obtain ⟨s, hs, hst⟩ := exists_section (H := H) (M := M) (F := H →L[ℝ] H →L[ℝ] ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, H) x →L[ℝ] TangentSpace 𝓘(ℝ, H) x →L[ℝ] ℝ)
    (fun x => {B | (∀ v w, B v w = B w v) ∧ ∃ c > 0, ∀ v : H, c * ‖v‖ ^ 2 ≤ B v v})
    (fun x => conv_aux x)
    (fun x0 => by
      obtain ⟨U, hU, s, hs, L, hL⟩ := local_sec (H := H) (M := M) (F := H) (E := fun x : M => TangentSpace 𝓘(ℝ, H) x) x0
      refine ⟨U, hU, s, hs, fun y hy => ⟨fun v w => ?_, ?_⟩⟩
      · rw [(hL y hy).1, (hL y hy).1, real_inner_comm]
      · obtain ⟨K, hK, hKv⟩ : ∃ K > 0, ∀ v : H, ‖v‖ ≤ K * ‖L y v‖ := by
          obtain ⟨S, hS⟩ := (hL y hy).2
          let S' : H →L[ℝ] H := S
          refine ⟨‖S'‖ + 1, by positivity, fun v => ?_⟩
          have h6 : S' (L y v) = v := hS v
          calc ‖v‖ = ‖S' (L y v)‖ := by rw [h6]
            _ ≤ ‖S'‖ * ‖L y v‖ := S'.le_opNorm _
            _ ≤ _ := by gcongr; linarith
        refine ⟨(K ^ 2)⁻¹, by positivity, fun v => ?_⟩
        have h7 : s y v v = ‖L y v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]; exact (hL y hy).1 v v
        refine le_trans ?_ h7.ge
        rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hKv v) 2)
  refine ⟨⟨s, fun x => (hst x).1, fun x v hv => ?_, fun x => ?_, hs⟩⟩
  · obtain ⟨c, hc, h⟩ := (hst x).2
    refine lt_of_lt_of_le ?_ (h v)
    have : 0 < @norm H _ v := norm_pos_iff.2 hv
    positivity
  · obtain ⟨c, hc, h⟩ := (hst x).2
    exact vonN x _ hc h

end Conf

section Loc
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]

def dch (x y : M) (v : TangentSpace 𝓘(ℝ, H) y) : H :=
  mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) x) y v

lemma chart_bound (g : Met H M) (x : M) : ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace 𝓘(ℝ, H) y,
    ‖dch x y v‖ ≤ C * nrm g y v := by
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle H (fun x : M => TangentSpace 𝓘(ℝ, H) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let i1 : ∀ z : H, NormedAddCommGroup (TangentSpace 𝓘(ℝ, H) z) := normedAddCommGroupTangentSpaceVectorSpace
  let i2 : ∀ z : H, NormedSpace ℝ (TangentSpace 𝓘(ℝ, H) z) := normedSpaceTangentSpaceVectorSpace
  obtain ⟨C, hC, h⟩ := eventually_enorm_mfderiv_extChartAt_lt 𝓘(ℝ, H) x
  refine ⟨C, hC, h.mono fun y hy v => ?_⟩
  have h1 := (ContinuousLinearMap.le_opENorm (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) x) y) v).trans
    (mul_le_mul_left hy.le _)
  rw [enorm_eq g y v] at h1
  have h2 : ENNReal.ofReal ‖dch x y v‖ ≤
      ENNReal.ofReal (C * nrm g y v) := by
    rw [ofReal_norm, ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
    exact h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C) (nrm_nonneg _ _ _))).1 h2

lemma symm_bound (g : Met H M) (x : M) : ∃ C > 0, ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℝ, H) x x), ∀ v : H,
    nrm g ((extChartAt 𝓘(ℝ, H) x).symm u)
      (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) x).symm u v) ≤ C * ‖v‖ := by
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, H) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle H (fun x : M => TangentSpace 𝓘(ℝ, H) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let i1 : ∀ z : H, NormedAddCommGroup (TangentSpace 𝓘(ℝ, H) z) := normedAddCommGroupTangentSpaceVectorSpace
  let i2 : ∀ z : H, NormedSpace ℝ (TangentSpace 𝓘(ℝ, H) z) := normedSpaceTangentSpaceVectorSpace
  obtain ⟨C, hC, h⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt 𝓘(ℝ, H) x
  rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at h
  refine ⟨C, hC, h.mono fun u hu v => ?_⟩
  rw [mfderivWithin_univ] at hu
  have h1 := (ContinuousLinearMap.le_opENorm
    (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) x).symm u) v).trans (mul_le_mul_left hu.le _)
  rw [enorm_eq g] at h1
  have h2 : ENNReal.ofReal (nrm g ((extChartAt 𝓘(ℝ, H) x).symm u)
      (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) x).symm u v)) ≤ ENNReal.ofReal (C * ‖v‖) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal, ofReal_norm]
    exact h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C) (norm_nonneg _))).1 h2

/-- chart length bound along a path -/
lemma chart_lip (g : Met H M) (x : M) {C : ℝ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℝ, H) x).source ∧
      ∀ v : TangentSpace 𝓘(ℝ, H) (γ t),
        ‖dch x (γ t) v‖ ≤ C * nrm g (γ t) v) :
    ‖extChartAt 𝓘(ℝ, H) x (γ 1) - extChartAt 𝓘(ℝ, H) x (γ 0)‖ ≤ C * len g γ 0 1 := by
  set φ := extChartAt 𝓘(ℝ, H) x with hφ
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => φ (γ t))
      (dch x (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, H) γ t (1 : ℝ))) t := by
    intro t ht
    have h1 : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, H) φ (γ t) :=
      mdifferentiableAt_extChartAt (by simpa [hφ, extChartAt_source] using (h t ht).1)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, H) γ t := hγ.mdifferentiableAt one_ne_zero
    have h3 := (h1.hasMFDerivAt.comp t h2.hasMFDerivAt)
    let L : ℝ →L[ℝ] H := by
      exact ContinuousLinearMap.comp (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) φ (γ t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, H) γ t)
    have h4 : HasFDerivAt (fun t => φ (γ t)) L t := hasMFDerivAt_iff_hasFDerivAt.1 h3
    exact h4.hasDerivAt
  have hB : ∀ t : ℝ, HasDerivAt (fun t => C * len g γ 0 t) (C * spd g γ t) t := fun t =>
    ((spd_cont g hγ).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul C
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (f := fun t => φ (γ t) - φ (γ 0)) (B := fun t => C * len g γ 0 t) (B' := fun t => C * spd g γ t)
    (fun t ht => ((hd t ht).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht => ((hd t ⟨ht.1, ht.2.le⟩).sub_const _).hasDerivWithinAt)
    (by simp [len]) hB (fun t ht => (h t ⟨ht.1, ht.2.le⟩).2 _) (right_mem_Icc.2 zero_le_one)
  exact this

/-- pushed-forward segments -/
lemma seg_path (g : Met H M) (x : M) {C : ℝ} (hC : 0 ≤ C) {s : Set H} (hs : Convex ℝ s) (hso : IsOpen s)
    (hst : s ⊆ (extChartAt 𝓘(ℝ, H) x).target)
    (hb : ∀ u ∈ s, ∀ v : H, nrm g ((extChartAt 𝓘(ℝ, H) x).symm u)
      (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) x).symm u v) ≤ C * ‖v‖)
    {a b : H} (ha : a ∈ s) (hbs : b ∈ s) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ ∧ γ 0 = (extChartAt 𝓘(ℝ, H) x).symm a ∧
      γ 1 = (extChartAt 𝓘(ℝ, H) x).symm b ∧ len g γ 0 1 ≤ C * ‖b - a‖ ∧
      ∀ t, ∃ r ∈ Icc (0 : ℝ) 1, γ t = (extChartAt 𝓘(ℝ, H) x).symm (a + r • (b - a)) := by
  set φ := extChartAt 𝓘(ℝ, H) x with hφ
  let c : ℝ → H := fun t => a + Real.smoothTransition t • (b - a)
  have hc : ContDiff ℝ 1 c :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hcs : ∀ t, c t ∈ s := fun t =>
    hs.add_smul_sub_mem ha hbs ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsm : ∀ u ∈ s, ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, H) 1 φ.symm u := fun u hu =>
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, H)) (n := 1) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hst hu)))
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 (fun t => φ.symm (c t)) := fun t =>
    (hsm _ (hcs t)).comp t hc.contMDiff.contMDiffAt
  refine ⟨fun t => φ.symm (c t), hγ, by simp [c], by simp [c], ?_, fun t =>
    ⟨Real.smoothTransition t, ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, rfl⟩⟩
  have hSd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hS0 : ∀ t, 0 ≤ deriv Real.smoothTransition t := fun t => Real.smoothTransition.monotone.deriv_nonneg
  have hSc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hsp : ∀ t, spd g (fun t => φ.symm (c t)) t ≤ C * ‖b - a‖ * deriv Real.smoothTransition t := by
    intro t
    have h1 : HasDerivAt c (deriv Real.smoothTransition t • (b - a)) t :=
      ((hSd t).hasDerivAt.smul_const (b - a)).const_add a
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, H) (fun t => φ.symm (c t)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) φ.symm (c t) (deriv Real.smoothTransition t • (b - a) : H) := by
      have h3 := ((hsm _ (hcs t)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t
        (hasMFDerivAt_iff_hasFDerivAt.2 h1.hasFDerivAt)
      have h4 := h3.mfderiv
      have h5 := congrArg (fun L : ℝ →L[ℝ] H => L 1) h4
      refine Eq.trans h5 ?_
      change mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) φ.symm (c t) ((1 : ℝ) • (deriv Real.smoothTransition t • (b - a)) : H) = _
      rw [one_smul]
    unfold spd
    rw [h2]
    refine (hb _ (hcs t) _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hS0 t)]
    exact le_of_eq (by ring)
  calc len g (fun t => φ.symm (c t)) 0 1
      ≤ ∫ t in (0 : ℝ)..1, C * ‖b - a‖ * deriv Real.smoothTransition t :=
        intervalIntegral.integral_mono_on zero_le_one ((spd_cont g hγ).intervalIntegrable _ _)
          ((continuous_const.mul hSc).intervalIntegrable _ _) fun t _ => hsp t
    _ = C * ‖b - a‖ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
          (fun t _ => hSd t) (hSc.intervalIntegrable _ _)]
        simp

/-- the local package -/
lemma loc (g : Met H M) (x : M) : ∃ C ≥ (1 : ℝ), ∃ R > 0, ∃ W ∈ 𝓝 x,
    Metric.ball (extChartAt 𝓘(ℝ, H) x x) R ⊆ (extChartAt 𝓘(ℝ, H) x).target ∧
    (∀ u ∈ Metric.ball (extChartAt 𝓘(ℝ, H) x x) R, ∀ v : H, nrm g ((extChartAt 𝓘(ℝ, H) x).symm u)
      (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (extChartAt 𝓘(ℝ, H) x).symm u v) ≤ C * ‖v‖) ∧
    ∀ y ∈ W, y ∈ (extChartAt 𝓘(ℝ, H) x).source ∧
      extChartAt 𝓘(ℝ, H) x y ∈ Metric.ball (extChartAt 𝓘(ℝ, H) x x) (R / 2) ∧
      ∀ v : TangentSpace 𝓘(ℝ, H) y,
        ‖dch x y v‖ ≤ C * nrm g y v := by
  obtain ⟨C1, h1, h1'⟩ := chart_bound g x
  obtain ⟨C2, h2, h2'⟩ := symm_bound g x
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1 (inter_mem (extChartAt_target_mem_nhds (I := 𝓘(ℝ, H)) x) h2')
  refine ⟨max 1 (max C1 C2), le_max_left _ _, R, hR, _, inter_mem (inter_mem h1'
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, H)) x))
    ((continuousAt_extChartAt (I := 𝓘(ℝ, H)) x).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hR))),
    fun u hu => (hRs hu).1, fun u hu v => ((hRs hu).2 v).trans ?_, fun y hy => ⟨hy.1.2, hy.2, fun v =>
      (hy.1.1 v).trans ?_⟩⟩
  · gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  · have := nrm_nonneg g y v
    gcongr; exact (le_max_left _ _).trans (le_max_right _ _)

end Loc
end
end OMA.P_mo_464786

namespace OMA.P_mo_464786
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

universe u v
noncomputable section
section GoodSec
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]

def GoodAt (g : Met H M) (a x : M) (C τ : ℝ) : Prop :=
  (∀ z, d g a z < 1 → z ∈ (extChartAt 𝓘(ℝ, H) x).source) ∧
  (∀ z w, d g a z < 1 / 4 → d g a w < 1 / 4 →
    ‖extChartAt 𝓘(ℝ, H) x z - extChartAt 𝓘(ℝ, H) x w‖ ≤ C * d g z w) ∧
  (∀ z, d g a z < 1 / 2 → ∀ u : H, ‖u - extChartAt 𝓘(ℝ, H) x z‖ < τ →
    u ∈ (extChartAt 𝓘(ℝ, H) x).target ∧ ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ ∧ γ 0 = z ∧
      γ 1 = (extChartAt 𝓘(ℝ, H) x).symm u ∧ len g γ 0 1 ≤ C * ‖u - extChartAt 𝓘(ℝ, H) x z‖ ∧
      ∀ t, ∃ r ∈ Icc (0 : ℝ) 1, γ t = (extChartAt 𝓘(ℝ, H) x).symm
        (extChartAt 𝓘(ℝ, H) x z + r • (u - extChartAt 𝓘(ℝ, H) x z)))

def Good (g : Met H M) : Prop := ∀ a, ∃ x : M, ∃ C ≥ (1 : ℝ), ∃ τ > (0 : ℝ), GoodAt g a x C τ

variable [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]

lemma exists_good : ∃ g : Met H M, Good g := by
  obtain ⟨g⟩ := exists_met (H := H) (M := M)
  choose C hC R hR W hW h1 h2 h3 using loc g
  let S : M → Set ℝ := fun a => {r | 0 < r ∧ r ≤ 1 ∧ ∃ x, ∀ z, d g a z < r → z ∈ W x}
  have hSne : ∀ a, ∃ r, r ∈ S a := by
    intro a
    obtain ⟨r, hr, h⟩ := nhds_d g (hW a)
    exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, a, fun z hz => h z (hz.trans_le (min_le_left _ _))⟩
  have hSb : ∀ a, BddAbove (S a) := fun a => ⟨1, fun r hr => hr.2.1⟩
  let ρ : M → ℝ := fun a => sSup (S a)
  have hρ : ∀ a, 0 < ρ a := fun a => by
    obtain ⟨r, hr⟩ := hSne a
    exact hr.1.trans_le (le_csSup (hSb a) hr)
  have hρ1 : ∀ a, ρ a ≤ 1 := fun a => csSup_le (hSne a) fun r hr => hr.2.1
  have hlip : ∀ a b, ρ a - d g a b ≤ ρ b := by
    intro a b
    rw [sub_le_iff_le_add]
    apply csSup_le (hSne a)
    intro r hr
    by_cases h : r - d g a b ≤ 0
    · linarith [hρ b]
    push Not at h
    obtain ⟨x, hx⟩ := hr.2.2
    have : r - d g a b ∈ S b := ⟨h, by linarith [hr.2.1, d_nonneg g a b], x, fun z hz =>
      hx z (by linarith [d_tri g a b z])⟩
    linarith [le_csSup (hSb b) this]
  have hρc : Continuous ρ := by
    refine lip_cont g zero_lt_one fun x y => ?_
    rw [abs_le]
    have e1 := hlip x y
    have e2 := hlip y x
    rw [d_comm g y x] at e2
    constructor <;> linarith
  obtain ⟨g', hg'⟩ := conf g (fun a => 8 / ρ a) (continuous_const.div hρc fun a => (hρ a).ne')
    fun a => div_pos (by norm_num) (hρ a)
  refine ⟨g', fun a => ?_⟩
  have ha := hρ a
  obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup (hSne a) (show ρ a / 2 < sSup (S a) from by
    change ρ a / 2 < ρ a; linarith)
  obtain ⟨x, hx⟩ := hrS.2.2
  have hxW : ∀ z, d g a z < ρ a / 2 → z ∈ W x := fun z hz => hx z (hz.trans hr)
  have hlow : ∀ z, d g a z < ρ a / 4 → ∀ v, 4 / ρ a * nrm g z v ≤ nrm g' z v := by
    intro z hz v
    refine le_trans ?_ (hg' z v).1
    apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _ _)
    rw [div_le_div_iff₀ ha (hρ z)]
    have := hlip z a
    rw [d_comm] at this
    linarith
  have hup : ∀ z, d g a z < ρ a / 2 → ∀ v, nrm g' z v ≤ 32 / ρ a * nrm g z v := by
    intro z hz v
    refine (hg' z v).2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _ _)
    rw [← mul_div_assoc, div_le_div_iff₀ (hρ z) ha]
    have := hlip a z
    linarith
  have hcmp : ∀ z, d g' a z < 1 → d g a z < ρ a / 4 ∧ 4 / ρ a * d g a z ≤ d g' a z := by
    intro z hz
    apply ball_compare g g' a (by positivity) (by positivity) hlow
    have : 4 / ρ a * (ρ a / 4) = 1 := by field_simp
    rwa [this]
  have hCx := hC x
  have hc0 : 0 < C x := lt_of_lt_of_le one_pos hCx
  have hCC : 32 * C x / ρ a ≥ 1 := by
    rw [ge_iff_le, le_div_iff₀ ha]; nlinarith [hρ1 a]
  refine ⟨x, 32 * C x / ρ a, hCC, min (R x / 2) (ρ a / (8 * C x)), lt_min (half_pos (hR x)) (by positivity),
    ?_, ?_, ?_⟩
  · intro z hz
    exact (h3 x z (hxW z (by linarith [(hcmp z hz).1]))).1
  · intro z w hz hw
    have hzw : d g' w z < 1 / 2 := by
      have := d_tri g' w a z
      rw [d_comm g' w a] at this
      linarith
    have key : ∀ r, d g' w z < r → r ≤ 1 / 2 →
        ‖extChartAt 𝓘(ℝ, H) x z - extChartAt 𝓘(ℝ, H) x w‖ ≤ 32 * C x / ρ a * r := by
      intro r hr hr2
      obtain ⟨γ, e0, e1, hγ, hl⟩ := exists_path g' hr
      have := chart_lip g' x (C := 32 * C x / ρ a) hγ (fun t ht => by
        have h4 : d g' a (γ t) < 1 := by
          have h5 := d_le_of_path g' hγ ht
          rw [e0] at h5
          linarith [d_tri g' a w (γ t)]
        have h6 := hcmp _ h4
        have h7 := h3 x (γ t) (hxW _ (by linarith [h6.1]))
        refine ⟨h7.1, fun v => (h7.2.2 v).trans ?_⟩
        have h8 := hlow _ h6.1 v
        have h9 : nrm g (γ t) v ≤ ρ a / 4 * nrm g' (γ t) v := by
          rw [div_mul_eq_mul_div, div_le_iff₀ ha] at h8
          linarith
        calc C x * nrm g (γ t) v ≤ C x * (ρ a / 4 * nrm g' (γ t) v) := by gcongr
          _ = (C x * (ρ a / 4)) * nrm g' (γ t) v := by ring
          _ ≤ 32 * C x / ρ a * nrm g' (γ t) v := by
            apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _ _)
            rw [le_div_iff₀ ha]
            nlinarith [hρ1 a, mul_pos hc0 ha])
      rw [e0, e1] at this
      exact this.trans (by gcongr)
    rw [d_comm g' z w]
    refine le_of_forall_gt_imp_ge_of_dense fun R' hR' => ?_
    have hCp : 0 < 32 * C x / ρ a := by positivity
    have h10 : d g' w z < min (R' / (32 * C x / ρ a)) (1 / 2) :=
      lt_min (by rw [lt_div_iff₀ hCp]; linarith) hzw
    refine (key _ h10 (min_le_right _ _)).trans ?_
    calc _ ≤ 32 * C x / ρ a * (R' / (32 * C x / ρ a)) := by gcongr; exact min_le_left _ _
      _ = R' := by field_simp
  · intro z hz u hu
    have hz' := hcmp z (by linarith)
    have hz8 : d g a z < ρ a / 8 := by
      have := hz'.2
      rw [div_mul_eq_mul_div, div_le_iff₀ ha] at this
      nlinarith
    have hzW := h3 x z (hxW z (by linarith [hz'.1]))
    have hu1 := hu.trans_le (min_le_left _ _)
    have hu2 := hu.trans_le (min_le_right _ _)
    have huR : u ∈ Metric.ball (extChartAt 𝓘(ℝ, H) x x) (R x) := by
      have := hzW.2.1
      rw [Metric.mem_ball, dist_eq_norm] at this ⊢
      calc ‖u - extChartAt 𝓘(ℝ, H) x x‖ = ‖(u - extChartAt 𝓘(ℝ, H) x z) +
            (extChartAt 𝓘(ℝ, H) x z - extChartAt 𝓘(ℝ, H) x x)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ < R x := by linarith
    refine ⟨h1 x huR, ?_⟩
    obtain ⟨γ, hγ, e0, e1, hl, hs⟩ := seg_path g x hc0.le (convex_ball _ _) Metric.isOpen_ball (h1 x) (h2 x)
      (Metric.ball_subset_ball (by linarith [hR x]) hzW.2.1) huR
    rw [(extChartAt 𝓘(ℝ, H) x).left_inv hzW.1] at e0
    refine ⟨γ, hγ, e0, e1, ?_, hs⟩
    have hl' : len g γ 0 1 < ρ a / 8 := by
      refine hl.trans_lt ?_
      rw [lt_div_iff₀ (by positivity)] at hu2
      linarith
    calc len g' γ 0 1 ≤ 32 / ρ a * len g γ 0 1 := by
          apply len_le_mul g g' hγ zero_le_one
          intro t ht
          apply hup
          have h5 := d_le_of_path g hγ ht
          rw [e0] at h5
          linarith [d_tri g a z (γ t)]
      _ ≤ 32 / ρ a * (C x * ‖u - extChartAt 𝓘(ℝ, H) x z‖) := by gcongr
      _ = _ := by ring

lemma Good.cpl [CompleteSpace H] {g : Met H M} (hg : Good g) : Cpl g := by
  intro u hu
  obtain ⟨N, hN⟩ := hu (1 / 4) (by norm_num)
  obtain ⟨x, C, hC, τ, hτ, h1, h2, h3⟩ := hg (u N)
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  have hb : ∀ n ≥ N, d g (u N) (u n) < 1 / 4 := fun n hn => hN N le_rfl n hn
  have hc : CauchySeq (fun n => extChartAt 𝓘(ℝ, H) x (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N', hN'⟩ := hu (ε / C) (by positivity)
    refine ⟨max N N', fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    refine (h2 _ _ (hb m (le_of_max_le_left hm)) (hb n (le_of_max_le_left hn))).trans_lt ?_
    have := hN' m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [lt_div_iff₀ hC0] at this
    linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨n, hn1, hn2⟩ := (((Metric.tendsto_nhds.1 hl) τ hτ).and (eventually_ge_atTop N)).exists
  have ht : l ∈ (extChartAt 𝓘(ℝ, H) x).target :=
    (h3 (u n) (by linarith [hb n hn2]) l (by rwa [dist_comm, dist_eq_norm] at hn1)).1
  refine ⟨(extChartAt 𝓘(ℝ, H) x).symm l, ?_⟩
  have h4 : ContinuousAt (extChartAt 𝓘(ℝ, H) x).symm l := continuousAt_extChartAt_symm'' ht
  refine (h4.tendsto.comp hl).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (extChartAt 𝓘(ℝ, H) x).left_inv (h1 _ (by linarith [hb n hn]))

end GoodSec
end
end OMA.P_mo_464786

namespace OMA.P_mo_464786
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

universe u v
noncomputable section
section Hilb
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma exists_on (hH : ¬ FiniteDimensional ℝ H) : ∃ e : ℕ → H, Orthonormal ℝ e := by
  have hi : Infinite (Module.Basis.ofVectorSpaceIndex ℝ H) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hH (Module.Finite.of_basis (Module.Basis.ofVectorSpace ℝ H))
  let f : ℕ → H := (Module.Basis.ofVectorSpace ℝ H) ∘ Infinite.natEmbedding _
  have hf : LinearIndependent ℝ f :=
    (Module.Basis.ofVectorSpace ℝ H).linearIndependent.comp _ (Infinite.natEmbedding _).injective
  exact ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal hf⟩

lemma coord_small {e : ℕ → H} (he : Orthonormal ℝ e) {K : Set H} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N, ∀ x ∈ K, |inner ℝ (e k) x| < ε := by
  obtain ⟨t, -, htf, ht⟩ := hK.finite_cover_balls (half_pos hε)
  have h1 : ∀ x : H, ∀ᶠ k in atTop, |inner ℝ (e k) x| < ε / 2 := by
    intro x
    have h2 := (he.inner_products_summable (x := x)).tendsto_atTop_zero
    have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (ε / 2) ^ 2 by positivity))
    filter_upwards [h3] with k hk
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hk
  have h4 : ∀ᶠ k in atTop, ∀ x ∈ t, |inner ℝ (e k) x| < ε / 2 :=
    (eventually_all_finite htf).2 fun x _ => h1 x
  obtain ⟨N, hN⟩ := eventually_atTop.1 h4
  refine ⟨N, fun k hk x hx => ?_⟩
  have h5 := ht hx
  simp only [mem_iUnion, Metric.mem_ball, exists_prop] at h5
  obtain ⟨y, hy, hxy⟩ := h5
  have h6 : inner ℝ (e k) x = inner ℝ (e k) y + inner ℝ (e k) (x - y) := by
    rw [← inner_add_right]; congr 1; abel
  have h7 : |inner ℝ (e k) (x - y)| ≤ ‖x - y‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he.1 k, one_mul]
  rw [dist_eq_norm] at hxy
  rw [h6]
  refine (abs_add_le _ _).trans_lt ?_
  linarith [hN k hk y hy]

end Hilb

section Push
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]

/-- the stage map -/
def F (g : Met H M) (a x : M) (lam : M → ℝ) (s : ℝ) (w : H) (z : M) : M :=
  open Classical in
  if d g a z < 1 / 4 then
    (extChartAt 𝓘(ℝ, H) x).symm (extChartAt 𝓘(ℝ, H) x z + (s * lam z) • w) else z

variable [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]

lemma F_id {g : Met H M} {a x : M} {C τ : ℝ} (hg : GoodAt g a x C τ) (lam : M → ℝ) (s : ℝ) (w : H) {z : M}
    (hz : lam z = 0) : F g a x lam s w z = z := by
  unfold F
  split_ifs with h
  · rw [hz, mul_zero, zero_smul, add_zero]
    exact (extChartAt 𝓘(ℝ, H) x).left_inv (hg.1 z (by linarith))
  · rfl

lemma F_near {g : Met H M} {a x : M} {C τ : ℝ} (hg : GoodAt g a x C τ) (lam : M → ℝ)
    (h01 : ∀ z, lam z ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 < s) (hsτ : s < τ) (hC : 1 ≤ C)
    {w : H} (hw : ‖w‖ = 1) (z : M) : d g z (F g a x lam s w z) ≤ C * s := by
  unfold F
  split_ifs with h
  · have hn : ‖extChartAt 𝓘(ℝ, H) x z + (s * lam z) • w - extChartAt 𝓘(ℝ, H) x z‖ ≤ s := by
      rw [add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg (mul_nonneg hs.le (h01 z).1)]
      exact mul_le_of_le_one_right hs.le (h01 z).2
    obtain ⟨-, γ, hγ, e0, e1, hl, -⟩ := hg.2.2 z (by linarith) _ (hn.trans_lt hsτ)
    have := d_le_len g hγ (zero_le_one (α := ℝ))
    rw [e0, e1] at this
    exact this.trans (hl.trans (by gcongr))
  · rw [d_self]; positivity

lemma F_smooth {g : Met H M} {a x : M} {C τ : ℝ} (hg : GoodAt g a x C τ) (lam : M → ℝ)
    (hlam : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ lam)
    (h01 : ∀ z, lam z ∈ Icc (0 : ℝ) 1) (hsupp : ∀ z, lam z ≠ 0 → d g a z < 3 / 16)
    {s : ℝ} (hs : 0 < s) (hsτ : s < τ) {w : H} (hw : ‖w‖ = 1) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 (fun t => F g a x lam s w (γ t)) := by
  intro t
  by_cases h : d g a (γ t) < 1 / 4
  · have hsrc := hg.1 (γ t) (by linarith)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 (fun t => extChartAt 𝓘(ℝ, H) x (γ t)) t :=
      (contMDiffAt_extChartAt' (n := 1) (by simpa [extChartAt_source] using hsrc)).comp t (hγ t)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t => s * lam (γ t)) t :=
      contMDiffAt_const.mul (((hlam.of_le (by exact_mod_cast le_top)).contMDiffAt).comp t (hγ t))
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1
        (fun t => extChartAt 𝓘(ℝ, H) x (γ t) + (s * lam (γ t)) • w) t :=
      h1.add (h2.smul contMDiffAt_const)
    have hn : ‖extChartAt 𝓘(ℝ, H) x (γ t) + (s * lam (γ t)) • w - extChartAt 𝓘(ℝ, H) x (γ t)‖ ≤ s := by
      rw [add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg (mul_nonneg hs.le (h01 _).1)]
      exact mul_le_of_le_one_right hs.le (h01 _).2
    have ht := (hg.2.2 (γ t) (by linarith) _ (hn.trans_lt hsτ)).1
    have h4 : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, H) 1 (extChartAt 𝓘(ℝ, H) x).symm
        (extChartAt 𝓘(ℝ, H) x (γ t) + (s * lam (γ t)) • w) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, H)) (n := 1) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds ht)
    have h5 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1
        (fun t => (extChartAt 𝓘(ℝ, H) x).symm (extChartAt 𝓘(ℝ, H) x (γ t) + (s * lam (γ t)) • w)) t :=
      ContMDiffAt.comp t h4 h3
    apply h5.congr_of_eventuallyEq
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds ((isOpen_ball g a (1 / 4)).mem_nhds h)] with r hr
    have hr' : d g a (γ r) < 1 / 4 := hr
    simp only [F, hr', if_true]
  · apply (hγ t).congr_of_eventuallyEq
    have ho : IsOpen {z | 3 / 16 < d g a z} := isOpen_lt continuous_const (d_cont g a)
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds
      (show 3 / 16 < d g a (γ t) by push Not at h; linarith))] with r hr
    apply F_id hg
    by_contra hne
    exact absurd (hsupp _ hne) (not_lt.2 (le_of_lt hr))

lemma compact_chart {g : Met H M} {a x : M} {C τ : ℝ} (hg : GoodAt g a x C τ) {K : Set M} (hK : IsCompact K) :
    IsCompact (extChartAt 𝓘(ℝ, H) x '' (K ∩ {z | d g a z ≤ 15 / 64})) := by
  apply (hK.inter_right (isClosed_le (d_cont g a) continuous_const)).image_of_continuousOn
  exact (continuousOn_extChartAt x).mono fun z hz => hg.1 z (by have := hz.2; simp only [mem_setOf_eq] at this; linarith)

lemma F_sep {g : Met H M} {a x : M} {C τ : ℝ} (hg : GoodAt g a x C τ) (lam : M → ℝ)
    (h01 : ∀ z, lam z ∈ Icc (0 : ℝ) 1) (hsupp : ∀ z, lam z ≠ 0 → d g a z < 3 / 16)
    {s : ℝ} (hs : 0 < s) (hsτ : s < τ) (hC : 1 ≤ C) (hCs : C * s ≤ 1 / 64)
    {e : ℕ → H} (he : Orthonormal ℝ e) {K A : Set M} (hK : IsCompact K) (hA : IsCompact A) :
    ∃ N, ∀ k ≥ N, ∀ z ∈ A, lam z = 1 → ∀ q ∈ K, s / (2 * C) ≤ d g (F g a x lam s (e k) z) q := by
  have hC0 : 0 < C := by linarith
  obtain ⟨N1, h1⟩ := coord_small he (compact_chart hg hK) (show 0 < s / 4 by positivity)
  obtain ⟨N2, h2⟩ := coord_small he (compact_chart hg hA) (show 0 < s / 4 by positivity)
  refine ⟨max N1 N2, fun k hk z hz hz1 q hq => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsC : s ≤ 1 / 64 := by nlinarith
  have hsm : s / (2 * C) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hza : d g a z < 3 / 16 := hsupp z (by rw [hz1]; exact one_ne_zero)
  have hFz := F_near hg lam h01 hs hsτ hC (he.1 k) z
  have hFa : d g a (F g a x lam s (e k) z) < 13 / 64 := by
    linarith [d_tri g a z (F g a x lam s (e k) z)]
  have hqa : d g a q ≤ 15 / 64 := by
    linarith [d_tri g a (F g a x lam s (e k) z) q]
  have h3 := hg.2.1 _ q (hFa.trans (by norm_num)) (hqa.trans_lt (by norm_num))
  have hval : extChartAt 𝓘(ℝ, H) x (F g a x lam s (e k) z) = extChartAt 𝓘(ℝ, H) x z + s • e k := by
    have h4 : d g a z < 1 / 4 := by linarith
    simp only [F, h4, if_true, hz1, mul_one]
    apply (extChartAt 𝓘(ℝ, H) x).right_inv
    refine (hg.2.2 z (by linarith) _ ?_).1
    rw [add_sub_cancel_left, norm_smul, he.1 k, mul_one, Real.norm_of_nonneg hs.le]
    exact hsτ
  rw [hval] at h3
  have h5 : C * d g (F g a x lam s (e k) z) q < s / 2 := by
    calc _ < C * (s / (2 * C)) := by gcongr
      _ = s / 2 := by field_simp
  have h6 := h1 k (le_of_max_le_left hk) _ (mem_image_of_mem _ ⟨hq, hqa⟩)
  have h7 := h2 k (le_of_max_le_right hk) _ (mem_image_of_mem _ ⟨hz, show d g a z ≤ 15 / 64 by linarith⟩)
  have h8 : |inner ℝ (e k) (extChartAt 𝓘(ℝ, H) x z + s • e k - extChartAt 𝓘(ℝ, H) x q)| ≤
      ‖extChartAt 𝓘(ℝ, H) x z + s • e k - extChartAt 𝓘(ℝ, H) x q‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he.1 k, one_mul]
  rw [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he.1 k] at h8
  rw [abs_lt] at h6 h7
  have h9 := (le_abs_self _).trans (h8.trans h3)
  linarith [h6.1, h6.2, h7.1, h7.2]

/-- star lemma -/
lemma star_sep {g : Met H M} {o x : M} {C τ : ℝ} (hg : GoodAt g o x C τ) (hC : 1 ≤ C)
    {s : ℝ} (hs : 0 < s) (hsτ : s < τ) (hCs : C * s ≤ 1 / 64)
    {e : ℕ → H} (he : Orthonormal ℝ e) {A : Set M} (hA : IsCompact A) (ho : o ∉ A) :
    ∃ N, ∃ η > 0, ∀ k ≥ N, ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ A,
      η ≤ d g ((extChartAt 𝓘(ℝ, H) x).symm (extChartAt 𝓘(ℝ, H) x o + r • (s • e k))) q := by
  have hC0 : 0 < C := by linarith
  obtain ⟨δ, hδ, hδA⟩ := nhds_d g (hA.isClosed.isOpen_compl.mem_nhds ho)
  have hδ' : ∀ q ∈ A, δ ≤ d g o q := fun q hq => by
    by_contra h; push Not at h; exact hδA q h hq
  have hK2 := (compact_chart hg hA).image (continuous_id.sub (continuous_const (y := extChartAt 𝓘(ℝ, H) x o)))
  obtain ⟨N, hN⟩ := coord_small he hK2 (show 0 < δ / (4 * C) by positivity)
  refine ⟨N, min (1 / 64) (δ / (4 * C ^ 2)), by positivity, fun k hk r hr q hq => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := lt_min_iff.1 hcon
  set p := (extChartAt 𝓘(ℝ, H) x).symm (extChartAt 𝓘(ℝ, H) x o + r • (s • e k)) with hp
  have hn : ‖extChartAt 𝓘(ℝ, H) x o + r • (s • e k) - extChartAt 𝓘(ℝ, H) x o‖ = r * s := by
    rw [add_sub_cancel_left, norm_smul, norm_smul, he.1 k, mul_one, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hr.1]
  have hrs : r * s ≤ s := mul_le_of_le_one_left hs.le hr.2
  obtain ⟨ht, γ, hγ, e0, e1, hl, -⟩ := hg.2.2 o (by rw [d_self]; norm_num) _
    (by rw [hn]; exact hrs.trans_lt hsτ)
  have hop : d g o p ≤ C * (r * s) := by
    have := d_le_len g hγ (zero_le_one (α := ℝ))
    rw [e0, e1] at this
    rw [hn] at hl
    exact this.trans hl
  have hop' : d g o p ≤ 1 / 64 := hop.trans ((mul_le_mul_of_nonneg_left hrs hC0.le).trans hCs)
  have hoq : d g o q ≤ 15 / 64 := by linarith [d_tri g o p q]
  have h3 := hg.2.1 p q (by linarith) (by linarith)
  have hval : extChartAt 𝓘(ℝ, H) x p = extChartAt 𝓘(ℝ, H) x o + r • (s • e k) :=
    (extChartAt 𝓘(ℝ, H) x).right_inv ht
  rw [hval] at h3
  have h6 := hN k hk _ (mem_image_of_mem _ (mem_image_of_mem _ ⟨hq, hoq⟩))
  change |inner ℝ (e k) (extChartAt 𝓘(ℝ, H) x q - extChartAt 𝓘(ℝ, H) x o)| < _ at h6
  have h8 : |inner ℝ (e k) (extChartAt 𝓘(ℝ, H) x o + r • (s • e k) - extChartAt 𝓘(ℝ, H) x q)| ≤
      ‖extChartAt 𝓘(ℝ, H) x o + r • (s • e k) - extChartAt 𝓘(ℝ, H) x q‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he.1 k, one_mul]
  rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    he.1 k] at h8
  rw [inner_sub_right, abs_lt] at h6
  have h9 := (le_abs_self _).trans (h8.trans h3)
  have h10 : r * s < δ / (4 * C) + C * d g p q := by linarith [h6.1, h6.2]
  have h11 : C * (r * s) < δ / 4 + C ^ 2 * d g p q := by
    calc C * (r * s) < C * (δ / (4 * C) + C * d g p q) := by gcongr
      _ = _ := by field_simp
  have h12 : C ^ 2 * d g p q < δ / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hc2; linarith
  have h13 : d g p q ≤ C ^ 2 * d g p q := le_mul_of_one_le_left (d_nonneg _ _ _) (one_le_pow₀ hC)
  linarith [hδ' q hq, d_tri g o p q]

end Push
end
end OMA.P_mo_464786

namespace OMA.P_mo_464786
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

universe u v
noncomputable section

lemma exists_sigma (b m : ℕ → ℝ) (hb : ∀ i, 0 < b i) (hm : ∀ i, 0 < m i) :
    ∃ s : ℕ → ℝ, ∀ i, 0 < s i ∧ s i ≤ b i ∧ s (i + 1) ≤ m i * s i := by
  let s : ℕ → ℝ := fun n => Nat.rec (b 0) (fun n r => min (b (n + 1)) (m n * r)) n
  have h0 : ∀ i, 0 < s i := by
    intro i
    induction i with
    | zero => exact hb 0
    | succ n ih => exact lt_min (hb _) (mul_pos (hm n) ih)
  refine ⟨s, fun i => ⟨h0 i, ?_, min_le_right _ _⟩⟩
  cases i with
  | zero => exact le_rfl
  | succ n => exact min_le_left _ _

section Arcs
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]

lemma bump01 [T3Space M] [SecondCountableTopology M] [Nonempty M] {A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : ∀ z ∈ A, z ∉ B) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ A, f z = 1) ∧
      ∀ z ∈ B, f z = 0 := by
  obtain ⟨f, hf, h⟩ := exists_fun (H := H) (M := M)
    (fun z => {r | r ∈ Icc (0 : ℝ) 1 ∧ (z ∈ A → r = 1) ∧ (z ∈ B → r = 0)}) (fun z => by
      intro r1 h1 r2 h2 a b ha hb hab
      refine ⟨convex_Icc _ _ h1.1 h2.1 ha hb hab, fun hz => ?_, fun hz => ?_⟩
      · rw [h1.2.1 hz, h2.2.1 hz]; simpa using hab
      · rw [h1.2.2 hz, h2.2.2 hz]; simp) (fun z => by
      by_cases hz : z ∈ B
      · refine ⟨0, ?_⟩
        filter_upwards [hA.isOpen_compl.mem_nhds (fun h => hAB z h hz)] with y hy
        exact ⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h hy, fun _ => rfl⟩
      · refine ⟨1, ?_⟩
        filter_upwards [hB.isOpen_compl.mem_nhds hz] with y hy
        exact ⟨⟨zero_le_one, le_rfl⟩, fun _ => rfl, fun h => absurd h hy⟩)
  exact ⟨f, hf, fun z => (h z).1, fun z => (h z).2.1, fun z => (h z).2.2⟩

structure Dat (g : Met H M) (o : M) where
  x : ℕ → M
  c : ℕ → M
  C : ℕ → ℝ
  τ : ℕ → ℝ
  lam : ℕ → M → ℝ
  s : ℕ → ℝ
  e : ℕ → H
  c0 : c 0 = o
  hC : ∀ i, 1 ≤ C i
  good : ∀ i, GoodAt g (c i) (x i) (C i) (τ i)
  sm : ∀ i, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (lam i)
  h01 : ∀ i z, lam i z ∈ Icc (0 : ℝ) 1
  supp : ∀ i z, lam i z ≠ 0 → d g (c i) z < 3 / 16
  l0 : lam 0 o = 1
  lz : ∀ i z, d g o z ≤ 1 / 32 → lam (i + 1) z = 0
  cov : ∀ y, ∃ i, ∀ z, d g y z < 1 / 32 → lam i z = 1
  spos : ∀ i, 0 < s i
  sτ : ∀ i, s i < τ i
  Cs : ∀ i, C i * s i ≤ 1 / 256
  dec : ∀ i, C (i + 1) * s (i + 1) ≤ s i / (8 * C i)
  on : Orthonormal ℝ e

variable [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]

lemma exists_dat (hH : ¬ FiniteDimensional ℝ H) {g : Met H M} (hg : Good g) (o : M) :
    Nonempty (Dat g o) := by
  obtain ⟨e, he⟩ := exists_on hH
  choose X CC hCC T hT hgood using hg
  let c : ℕ → M := fun n => Nat.casesOn n o (TopologicalSpace.denseSeq M)
  have hdo : ∀ a : M, Continuous (fun z => d g a z) := d_cont g
  obtain ⟨l0, a1, a2, a3, a4⟩ := bump01 (H := H) (A := {z | d g o z ≤ 1 / 8}) (B := {z | 3 / 16 ≤ d g o z})
    (isClosed_le (hdo _) continuous_const) (isClosed_le continuous_const (hdo _))
    (fun z hz hz' => by simp only [mem_setOf_eq] at hz hz'; linarith)
  have hl : ∀ n : ℕ, ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ {z | d g (c (n + 1)) z ≤ 1 / 8} ∩ {z | 1 / 16 ≤ d g o z}, f z = 1) ∧
      ∀ z ∈ {z | 3 / 16 ≤ d g (c (n + 1)) z} ∪ {z | d g o z ≤ 1 / 32}, f z = 0 := fun n =>
    bump01 (H := H) ((isClosed_le (hdo _) continuous_const).inter (isClosed_le continuous_const (hdo _)))
      ((isClosed_le continuous_const (hdo _)).union (isClosed_le (hdo _) continuous_const))
      (fun z hz hz' => by
        simp only [mem_inter_iff, mem_union, mem_setOf_eq] at hz hz'
        rcases hz' with h | h
        · linarith [hz.1]
        · linarith [hz.2])
  choose l b1 b2 b3 b4 using hl
  let lam : ℕ → M → ℝ := fun n => Nat.casesOn n l0 l
  have hC0 : ∀ a, 0 < CC a := fun a => lt_of_lt_of_le one_pos (hCC a)
  obtain ⟨s, hs⟩ := exists_sigma (fun i => min (T (c i) / 2) (1 / (256 * CC (c i))))
    (fun i => 1 / (8 * CC (c i) * CC (c (i + 1))))
    (fun i => lt_min (half_pos (hT _)) (by have := hC0 (c i); positivity))
    (fun i => by have := hC0 (c i); have := hC0 (c (i + 1)); positivity)
  refine ⟨⟨fun i => X (c i), c, fun i => CC (c i), fun i => T (c i), lam, s, e, rfl, fun i => hCC _,
    fun i => hgood _, ?_, ?_, ?_, ?_, ?_, ?_, fun i => (hs i).1, ?_, ?_, ?_, he⟩⟩
  · rintro (_ | n)
    exacts [a1, b1 n]
  · rintro (_ | n)
    exacts [a2, b2 n]
  · rintro (_ | n) z hz
    · by_contra h; push Not at h
      exact hz (a4 z h)
    · by_contra h; push Not at h
      exact hz (b4 n z (Or.inl h))
  · exact a3 o (by change d g o o ≤ 1 / 8; rw [d_self]; norm_num)
  · intro i z hz
    exact b4 i z (Or.inr hz)
  · intro y
    by_cases h : d g o y < 3 / 32
    · refine ⟨0, fun z hz => a3 z ?_⟩
      change d g o z ≤ 1 / 8
      linarith [d_tri g o y z]
    · push Not at h
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq M).exists_mem_open (isOpen_ball g y (1 / 16))
        ⟨y, by change d g y y < _; rw [d_self]; norm_num⟩
      refine ⟨n + 1, fun z hz => b3 n z ⟨?_, ?_⟩⟩
      · change d g (TopologicalSpace.denseSeq M n) z ≤ 1 / 8
        have hn' : d g y (TopologicalSpace.denseSeq M n) < 1 / 16 := hn
        rw [d_comm] at hn'
        linarith [d_tri g (TopologicalSpace.denseSeq M n) y z]
      · change 1 / 16 ≤ d g o z
        have := d_tri g o z y
        rw [d_comm g z y] at this
        linarith
  · intro i
    have := (hs i).2.1.trans (min_le_left _ _)
    linarith [hT (c i)]
  · intro i
    have := (hs i).2.1.trans (min_le_right _ _)
    have h0 := hC0 (c i)
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by norm_num)]; linarith
  · intro i
    have h0 := hC0 (c i)
    have h1 := hC0 (c (i + 1))
    calc CC (c (i + 1)) * s (i + 1) ≤ CC (c (i + 1)) * (1 / (8 * CC (c i) * CC (c (i + 1))) * s i) := by
          gcongr; exact (hs i).2.2
      _ = _ := by field_simp

namespace Dat
variable {g : Met H M} {o : M} (D : Dat g o)

def stage (i k : ℕ) (z : M) : M := F g (D.c i) (D.x i) (D.lam i) (D.s i) (D.e k) z
def hub (k : ℕ) : M := D.stage 0 k o
def star (k : ℕ) (r : ℝ) : M :=
  (extChartAt 𝓘(ℝ, H) (D.x 0)).symm (extChartAt 𝓘(ℝ, H) (D.x 0) o + r • (D.s 0 • D.e k))
def δ (i : ℕ) : ℝ := D.C i * D.s i

lemma Cpos (i : ℕ) : 0 < D.C i := lt_of_lt_of_le one_pos (D.hC i)
lemma δpos (i : ℕ) : 0 < D.δ i := mul_pos (D.Cpos i) (D.spos i)
lemma δdec (i : ℕ) : 8 * D.δ (i + 1) ≤ D.δ i := by
  have h1 := D.dec i
  have h2 : D.s i / (8 * D.C i) ≤ D.C i * D.s i / 8 := by
    rw [div_le_div_iff₀ (by have := D.Cpos i; positivity) (by norm_num)]
    have := mul_le_mul (D.hC i) (D.hC i) zero_le_one (D.Cpos i).le
    nlinarith [D.spos i]
  unfold δ
  linarith

lemma near (i k : ℕ) (z : M) : d g z (D.stage i k z) ≤ D.δ i :=
  F_near (D.good i) _ (D.h01 i) (D.spos i) (D.sτ i) (D.hC i) (D.on.1 k) z

lemma smooth (i k : ℕ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 (fun t => D.stage i k (γ t)) :=
  F_smooth (D.good i) _ (D.sm i) (D.h01 i) (D.supp i) (D.spos i) (D.sτ i) (D.on.1 k) hγ

lemma sep (i : ℕ) {K A : Set M} (hK : IsCompact K) (hA : IsCompact A) :
    ∃ N, ∀ k ≥ N, ∀ z ∈ A, D.lam i z = 1 → ∀ q ∈ K, D.s i / (2 * D.C i) ≤ d g (D.stage i k z) q :=
  F_sep (D.good i) _ (D.h01 i) (D.supp i) (D.spos i) (D.sτ i) (D.hC i)
    ((D.Cs i).trans (by norm_num)) D.on hK hA

lemma push (I : ℕ) : ∀ K : Set M, IsCompact K → ∀ kmin : ℕ, ∀ α : ℝ → M,
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 α → α 0 = o → ∃ k ≥ kmin, ∃ β : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 β ∧ β 0 = D.hub k ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        d g (α t) (β t) ≤ 2 * D.δ 0 - 2 * D.δ (I + 1) ∧
        ∀ i ≤ I, (∀ z, d g (α t) z ≤ 1 / 64 → D.lam i z = 1) → ∀ q ∈ K,
          D.s i / (2 * D.C i) - 2 * D.δ (i + 1) + 2 * D.δ (I + 1) ≤ d g (β t) q := by
  induction I with
  | zero =>
    intro K hK kmin α hα h0
    obtain ⟨N, hN⟩ := D.sep 0 hK (isCompact_Icc.image hα.continuous (s := Icc (0 : ℝ) 1))
    refine ⟨max kmin N, le_max_left _ _, _, D.smooth 0 (max kmin N) hα, by simp only [h0]; rfl, fun t ht => ⟨?_, ?_⟩⟩
    · have := D.near 0 (max kmin N) (α t)
      have := D.δdec 0
      have := D.δpos 1
      simp only [zero_add] at *
      linarith
    · intro i hi hl q hq
      obtain rfl : i = 0 := by omega
      have := hN _ (le_max_right kmin N) _ (mem_image_of_mem _ ht) (hl _ (by rw [d_self]; norm_num)) q hq
      linarith
  | succ I ih =>
    intro K hK kmin α hα h0
    obtain ⟨k, hk, β, hβ, hβ0, h⟩ := ih K hK kmin α hα h0
    obtain ⟨N, hN⟩ := D.sep (I + 1) hK (isCompact_Icc.image hβ.continuous (s := Icc (0 : ℝ) 1))
    have e1 := D.δdec (I + 1)
    have e2 := D.δpos (I + 1 + 1)
    refine ⟨k, hk, _, D.smooth (I + 1) N hβ, ?_, fun t ht => ⟨?_, ?_⟩⟩
    · have : D.lam (I + 1) (D.hub k) = 0 := by
        apply D.lz
        have := D.near 0 k o
        exact this.trans ((D.Cs 0).trans (by norm_num))
      simp only [hβ0]
      exact F_id (D.good (I + 1)) _ _ _ this
    · have h1 := (h t ht).1
      have h2 := D.near (I + 1) N (β t)
      linarith [d_tri g (α t) (β t) (D.stage (I + 1) N (β t))]
    · intro i hi hl q hq
      rcases Nat.lt_or_ge i (I + 1) with hi' | hi'
      · have h1 := (h t ht).2 i (by omega) hl q hq
        have h2 := D.near (I + 1) N (β t)
        have h3 := d_tri g (β t) (D.stage (I + 1) N (β t)) q
        linarith
      · obtain rfl : i = I + 1 := by omega
        have h1 := (h t ht).1
        have h4 : D.δ 0 ≤ 1 / 256 := D.Cs 0
        have := hN N le_rfl _ (mem_image_of_mem _ ht) (hl _ (by linarith [D.δpos (I + 1)])) q hq
        linarith

lemma step (n : ℕ) (K : Set M) (hK : IsCompact K) (ho : o ∈ K) (kmin : ℕ) (p : M) :
    ∃ k ≥ kmin, ∃ β : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 β ∧ β 0 = D.hub k ∧ d g p (β 1) ≤ 1 / 64 ∧
      (∀ y, ∀ i ≤ n, (∀ z, d g y z < 1 / 32 → D.lam i z = 1) → ∀ t ∈ Icc (0 : ℝ) 1, d g y (β t) < 1 / 128 →
        ∀ q ∈ K, D.s i / (4 * D.C i) ≤ d g (β t) q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, β t ∉ K) ∧
      ∃ N, ∃ η > 0, ∀ k' ≥ N, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, η ≤ d g (D.star k' r) (β t) := by
  obtain ⟨α, h0, h1, hα, -⟩ := exists_path g (lt_add_one (d g o p))
  choose ι hι using D.cov
  obtain ⟨t, ht⟩ := (isCompact_Icc.image hα.continuous (s := Icc (0 : ℝ) 1)).elim_finite_subcover
    (fun y : M => {z | d g y z < 1 / 64}) (fun y => isOpen_ball g y _)
    (fun y _ => mem_iUnion.2 ⟨y, by change d g y y < _; rw [d_self]; norm_num⟩)
  obtain ⟨k, hk, β, hβ, hβ0, h⟩ := D.push (max n (t.sup ι)) K hK kmin α hα h0
  have hd0 : D.δ 0 ≤ 1 / 256 := D.Cs 0
  have hκ : ∀ i, 2 * D.δ (i + 1) ≤ D.s i / (4 * D.C i) := fun i => by
    have h1 := D.dec i
    have h2 : D.s i / (4 * D.C i) = 2 * (D.s i / (8 * D.C i)) := by
      have := D.Cpos i; field_simp; ring
    unfold δ; linarith
  have hκ2 : ∀ i, D.s i / (2 * D.C i) = 2 * (D.s i / (4 * D.C i)) := fun i => by
    have := D.Cpos i; field_simp; norm_num
  have hdist : ∀ r ∈ Icc (0 : ℝ) 1, d g (α r) (β r) ≤ 1 / 128 := fun r hr => by
    linarith [(h r hr).1, D.δpos (max n (t.sup ι) + 1)]
  have hdisj : ∀ r ∈ Icc (0 : ℝ) 1, β r ∉ K := by
    intro r hr hrK
    have h3 := ht (mem_image_of_mem _ hr)
    simp only [mem_iUnion, exists_prop] at h3
    obtain ⟨y, hy, hyr⟩ := h3
    have hyr' : d g y (α r) < 1 / 64 := hyr
    have h4 := (h r hr).2 (ι y) ((Finset.le_sup hy).trans (le_max_right _ _))
      (fun z hz => hι y z (by linarith [d_tri g y (α r) z])) _ hrK
    rw [d_self] at h4
    have h5 := hκ (ι y)
    have h6 := hκ2 (ι y)
    have h7 := D.δpos (max n (t.sup ι) + 1)
    have h8 : 0 < D.s (ι y) / (4 * D.C (ι y)) := div_pos (D.spos _) (by have := D.Cpos (ι y); positivity)
    linarith
  refine ⟨k, hk, β, hβ, hβ0, ?_, ?_, hdisj, ?_⟩
  · rw [← h1]; exact (hdist 1 ⟨zero_le_one, le_rfl⟩).trans (by norm_num)
  · intro y i hi hl r hr hyr q hq
    have h4 := (h r hr).2 i (hi.trans (le_max_left _ _)) (fun z hz => hl z (by
      have e1 := d_tri g y (β r) z
      have e2 := d_tri g (β r) (α r) z
      have e3 := hdist r hr
      rw [d_comm] at e3
      linarith)) q hq
    have h5 := hκ i
    have h6 := hκ2 i
    have h7 := D.δpos (max n (t.sup ι) + 1)
    linarith
  · have hg := D.good 0
    rw [D.c0] at hg
    obtain ⟨N, η, hη, h9⟩ := star_sep hg (D.hC 0) (D.spos 0) (D.sτ 0) ((D.Cs 0).trans (by norm_num)) D.on
      (isCompact_Icc.image hβ.continuous (s := Icc (0 : ℝ) 1)) (by
        rintro ⟨r, hr, hro⟩
        exact hdisj r hr (hro ▸ ho))
    exact ⟨N, η, hη, fun k' hk' r hr r' hr' => h9 k' hk' r hr _ (mem_image_of_mem _ hr')⟩

lemma star_path (k : ℕ) : ∃ om : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 om ∧ om 0 = o ∧ om 1 = D.hub k ∧
    len g om 0 1 ≤ 1 ∧ ∀ t, ∃ r ∈ Icc (0 : ℝ) 1, om t = D.star k r := by
  have hg := D.good 0
  rw [D.c0] at hg
  have hn : ‖extChartAt 𝓘(ℝ, H) (D.x 0) o + D.s 0 • D.e k - extChartAt 𝓘(ℝ, H) (D.x 0) o‖ = D.s 0 := by
    rw [add_sub_cancel_left, norm_smul, D.on.1 k, mul_one, Real.norm_of_nonneg (D.spos 0).le]
  obtain ⟨-, om, hom, e0, e1, hl, hr⟩ := hg.2.2 o (by rw [d_self]; norm_num) _ (by rw [hn]; exact D.sτ 0)
  refine ⟨om, hom, e0, ?_, ?_, fun t => ?_⟩
  · rw [e1]
    have h1 : d g o o < 1 / 4 := by rw [d_self]; norm_num
    simp only [hub, stage, F, D.c0, h1, if_true, D.l0, mul_one]
  · rw [hn] at hl
    linarith [D.Cs 0]
  · obtain ⟨r, hr1, hr2⟩ := hr t
    refine ⟨r, hr1, ?_⟩
    rw [hr2, add_sub_cancel_left]; rfl

end Dat

/-- the highways -/
theorem arcs (hH : ¬ FiniteDimensional ℝ H) {g : Met H M} (hg : Good g) (o : M) (p : ℕ → M) :
    ∃ β om : ℕ → ℝ → M, (∀ n, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 (β n)) ∧
      (∀ n, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 (om n)) ∧ (∀ n, om n 0 = o) ∧ (∀ n, om n 1 = β n 0) ∧
      (∀ n, len g (om n) 0 1 ≤ 1) ∧ (∀ n, d g (p n) (β n 1) ≤ 1 / 64) ∧
      (∀ y, ∃ r > 0, ∃ N, ∀ n ≥ N, ∀ m < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        d g y (β n t) < r → r ≤ d g y (β m t')) ∧
      (∀ n, ∀ m < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, β n t ≠ β m t') ∧
      (∀ n, ∃ η > 0, ∀ m ≠ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, η ≤ d g (om m t) (β n t')) := by
  obtain ⟨D⟩ := exists_dat hH hg o
  choose om w1 w2 w3 w4 w5 using D.star_path
  let St := {K : Set M // IsCompact K ∧ o ∈ K} × ℕ
  choose k k1 β b1 b2 b3 b4 b5 N η hη b6 using fun (n : ℕ) (S : St) =>
    D.step n S.1.1 S.1.2.1 S.1.2.2 S.2 (p n)
  let nx : ℕ → St → St := fun n S =>
    (⟨S.1.1 ∪ (β n S '' Icc 0 1 ∪ om (k n S) '' Icc 0 1),
      S.1.2.1.union ((isCompact_Icc.image (b1 n S).continuous).union (isCompact_Icc.image (w1 _).continuous)),
      Or.inl S.1.2.2⟩, max S.2 (N n S))
  let st : ℕ → St := fun n => Nat.rec (⟨{o}, isCompact_singleton, rfl⟩, 0) nx n
  have hst : ∀ n, st (n + 1) = nx n (st n) := fun n => rfl
  have hK1 : ∀ n, (st n).1.1 ⊆ (st (n + 1)).1.1 := fun n => by rw [hst]; exact subset_union_left
  have hKm : Monotone fun n => (st n).1.1 := monotone_nat_of_le_succ hK1
  have hNm : Monotone fun n => (st n).2 := monotone_nat_of_le_succ fun n => by
    rw [hst]; exact le_max_left _ _
  have hA : ∀ m n, m < n → ∀ t ∈ Icc (0 : ℝ) 1, β m (st m) t ∈ (st n).1.1 := fun m n hmn t ht =>
    hKm (Nat.succ_le_of_lt hmn) (by
      change _ ∈ (st (m + 1)).1.1
      rw [hst]; exact Or.inr (Or.inl (mem_image_of_mem _ ht)))
  have hW : ∀ m n, m < n → ∀ t ∈ Icc (0 : ℝ) 1, om (k m (st m)) t ∈ (st n).1.1 := fun m n hmn t ht =>
    hKm (Nat.succ_le_of_lt hmn) (by
      change _ ∈ (st (m + 1)).1.1
      rw [hst]; exact Or.inr (Or.inr (mem_image_of_mem _ ht)))
  have hNN : ∀ m n, m < n → N m (st m) ≤ k n (st n) := fun m n hmn => by
    refine le_trans ?_ (k1 n (st n))
    refine le_trans ?_ (hNm (Nat.succ_le_of_lt hmn))
    change _ ≤ (st (m + 1)).2
    rw [hst]; exact le_max_right _ _
  refine ⟨fun n => β n (st n), fun n => om (k n (st n)), fun n => b1 _ _, fun n => w1 _, fun n => w2 _,
    fun n => (w3 _).trans (b2 _ _).symm, fun n => w4 _, fun n => b3 _ _, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨i, hi⟩ := D.cov y
    have hκ : 0 < D.s i / (4 * D.C i) := div_pos (D.spos _) (by have := D.Cpos i; positivity)
    refine ⟨min (1 / 128) (D.s i / (4 * D.C i) / 2), by positivity, i, fun n hn m hmn t ht t' ht' h => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 := b4 n (st n) y i hn hi t ht (h.trans_le (min_le_left _ _)) _ (hA m n hmn t' ht')
    have h2 := h.trans_le (min_le_right _ _)
    have h3 := hcon.trans_le (min_le_right _ _)
    have h4 := d_tri g (β n (st n) t) y (β m (st m) t')
    rw [d_comm g _ y] at h4
    linarith
  · intro n m hmn t ht t' ht' h
    have h' : β n (st n) t = β m (st m) t' := h
    exact b5 n (st n) t ht (by rw [h']; exact hA m n hmn t' ht')
  · intro n
    have hAc : IsCompact (β n (st n) '' Icc 0 1) := isCompact_Icc.image (b1 _ _).continuous
    -- positive distance to the compact set of earlier ones
    obtain ⟨η', hη', h'⟩ : ∃ η' > 0, ∀ q ∈ (st n).1.1, ∀ t ∈ Icc (0 : ℝ) 1, η' ≤ d g q (β n (st n) t) := by
      have hc : Continuous (fun q : M × M => d g q.1 q.2) := by
        rw [continuous_iff_continuousAt]
        rintro ⟨a, b⟩
        rw [Metric.continuousAt_iff']
        intro ε hε
        have e1 := (d_nhds g a (half_pos hε))
        have e2 := (d_nhds g b (half_pos hε))
        filter_upwards [e1.prod_nhds e2] with q hq
        rw [Real.dist_eq, abs_lt]
        have f1 := d_tri g q.1 a q.2
        have f2 := d_tri g a b q.2
        have f3 := d_tri g a q.1 b
        have f4 := d_tri g q.1 q.2 b
        rw [d_comm g q.1 a] at f1
        rw [d_comm g q.2 b] at f4
        constructor <;> linarith [hq.1, hq.2]
      have hcomp := (st n).1.2.1.prod hAc
      obtain ⟨q, hq, hmin⟩ := hcomp.exists_isMinOn
        ⟨(o, β n (st n) 0), (st n).1.2.2, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩ hc.continuousOn
      refine ⟨d g q.1 q.2, ?_, fun a ha t ht => hmin (show (a, β n (st n) t) ∈ _ from ⟨ha, mem_image_of_mem _ ht⟩)⟩
      obtain ⟨t, ht, htq⟩ := hq.2
      have hne : q.2 ≠ q.1 := fun h => b5 n (st n) t ht (by rw [htq, h]; exact hq.1)
      obtain ⟨r, hr, h⟩ := nhds_d g (isOpen_compl_singleton.mem_nhds hne.symm)
      by_contra hcon
      push Not at hcon
      exact h q.2 (by linarith) rfl
    refine ⟨min η' (η n (st n)), lt_min hη' (hη _ _), fun m hmn t ht t' ht' => ?_⟩
    rcases Nat.lt_or_gt_of_ne hmn with h | h
    · exact (min_le_left _ _).trans (h' _ (hW m n h t ht) t' ht')
    · obtain ⟨r, hr, hrt⟩ := w5 (k m (st m)) t
      refine (min_le_right _ _).trans ?_
      simp only [hrt]
      exact b6 n (st n) _ (hNN n m h) r hr t' ht'

end Arcs
end
end OMA.P_mo_464786

namespace OMA.P_mo_464786
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

universe u v
noncomputable section

/-- profile of the conformal factor -/
def prof (r c x : ℝ) : ℝ :=
  min (c + (1 / r - c) * min 1 (3 * x / r)) (1 + (1 / r - 1) * min 1 (max 0 (3 - 3 * x / r)))

section Prof
variable {r c x : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
include hr

lemma prof_cont : Continuous (prof r c) := by unfold prof; fun_prop

include hr1 hc hc1

lemma one_le_inv' : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith

lemma prof_out (hx : r ≤ x) : prof r c x = 1 := by
  have h1 := one_le_inv' hr hr1 hc hc1
  have h2 : 3 ≤ 3 * x / r := by rw [le_div_iff₀ hr]; linarith
  unfold prof
  rw [min_eq_left (show (1 : ℝ) ≤ 3 * x / r by linarith), max_eq_left (by linarith),
    min_eq_right (zero_le_one), min_eq_right (by linarith)]
  ring

lemma prof_zero : prof r c 0 = c := by
  have h1 := one_le_inv' hr hr1 hc hc1
  unfold prof
  simp only [mul_zero, zero_div, sub_zero]
  rw [min_eq_right (zero_le_one), min_eq_left (show (1 : ℝ) ≤ max 0 3 by norm_num), min_eq_left (by linarith)]
  ring

lemma prof_le (hx : 0 ≤ x) : prof r c x ≤ 1 / r := by
  have h1 := one_le_inv' hr hr1 hc hc1
  refine (min_le_right _ _).trans ?_
  have : (1 / r - 1) * min 1 (max 0 (3 - 3 * x / r)) ≤ (1 / r - 1) * 1 :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
  linarith

lemma prof_ge (hx : 0 ≤ x) : c ≤ prof r c x := by
  have h1 := one_le_inv' hr hr1 hc hc1
  apply le_min
  · have : 0 ≤ (1 / r - c) * min 1 (3 * x / r) := mul_nonneg (by linarith) (by positivity)
    linarith
  · have : 0 ≤ (1 / r - 1) * min 1 (max 0 (3 - 3 * x / r)) := mul_nonneg (by linarith) (by positivity)
    linarith

lemma prof_ge_one (hx : r / 3 ≤ x) : 1 ≤ prof r c x := by
  have h1 := one_le_inv' hr hr1 hc hc1
  apply le_min
  · rw [min_eq_left (by rw [le_div_iff₀ hr]; linarith)]; linarith
  · have : 0 ≤ (1 / r - 1) * min 1 (max 0 (3 - 3 * x / r)) := mul_nonneg (by linarith) (by positivity)
    linarith

lemma prof_shell (hx : r / 3 ≤ x) (hx2 : x ≤ 2 * r / 3) : 1 / r ≤ prof r c x := by
  apply le_min
  · rw [min_eq_left (by rw [le_div_iff₀ hr]; linarith)]; linarith
  · have : 3 * x / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
    rw [min_eq_left ((show (1 : ℝ) ≤ 3 - 3 * x / r by linarith).trans (le_max_right _ _))]; linarith

end Prof

section Final
variable {H : Type u} {M : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]

lemma len_le_mul' (g g' : Met H M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ) {a b c : ℝ}
    (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, ∀ v, nrm g' (γ t) v ≤ c * nrm g (γ t) v) :
    len g' γ a b ≤ c * len g γ a b := by
  unfold len
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab ((spd_cont g' hγ).intervalIntegrable _ _)
    ((continuous_const.mul (spd_cont g hγ)).intervalIntegrable _ _) fun t ht => h t ht _

variable [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]

lemma cpl_of_cmp {g g' : Met H M} (hg : Cpl g) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ a, ∃ c > 0, ∀ x, d g' a x < ε → ∀ v, c * nrm g x v ≤ nrm g' x v) : Cpl g' := by
  intro u hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hcx⟩ := h (u N)
  apply hg u
  intro η hη
  obtain ⟨N', hN'⟩ := hu (min (ε / 2) (c * η)) (by positivity)
  refine ⟨max N N', fun m hm n hn => ?_⟩
  obtain ⟨γ, e0, e1, hγ, hl⟩ := exists_path g' (hN' m (le_of_max_le_right hm) n (le_of_max_le_right hn))
  have h1 := hN N le_rfl m (le_of_max_le_left hm)
  have h2 := len_le_mul g' g hγ (c := c⁻¹) zero_le_one (fun t ht v => by
    have h3 := d_le_of_path g' hγ ht
    rw [e0] at h3
    have h4 := hcx (γ t) (by linarith [d_tri g' (u N) (u m) (γ t), min_le_left (ε / 2) (c * η)]) v
    rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith)
  have h5 := d_le_len g hγ (zero_le_one (α := ℝ))
  rw [e0, e1] at h5
  refine (h5.trans h2).trans_lt ?_
  rw [inv_mul_eq_div, div_lt_iff₀ hc]
  linarith [min_le_right (ε / 2) (c * η)]

/-- distance to an arc -/
lemma arc_dist (g : Met H M) {β : ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 β) :
    ∃ δ : M → ℝ, (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, δ x ≤ d g x (β t)) ∧
      (∀ x, ∃ t ∈ Icc (0 : ℝ) 1, δ x = d g x (β t)) ∧ ∀ x y, δ y ≤ δ x + d g x y := by
  have h : ∀ x, ∃ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, d g x (β t) ≤ d g x (β t') := fun x => by
    obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩
      ((d_cont g x).comp hβ.continuous).continuousOn
    exact ⟨t, ht, fun t' ht' => h ht'⟩
  choose t ht h using h
  refine ⟨fun x => d g x (β (t x)), fun x s hs => h x s hs, fun x => ⟨t x, ht x, rfl⟩, fun x y => ?_⟩
  have h1 := h y (t x) (ht x)
  have h2 := d_tri g y x (β (t x))
  rw [d_comm g y x] at h2
  linarith

theorem final (g : Met H M) (hcpl : Cpl g) (o : M) (p : ℕ → M) (hp : DenseRange p) (β om : ℕ → ℝ → M)
    (h1 : ∀ n, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 (β n)) (h2 : ∀ n, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 (om n))
    (h3 : ∀ n, om n 0 = o) (h4 : ∀ n, om n 1 = β n 0) (h5 : ∀ n, len g (om n) 0 1 ≤ 1)
    (h6 : ∀ n, d g (p n) (β n 1) ≤ 1 / 64)
    (T1 : ∀ y, ∃ r > 0, ∃ N, ∀ n ≥ N, ∀ m < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        d g y (β n t) < r → r ≤ d g y (β m t'))
    (T2 : ∀ n, ∀ m < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, β n t ≠ β m t')
    (T3 : ∀ n, ∃ η > 0, ∀ m ≠ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, η ≤ d g (om m t) (β n t')) :
    ∃ g' : Met H M, Cpl g' ∧ ∀ x y, d g' x y ≤ 32 := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  choose δ d1 d2 d3 using fun n => arc_dist g (h1 n)
  have dnn : ∀ n x, 0 ≤ δ n x := fun n x => by
    obtain ⟨t, -, h⟩ := d2 n x; rw [h]; exact d_nonneg _ _ _
  have dc : ∀ n, Continuous (δ n) := fun n => lip_cont g zero_lt_one fun x y => by
    rw [abs_le]
    have e1 := d3 n x y
    have e2 := d3 n y x
    rw [d_comm g y x] at e2
    constructor <;> linarith
  have dz : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, δ n (β n t) = 0 := fun n t ht => le_antisymm
    ((d1 n _ t ht).trans (d_self g _).le) (dnn _ _)
  have T2' : ∀ n m, m ≠ n → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, β n t ≠ β m t' := by
    intro n m hmn t ht t' ht'
    rcases Nat.lt_or_gt_of_ne hmn with h | h
    · exact T2 n m h t ht t' ht'
    · exact (T2 m n h t' ht' t ht).symm
  -- positivity of the distance to other arcs
  have dpos : ∀ n x, (∀ t ∈ Icc (0 : ℝ) 1, x ≠ β n t) → 0 < δ n x := by
    intro n x hx
    obtain ⟨t, ht, h⟩ := d2 n x
    rw [h]
    obtain ⟨r, hr, hr'⟩ := nhds_d g (isOpen_compl_singleton.mem_nhds (hx t ht))
    by_contra hcon
    push Not at hcon
    exact hr' (β n t) (by linarith) rfl
  -- pointwise separation
  have sep1 : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, ∀ m ≠ n, r ≤ δ m (β n t) := by
    intro n t ht
    obtain ⟨r, hr, N, hN⟩ := T1 (β n t)
    have hfin : ∃ r' > 0, ∀ m < N, m ≠ n → r' ≤ δ m (β n t) := by
      clear hN
      induction N with
      | zero => exact ⟨1, one_pos, fun m hm => by omega⟩
      | succ N ih =>
        obtain ⟨r', hr', h⟩ := ih
        by_cases hNn : N = n
        · exact ⟨r', hr', fun m hm hmn => h m (by omega) hmn⟩
        · have := dpos N (β n t) fun t' ht' => T2' n N hNn t ht t' ht'
          refine ⟨min r' (δ N (β n t)), lt_min hr' this, fun m hm hmn => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | h'
          · exact (min_le_left _ _).trans (h m h' hmn)
          · subst h'; exact min_le_right _ _
    obtain ⟨r', hr', h⟩ := hfin
    refine ⟨min r r', lt_min hr hr', fun m hmn => ?_⟩
    by_cases hmN : m < N
    · exact (min_le_right _ _).trans (h m hmN hmn)
    · obtain ⟨t', ht', e⟩ := d2 m (β n t)
      refine (min_le_left _ _).trans ?_
      rw [e]
      rcases Nat.lt_or_gt_of_ne hmn with h' | h'
      · exact hN n (by omega) m h' t ht t' ht' (by rw [d_self]; exact hr)
      · by_contra hcon
        push Not at hcon
        have := hN m (by omega) n h' t' ht' t ht hcon
        rw [d_self] at this
        linarith
  have sep2 : ∀ n, ∃ ζ > 0, ∀ m ≠ n, ∀ t ∈ Icc (0 : ℝ) 1, ζ ≤ δ m (β n t) := by
    intro n
    choose! r hr hrm using sep1 n
    obtain ⟨T, hTs, hT⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc (0 : ℝ) 1)
      (fun t => {s | d g (β n t) (β n s) < r t / 2}) (fun t ht =>
        ((isOpen_ball g (β n t) (r t / 2)).preimage (h1 n).continuous).mem_nhds
          (by change d g _ _ < _; rw [d_self]; exact half_pos (hr t ht)))
    have hTne : T.Nonempty := by
      rcases T.eq_empty_or_nonempty with h | h
      · subst h; have := hT i0; simp at this
      · exact h
    refine ⟨T.inf' hTne fun t => r t / 2, (Finset.lt_inf'_iff _).2 fun t ht => half_pos (hr t (hTs t ht)),
      fun m hmn t ht => ?_⟩
    have h7 := hT ht
    simp only [mem_iUnion, exists_prop] at h7
    obtain ⟨s, hs, hst⟩ := h7
    have hst' : d g (β n s) (β n t) < r s / 2 := hst
    refine (Finset.inf'_le _ hs).trans ?_
    have h8 := hrm s (hTs s hs) m hmn
    have h9 := d3 m (β n t) (β n s)
    rw [d_comm] at h9
    linarith
  choose ζ hζ hζ' using sep2
  choose η hη hη' using T3
  let r : ℕ → ℝ := fun n => min (min (ζ n / 8) (η n / 4)) (1 / (n + 1))
  have hr : ∀ n, 0 < r n := fun n => lt_min (lt_min (by linarith [hζ n]) (by linarith [hη n])) (by positivity)
  have hr1 : ∀ n, r n ≤ 1 := fun n => (min_le_right _ _).trans (by
    rw [div_le_iff₀ (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hrζ : ∀ n, 8 * r n ≤ ζ n := fun n => by
    have := (min_le_left _ _ : r n ≤ min (ζ n / 8) (η n / 4)).trans (min_le_left _ _); linarith
  have hrη : ∀ n, 4 * r n ≤ η n := fun n => by
    have := (min_le_left _ _ : r n ≤ min (ζ n / 8) (η n / 4)).trans (min_le_right _ _); linarith
  -- the tubes are disjoint
  have disj : ∀ n m, m ≠ n → ∀ x, δ n x < 4 * r n → 4 * r m ≤ δ m x := by
    have aux : ∀ n m, m ≠ n → r m ≤ r n → ∀ x, δ n x < 4 * r n → δ m x < 4 * r m → False := by
      intro n m hmn hle x hx hx'
      obtain ⟨t, ht, e⟩ := d2 n x
      have e1 := hζ' n m hmn t ht
      have e2 := d3 m x (β n t)
      rw [← e] at e2
      linarith [hrζ n]
    intro n m hmn x hx
    by_contra hcon
    push Not at hcon
    rcases le_total (r m) (r n) with h | h
    · exact aux n m hmn h x hx hcon
    · exact aux m n hmn.symm h x hcon hx
  -- local finiteness of the tubes
  have lf : ∀ y, ∃ s > 0, ∃ N, ∀ n ≥ N, ∀ x, d g y x < s → 4 * r n < δ n x := by
    intro y
    obtain ⟨s, hs, N, hN⟩ := T1 y
    have h7 : ∃ N', ∀ n ≥ N', ∀ t ∈ Icc (0 : ℝ) 1, s ≤ d g y (β n t) := by
      by_cases hex : ∃ n ≥ N, ∃ t ∈ Icc (0 : ℝ) 1, d g y (β n t) < s
      · obtain ⟨n, hn, t, ht, h⟩ := hex
        refine ⟨n + 1, fun m hm t' ht' => ?_⟩
        by_contra hcon
        push Not at hcon
        have := hN m (by omega) n (by omega) t' ht' t ht hcon
        linarith
      · push Not at hex
        exact ⟨N, hex⟩
    obtain ⟨N', hN'⟩ := h7
    obtain ⟨N'', hN''⟩ := exists_nat_one_div_lt (show 0 < s / 8 by positivity)
    refine ⟨s / 2, half_pos hs, max N' N'', fun n hn x hx => ?_⟩
    obtain ⟨t, ht, e⟩ := d2 n x
    have e1 := hN' n (le_of_max_le_left hn) t ht
    have e2 := d_tri g y x (β n t)
    have e3 : r n < s / 8 := by
      refine (min_le_right _ _).trans_lt (lt_of_le_of_lt ?_ hN'')
      apply one_div_le_one_div_of_le (by positivity)
      have : (N'' : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      linarith
    rw [e]; linarith
  let L : ℕ → ℝ := fun n => len g (β n) 0 1
  have hL : ∀ n, 0 ≤ L n := fun n => len_nonneg _ _ zero_le_one
  let c : ℕ → ℝ := fun n => 1 / (1 + L n)
  have hc : ∀ n, 0 < c n := fun n => by have := hL n; positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    have := hL n
    change 1 / (1 + L n) ≤ 1
    rw [div_le_iff₀ (by positivity)]; linarith
  let ψ : M → ℝ := fun x => 1 + ∑ᶠ n, (prof (r n) (c n) (δ n x) - 1)
  have out : ∀ n x, r n ≤ δ n x → prof (r n) (c n) (δ n x) - 1 = 0 := fun n x h => by
    rw [prof_out (hr n) (hr1 n) (hc n) (hc1 n) h, sub_self]
  have ψ1 : ∀ n x, δ n x < 4 * r n → ψ x = prof (r n) (c n) (δ n x) := by
    intro n x hx
    change 1 + ∑ᶠ n, (prof (r n) (c n) (δ n x) - 1) = _
    rw [finsum_eq_single _ n fun m hm => out m x (by linarith [disj n m hm x hx, hr m])]
    ring
  have ψ0 : ∀ x, (∀ n, r n ≤ δ n x) → ψ x = 1 := by
    intro x hx
    change 1 + ∑ᶠ n, (prof (r n) (c n) (δ n x) - 1) = _
    rw [finsum_congr fun n => out n x (hx n), finsum_zero, add_zero]
  have ψc : Continuous ψ := by
    apply continuous_const.add
    apply continuous_finsum
    · exact fun n => ((prof_cont (hr n)).comp (dc n)).sub continuous_const
    · intro y
      obtain ⟨s, hs, N, hN⟩ := lf y
      refine ⟨{x | d g y x < s}, d_nhds g y hs, (finite_Iio N).subset ?_⟩
      rintro n ⟨x, hx1, hx2⟩
      by_contra hcon
      simp only [mem_Iio, not_lt] at hcon
      exact hx1 (out n x (by linarith [hN n hcon x hx2, hr n]))
  have ψpos : ∀ x, 0 < ψ x := by
    intro x
    by_cases h : ∃ n, δ n x < r n
    · obtain ⟨n, hn⟩ := h
      rw [ψ1 n x (by linarith [hr n])]
      exact (hc n).trans_le (prof_ge (hr n) (hr1 n) (hc n) (hc1 n) (dnn n x))
    · push Not at h
      rw [ψ0 x h]; exact one_pos
  obtain ⟨g', hg'⟩ := conf g ψ ψc ψpos
  have up : ∀ x, ∀ B, ψ x ≤ B → ∀ v, nrm g' x v ≤ 2 * B * nrm g x v := fun x B hB v =>
    (hg' x v).2.trans (mul_le_mul_of_nonneg_right (by linarith) (nrm_nonneg _ _ _))
  have low : ∀ x, ∀ B, B ≤ ψ x → ∀ v, B * nrm g x v ≤ nrm g' x v := fun x B hB v =>
    (mul_le_mul_of_nonneg_right hB (nrm_nonneg _ _ _)).trans (hg' x v).1
  -- (B1) from a tube to its arc
  have B1 : ∀ n x, δ n x ≤ r n → ∃ t ∈ Icc (0 : ℝ) 1, d g' x (β n t) ≤ 4 := by
    intro n x hx
    obtain ⟨t, ht, e⟩ := d2 n x
    obtain ⟨γ, e0, e1, hγ, hl⟩ := exists_path g (show d g x (β n t) < 2 * r n by linarith [hr n])
    refine ⟨t, ht, ?_⟩
    have h7 := d_le_path g g' hγ (zero_le_one (α := ℝ)) (c := 2 * (1 / r n))
      (by have := hr n; positivity) (fun s hs => up _ _ (by
        have h8 := d_le_of_path g hγ hs
        rw [e0] at h8
        have h9 := d3 n x (γ s)
        rw [ψ1 n _ (by linarith [hr n])]
        exact prof_le (hr n) (hr1 n) (hc n) (hc1 n) (dnn _ _))) hl.le
    rw [e0, e1] at h7
    refine h7.trans (le_of_eq ?_)
    have := (hr n).ne'
    field_simp; norm_num
  -- (B2) first hit
  have hE : IsClosed {x | ∃ n, δ n x ≤ r n} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨s, hs, N, hN⟩ := lf y
    have hfin : ∀ᶠ x in 𝓝 y, ∀ n ∈ Iio N, r n < δ n x := by
      rw [eventually_all_finite (finite_Iio N)]
      intro n _
      apply (dc n).continuousAt.eventually_const_lt
      by_contra hcon; push Not at hcon
      exact hy ⟨n, hcon⟩
    filter_upwards [hfin, d_nhds g y hs] with x hx1 hx2
    rintro ⟨n, hn⟩
    by_cases hnN : n < N
    · linarith [hx1 n hnN]
    · linarith [hN n (not_lt.1 hnN) x hx2, hr n]
  have B2 : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) 1 γ → len g γ 0 1 ≤ 1 → (∃ n, δ n (γ 1) ≤ r n) →
      ∃ n, ∃ s ∈ Icc (0 : ℝ) 1, δ n (γ s) ≤ r n ∧ d g' (γ 0) (γ s) ≤ 2 := by
    intro γ hγ hl hend
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' {x | ∃ n, δ n x ≤ r n}) :=
      isCompact_Icc.inter_right (hE.preimage hγ.continuous)
    obtain ⟨s, ⟨hs, n, hn⟩, hmin⟩ := hcomp.exists_isLeast ⟨1, i1, hend⟩
    refine ⟨n, s, hs, hn, ?_⟩
    refine (d_le_len g' hγ hs.1).trans ?_
    have h7 := len_le_mul' g g' hγ (c := 2 * 1) hs.1 (fun t ht => up _ _ (le_of_eq (ψ0 _ fun m => by
      by_contra hcon
      push Not at hcon
      have h9 : t ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' {x | ∃ n, δ n x ≤ r n} :=
        ⟨⟨ht.1.le, ht.2.le.trans hs.2⟩, m, hcon.le⟩
      exact absurd (hmin h9) (not_le.2 ht.2))))
    have h8 := len_sub_le g hγ (le_refl (0 : ℝ)) hs.1 hs.2
    linarith
  -- (B3) along the arcs
  have B3 : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, d g' (β n 0) (β n t) ≤ 2 := by
    intro n t ht
    have h7 := d_le_path g g' (h1 n) ht.1 (c := 2 * c n) (by have := hc n; positivity)
      (fun s hs => up _ _ (by
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        rw [ψ1 n _ (by rw [dz n s hs']; linarith [hr n]), dz n s hs',
          prof_zero (hr n) (hr1 n) (hc n) (hc1 n)]))
      (len_sub_le g (h1 n) (le_refl (0 : ℝ)) ht.1 ht.2)
    refine h7.trans ?_
    change 2 * (1 / (1 + L n)) * L n ≤ 2
    have := hL n
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have B4 : ∀ x, ∃ n, d g' x (β n 0) ≤ 8 := by
    intro x
    obtain ⟨n, hn⟩ := hp.exists_mem_open (isOpen_ball g x (1 / 2)) ⟨x, by change d g x x < _; rw [d_self]; norm_num⟩
    have hn' : d g x (p n) < 1 / 2 := hn
    obtain ⟨γ, e0, e1, hγ, hl⟩ := exists_path g (show d g x (β n 1) < 1 by
      linarith [d_tri g x (p n) (β n 1), h6 n])
    obtain ⟨m, s, hs, hm, hds⟩ := B2 γ hγ hl.le ⟨n, by rw [e1, dz n 1 i1]; exact (hr n).le⟩
    obtain ⟨t, ht, hdt⟩ := B1 m _ hm
    refine ⟨m, ?_⟩
    have h7 := B3 m t ht
    rw [d_comm] at h7
    rw [e0] at hds
    linarith [d_tri g' x (γ s) (β m t), d_tri g' x (β m t) (β m 0)]
  have B5 : ∀ n, d g' o (β n 0) ≤ 8 := by
    intro n
    obtain ⟨m, s, hs, hm, hds⟩ := B2 (om n) (h2 n) (h5 n) ⟨n, by rw [h4, dz n 0 i0]; exact (hr n).le⟩
    have hmn : m = n := by
      by_contra hne
      obtain ⟨t, ht, e⟩ := d2 m (om n s)
      have := hη' m n (fun h => hne h.symm) s hs t ht
      linarith [hrη m, hr m]
    subst hmn
    obtain ⟨t, ht, hdt⟩ := B1 m _ hm
    have h7 := B3 m t ht
    rw [d_comm] at h7
    rw [h3] at hds
    linarith [d_tri g' o (om m s) (β m t), d_tri g' o (β m t) (β m 0)]
  have B6 : ∀ x, d g' o x ≤ 16 := by
    intro x
    obtain ⟨n, hn⟩ := B4 x
    rw [d_comm] at hn
    linarith [d_tri g' o (β n 0) x, B5 n]
  refine ⟨g', ?_, fun x y => ?_⟩
  swap
  · have e1 := B6 x
    rw [d_comm] at e1
    linarith [d_tri g' x o y, B6 y]
  -- completeness
  have cross : ∀ n x y, δ n x ≤ r n / 3 → 2 * r n / 3 ≤ δ n y → 1 / 3 ≤ d g' x y := by
    intro n x y hx hy
    by_contra hcon
    push Not at hcon
    obtain ⟨γ, e0, e1, hγ, hl⟩ := exists_path g' hcon
    have hf : Continuous fun t => δ n (γ t) := (dc n).comp hγ.continuous
    have k2 : IsCompact (Icc (0 : ℝ) 1 ∩ {t | 2 * r n / 3 ≤ δ n (γ t)}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hf)
    obtain ⟨t2, ⟨ht2, ht2'⟩, hmin⟩ := k2.exists_isLeast ⟨1, i1, by rw [mem_setOf_eq, e1]; exact hy⟩
    have k1 : IsCompact (Icc (0 : ℝ) t2 ∩ {t | δ n (γ t) ≤ r n / 3}) :=
      isCompact_Icc.inter_right (isClosed_le hf continuous_const)
    obtain ⟨t1, ⟨ht1, ht1'⟩, hmax⟩ := k1.exists_isGreatest ⟨0, ⟨le_rfl, ht2.1⟩, by rw [mem_setOf_eq, e0]; exact hx⟩
    simp only [mem_setOf_eq] at ht1' ht2'
    have h7 := len_le_mul' g' g hγ (c := r n) ht1.2 (fun t ht v => by
      have f1 : r n / 3 ≤ δ n (γ t) := by
        by_contra hc'; push Not at hc'
        exact absurd (hmax ⟨⟨ht1.1.trans ht.1.le, ht.2.le⟩, hc'.le⟩) (not_le.2 ht.1)
      have f2 : δ n (γ t) ≤ 2 * r n / 3 := by
        by_contra hc'; push Not at hc'
        exact absurd (hmin ⟨⟨ht1.1.trans ht.1.le, ht.2.le.trans ht2.2⟩, hc'.le⟩) (not_le.2 ht.2)
      have f3 := low (γ t) (1 / r n) (by
        rw [ψ1 n _ (by linarith [hr n])]
        exact prof_shell (hr n) (hr1 n) (hc n) (hc1 n) f1 f2) v
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (hr n)] at f3
      linarith)
    have h8 := d_le_len g hγ ht1.2
    have h9 := d3 n (γ t1) (γ t2)
    have h10 := len_sub_le g' hγ ht1.1 ht1.2 ht2.2
    have h11 : r n / 3 ≤ r n * len g' γ t1 t2 := by linarith
    have h12 : r n * len g' γ t1 t2 < r n * (1 / 3) := by
      apply mul_lt_mul_of_pos_left _ (hr n); linarith
    linarith
  apply cpl_of_cmp hcpl (ε := 1 / 6) (by norm_num)
  intro a
  have big : ∀ x, (∀ n, r n / 3 ≤ δ n x) → 1 ≤ ψ x := by
    intro x hx
    by_cases h : ∃ n, δ n x < r n
    · obtain ⟨n, hn⟩ := h
      rw [ψ1 n x (by linarith [hr n])]
      exact prof_ge_one (hr n) (hr1 n) (hc n) (hc1 n) (hx n)
    · push Not at h
      rw [ψ0 x h]
  by_cases h : ∃ n x, d g' a x < 1 / 6 ∧ δ n x < r n / 3
  · obtain ⟨n, x0, hx0, hn⟩ := h
    refine ⟨c n, hc n, fun x hx => low x _ ?_⟩
    by_cases hx' : ∃ m, δ m x < r m / 3
    · obtain ⟨m, hm⟩ := hx'
      have hmn : m = n := by
        by_contra hne
        have e1 := disj m n (fun h => hne h.symm) x (by linarith [hr m])
        have e2 := cross n x0 x hn.le (by linarith [hr n])
        have e3 := d_tri g' x0 a x
        rw [d_comm g' x0 a] at e3
        linarith
      subst hmn
      rw [ψ1 m x (by linarith [hr m])]
      exact prof_ge (hr m) (hr1 m) (hc m) (hc1 m) (dnn m x)
    · push Not at hx'
      exact (hc1 n).trans (big x hx')
  · push Not at h
    exact ⟨1, one_pos, fun x hx => low x 1 (big x fun n => h n x hx)⟩

theorem main_proof [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) : AdmitsCompleteBoundedMetric H M := by
  obtain ⟨g, hg⟩ := exists_good (H := H) (M := M)
  obtain ⟨o⟩ : Nonempty M := inferInstance
  obtain ⟨β, om, h1, h2, h3, h4, h5, h6, T1, T2, T3⟩ := arcs hH hg o (TopologicalSpace.denseSeq M)
  obtain ⟨g', h7, h8⟩ := final g hg.cpl o _ (TopologicalSpace.denseRange_denseSeq M) β om h1 h2 h3 h4 h5 h6 T1 T2 T3
  exact finish g' h7 32 h8

end Final
end
end OMA.P_mo_464786

theorem OMA.solution : type_of% @OMA.S_mo_464786.main := by
  intro H _ _ _ _ hH M _ _ _ _ _ _
  exact OMA.P_mo_464786.main_proof hH
