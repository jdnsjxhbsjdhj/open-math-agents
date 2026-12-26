import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1
-- Credit: @EugeneDraitsev
-- H2 := ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →     (∃ C : WilsonFamily g, WilsonRegularity C ∧       ∃ order : ℕ → ℕ, StrictMono order ∧       ∃ T : Hierarchy C,         C.Converges order (fun v => T.correlation none (T.project ∘ v))) →     ∃ C : WilsonFamily g, WilsonRegularity C ∧     ∃ order : ℕ → ℕ, StrictMono order ∧       ∃ T : Hierarchy C,         C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧         T.Reconstructed

/-!
# Local conditional averages and the freedom in Wilson reconstruction

H2 quantifies existentially over the family. We keep the original group, periods,
mesh, beta, Haar probability, Wilson laws and order of volumes. We may change
the token set and insertions. The final example realizes a scalar theory with
unbounded local fluctuations. The theorem scope proves explicitly that this
example fails both TraceTest and PositiveFiniteMassGap.

The block argument also applies to any prescribed continuum hierarchy.

* markov, rim_boundary. Resampling all links touching the stencil with their
  conditional Wilson weight leaves a function of its exterior rim only.
* finite_exchange, exact_exchange. On the support of a fixed separated test
  in a suitable box the relevant translated stencils are disjoint at fine mesh.
  The smeared sums agree exactly from then on, without a uniform bound.
* dispersion_pos, tile_varies. A plaquette has positive conditional variance
  at every fixed exterior, including on the one-site torus.
* general_freedom, arbitrary_diagonal, arbitrary_growth. For any regular family,
  prescribe conditional variance at each token, site, mesh and volume. Retain the
  same conditional means and separated limits. Every proposed magnitude bound
  can be violated simultaneously in one choice of family.
* retain_full. If an interacting solution exists this operation preserves its
  continuum data, including the complete spectral resolution.

We reuse the scalar reference theory and the Riemann-sum estimates from the
earlier H3. The block, separation and variance arguments below are independent
of a weak-coupling asymptotic or a flat-connection estimate.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L30-L982 (via LTS Wiki)
noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

abbrev Index (n : ℕ) := Σ _ : Fin n, Axis

/-- Flattened real coordinates respect the normalizations of both Euclidean volumes. -/
def pack (n : ℕ) : (Index n → ℝ) ≃ᵐ Points n :=
  (MeasurableEquiv.toLp 2 (Index n → ℝ)).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).toMeasurableEquiv

theorem pack_preserves (n : ℕ) : MeasurePreserving (pack n) volume volume :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).measurePreserving.comp
    (PiLp.volume_preserving_toLp (Index n))

theorem pack_continuous (n : ℕ) : Continuous (pack n) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).continuous.comp
    (PiLp.homeomorph 2 (fun _ : Index n => ℝ)).symm.continuous

theorem pack_coord {n : ℕ} (u : Index n → ℝ) (i : Fin n) (a : Axis) :
    pack n u i a = u ⟨i,a⟩ := rfl

/-- The measure on configurations, read as the usual product of spacetime measures. -/
theorem tuple_preserves (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → Spacetime)) volume volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → Spacetime)).trans (pack n).symm
  have he : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, Eq.symm (Measure.pi_eq (μ := fun _ : Index n => (volume : Measure ℝ)) ?_)⟩
    intro s hs
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    let t := fun i : Fin n => univ.pi (fun a : Axis => s ⟨i,a⟩)
    have hpre : e ⁻¹' univ.pi s =
        univ.pi (fun i => (WithLp.ofLp : Spacetime → Axis → ℝ) ⁻¹' t i) := by
      ext w
      simp only [mem_preimage, mem_univ_pi, t]
      exact ⟨fun h i a => h ⟨i,a⟩, fun h j => h j.1 j.2⟩
    rw [hpre, volume_pi_pi, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(PiLp.volume_preserving_ofLp Axis).measure_preimage
      (MeasurableSet.univ_pi (fun a => hs ⟨i,a⟩)).nullMeasurableSet, volume_pi_pi]
  exact ((he.trans (pack_preserves n)) : MeasurePreserving (e.trans (pack n)) volume volume)

theorem tensor_integral {n : ℕ} (f : Fin n → YangMills.TestFunction) :
    (∫ x, Hierarchy.tensorTest f x) = ∏ i, ∫ z : Spacetime, f i z := by
  rw [← (tuple_preserves n).integral_comp' (Hierarchy.tensorTest f)]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure Spacetime))
    (fun i => (f i : Spacetime → ℂ))

end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

section Grid
variable {ι : Type} [Fintype ι] {m : ℕ} [NeZero m]

def node (h : ℝ) (x : ι → ZMod m) : ι → ℝ := fun i => h * ((x i).valMinAbs : ℝ)

/-- The right endpoint convention also works for the half-period tie at an even modulus. -/
def cell (h : ℝ) (x : ι → ZMod m) : Set (ι → ℝ) :=
  univ.pi (fun i => Ioc (node h x i - h) (node h x i))

omit [NeZero m] in
lemma cell_measurable (h : ℝ) (x : ι → ZMod m) : MeasurableSet (cell h x) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

omit [NeZero m] in
lemma cell_volume (h : ℝ) (x : ι → ZMod m) :
    volume (cell h x) = ENNReal.ofReal h ^ Fintype.card ι := by
  rw [cell, volume_pi_pi]
  simp [Real.volume_Ioc]

omit [Fintype ι] in
lemma node_range {P h : ℝ} (hh : 0 < h) (hP : (m:ℝ) * h = P) (x : ι → ZMod m) (i : ι) :
    -P/2 < node h x i ∧ node h x i ≤ P/2 := by
  obtain ⟨hl,hu⟩ := ZMod.valMinAbs_mem_Ioc (x i)
  have hl' : -(m:ℝ) < ((x i).valMinAbs : ℝ) * 2 := by exact_mod_cast hl
  have hu' : ((x i).valMinAbs : ℝ) * 2 ≤ (m:ℝ) := by exact_mod_cast hu
  unfold node
  constructor
  · linarith [mul_lt_mul_of_pos_left hl' hh]
  · linarith [mul_le_mul_of_nonneg_left hu' hh.le]

omit [Fintype ι] [NeZero m] in
lemma cell_unique {h : ℝ} (hh : 0 < h) {x y : ι → ZMod m} {u : ι → ℝ}
    (hx : u ∈ cell h x) (hy : u ∈ cell h y) : x = y := by
  have aux {a b : ι → ZMod m} (ha : u ∈ cell h a) (hb : u ∈ cell h b) (i : ι) :
      (a i).valMinAbs ≤ (b i).valMinAbs := by
    by_contra! hlt
    have hc : ((b i).valMinAbs : ℝ) + 1 ≤ ((a i).valMinAbs : ℝ) := by
      exact_mod_cast (show (b i).valMinAbs + 1 ≤ (a i).valMinAbs by omega)
    have h1 := (ha i trivial).1
    have h2 := (hb i trivial).2
    unfold node at *
    linarith [mul_le_mul_of_nonneg_left hc hh.le]
  exact funext fun i => ZMod.injective_valMinAbs (le_antisymm (aux hx hy i) (aux hy hx i))

omit [Fintype ι] in
lemma cell_covers {P h : ℝ} (hh : 0 < h) (hP : (m:ℝ)*h = P)
    {u : ι → ℝ} (hu : ∀ i, -P/2 < u i ∧ u i + h ≤ P/2) :
    ∃ x : ι → ZMod m, u ∈ cell h x := by
  let k := fun i => ⌈u i / h⌉
  refine ⟨fun i => (k i : ZMod m), fun i _ => ?_⟩
  have h1 : u i ≤ (k i : ℝ)*h := (div_le_iff₀ hh).mp (Int.le_ceil _)
  have h2 : ((k i : ℝ) - 1)*h < u i := (lt_div_iff₀ hh).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
  have hl : -(m : ℝ) < (k i:ℝ)*2 := by
    apply lt_of_mul_lt_mul_right _ hh.le
    linarith [(hu i).1]
  have hr : (k i:ℝ)*2 ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_right _ hh
    linarith [(hu i).2]
  have he : (k i : ZMod m).valMinAbs = k i :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by exact_mod_cast hl, by exact_mod_cast hr⟩
  simp only [mem_Ioc, node, he]
  constructor <;> linarith

end Grid
end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

section
variable {ι : Type} [Fintype ι] {m : ℕ} [NeZero m]

def sample (h : ℝ) (A : (ι → ZMod m) → ℂ) (u : ι → ℝ) : ℂ :=
  ∑ x, (cell h x).indicator (fun _ => A x) u

lemma sample_value {h : ℝ} (hh : 0 < h) (A : (ι → ZMod m) → ℂ)
    {x : ι → ZMod m} {u : ι → ℝ} (hx : u ∈ cell h x) : sample h A u = A x := by
  rw [sample, Finset.sum_eq_single x, indicator_of_mem hx]
  · exact fun y _ hy => indicator_of_notMem (fun hu => hy (cell_unique hh hu hx)) _
  · simp

lemma sample_off {h : ℝ} (A : (ι → ZMod m) → ℂ)
    {u : ι → ℝ} (hx : ¬∃ x : ι → ZMod m, u ∈ cell h x) : sample h A u = 0 := by
  exact Finset.sum_eq_zero fun x _ => indicator_of_notMem (fun hu => hx ⟨x,hu⟩) _

omit [NeZero m] in
lemma term_integrable (h : ℝ) (A : (ι → ZMod m) → ℂ) (x : ι → ZMod m) :
    Integrable ((cell h x).indicator (fun _ => A x)) volume :=
  (integrable_indicator_iff (cell_measurable h x)).mpr
    (integrableOn_const (by rw [cell_volume]; finiteness))

lemma sample_integrable (h : ℝ) (A : (ι → ZMod m) → ℂ) :
    Integrable (sample h A) volume :=
  integrable_finsetSum _ fun i _ => term_integrable h A i

lemma quadrature (h : ℝ) (hh : 0 < h) (A : (ι → ZMod m) → ℂ) :
    (∫ u, sample h A u) = (h:ℂ) ^ Fintype.card ι * ∑ x, A x := by
  unfold sample
  rw [integral_finsetSum _ (fun x _ => term_integrable h A x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (cell_measurable h x), measureReal_def, cell_volume,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, Complex.real_smul, Complex.ofReal_pow]

end

section Limit
variable {ι : Type} [Fintype ι] {m : ℕ → ℕ} [∀ N, NeZero (m N)]
    {h : ℕ → ℝ} {P : ℝ}

lemma eventually_covers (hh : ∀ N, 0 < h N) (hm : ∀ N, (m N:ℝ) * h N = P)
    (ht : Tendsto h atTop (𝓝 0)) {u : ι → ℝ}
    (hu : ∀ i, -P/2 < u i ∧ u i < P/2) :
    ∀ᶠ N in atTop, ∃ x : ι → ZMod (m N), u ∈ cell (h N) x := by
  have he : ∀ᶠ N in atTop, ∀ i, u i + h N < P/2 := by
    refine eventually_all.mpr fun i => ?_
    have ht' : Tendsto (fun N => u i + h N) atTop (𝓝 (u i)) := by
      simpa using ht.const_add (u i)
    exact ht'.eventually (gt_mem_nhds (hu i).2)
  filter_upwards [he] with N hN
  exact cell_covers (hh N) (hm N) (fun i => ⟨(hu i).1, (hN i).le⟩)

lemma sample_tendsto (hh : ∀ N, 0 < h N) (hm : ∀ N, (m N:ℝ)*h N = P)
    (ht : Tendsto h atTop (𝓝 0)) (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hu : ∀ u, f u ≠ 0 → ∀ i, -P/2 < u i ∧ u i < P/2) (u : ι → ℝ) :
    Tendsto (fun N => sample (h N) (fun x : ι → ZMod (m N) => f (node (h N) x)) u)
      atTop (𝓝 (f u)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := u)) ε hε
  have hev : ∀ᶠ N in atTop, f u ≠ 0 → ∃ x : ι → ZMod (m N), u ∈ cell (h N) x := by
    by_cases hz : f u = 0
    · exact Eventually.of_forall fun _ h => (h hz).elim
    exact (eventually_covers hh hm ht (hu u hz)).mono (fun _ h _ => h)
  filter_upwards [hev, ht.eventually (gt_mem_nhds hδ)] with N hN hsmall
  by_cases hex : ∃ x : ι → ZMod (m N), u ∈ cell (h N) x
  · obtain ⟨x,hx⟩ := hex
    rw [sample_value (hh N) _ hx]
    apply hnear
    refine (dist_pi_lt_iff hδ).mpr fun i => ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx i trivial).2)]
    linarith [(hx i trivial).1]
  · rw [sample_off _ hex, (show f u = 0 from by_contra fun he => hex (hN he)), dist_self]
    exact hε
end Limit
end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

section
variable {ι : Type} [Fintype ι] {m : ℕ → ℕ} [∀ N, NeZero (m N)]
    {h : ℕ → ℝ} {P : ℝ}

/-- The entries may depend on the cutoff in addition to the lattice site.
Only the entries multiplied by the test need to be controlled. -/
theorem lattice_integral (hh : ∀ N, 0 < h N) (hm : ∀ N, (m N:ℝ) * h N = P)
    (ht : Tendsto h atTop (𝓝 0)) (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hu : ∀ u, f u ≠ 0 → ∀ i, -P/2 < u i ∧ u i < P/2)
    (A : ∀ N, (ι → ZMod (m N)) → ℂ)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ x, dist (A N x) (f (node (h N) x)) < ε) :
    Tendsto (fun N => (h N:ℂ) ^ Fintype.card ι * ∑ x, A N x)
      atTop (𝓝 (∫ u, f u)) := by
  let box : Set (ι → ℝ) := Icc (fun _ => -P/2-1) (fun _ => P/2)
  have hc : IsCompact box := isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  let bound := box.indicator (fun _ => |B|+1)
  have bi : Integrable bound volume :=
    (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
  have bl : ∀ u, 0 ≤ bound u := fun u => indicator_nonneg (fun _ _ => by positivity) u
  have hb : ∀ᶠ N in atTop, ∀ᵐ u ∂volume, ‖sample (h N) (A N) u‖ ≤ bound u := by
    filter_upwards [ha 1 zero_lt_one, ht.eventually (gt_mem_nhds zero_lt_one)] with N hN h1
    refine Eventually.of_forall fun u => ?_
    by_cases hex : ∃ x : ι → ZMod (m N), u ∈ cell (h N) x
    · obtain ⟨x,hx⟩ := hex
      have hn : node (h N) x ∈ box := by
        constructor
        · intro i
          change -P/2-1 ≤ node (h N) x i
          linarith [(node_range (hh N) (hm N) x i).1]
        · exact fun i => (node_range (hh N) (hm N) x i).2
      have hbox : u ∈ box := by
        constructor
        · intro i
          change -P/2-1 ≤ u i
          linarith [(node_range (hh N) (hm N) x i).1, (hx i trivial).1]
        · exact fun i => (hx i trivial).2.trans (hn.2 i)
      rw [sample_value (hh N) _ hx, show bound u = |B|+1 from indicator_of_mem hbox _]
      have hdist := hN x
      rw [dist_eq_norm] at hdist
      linarith [norm_sub_norm_le (A N x) (f (node (h N) x)), hB _ hn, le_abs_self B]
    · rw [sample_off _ hex, norm_zero]
      exact bl u
  have hm' : ∀ᶠ N in atTop, AEStronglyMeasurable (sample (h N) (A N)) volume :=
    Eventually.of_forall fun N => (sample_integrable (h N) (A N)).aestronglyMeasurable
  have hl : ∀ᵐ u ∂volume, Tendsto (fun N => sample (h N) (A N) u) atTop (𝓝 (f u)) := by
    refine Eventually.of_forall fun u => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have ht' := Metric.tendsto_nhds.mp (sample_tendsto hh hm ht f hf hu u)
      (ε/2) (half_pos hε)
    filter_upwards [ha (ε/2) (half_pos hε), ht'] with N hN hnear
    let v := sample (h N) (fun x : ι → ZMod (m N) => f (node (h N) x)) u
    have hdiff : dist (sample (h N) (A N) u) v < ε/2 := by
      unfold v
      by_cases hex : ∃ x : ι → ZMod (m N), u ∈ cell (h N) x
      · obtain ⟨x,hx⟩ := hex
        rw [sample_value (hh N) _ hx, sample_value (hh N) _ hx]
        exact hN x
      · rw [sample_off _ hex, sample_off _ hex, dist_self]
        exact half_pos hε
    exact (dist_triangle _ v _).trans_lt ((add_lt_add hdiff hnear).trans_eq (add_halves ε))
  have he := tendsto_integral_filter_of_dominated_convergence bound hm' hb bi hl
  simpa only [quadrature _ (hh _) _] using he

end
end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

section
variable {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ}

lemma mesh_pos (N : ℕ) : 0 < C.mesh N :=
  inv_pos.mpr (by exact_mod_cast (C.denominator N).pos)

lemma mesh_limit : Tendsto C.mesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)

lemma period_mesh (N p : ℕ) : ((C.period p * C.denominator N).val : ℝ)*C.mesh N =
    ((C.period p).val : ℝ) := by
  change (((C.period p).val * (C.denominator N).val : ℕ) : ℝ) *
    ((C.denominator N).val : ℝ)⁻¹ = _
  rw [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (C.denominator N).pos.ne'), mul_one]

def placed (N p : ℕ) (x : Fin n → Site (C.period p * C.denominator N)) : Points n :=
  WithLp.toLp 2 (fun i => C.place N p (x i))

def reindex (n : ℕ) (l : ℕ+) : (Index n → ZMod l.val) ≃ (Fin n → Site l) :=
  Equiv.piCurry (fun (_ : Fin n) (_ : Axis) => ZMod l.val)

lemma node_placed (N p : ℕ) (x : Index n → ZMod (C.period p * C.denominator N).val) :
    pack n (node (C.mesh N) x) = placed C N p (reindex n _ x) := rfl

/-- Sufficient local estimate at each fixed physical period. All dependence on the
gauge dynamics is in the array of finite moments. The limiting density only has to
be continuous after multiplication by the separated test. -/
theorem wilson_limit (p : ℕ) (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n)
    (hp : C.suitable p t) (K : Points n → ℂ) (hc : Continuous (fun y => t y * K y))
    (hk : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ x : Fin n → Site (C.period p * C.denominator N),
      dist (t (placed C N p x) * C.finiteMoment N p v x)
        (t (placed C N p x) * K (placed C N p x)) < ε) :
    Tendsto (fun N => C.smear N p v t) atTop (𝓝 (∫ y, t y * K y)) := by
  let f := fun u => t (pack n u) * K (pack n u)
  let A := fun (N : ℕ) (x : Fin n → Site (C.period p * C.denominator N)) =>
    t (placed C N p x) * C.finiteMoment N p v x
  have hf : Continuous f := hc.comp (pack_continuous n)
  have hu : ∀ u, f u ≠ 0 → ∀ i, -((C.period p).val:ℝ)/2 < u i ∧
      u i < ((C.period p).val:ℝ)/2 := by
    intro u hne i
    have hs : pack n u ∈ tsupport t :=
      subset_tsupport t (left_ne_zero_of_mul hne)
    rw [neg_div]
    exact hp hs i.1 i.2
  have hd : Fintype.card (Index n) = 4*n := by
    simp [Index, Fintype.card_sigma, Axis, Nat.mul_comm]
  have hA := lattice_integral (mesh_pos C) (fun N => period_mesh C N p) (mesh_limit C)
    f hf hu (fun N x => A N (reindex n _ x))
    (fun ε hε => (hk ε hε).mono fun _ he x => he (reindex n _ x))
  have hint : (∫ u, f u) = ∫ y, t y * K y :=
    (pack_preserves n).integral_comp' (fun y => t y * K y)
  rw [hint,hd] at hA
  simp_rw [Equiv.sum_comp] at hA
  exact hA

end
end YMScaling
end

noncomputable section

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Matrix MeasureTheory Set Filter Function Metric Bornology
open scoped InnerProductSpace Topology BigOperators Matrix.Norms.L2Operator

namespace YMUnit

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L15-L476 (via LTS Wiki)
abbrev Mone := (⊤ : Submodule ℂ ℂ)

def Iₗ : TestFunction →ₗ[ℂ] ℂ := (SchwartzMap.integralCLM ℂ volume).toLinearMap

def smOpPoint (c : ℂ) : Mone →ₗ[ℂ] Mone :=
  { toFun := fun s => ⟨c * s.1, Submodule.mem_top⟩,
    map_add' := by
      intro x y
      apply Subtype.ext
      simp [Submodule.coe_add, Submodule.coe_mk]
      ring_nf
    map_smul' := by
      intro z x
      apply Subtype.ext
      simp [Submodule.coe_mk]
      ring_nf }

def smearOp (ℓ : ℂ) (t : TestFunction) : Mone →ₗ[ℂ] Mone :=
  smOpPoint (ℓ • Iₗ t)

def fieldMid (ℓ : ℂ) : TestFunction →ₗ[ℂ] Mone →ₗ[ℂ] Mone :=
  { toFun := smearOp ℓ,
    map_add' := by
      intro t u
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [smOpPoint, smearOp, Iₗ, Submodule.coe_mk, LinearMap.map_add, mul_add]
      ring_nf
    map_smul' := by
      intro z t
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [smOpPoint, smearOp, Iₗ, Submodule.coe_mk]
      ring_nf }

def fieldOuter : ℂ →ₗ[ℂ] (TestFunction →ₗ[ℂ] Mone →ₗ[ℂ] Mone) :=
  { toFun := fieldMid,
    map_add' := by
      intro a b
      refine LinearMap.ext fun t => ?_
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [fieldMid, smearOp, smOpPoint, Iₗ, Submodule.coe_mk]
      ring_nf
    map_smul' := by
      intro z a
      refine LinearMap.ext fun t => ?_
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [fieldMid, smearOp, smOpPoint, Iₗ, Submodule.coe_mk]
      ring_nf }

def L1 : ProperLorentz :=
  ⟨1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (LinearMap.id : Spacetime →ₗ[ℝ] Spacetime) = 1
      exact LinearMap.det_id
    · intro x
      rfl
    · intro x
      rfl⟩

def Lmul (g h : ProperLorentz) : ProperLorentz :=
  ⟨g.1 * h.1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (g.1.val.toLinearMap.comp h.1.val.toLinearMap) = 1
      rw [LinearMap.det_comp, g.2.1, h.2.1, mul_one]
    · intro x
      change minkowskiSquare (g.1.val (h.1.val x)) = _
      rw [g.2.2.1, h.2.2.1]
    · intro x
      change g.1.val (h.1.val x) ∈ forwardCone ↔ x ∈ forwardCone
      exact (g.2.2.2 _).trans (h.2.2.2 _)⟩

theorem shift_growth (b : Spacetime) :
    (fun x : Spacetime => x - b).HasTemperateGrowth := by
  exact (ContinuousLinearMap.id ℝ Spacetime).hasTemperateGrowth.sub (by fun_prop)

theorem shift_isometry (b : Spacetime) : Isometry (fun x : Spacetime => x - b) :=
  Isometry.of_dist_eq fun x y => dist_sub_right x y b

def pullTest (s : PoincareCoordinates) (f : YangMills.TestFunction) :
    YangMills.TestFunction :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (shift_growth s.2) (shift_isometry s.2).antilipschitz
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime s.1.val⁻¹) f)

theorem det1_vol {L : Spacetime →ₗ[ℝ] Spacetime} (hL : LinearMap.det L = 1) :
    Measure.map L volume = volume := by
  have hf : LinearMap.det L ≠ 0 := by rw [hL]; norm_num
  rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) (f := L) hf, hL]
  · simp [ENNReal.ofReal_one, inv_one, abs_one, one_smul]

theorem vol_shift (b : Spacetime) :
    Measure.map (fun x : Spacetime => x - b) volume = volume := by
  have hform : (fun x : Spacetime => x - b) = (fun x : Spacetime => (-b) + x) := by
    ext x; rw [sub_eq_add_neg, add_comm]
  rw [hform]
  exact MeasureTheory.map_add_left_eq_self volume (-b)

theorem vol_affine {Linv : Spacetime →L[ℝ] Spacetime} (hL : LinearMap.det Linv.toLinearMap = 1)
    (b : Spacetime) :
    Measure.map (fun x : Spacetime => Linv (x - b)) volume = volume := by
  have hf : LinearMap.det Linv.toLinearMap ≠ 0 := by rw [hL]; norm_num
  have hlin : Measure.map (Linv : Spacetime → Spacetime) volume = volume := by
    have : (Linv : Spacetime → Spacetime) = (Linv.toLinearMap : Spacetime → Spacetime) := by
      ext x; rfl
    rw [this, MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := volume) (f := Linv.toLinearMap) hf, hL]
    simp [ENNReal.ofReal_one, inv_one, abs_one, one_smul]
  have hsh : Measure.map (fun x : Spacetime => x - b) volume = volume := vol_shift b
  have hcomp : Measure.map (fun x : Spacetime => Linv (x - b)) volume =
      (Measure.map (fun x : Spacetime => x - b) volume).map Linv := by
    rw [MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hcomp, hsh, hlin]

abbrev Hone : HilbertSpace where
  carrier := ℂ
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance

abbrev Lone : FieldLabels where
  carrier := ℂ
  addCommGroup := inferInstance
  module := inferInstance

def fieldsOne : FieldSystem Hone Lone where
  domain := ⊤
  vacuum := ⟨(1 : ℂ), Submodule.mem_top⟩
  field := fieldOuter

def translationsOne : TranslationAction Hone where
  operator _ := ContinuousLinearMap.id ℂ Hone.carrier
  identity := rfl
  add _ _ := by simp
  unitary _ state := by simp
  stronglyContinuous _ := continuous_const

open scoped Classical in
noncomputable def projAt (A : Set Spacetime) : Hone.carrier →L[ℂ] Hone.carrier :=
  if (0 : Spacetime) ∈ A then ContinuousLinearMap.id ℂ Hone.carrier else 0

open scoped Classical in
theorem projAt_apply (A : Set Spacetime) (s : Hone.carrier) :
    projAt A s = if (0 : Spacetime) ∈ A then s else 0 := by
  by_cases h : (0 : Spacetime) ∈ A <;> simp [projAt, h]

def momentumOne : EnergyMomentumMeasure Hone where
  projection A := projAt A
  empty := by
    apply ContinuousLinearMap.ext
    intro s
    rw [projAt_apply, if_neg (by simp : (0 : Spacetime) ∉ (∅ : Set Spacetime))]
    rfl
  univ := by
    apply ContinuousLinearMap.ext
    intro s
    rw [projAt_apply, if_pos (Set.mem_univ (0 : Spacetime))]
    rfl
  intersection {left right} _ _ := by
    apply ContinuousLinearMap.ext
    intro s
    show (projAt left) ((projAt right) s) = (projAt (left ∩ right)) s
    rw [projAt_apply, projAt_apply, projAt_apply]
    split_ifs with h1 h2 h3 <;> simp_all [Set.mem_inter_iff]
  selfAdjoint {region} _ := by
    by_cases h : (0 : Spacetime) ∈ region
    · have hid : projAt region = ContinuousLinearMap.id ℂ Hone.carrier := by
        apply ContinuousLinearMap.ext
        intro s
        rw [projAt_apply, if_pos h]
        rfl
      rw [hid]
      exact ContinuousLinearMap.adjoint_id
    · have hz : projAt region = 0 := by
        apply ContinuousLinearMap.ext
        intro s
        rw [projAt_apply, if_neg h]
        rfl
      rw [hz]
      exact map_zero _
  countablyAdditive regions _ disjoint state := by
    by_cases h0 : ∃ i, (0 : Spacetime) ∈ regions i
    · obtain ⟨i, hi⟩ := h0
      have hdisj : ∀ j, j ≠ i → (0 : Spacetime) ∉ regions j := by
        intro j hj hjz
        exact Set.disjoint_left.mp (disjoint hj) hjz hi
      have hterm : ∀ j, projAt (regions j) state = if j = i then state else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [projAt_apply, if_pos hi]
          simp
        · rw [projAt_apply, if_neg (hdisj j hj), if_neg hj]
      have hmem : (0 : Spacetime) ∈ ⋃ i, regions i := Set.mem_iUnion_of_mem i hi
      have htarget : projAt (⋃ i, regions i) state = state := by
        rw [projAt_apply, if_pos hmem]
      rw [htarget]
      simp only [hterm]
      exact hasSum_ite_eq i state
    · have hall : ∀ i, (0 : Spacetime) ∉ regions i := by
        intro m hm
        exact h0 ⟨m, hm⟩
      have hterm : ∀ j, projAt (regions j) state = 0 := by
        intro j
        rw [projAt_apply, if_neg (hall j)]
      have htarget : projAt (⋃ i, regions i) state = 0 := by
        have hmem : (0 : Spacetime) ∉ ⋃ i, regions i := by
          intro hm
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
          exact hall i hi
        rw [projAt_apply, if_neg hmem]
      rw [htarget]
      simp only [hterm]
      exact hasSum_zero
  diagonal s := (ENNReal.ofReal (‖s‖ ^ 2)) • Measure.dirac (0 : Spacetime)
  finite s := by
    refine ⟨?_⟩
    have h : (((ENNReal.ofReal (‖s‖ ^ 2)) • Measure.dirac (0 : Spacetime)) Set.univ)
        = ENNReal.ofReal (‖s‖ ^ 2) := by
      rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ (0 : Spacetime)), mul_one]
    rw [h]
    exact ENNReal.ofReal_lt_top
  diagonalIdentity {region} hmeas state := by
    by_cases h : (0 : Spacetime) ∈ region
    · have hd : ((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime)) region
          = ENNReal.ofReal (‖state‖ ^ 2) := by
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
          MeasureTheory.Measure.dirac_apply_of_mem h, mul_one]
      show (((ENNReal.ofReal (‖state‖ ^ 2) • Measure.dirac (0 : Spacetime)).real region : ℝ) : ℂ)
          = inner ℂ state (projAt region state)
      rw [MeasureTheory.measureReal_def, hd, ENNReal.toReal_ofReal (sq_nonneg ‖state‖),
        projAt_apply, if_pos h]
      simp [inner_self_eq_norm_sq_to_K]
    · have hd : ((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime)) region = 0 := by
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
        by_cases hd0 : (0 : Spacetime) ∈ region
        · rw [MeasureTheory.Measure.dirac_apply_of_mem hd0, mul_one]
          exfalso
          exact h hd0
        · rw [MeasureTheory.Measure.dirac_apply]
          simp only [Set.indicator_of_notMem hd0]
          simp
      show (((ENNReal.ofReal (‖state‖ ^ 2) • Measure.dirac (0 : Spacetime)).real region : ℝ) : ℂ)
          = inner ℂ state (projAt region state)
      rw [MeasureTheory.measureReal_def, hd]
      rw [projAt_apply, if_neg h]
      simp [RCLike.inner_apply]

def actionOne : PoincareAction Hone Lone where
  Symmetry := PoincareCoordinates
  one := ⟨(L1, 0)⟩
  mul := ⟨fun g h => (Lmul g.1 h.1, g.1.val.val h.2 + g.2)⟩
  topology := inferInstance
  onStates _ := ContinuousLinearMap.id ℂ Hone.carrier
  onLabels _ := LinearEquiv.refl ℂ ℂ
  onTests := pullTest
  pureTranslation x := (L1, x)
  identity := rfl
  composition _ _ := by simp
  unitary _ state := by simp
  stronglyContinuous _ := continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates _ _ := ⟨rfl, rfl⟩
  translationCoordinates _ := ⟨rfl, rfl⟩
  pullback _ _ _ := rfl
  translationZero := rfl
  translationAdd x y := by
    change (L1, x + y) = (Lmul L1 L1, L1.val.val y + x)
    have h : L1 = Lmul L1 L1 := Subtype.ext (by simp [L1, Lmul])
    exact Prod.ext h (by change x + y = y + x; exact add_comm _ _)

def adjointLabelOne : Lone.carrier →ₛₗ[starRingEnd ℂ] Lone.carrier :=
  { toFun := fun ℓ => starRingEnd ℂ ℓ,
    map_add' := fun a b => map_add (starRingEnd ℂ) a b
    map_smul' := fun z ℓ => map_mul (starRingEnd ℂ) z ℓ }

def theoryOne : WightmanTheory Hone Lone where
  fields := fieldsOne
  adjointLabel := adjointLabelOne
  translations := translationsOne
  energyMomentum := momentumOne
  poincare := actionOne
  translationCompatibility _ := rfl

noncomputable def bumpTest : TestFunction :=
  SchwartzMap.postcompCLM (Complex.ofRealCLM) ((ExistsContDiffBumpBase.u_compact_support Spacetime).toSchwartzMap (ExistsContDiffBumpBase.u_smooth Spacetime))

theorem bumpTest_int_ne : Iₗ bumpTest ≠ 0 := by
  have hpos : (0 : ℝ) < ∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume := by
    refine (integral_pos_iff_support_of_nonneg ExistsContDiffBumpBase.u_nonneg ?_).mpr ?_
    · exact (ExistsContDiffBumpBase.u_continuous Spacetime).integrable_of_hasCompactSupport
        (ExistsContDiffBumpBase.u_compact_support Spacetime)
    · rw [ExistsContDiffBumpBase.u_support]; exact measure_ball_pos _ _ zero_lt_one
  have hint : (∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume) ≠ 0 := ne_of_gt hpos
  show Iₗ bumpTest ≠ 0
  have h2 : Iₗ bumpTest = ((∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume : ℝ) : ℂ) := by
    show ((SchwartzMap.integralCLM ℂ volume) bumpTest : ℂ) = _
    rw [SchwartzMap.integralCLM_apply]
    simp only [bumpTest, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
    show (∫ x : Spacetime, ((ExistsContDiffBumpBase.u x : ℝ) : ℂ) ∂volume) = ((∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume : ℝ) : ℂ)
    exact integral_ofReal
  rw [h2]
  exact_mod_cast hint

theorem fieldsOne_apply (ℓ : ℂ) (t : TestFunction) (s : Mone) :
    (fieldsOne.field ℓ t s).1 = (ℓ • Iₗ t) * s.1 := rfl

theorem theoryOne_W0 : theoryOne.W0 where
  spectralRepresentation state momentum := by
    change charFun (((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime))) momentum
      = inner ℂ state (ContinuousLinearMap.id ℂ Hone.carrier state)
    rw [charFun_apply, MeasureTheory.integral_smul_measure, integral_dirac]
    simp [inner_self_eq_norm_sq_to_K]
  positiveEnergy := by
    show projAt forwardConeᶜ = 0
    apply ContinuousLinearMap.ext
    intro s
    by_cases h0 : (0 : Spacetime) ∈ forwardConeᶜ
    · have hf : (0 : Spacetime) ∈ forwardCone := by
        have hsp : spatial (0 : Spacetime) = 0 := rfl
        simp [forwardCone, time, hsp]
      simp only [Set.mem_compl_iff] at h0
      exact absurd hf h0
    · rw [projAt_apply, if_neg h0]
      simp
  uniqueVacuum state _ := by
    refine ⟨state, ?_⟩
    change state • (1 : ℂ) = state
    simp

theorem fieldsOne_domain : fieldsOne.DomainAxioms where
  normalizedVacuum := by
    change ‖(1 : ℂ)‖ = 1
    simp
  denseDomain := by
    have h : (fieldsOne.domain : Set Hone.carrier) = Set.univ := by
      simp [fieldsOne]
    rw [h]
    exact dense_univ
  cyclicVacuum := by
    have hspan : Submodule.span ℂ (Set.range fun word ↦ (fieldsOne.vector word).1) = ⊤ := by
      apply eq_top_iff.mpr
      intro z hz
      have hmem : (1 : ℂ) ∈ Set.range fun word ↦ (fieldsOne.vector word).1 := by
        refine ⟨[], ?_⟩
        rfl
      have h1 : (1 : ℂ) ∈ Submodule.span ℂ (Set.range fun word ↦ (fieldsOne.vector word).1) :=
        Submodule.subset_span hmem
      have hz1 : (z : ℂ) = (z : ℂ) • (1 : ℂ) := by simp
      rw [hz1]
      exact Submodule.smul_mem _ z h1
    exact hspan.symm
  tempered label state := by
    have hcont : Continuous fun t : TestFunction => ((label : ℂ) • Iₗ t) * (state.1 : ℂ) := by
      apply Continuous.mul
      · exact Continuous.smul (f := fun _ : TestFunction => (label : ℂ)) (g := fun t : TestFunction => (Iₗ t : ℂ)) continuous_const (SchwartzMap.integralCLM ℂ (volume : Measure Spacetime)).continuous
      · exact continuous_const
    have hcont2 : Continuous fun t : TestFunction => (fieldsOne.field label t state).1 := by
      have heq : (fun t : TestFunction => (fieldsOne.field label t state).1) = fun t : TestFunction => ((label : ℂ) • Iₗ t) * (state.1 : ℂ) := by
        funext t
        exact fieldsOne_apply label t state
      rw [heq]
      exact hcont
    exact hcont2

theorem fieldsOne_adjoint : fieldsOne.AdjointAxiom adjointLabelOne := by
  intro label test left right
  change inner ℂ (((label : ℂ) • Iₗ test) * (left.1 : ℂ)) (right.1 : ℂ) =
      inner ℂ (left.1 : ℂ) (((starRingEnd ℂ (label : ℂ)) • Iₗ (conjugateTest test)) * (right.1 : ℂ))
  have hconj : Iₗ (conjugateTest test) = starRingEnd ℂ (Iₗ test) := by
    show (SchwartzMap.integralCLM ℂ volume) (conjugateTest test) = starRingEnd ℂ ((SchwartzMap.integralCLM ℂ volume) test)
    rw [SchwartzMap.integralCLM_apply, SchwartzMap.integralCLM_apply]
    simp only [conjugateTest, SchwartzMap.postcompCLM_apply]
    change (∫ x : Spacetime, starRingEnd ℂ (test x) ∂volume) = starRingEnd ℂ (∫ x : Spacetime, test x ∂volume)
    exact integral_conj
  rw [hconj]
  simp only [RCLike.inner_apply, smul_eq_mul]
  rw [map_mul, map_mul]
  ring

theorem theoryOne_W2 : theoryOne.W2 where
  labelIdentity label := rfl
  labelComposition g h label := rfl
  domainInvariant g := by
    intro z hz
    exact hz
  vacuumInvariant g := by
    show (theoryOne.poincare.onStates g) (theoryOne.fields.vacuum.1 : Hone.carrier) = theoryOne.fields.vacuum.1
    change (ContinuousLinearMap.id ℂ Hone.carrier) (theoryOne.fields.vacuum.1 : Hone.carrier) = theoryOne.fields.vacuum.1
    simp
  fieldCovariance g label test state := by
    have hdet' : LinearMap.det ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap.toLinearMap) = 1 := by
      have hd : LinearMap.det ((g.1.val : Spacetime →L[ℝ] Spacetime).toLinearMap) = 1 := g.1.property.1
      have hcomp : ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap.toLinearMap).comp ((g.1.val : Spacetime →L[ℝ] Spacetime).toLinearMap) = LinearMap.id := by
        apply LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply,
          ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
        show (((g.1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) : Spacetime →L[ℝ] Spacetime)
            (((g.1.val : (Spacetime →L[ℝ] Spacetime)ˣ) : Spacetime →L[ℝ] Spacetime) x)) = x
        have h1 : (g.1.val⁻¹ * g.1.val : (Spacetime →L[ℝ] Spacetime)ˣ) = 1 := inv_mul_eq_one.mpr rfl
        rw [← mul_apply_eq_comp, ← Units.val_mul, h1]
        simp
      have hmul := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, hd, mul_one, LinearMap.det_id] at hmul
      exact hmul
    have hvol : Measure.map (fun x : Spacetime => ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap) (x - g.2)) volume = volume :=
      vol_affine hdet' g.2
    have hint : Iₗ (pullTest g test) = Iₗ test := by
      show (∫ x : Spacetime, pullTest g test x ∂volume) = ∫ x : Spacetime, test x ∂volume
      have hcomp : (∫ x : Spacetime, pullTest g test x ∂volume)
          = ∫ y : Spacetime, test y ∂(Measure.map (fun x : Spacetime => ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap) (x - g.2)) volume) := by
        rw [MeasureTheory.integral_map]
        · rfl
        · fun_prop
        · fun_prop
      rw [hcomp, hvol]
    show (theoryOne.poincare.onStates g) ((theoryOne.fields.field label test state).1)
        = ((theoryOne.fields.field ((theoryOne.poincare.onLabels g) label) ((theoryOne.poincare.onTests g) test) ⟨(theoryOne.poincare.onStates g) (state.1 : Hone.carrier), Submodule.mem_top⟩).1)
    have e1 : ((theoryOne.poincare.onStates g) ((theoryOne.fields.field label test state).1) : Hone.carrier) = ((theoryOne.fields.field label test state).1 : Hone.carrier) := rfl
    have e2 : ((theoryOne.fields.field ((theoryOne.poincare.onLabels g) label) ((theoryOne.poincare.onTests g) test) ⟨(theoryOne.poincare.onStates g) (state.1 : Hone.carrier), Submodule.mem_top⟩).1 : Hone.carrier) = ((theoryOne.fields.field label (pullTest g test) ⟨(state.1 : ℂ), Submodule.mem_top⟩).1 : Hone.carrier) := rfl
    rw [e1, e2]
    have h1 := fieldsOne_apply label test ⟨state.1, Submodule.mem_top⟩
    have h2 := fieldsOne_apply label (pullTest g test) ⟨(state.1 : ℂ), Submodule.mem_top⟩
    rw [hint] at h2
    exact h1.trans h2.symm

theorem fieldsOne_faithful : fieldsOne.Faithful := by
  intro label hlabel
  refine ⟨bumpTest, ?_⟩
  intro hzero
  have happ : ∀ s : Mone, (fieldsOne.field label bumpTest s).1 = 0 := by
    intro s
    have hs : fieldsOne.field label bumpTest s = 0 := by rw [hzero]; rfl
    rw [hs]
    rfl
  have h1 := happ ⟨(1 : ℂ), Submodule.mem_top⟩
  rw [fieldsOne_apply] at h1
  simp only [mul_one] at h1
  have hsm : (label : ℂ) • Iₗ bumpTest = 0 := h1
  rcases smul_eq_zero.mp hsm with h | h
  · exact hlabel h
  · exact bumpTest_int_ne h

theorem fieldsOne_acts : fieldsOne.field (1 : ℂ) bumpTest ≠ 0 := by
  intro hzero
  have happ : ∀ s : Mone, (fieldsOne.field (1 : ℂ) bumpTest s).1 = 0 := by
    intro s
    have hs : fieldsOne.field (1 : ℂ) bumpTest s = 0 := by rw [hzero]; rfl
    rw [hs]
    rfl
  have h1 := happ ⟨(1 : ℂ), Submodule.mem_top⟩
  rw [fieldsOne_apply] at h1
  simp only [mul_one] at h1
  have hsm : (1 : ℂ) • Iₗ bumpTest = 0 := h1
  simp only [one_smul] at hsm
  exact bumpTest_int_ne hsm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L489-L560 (via LTS Wiki)
/- Ambient compactness argument adapted from the Wilson pillar proof. -/
instance unitaryGroupCompact (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let m := n + 1
  let M : Type := Matrix (Fin m) (Fin m) ℂ
  have hEq : (Matrix.unitaryGroup (Fin m) ℂ : Set M) = {A : M | A * star A = 1} :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff
  have hClosed : IsClosed {A : M | A * star A = 1} :=
    IsClosed.preimage (Continuous.mul continuous_id continuous_star) isClosed_singleton
  have hBounded : IsBounded {A : M | A * star A = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : M)]
    refine ⟨1, fun A hA => ?_⟩
    have hm : A ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.mem_unitaryGroup_iff.mpr hA
    have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hm
    have hnorm : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary ⟨h1, hA⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
  have hCompact : IsCompact {A : M | A * star A = 1} :=
    Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  rw [← hEq] at hCompact
  exact isCompact_iff_compactSpace.mp hCompact

instance subgroupCompact (g : GaugeGroup) : CompactSpace g.image :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact g.imageClosed)

instance subgroupSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have hA : Topology.IsEmbedding ((↑) : g.image → UnitaryRepresentation g.n) :=
    Topology.IsEmbedding.subtypeVal
  have hB : Topology.IsEmbedding
      ((↑) : UnitaryRepresentation g.n → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    Topology.IsEmbedding.subtypeVal
  have : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ)
    infer_instance
  exact (hB.comp hA).secondCountableTopology

theorem plaquette_continuous (g : GaugeGroup) (l : ℕ+) (x : Site l) (i j : Axis) :
    Continuous (fun U : Configuration g l => plaquette U x i j) := by
  unfold plaquette
  fun_prop

theorem energy_continuous (g : GaugeGroup) (l : ℕ+) :
    Continuous (wilsonEnergy (g := g) (l := l)) := by
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  refine continuous_const.sub (Continuous.div_const ?_ _)
  apply Complex.continuous_re.comp
  unfold Matrix.trace
  apply continuous_finsetSum
  intro i _
  have hP := plaquette_continuous g l p.1 p.2.val.1 p.2.val.2
  have hval : Continuous (fun u : g.image => (u.1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_apply i).comp (continuous_apply i)).comp (hval.comp hP)

theorem wilsonLaw_univ (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    wilsonLaw g l β haar univ = 1 := by
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let density := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have : IsProbabilityMeasure prior := by dsimp [prior]; infer_instance
  have hcont : Continuous density :=
    Real.continuous_exp.comp (continuous_const.mul (energy_continuous g l))
  have hint : Integrable density prior :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < ∫ V, density V ∂prior := integral_exp_pos hint
  change (prior.withDensity fun U => ENNReal.ofReal
    (density U / ∫ V, density V ∂prior)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
    (Eventually.of_forall fun U => div_nonneg (Real.exp_nonneg _) hZ.le)]
  simp only [div_eq_mul_inv, integral_mul_const, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L596-L617 (via LTS Wiki)
theorem suitable_eventually {g : GaugeGroup} (C : WilsonFamily g)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ p : ℕ in atTop, C.suitable p t := by
  have hcompact : IsCompact (tsupport t) := t.hasCompactSupport
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Points n)).mp hcompact.isBounded
  obtain ⟨l, hl⟩ := exists_nat_gt (2 * R)
  have hperiod (p : ℕ) : p + 1 ≤ (C.period p).val := by
    induction p with
    | zero => exact (C.period 0).pos
    | succ p ih =>
      have hp : (C.period p).val < (C.period (p + 1)).val := C.periodStrict (Nat.lt_succ_self p)
      omega
  filter_upwards [eventually_ge_atTop l] with p hp
  intro x hx i a
  have hnorm : ‖x‖ ≤ R := by simpa using hR hx
  have hcoord : |x i a| ≤ R := by
    change ‖x i a‖ ≤ R
    exact ((PiLp.norm_apply_le (x i) a).trans (PiLp.norm_apply_le x i)).trans hnorm
  have hlarge : R < ((C.period p).val : ℝ) / 2 := by
    have h : (l : ℝ) ≤ ((C.period p).val : ℝ) := by exact_mod_cast (le_trans hp ((Nat.le_succ p).trans (hperiod p)))
    linarith
  exact abs_lt.mp (hcoord.trans_lt hlarge)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L686-L700 (via LTS Wiki)
theorem pUnitDiracOpenPos' :
    (Measure.dirac PUnit.unit : Measure PUnit).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  have hUuniv : U = Set.univ := by
    ext z
    refine ⟨?_, ?_⟩
    · intro _
      exact Set.mem_univ z
    · intro _
      have hzx : z = x := Subsingleton.elim z x
      subst z
      exact hx
  rw [hUuniv, Measure.dirac_apply_of_mem (Set.mem_univ PUnit.unit)]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L707-L720 (via LTS Wiki)
theorem fieldsOne_locality : fieldsOne.LocalCommutativity := by
  intro l₁ l₂ t₁ t₂ _ state
  apply Subtype.ext
  have h1 := fieldsOne_apply l₁ t₁ ((fieldsOne.field l₂ t₂) state)
  have h2 := fieldsOne_apply l₂ t₂ state
  have h3 := fieldsOne_apply l₂ t₂ ((fieldsOne.field l₁ t₁) state)
  have h4 := fieldsOne_apply l₁ t₁ state
  rw [h2] at h1
  rw [h4] at h3
  rw [h1, h3]
  ring

theorem theoryOne_Axioms : theoryOne.Axioms :=
  ⟨theoryOne_W0, ⟨fieldsOne_domain, fieldsOne_adjoint⟩, theoryOne_W2, ⟨fieldsOne_locality⟩⟩

end YMUnit
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L984-L1055 (via LTS Wiki)
noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

abbrev Mat (g : GaugeGroup) := Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ
abbrev mat (a : g.image) : Mat g := a.1.1
def cost (a : g.image) := 1 - (mat a).trace.re / ((g.n + 1 : ℕ) : ℝ)
def dim (g : GaugeGroup) : ℝ := ((g.n + 1 : ℕ) : ℝ)
lemma dim_pos (g : GaugeGroup) : 0 < dim g := by unfold dim; positivity

lemma cost_cont : Continuous (cost (g := g)) := by
  refine continuous_const.sub (Continuous.div_const (Complex.continuous_re.comp ?_) _)
  unfold mat Matrix.trace
  refine continuous_finsetSum _ fun i _ => ?_
  have hc : Continuous (mat (g := g)) := continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_apply i).comp (continuous_apply i)).comp hc

lemma sq_frob (a : Mat g) : ‖a‖ ^ 2 = (a * star a).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj, Complex.ofReal_re, Real.rpow_two, Complex.normSq_eq_norm_sq]

lemma orth (a : g.image) : mat a * star (mat a) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp a.1.2

@[simp] lemma mat_mul (a b : g.image) : mat (a*b) = mat a * mat b := rfl
@[simp] lemma mat_inv (a : g.image) : mat a⁻¹ = star (mat a) :=
  Matrix.UnitaryGroup.inv_val a.1
@[simp] lemma mat_one : mat (1 : g.image) = 1 := rfl
@[simp] lemma cost_one : cost (1 : g.image) = 0 := by
  simp [cost, Matrix.trace_one, Fintype.card_fin, div_self (show (g.n:ℝ)+1 ≠ 0 by positivity)]

lemma cost_comm (a b : g.image) : cost (a*b) = cost (b*a) := by
  unfold cost
  rw [mat_mul, mat_mul, Matrix.trace_mul_comm]

@[simp] lemma cost_conj (a b : g.image) : cost (a*b*a⁻¹) = cost b := by
  rw [cost_comm, inv_mul_cancel_left]

lemma dist_cost (a b : g.image) :
    ‖mat a - mat b‖ ^ 2 = 2 * dim g * cost (a*b⁻¹) := by
  have he : (mat b * star (mat a)).trace.re = (mat a * star (mat b)).trace.re := by
    conv_lhs => rw [show mat b * star (mat a) = star (mat a * star (mat b)) by simp]
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [sq_frob, star_sub, sub_mul, mul_sub, mul_sub, orth, orth, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  unfold cost dim
  simp only [Complex.sub_re, Complex.natCast_re, mat_mul, mat_inv, he]
  field_simp
  ring

lemma norm_cost (a : g.image) :
    ‖mat a - 1‖ ^ 2 = 2 * dim g * cost a := by simpa using dist_cost a 1

lemma cost_zero (a : g.image) : cost a = 0 ↔ a = 1 := by
  refine ⟨fun h => ?_, by rintro rfl; exact cost_one⟩
  have e := norm_cost a
  rw [h, mul_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at e
  exact Subtype.ext (Subtype.ext e)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1152-L1157 (via LTS Wiki)
lemma right_invariant (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  refine ⟨fun a => ?_⟩
  have : IsProbabilityMeasure (μ.map (· * a)) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const a) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1214-L1216 (via LTS Wiki)
abbrev Edge (l : ℕ+) := Site l × Axis
abbrev prior (l : ℕ+) (μ : Measure g.image) : Measure (Configuration g l) :=
  Measure.pi fun _ => μ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1303-L1303 (via LTS Wiki)
abbrev δ (i : Axis) : Site l := Pi.single i 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1307-L1308 (via LTS Wiki)
def leaf (U : Configuration g l) (x : Site l) (d : Directions) :=
  cost (plaquette U x d.1.1 d.1.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1351-L1353 (via LTS Wiki)
lemma face_sum (U : Configuration g l) :
    wilsonEnergy U = ∑ x : Site l, ∑ d : Directions, leaf U x d :=
  Fintype.sum_prod_type (fun p : Site l × Directions => leaf U p.1 p.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1467-L1482 (via LTS Wiki)
def gauge (s : Site l → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => s e.1 * U e * (s (e.1 + (δ (l := l)) e.2))⁻¹

lemma gauge_leaf (s : Site l → g.image) (U : Configuration g l) (x : Site l) (d : Directions) :
    leaf (gauge s U) x d = leaf U x d := by
  have he (i j : Axis) : plaquette (gauge s U) x i j =
      s x * plaquette U x i j * (s x)⁻¹ := by
    unfold plaquette gauge
    simp only [δ, add_right_comm x (Pi.single i (1 : ZMod l.val)) (Pi.single j (1 : ZMod l.val))]
    group
  unfold leaf
  rw [he, cost_conj]

lemma gauge_energy (s : Site l → g.image) (U : Configuration g l) :
    wilsonEnergy (gauge s U) = wilsonEnergy U := by
  simp only [face_sum, gauge_leaf]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1614-L1614 (via LTS Wiki)
def weight (β : ℝ) (U : Configuration g l) := Real.exp (-β * wilsonEnergy U)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1616-L1616 (via LTS Wiki)
def Z (μ : Measure g.image) (l : ℕ+) (β : ℝ) := ∫ U, weight β U ∂prior l μ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1618-L1619 (via LTS Wiki)
lemma weight_cont (β : ℝ) : Continuous (weight (g := g) (l := l) β) :=
  Real.continuous_exp.comp (continuous_const.mul (YMUnit.energy_continuous g l))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1623-L1631 (via LTS Wiki)
variable (μ : Measure g.image) [IsProbabilityMeasure μ]

lemma wintegrable {μ : Measure g.image} [IsProbabilityMeasure μ]
    {F : Configuration g l → ℝ} (h : Continuous F) :
    Integrable F (prior l μ) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Z_pos (l : ℕ+) (β : ℝ) : 0 < Z μ l β :=
  integral_exp_pos (wintegrable (weight_cont β))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L1780-L1781 (via LTS Wiki)
lemma law_prob (l : ℕ+) (β : ℝ) : IsProbabilityMeasure (wilsonLaw g l β μ) :=
  ⟨YMUnit.wilsonLaw_univ _ _ _ _⟩

end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

/-- Replace all links of a block in one operation. -/
def splice (I : Set (Edge l)) (U V : Configuration g l) : Configuration g l :=
  fun e => if e ∈ I then V e else U e

variable (I : Set (Edge l))

lemma splice_cont : Continuous (uncurry (splice (g := g) I)) := by
  refine continuous_pi fun e => ?_
  simp only [uncurry,splice]
  by_cases h : e ∈ I
  · simp only [if_pos h];exact (continuous_apply e).comp continuous_snd
  · simp only [if_neg h];exact (continuous_apply e).comp continuous_fst

lemma fixed_cont (U : Configuration g l) : Continuous (splice I U) :=
  (splice_cont I).comp (continuous_const.prodMk continuous_id)

@[simp] lemma absorb (U V W : Configuration g l) :
    splice I (splice I U V) W = splice I U W := by
  funext e
  by_cases h : e ∈ I <;> simp [splice,h]

lemma left (U V : Configuration g l) :
    splice I U (V*U) = splice I 1 V * U := by
  funext e
  by_cases h : e ∈ I <;> simp [splice,h]

lemma equivariant (t : Site l → g.image) (U V : Configuration g l) :
    splice I (gauge t U) (gauge t V) = gauge t (splice I U V) := by
  funext e
  by_cases h : e ∈ I <;> simp [splice,h,gauge]

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

lemma prior_gauge (t : Site l → g.image) (F : Configuration g l → ℂ) :
    ∫ V, F (gauge t V) ∂prior l μ = ∫ V, F V ∂prior l μ := by
  have : μ.IsMulRightInvariant := right_invariant μ
  let A : Configuration g l := fun e => t e.1
  let B : Configuration g l := fun e => (t (e.1 + δ e.2))⁻¹
  have he (V : Configuration g l) : gauge t V = A * V * B := rfl
  simp_rw [he]
  exact (integral_mul_left_eq_self (μ := prior l μ) (fun U => F (U * B)) A).trans
    (integral_mul_right_eq_self (μ := prior l μ) F B)

/-- Haar resampling on a finite block, including all wraparound sizes. -/
lemma prior_splice {F : Configuration g l → ℂ} (hF : Continuous F) :
    ∫ U, ∫ V, F (splice I U V) ∂prior l μ ∂prior l μ =
      ∫ U, F U ∂prior l μ := by
  have : μ.IsMulRightInvariant := right_invariant μ
  have he (U : Configuration g l) :
      ∫ V, F (splice I U V) ∂prior l μ =
        ∫ V, F (splice I 1 V * U) ∂prior l μ := by
    rw [← integral_mul_right_eq_self (μ := prior l μ) (fun V => F (splice I U V)) U]
    simp only [left]
  simp_rw [he]
  have hc : Continuous (uncurry fun (U V : Configuration g l) =>
      F (splice I 1 V * U)) :=
    hF.comp (((fixed_cont I 1).comp continuous_snd).mul continuous_fst)
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_mul_left_eq_self F]
  simp

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)

/-- Complexified weight, to use the same coefficient field as the insertions. -/
def density (β : ℝ) (U : Configuration g l) := (weight β U : ℂ)

lemma density_cont : Continuous (density (g := g) (l := l) β) :=
  Complex.continuous_ofReal.comp (weight_cont β)

lemma density_ne (U : Configuration g l) : density β U ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

lemma integral_law (F : Configuration g l → ℂ) :
    ∫ U, F U ∂wilsonLaw g l β μ =
      (∫ U, density β U * F U ∂prior l μ) / (Z μ l β : ℂ) := by
  change ∫ U, F U ∂(prior l μ).withDensity
    (fun U => ENNReal.ofReal (weight β U / Z μ l β)) = _
  have hm := ((weight_cont (g := g) (l := l) β).div_const (Z μ l β)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (show 0 ≤ weight β U from Real.exp_nonneg _) (Z_pos μ l β).le),
    Complex.real_smul,Complex.ofReal_div,div_mul_eq_mul_div]
  rfl

variable (I : Set (Edge l))

def den (U : Configuration g l) := ∫ V, density β (splice I U V) ∂prior l μ

def expect (F : Configuration g l → ℂ) (U : Configuration g l) :=
  (∫ V, density β (splice I U V) * F (splice I U V) ∂prior l μ) / den μ β I U

lemma den_ne (U : Configuration g l) : den μ β I U ≠ 0 := by
  have hc : Continuous (fun V => weight β (splice I U V)) :=
    (weight_cont _).comp (fixed_cont _ _)
  have hi := hc.integrable_of_hasCompactSupport (μ := prior l μ)
    (HasCompactSupport.of_compactSpace _)
  unfold den density
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr (integral_exp_pos hi).ne'

lemma parametric {F : Configuration g l → Configuration g l → ℂ}
    (hc : Continuous (uncurry F)) :
    Continuous (fun U => ∫ V, F U V ∂prior l μ) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := prior l μ) hc isCompact_univ)

lemma expect_cont {F : Configuration g l → ℂ} (h : Continuous F) :
    Continuous (expect μ β I F) :=
  (parametric μ (F := fun U V => density β (splice I U V) * F (splice I U V))
    (((density_cont β).mul h).comp (splice_cont I))).div
    (parametric μ (F := fun U V => density β (splice I U V))
      ((density_cont β).comp (splice_cont I))) (fun U => den_ne μ β I U)

omit [IsProbabilityMeasure μ] in
@[simp] lemma expect_splice (F : Configuration g l → ℂ) (U V : Configuration g l) :
    expect μ β I F (splice I U V) = expect μ β I F U := by
  simp only [expect,den,absorb]

variable [μ.IsHaarMeasure]

lemma expect_invariant {F : Configuration g l → ℂ} (t : Site l → g.image)
    (h : ∀ U, F (gauge t U) = F U) (U : Configuration g l) :
    expect μ β I F (gauge t U) = expect μ β I F U := by
  have he (V : Configuration g l) : density β (gauge t V) = density β V := by
    rw [density,density,weight,weight,gauge_energy]
  unfold expect den
  rw [← prior_gauge μ t (fun V => density β (splice I (gauge t U) V) *
    F (splice I (gauge t U) V)),← prior_gauge μ t (fun V => density β (splice I (gauge t U) V))]
  simp only [equivariant,h,he]

/-- Integrating out any finite set of links preserves the normalized Wilson law. -/
theorem law {F : Configuration g l → ℂ} (hc : Continuous F) :
    ∫ U, expect μ β I F U ∂wilsonLaw g l β μ = ∫ U, F U ∂wilsonLaw g l β μ := by
  have hl : Continuous (fun U => density β U * expect μ β I F U) :=
    (density_cont β).mul (expect_cont μ β I hc)
  have hr : Continuous (fun U => density β U * F U) := (density_cont β).mul hc
  rw [integral_law,integral_law,← prior_splice I μ hl,← prior_splice I μ hr]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  simp only [expect_splice,integral_mul_const]
  exact mul_div_cancel₀ _ (den_ne μ β I U)

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

def depends (I : Set (Edge l)) (F : Configuration g l → ℂ) : Prop :=
  ∀ U V, EqOn U V I → F U = F V

lemma depends.mono {I J : Set (Edge l)} {F : Configuration g l → ℂ}
    (h : depends I F) (hIJ : I ⊆ J) : depends J F :=
  fun U V hh => h U V (hh.mono hIJ)

def face (x : Site l) (d : Directions) : Set (Edge l) :=
  {(x,d.1.1),(x+δ d.1.1,d.1.2),(x+δ d.1.2,d.1.1),(x,d.1.2)}

/-- The outer links sharing a plaquette with one of the erased links. -/
def rim (I : Set (Edge l)) : Set (Edge l) :=
  {e | e ∉ I ∧ ∃ x d, e ∈ face x d ∧ ∃ b ∈ face x d, b ∈ I}

lemma face_equal (x : Site l) (d : Directions) {U V : Configuration g l}
    (h : EqOn U V (face x d)) : leaf U x d = leaf V x d := by
  have ha := h (show (x,d.1.1) ∈ face x d by simp [face])
  have hb := h (show (x+δ d.1.1,d.1.2) ∈ face x d by simp [face])
  have hc := h (show (x+δ d.1.2,d.1.1) ∈ face x d by simp [face])
  have hd := h (show (x,d.1.2) ∈ face x d by simp [face])
  change cost (U (x,d.1.1) * (U (x+δ d.1.1,d.1.2) *
    ((U (x+δ d.1.2,d.1.1))⁻¹ * (U (x,d.1.2))⁻¹))) = _
  rw [ha,hb,hc,hd]
  rfl

variable {I : Set (Edge l)} {U V : Configuration g l}

lemma energy_ratio (h : EqOn U V (rim I)) (Z W : Configuration g l) :
    wilsonEnergy (splice I U Z) + wilsonEnergy (splice I V W) =
      wilsonEnergy (splice I V Z) + wilsonEnergy (splice I U W) := by
  simp only [face_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hh : ∃ b ∈ face x d, b ∈ I
  · have he (A : Configuration g l) :
        leaf (splice I U A) x d = leaf (splice I V A) x d := by
      apply face_equal
      intro e he
      by_cases hm : e ∈ I
      · simp only [splice,if_pos hm]
      · simp only [splice,if_neg hm]
        exact h ⟨hm,x,d,he,hh⟩
    rw [he,he W]
  · have he (A : Configuration g l) :
        leaf (splice I A Z) x d = leaf (splice I A W) x d := by
      apply face_equal
      intro e he
      have hm : e ∉ I := fun hm => hh ⟨e,he,hm⟩
      simp only [splice,if_neg hm]
    rw [he,he V,add_comm]

lemma density_ratio (β : ℝ) (h : EqOn U V (rim I)) (Z W : Configuration g l) :
    density β (splice I U Z) * density β (splice I V W) =
      density β (splice I V Z) * density β (splice I U W) := by
  simp only [density,weight,← Complex.ofReal_mul,← Real.exp_add,← mul_add,energy_ratio h Z W]

lemma local_ratio {F : Configuration g l → ℂ} (h : depends I F)
    (Z : Configuration g l) : F (splice I U Z) = F (splice I V Z) := by
  refine h _ _ (fun e he => ?_)
  simp only [splice,if_pos he]

/-- At every mesh and coupling the conditional insertion is a function only of
the outer rim, including in the case where the rim is empty. -/
theorem markov (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
    {F : Configuration g l → ℂ} (h : depends I F) :
    depends (rim I) (expect μ β I F) := by
  intro U V he
  let c := density β (splice I V 1) / density β (splice I U 1)
  have hc : c ≠ 0 := div_ne_zero (density_ne _ _) (density_ne _ _)
  have hx (Z : Configuration g l) :
      density β (splice I V Z) = c * density β (splice I U Z) := by
    unfold c
    rw [div_mul_eq_mul_div,eq_div_iff (density_ne _ _),mul_comm (density β (splice I V 1))]
    exact (density_ratio β he Z 1).symm
  have hf (Z : Configuration g l) : F (splice I V Z) = F (splice I U Z) := local_ratio h Z
  unfold expect den
  simp_rw [hx,hf,mul_assoc,integral_const_mul]
  exact (mul_div_mul_left _ _ hc).symm

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
variable {I J : Set (Edge l)}

omit [IsProbabilityMeasure μ] in
lemma take_out (F : Configuration g l → ℂ)
    {G : Configuration g l → ℂ} (h : depends J G) (hd : Disjoint I J)
    (U : Configuration g l) :
    expect μ β I (fun V => F V * G V) U = expect μ β I F U * G U := by
  have he (V : Configuration g l) : G (splice I U V) = G U := by
    refine h _ _ (fun e he => ?_)
    exact if_neg (fun hi => Set.disjoint_left.mp hd hi he)
  unfold expect
  simp_rw [he,← mul_assoc,integral_mul_const,div_mul_eq_mul_div]

/-- Subtracting the conditional mean gives a local term invisible to
every product of observables outside the block. The scalar term is retained. -/
lemma noise (I : Set (Edge l)) (c : ℂ) {F : Configuration g l → ℂ}
    (hc : Continuous F) (U : Configuration g l) :
    expect μ β I (fun V => F V + (c - expect μ β I F V)) U = c := by
  let a := c - expect μ β I F U
  have hi : Continuous (fun V => density β (splice I U V) * F (splice I U V)) :=
    ((density_cont β).mul hc).comp (fixed_cont _ _)
  have hj : Continuous (fun V => density β (splice I U V) * a) :=
    ((density_cont β).comp (fixed_cont I U)).mul continuous_const
  have he : expect μ β I (fun V => F V + (c - expect μ β I F V)) U =
      expect μ β I F U + a := by
    rw [expect]
    simp only [expect_splice,mul_add]
    conv_rhs => rw [expect]
    rw [integral_add (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_mul_const,add_div,mul_comm _ a,mul_div_assoc]
    erw [div_self (den_ne μ β I U),mul_one]
  rw [he,show a = c - expect μ β I F U from rfl,add_sub_cancel]

variable [μ.IsHaarMeasure]

lemma replace_one {F G : Configuration g l → ℂ} (hc : Continuous F)
    (hg : Continuous G) (h : depends J G) (hd : Disjoint I J) :
    ∫ U, F U * G U ∂wilsonLaw g l β μ =
      ∫ U, expect μ β I F U * G U ∂wilsonLaw g l β μ := by
  rw [← law μ β I (F := fun U => F U * G U) (hc.mul hg)]
  simp_rw [take_out μ β F h hd]

variable {ι : Type} [Fintype ι]

theorem replace_many (F H : ι → Configuration g l → ℂ)
    (I J : ι → Set (Edge l))
    (hF : ∀ i, Continuous (F i)) (hH : ∀ i, Continuous (H i))
    (hL : ∀ i, depends (J i) (F i)) (hR : ∀ i, depends (J i) (H i))
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (J j))
    (he : ∀ i U, expect μ β (I i) (F i) U = H i U) :
    ∫ U, ∏ i, F i U ∂wilsonLaw g l β μ =
      ∫ U, ∏ i, H i U ∂wilsonLaw g l β μ := by
  let M := fun (s : Finset ι) i => if i ∈ s then H i else F i
  have aux (s : Finset ι) :
      ∫ U, ∏ i, F i U ∂wilsonLaw g l β μ =
        ∫ U, ∏ i, M s i U ∂wilsonLaw g l β μ := by
    induction s using Finset.induction_on with
    | empty => simp [M]
    | @insert i s hi ih =>
      let S := (Finset.univ : Finset ι).erase i
      let G := fun U => ∏ j ∈ S, M s j U
      have hg : Continuous G := by
        refine continuous_finsetProd _ (fun j _ => ?_)
        by_cases hj : j ∈ s
        · simpa only [M,if_pos hj] using hH j
        · simpa only [M,if_neg hj] using hF j
      have hr : depends (I i)ᶜ G := by
        intro U V huv
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji := (Finset.mem_erase.mp hj).1
        have hsub : J j ⊆ (I i)ᶜ :=
          fun _ hx hy => Set.disjoint_left.mp (hd i j hji.symm) hy hx
        by_cases hjs : j ∈ s
        · simp only [M,if_pos hjs];exact hR j _ _ (huv.mono hsub)
        · simp only [M,if_neg hjs];exact hL j _ _ (huv.mono hsub)
      have h₁ (U : Configuration g l) : ∏ j, M s j U = F i U * G U := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [M,if_neg hi,G,S]
      have h₂ (U : Configuration g l) : ∏ j, M (insert i s) j U = H i U * G U := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [M,Finset.mem_insert,eq_self,true_or,if_true]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by
          simp only [M,(Finset.mem_erase.mp hj).1,false_or]
      rw [ih]
      simp_rw [h₁,h₂,← he i]
      exact replace_one μ β (hF i) hg hr disjoint_compl_right
  simpa only [M,Finset.mem_univ,if_true] using aux Finset.univ

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open scoped Pointwise

abbrev Point := Axis → ℤ
def wrap (l : ℕ+) (a : Point) : Site l := fun i => (a i : ZMod l.val)
def step (i : Axis) : Point := Pi.single i 1

@[simp] lemma wrap_zero : wrap l 0 = 0 := by ext; simp [wrap]
@[simp] lemma wrap_add (a b : Point) : wrap l (a+b) = wrap l a + wrap l b := by
  ext; simp [wrap]
@[simp] lemma wrap_sub (a b : Point) : wrap l (a-b) = wrap l a - wrap l b := by
  ext; simp [wrap]
@[simp] lemma wrap_step (i : Axis) : wrap l (step i) = δ i := by
  ext j
  by_cases h : j = i
  · subst j; simp [wrap,step,δ]
  · simp [wrap,step,δ,Pi.single_eq_of_ne h]

def steps : Finset Point := insert 0 (Finset.univ.image step)
def corners : Finset Point := steps + steps
def thicken (s : Finset Point) : Finset Point := (s + corners) - corners
def nodes (s : Finset Point) (x : Site l) : Set (Site l) :=
  {y | ∃ a ∈ s, wrap l a + x = y}
def starBlock (S : Set (Site l)) : Set (Edge l) :=
  {e | e.1 ∈ S ∨ e.1 + δ e.2 ∈ S}
def internal (S : Set (Site l)) : Set (Edge l) :=
  {e | e.1 ∈ S ∧ e.1 + δ e.2 ∈ S}

lemma int_sub {S : Set (Site l)} : internal S ⊆ starBlock S := fun _ h => .inl h.1
lemma int_mono {S T : Set (Site l)} (h : S ⊆ T) : internal S ⊆ internal T :=
  fun _ e => ⟨h e.1,h e.2⟩
lemma star_disjoint {S T : Set (Site l)} (h : Disjoint S T) :
    Disjoint (starBlock S) (internal T) := by
  exact Set.disjoint_left.mpr fun _ e f => e.elim
    (fun p => Set.disjoint_left.mp h p f.1) (fun p => Set.disjoint_left.mp h p f.2)

lemma origin : (0 : Point) ∈ steps := by simp [steps]
lemma axial (i : Axis) : step i ∈ steps := by simp [steps]
lemma join_corner {a b : Point} (ha : a ∈ steps) (hb : b ∈ steps) :
    a + b ∈ corners := Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩
lemma in_corner {a : Point} (h : a ∈ steps) : a ∈ corners :=
  by simpa using join_corner h origin

lemma sub_thick (s : Finset Point) (x : Site l) : nodes s x ⊆ nodes (thicken s) x := by
  rintro _ ⟨a,ha,rfl⟩
  have hh := in_corner origin
  refine ⟨a,?_,rfl⟩
  exact Finset.mem_sub.mpr ⟨a+0,Finset.mem_add.mpr ⟨a,ha,0,hh,rfl⟩,0,hh,by simp⟩

lemma cover {s : Finset Point} {x y : Site l} {a : Site l}
    (h : a ∈ nodes s x) (h' : a ∈ nodes corners y) :
    nodes corners y ⊆ nodes (thicken s) x := by
  rcases h with ⟨z,hz,rfl⟩
  rcases h' with ⟨u,hu,hu'⟩
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨z + v - u,Finset.mem_sub.mpr ⟨_,Finset.mem_add.mpr ⟨z,hz,v,hv,rfl⟩,u,hu,rfl⟩,?_⟩
  rw [wrap_sub,wrap_add,show wrap l z + wrap l v - wrap l u + x =
    (wrap l z + x) + (wrap l v - wrap l u) by abel,← hu']
  abel

lemma corner0 (y : Site l) : y ∈ nodes corners y :=
  ⟨0,in_corner origin,by simp⟩
lemma corner1 (i : Axis) (y : Site l) : y + δ i ∈ nodes corners y :=
  ⟨step i,in_corner (axial i),by simp [add_comm]⟩
lemma corner2 (i j : Axis) (y : Site l) : y + δ i + δ j ∈ nodes corners y :=
  ⟨step i + step j,join_corner (axial i) (axial j),by simp only [wrap_add,wrap_step];abel⟩

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

lemma face_corner (y : Site l) (d : Directions) :
    face y d ⊆ internal (nodes corners y) := by
  intro e he
  simp only [face, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact ⟨corner0 _,corner1 _ _⟩
  · exact ⟨corner1 _ _,corner2 _ _ _⟩
  · exact ⟨corner1 _ _,corner2 _ _ _⟩
  · exact ⟨corner0 _,corner1 _ _⟩

lemma cover_block {s : Finset Point} {x y : Site l} {e : Edge l}
    (h : e ∈ starBlock (nodes s x)) (h' : e ∈ internal (nodes corners y)) :
    nodes corners y ⊆ nodes (thicken s) x :=
  h.elim (fun h => cover h h'.1) (fun h => cover h h'.2)

lemma star_thick (s : Finset Point) (x : Site l) :
    starBlock (nodes s x) ⊆ internal (nodes (thicken s) x) := by
  intro e he
  have hh : e ∈ internal (nodes corners e.1) := ⟨corner0 _,corner1 _ _⟩
  exact int_mono (cover_block he hh) hh

/-- Both endpoints of every remaining link lie outside the original stencil. -/
theorem rim_boundary (s : Finset Point) (x : Site l) :
    rim (starBlock (nodes s x)) ⊆ internal (nodes (thicken s) x \ nodes s x) := by
  rintro e ⟨h,x',d,hf,b,hb,hb'⟩
  have he := int_mono (cover_block hb' (face_corner x' d hb)) (face_corner x' d hf)
  exact ⟨⟨he.1,fun h' => h (.inl h')⟩,⟨he.2,fun h' => h (.inr h')⟩⟩

lemma int_boundary (s : Finset Point) (x : Site l) :
    internal (nodes (thicken s) x \ nodes s x) ⊆
        internal (nodes (thicken s) x) := int_mono sdiff_subset

lemma boundary_finite (s : Finset Point) (x : Site l) :
    nodes (thicken s) x \ nodes s x ⊆ nodes (thicken s \ s) x := by
  rintro _ ⟨⟨z,hz,rfl⟩,h⟩
  exact ⟨z,Finset.mem_sdiff.mpr ⟨hz,fun hm => h ⟨_,hm,rfl⟩⟩,rfl⟩

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} (C : WilsonFamily g)

def deltaShift (a b : Point) (i j : Fin n) (k : Axis) (h : ℝ) (y : Points n) : ℝ :=
  y i k - y j k + h * ((a k : ℝ) - (b k : ℝ))

lemma collision {N p : ℕ} {a b : Point} {i j : Fin n}
    (x : Fin n → Site (C.period p * C.denominator N))
    (h : wrap _ a + x i = wrap _ b + x j) (k : Axis) :
    ∃ z : ℤ, deltaShift a b i j k (C.mesh N) (placed C N p x) =
      (C.period p).val * (z : ℝ) := by
  let m := (C.period p * C.denominator N).val
  have he : (a k : ZMod m) + x i k = (b k : ZMod m) + x j k := congrFun h k
  let d := a k + (x i k).valMinAbs - (b k + (x j k).valMinAbs)
  have hd : (d : ZMod m) = 0 := by
    simp only [d, Int.cast_sub,Int.cast_add,ZMod.coe_valMinAbs,he,sub_self]
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp hd
  refine ⟨z,?_⟩
  have hz' : (d : ℝ) = (m : ℝ) * (z : ℝ) := by exact_mod_cast hz
  have hm : (m : ℝ) * C.mesh N = (C.period p).val := period_mesh C N p
  calc
    _ = (d : ℝ) * C.mesh N := by
      change C.mesh N * ((x i k).valMinAbs : ℝ) - C.mesh N * ((x j k).valMinAbs : ℝ) +
        C.mesh N * ((a k : ℝ) - (b k : ℝ)) = _
      simp only [d,Int.cast_sub,Int.cast_add]
      ring
    _ = _ := by rw [hz',← hm]; ring

lemma not_multiple {r P : ℝ} (hr : 0 < |r|) (hP : |r| < P) (z : ℤ) :
    r ≠ P * (z : ℝ) := by
  intro he
  rw [he] at hr hP
  by_cases hz : z = 0
  · simp [hz] at hr
  have hp := hr.trans hP
  have hz' : 1 ≤ |(z : ℝ)| := by
    have h0 := abs_pos.mpr hz
    have hh : 1 ≤ |z| := by omega
    exact_mod_cast hh
  rw [abs_mul,abs_of_pos hp] at hP
  exact hP.not_ge (le_mul_of_one_le_right hp.le hz')

lemma axis_gap {t : WilsonFamily.SeparatedTest n} {p : ℕ} (hp : C.suitable p t)
    {i j : Fin n} (hij : i ≠ j) (a b : Point) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ y ∈ tsupport t, ∃ k : Axis,
      0 < |deltaShift a b i j k h y| ∧ |deltaShift a b i j k h y| < (C.period p).val := by
  have hc : IsCompact (tsupport t) := t.hasCompactSupport
  refine hc.eventually_forall_of_forall_eventually (fun y hy => ?_)
  have hinj : Injective y.ofLp := t.tsupport_subset hy
  obtain ⟨k,hk⟩ : ∃ k : Axis, y i k ≠ y j k := by
    by_contra! h
    exact hij (hinj (PiLp.ext h))
  have hl : 0 < |deltaShift a b i j k 0 y| := by
    simpa [deltaShift] using abs_pos.mpr (sub_ne_zero.mpr hk)
  have hu : |deltaShift a b i j k 0 y| < (C.period p).val := by
    simp only [deltaShift,zero_mul,add_zero,abs_lt]
    constructor <;> linarith [(hp hy i k).1,(hp hy i k).2,(hp hy j k).1,(hp hy j k).2]
  have hcont : Continuous fun z : ℝ × Points n => |deltaShift a b i j k z.1 z.2| := by
    unfold deltaShift
    fun_prop
  filter_upwards [hcont.continuousAt.eventually (Ioo_mem_nhds hl hu)] with z hz
  exact ⟨k,hz⟩

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} (C : WilsonFamily g)

lemma avoid_wrap {t : WilsonFamily.SeparatedTest n} {p : ℕ} (hp : C.suitable p t)
    {i j : Fin n} (hij : i ≠ j) (a b : Point) :
    ∀ᶠ N in atTop, ∀ x : Fin n → Site (C.period p * C.denominator N),
      t (placed C N p x) ≠ 0 → wrap _ a + x i ≠ wrap _ b + x j := by
  filter_upwards [(mesh_limit C).eventually (axis_gap C hp hij a b)] with N hN
  intro x hx he
  obtain ⟨k,hk,hk'⟩ := hN _ (subset_tsupport t hx)
  obtain ⟨z,hz⟩ := collision C x he k
  exact not_multiple hk hk' z hz

/-- All translated stencils are simultaneously disjoint at sufficiently fine
mesh across the support of a fixed separated test, even on a periodic box. -/
theorem disjoint_eventually {t : WilsonFamily.SeparatedTest n} {p : ℕ} (hp : C.suitable p t)
    (s : Fin n → Finset Point) :
    ∀ᶠ N in atTop, ∀ x : Fin n → Site (C.period p * C.denominator N),
      t (placed C N p x) ≠ 0 → ∀ i j, i ≠ j →
        Disjoint (nodes (s i) (x i)) (nodes (s j) (x j)) := by
  have he : ∀ᶠ N in atTop, ∀ i j : Fin n, i ≠ j →
      ∀ a ∈ s i, ∀ b ∈ s j, ∀ x : Fin n → Site (C.period p * C.denominator N),
        t (placed C N p x) ≠ 0 → wrap _ a + x i ≠ wrap _ b + x j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hh := (eventually_all_finite (s i).finite_toSet).mpr fun a _ =>
      (eventually_all_finite (s j).finite_toSet).mpr fun b _ => avoid_wrap C hp hij a b
    exact hh.mono fun _ h _ => h
  filter_upwards [he] with N hN
  intro x hx i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hb'⟩
  exact hN i j hij a ha b hb x hx hb'.symm

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

abbrev side (C : WilsonFamily g) (N p : ℕ) := C.period p * C.denominator N

/-- Only the integer footprint is fixed. The formula may vary arbitrarily
with mesh, volume and position. No uniform bounds on its values are imposed. -/
structure Rule (C : WilsonFamily g) where
  stencil : Finset Point
  eval (N p : ℕ) : Site (side C N p) → Configuration g (side C N p) → ℂ
  continuous (N p x) : Continuous (eval N p x)
  invariant (N p x) (t : Site (side C N p) → g.image) (U) :
    eval N p x (gauge t U) = eval N p x U
  footprint (N p x) : depends (internal (nodes stencil x)) (eval N p x)

variable (C) in
def scalarRule (c : ℂ) : Rule C where
  stencil := ∅
  eval _ _ _ _ := c
  continuous _ _ _ := continuous_const
  invariant _ _ _ _ _ := rfl
  footprint _ _ _ _ _ _ := rfl

def build (f : A → Rule C) : WilsonFamily g :=
  { C with Token := A, insertion := fun N p a => (f a).eval N p }

theorem build_regular (hc : WilsonRegularity C) (f : A → Rule C) :
    WilsonRegularity (build f) := by
  refine ⟨hc.running,fun N p a => (f a).continuous N p,
    fun N p a => (f a).invariant N p,?_⟩
  intro a
  refine ⟨(f a).stencil,?_⟩
  intro N p x _ U V h
  exact (f a).footprint N p x U V fun e he =>
    h e (Finset.mem_image.mpr he.1) (Finset.mem_image.mpr he.2)

def original (hc : WilsonRegularity C) (v : C.Token) : Rule C where
  stencil := (hc.localSupport v).choose
  eval N p := C.insertion N p v
  continuous N p := hc.continuous N p v
  invariant N p := hc.invariant N p v
  footprint N p x U V h := by
    refine (hc.localSupport v).choose_spec N p x U V fun e he he' => ?_
    exact h ⟨Finset.mem_image.mp he, Finset.mem_image.mp he'⟩

namespace Rule

variable (f : Rule C)

def block (N p : ℕ) (x : Site (side C N p)) : Set (Edge (side C N p)) :=
  starBlock (nodes f.stencil x)

def shell : Rule C where
  stencil := thicken f.stencil \ f.stencil
  eval N p x := expect C.haar (C.beta N p) (f.block N p x) (f.eval N p x)
  continuous N p x := by
    have := C.probability
    exact expect_cont _ _ _ (f.continuous _ _ _)
  invariant N p x t := by
    have := C.probability
    have := C.invariantHaar
    exact expect_invariant _ _ _ t (f.invariant _ _ _ t)
  footprint N p x := by
    have := C.probability
    apply (markov C.haar (C.beta N p) ((f.footprint N p x).mono int_sub)).mono
    exact (rim_boundary f.stencil x).trans (int_mono (boundary_finite _ _))

/-- The actual dependence is disjoint from the core also on small tori
where two different integer offsets can name the same site. -/
theorem exterior (N p : ℕ) (x : Site (side C N p)) :
    depends (internal (nodes (thicken f.stencil) x \ nodes f.stencil x))
      (f.shell.eval N p x) := by
  have := C.probability
  exact (markov C.haar (C.beta N p) ((f.footprint N p x).mono int_sub)).mono
    (rim_boundary f.stencil x)

end Rule

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

lemma nodes_mono {s t : Finset Point} (h : s ⊆ t) (x : Site l) :
    nodes s x ⊆ nodes t x := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,h hz,rfl⟩

/-- A fixed core may be chosen separately for every insertion. -/
def Replaces (f h : Rule C) : Prop :=
  ∃ s : Finset Point, ∀ N p x U,
    expect C.haar (C.beta N p) (starBlock (nodes s x)) (f.eval N p x) U = h.eval N p x U

variable {F H : A → Rule C}

theorem finite_exchange (hr : ∀ a, Replaces (F a) (H a)) (v : Fin n → A)
    {t : WilsonFamily.SeparatedTest n} {p : ℕ} (hp : C.suitable p t) :
    ∀ᶠ N in atTop, ∀ x : Fin n → Site (side C N p), t (placed C N p x) ≠ 0 →
      (build F).finiteMoment N p v x = (build H).finiteMoment N p v x := by
  have := C.probability
  have := C.invariantHaar
  choose s hs using hr
  let ext := fun a => s a ∪ ((F a).stencil ∪ (H a).stencil)
  have hc (a : A) : s a ⊆ ext a := Finset.subset_union_left
  have hf (a : A) : (F a).stencil ⊆ ext a :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hh (a : A) : (H a).stencil ⊆ ext a :=
    Finset.subset_union_right.trans Finset.subset_union_right
  filter_upwards [disjoint_eventually C hp (ext ∘ v)] with N hN
  intro x hx
  refine replace_many C.haar (C.beta N p) (fun i => (F (v i)).eval N p (x i))
    (fun i => (H (v i)).eval N p (x i))
    (fun i => starBlock (nodes (s (v i)) (x i)))
    (fun i => internal (nodes (ext (v i)) (x i)))
    (fun i => (F _).continuous _ _ _) (fun i => (H _).continuous _ _ _)
    (fun i => ((F _).footprint _ _ _).mono (int_mono (nodes_mono (hf _) _)))
    (fun i => ((H _).footprint _ _ _).mono (int_mono (nodes_mono (hh _) _)))
    (fun i j hij => star_disjoint ((hN x hx i j hij).mono_left (nodes_mono (hc _) _)))
    (fun i => hs _ _ _ _)

theorem exact_exchange (hr : ∀ a, Replaces (F a) (H a)) (v : Fin n → A)
    {t : WilsonFamily.SeparatedTest n} {p : ℕ} (hp : C.suitable p t) :
    (fun N => (build F).smear N p v t) =ᶠ[atTop] fun N => (build H).smear N p v t := by
  filter_upwards [finite_exchange hr v hp] with N hN
  unfold WilsonFamily.smear
  refine congrArg ((C.mesh N : ℂ) ^ (4*n) * ·) (Finset.sum_congr rfl fun x _ => ?_)
  change t (placed C N p x) * _ = t (placed C N p x) * _
  by_cases h : t (placed C N p x) = 0
  · rw [h,zero_mul,zero_mul]
  · rw [hN x h]

/-- Every mesh limit at a suitable volume, and then the volume limit, is
preserved. There is no interchange of these two limits. -/
theorem transfer (hr : ∀ a, Replaces (F a) (H a)) (order : ℕ → ℕ)
    (K : {m : ℕ} → (Fin m → A) → Points m → ℂ) :
    (build F).Converges order K ↔ (build H).Converges order K := by
  constructor
  · intro h m v t
    obtain ⟨ha,r,hb,hc⟩ := h m v t
    exact ⟨ha,r,fun p hp => (hb p hp).congr' (exact_exchange hr v hp),hc⟩
  · intro h m v t
    obtain ⟨ha,r,hb,hc⟩ := h m v t
    exact ⟨ha,r,fun p hp => (hb p hp).congr' (exact_exchange hr v hp).symm,hc⟩

def exteriorFamily (hc : WilsonRegularity C) := build (fun v => (original hc v).shell)

/-- Every regular Wilson family has a representative in which only the
exterior links of each token enter, with the very same separated limits. -/
theorem shell_transfer (hc : WilsonRegularity C) (order : ℕ → ℕ)
    (K : {m : ℕ} → (Fin m → C.Token) → Points m → ℂ) :
    WilsonRegularity (exteriorFamily hc) ∧
      (C.Converges order K ↔ (exteriorFamily hc).Converges order K) := by
  refine ⟨build_regular hc _,?_⟩
  exact transfer (F := original hc) (H := fun v => (original hc v).shell)
    (fun v => ⟨_,fun _ _ _ _ => rfl⟩) order K

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
  (I : Set (Edge l)) (F : Configuration g l → ℂ)

def centered (U : Configuration g l) : ℂ := F U - expect μ β I F U
def sizeSq (z : ℂ) : ℂ := (↑(‖z‖ ^ 2 : ℝ) : ℂ)
def dispersion (U : Configuration g l) : ℝ :=
  (expect μ β I (sizeSq ∘ centered μ β I F) U).re

lemma size_cont : Continuous sizeSq :=
  Complex.continuous_ofReal.comp (continuous_id.norm.pow 2)

lemma center_cont (hc : Continuous F) : Continuous (centered μ β I F) :=
  hc.sub (expect_cont μ β I hc)

lemma dispersion_cont (hc : Continuous F) : Continuous (dispersion μ β I F) :=
  Complex.continuous_re.comp
    (expect_cont μ β I (size_cont.comp (center_cont μ β I F hc)))

omit [IsProbabilityMeasure μ] in
lemma dispersion_splice (U V : Configuration g l) :
    dispersion μ β I F (splice I U V) = dispersion μ β I F U := by
  simp only [dispersion,expect_splice]

omit [IsProbabilityMeasure μ] in
lemma second_identity (U : Configuration g l) :
    expect μ β I (sizeSq ∘ centered μ β I F) U =
      (↑((∫ V, weight β (splice I U V) * ‖F (splice I U V) - expect μ β I F U‖ ^ 2
        ∂prior l μ) / (∫ V, weight β (splice I U V) ∂prior l μ)) : ℂ) := by
  rw [Complex.ofReal_div,← integral_complex_ofReal,← integral_complex_ofReal]
  rw [expect]
  simp only [den,density,comp_apply,sizeSq,centered,expect_splice,Complex.ofReal_mul]

omit [IsProbabilityMeasure μ] in
lemma second_real (U : Configuration g l) :
    expect μ β I (sizeSq ∘ centered μ β I F) U = (dispersion μ β I F U : ℂ) := by
  unfold dispersion
  rw [second_identity,Complex.ofReal_re]

lemma mean_zero (hc : Continuous F) (U : Configuration g l) :
    expect μ β I (centered μ β I F) U = 0 := by
  simpa only [zero_sub,← sub_eq_add_neg] using! noise μ β I 0 hc U

lemma dispersion_depends (hf : depends I F) :
    depends (rim I) (fun U => (dispersion μ β I F U : ℂ)) := by
  have he (U : Configuration g l) :
      (dispersion μ β I F U : ℂ) =
        expect μ β I (fun V => sizeSq (F V - expect μ β I F U)) U := by
    rw [← second_real, expect, expect]
    simp only [comp_apply,centered,expect_splice]
  intro U V huv
  dsimp only
  rw [he,he V,markov μ β hf U V huv]
  apply markov μ β _ _ _ huv
  intro X Y h
  dsimp only
  rw [hf X Y h]

variable [μ.IsHaarMeasure]
omit [IsProbabilityMeasure μ] in

/-- Every exterior configuration yields strictly positive variance as soon
as the observable is a nonconstant continuous function of the inner links. -/
theorem dispersion_pos (hc : Continuous F) (hf : depends I F)
    (hn : ∃ U V, F U ≠ F V) (U : Configuration g l) : 0 < dispersion μ β I F U := by
  have h (V : Configuration g l) : F (splice I U V) = F V :=
    hf _ _ fun _ he => if_pos he
  have ha : ∃ V, F V ≠ expect μ β I F U := by
    obtain ⟨A,B,hne⟩ := hn
    by_contra! hconst
    exact hne ((hconst A).trans (hconst B).symm)
  obtain ⟨V,hV⟩ := ha
  have hw : Continuous (fun Z => weight β (splice I U Z)) :=
    (weight_cont _).comp (fixed_cont _ _)
  have he : Continuous (fun Z => weight β (splice I U Z) *
      ‖F (splice I U Z) - expect μ β I F U‖ ^ 2) :=
    hw.mul (((hc.comp (fixed_cont _ _)).sub continuous_const).norm.pow _)
  unfold dispersion
  rw [second_identity,Complex.ofReal_re]
  apply div_pos
  · apply he.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := V)
      (HasCompactSupport.of_compactSpace _) (fun _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    rw [h]
    exact mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hV)))
  · exact integral_exp_pos
      (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

variable (μ : Measure g.image) (β : ℝ)
  (I : Set (Edge l)) (F : Configuration g l → ℂ)

def rescale (r : ℝ) (U : Configuration g l) :=
  centered μ β I F U * (↑(Real.sqrt (r / dispersion μ β I F U)) : ℂ)

lemma factor (a : Configuration g l → ℂ)
    (h : ∀ U V, a (splice I U V) = a U) (U : Configuration g l) :
    expect μ β I (fun V => F V * a V) U = expect μ β I F U * a U := by
  rw [expect,expect]
  simp_rw [h,← mul_assoc,integral_mul_const,div_mul_eq_mul_div]

lemma size_mul (z w : ℂ) : sizeSq (z*w) = sizeSq z * sizeSq w := by
  simp only [sizeSq,norm_mul,mul_pow,Complex.ofReal_mul]

lemma size_root {x : ℝ} (hx : 0 ≤ x) : sizeSq (↑(Real.sqrt x) : ℂ) = x := by
  rw [sizeSq,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx]

variable [IsProbabilityMeasure μ]

lemma rescale_mean (r : ℝ) (hc : Continuous F) (U : Configuration g l) :
    expect μ β I (rescale μ β I F r) U = 0 := by
  unfold rescale
  rw [factor μ β I _ (fun V => (↑(Real.sqrt (r / dispersion μ β I F V)) : ℂ))
    (fun V W => by rw [dispersion_splice]),mean_zero μ β I F hc,zero_mul]

variable [μ.IsHaarMeasure]

omit [IsProbabilityMeasure μ] in
lemma rescale_second {r : ℝ} (hr : 0 ≤ r) (hc : Continuous F) (hf : depends I F)
    (hn : ∃ U V, F U ≠ F V) (U : Configuration g l) :
    expect μ β I (sizeSq ∘ rescale μ β I F r) U = (r : ℂ) := by
  have hp := dispersion_pos μ β I F hc hf hn U
  simp only [Function.comp_def,rescale,size_mul]
  erw [factor μ β I (sizeSq ∘ centered μ β I F)
    (fun V => sizeSq (↑(Real.sqrt (r / dispersion μ β I F V)) : ℂ))
    (fun V W => by rw [dispersion_splice]),second_real,
    size_root (div_nonneg hr hp.le),Complex.ofReal_div,
    mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

lemma rescale_cont (r : ℝ) (hc : Continuous F) (hf : depends I F)
    (hn : ∃ U V, F U ≠ F V) : Continuous (rescale μ β I F r) :=
  (center_cont μ β I F hc).mul (Complex.continuous_ofReal.comp
    (continuous_const.div (dispersion_cont μ β I F hc)
      (fun U => (dispersion_pos μ β I F hc hf hn U).ne')).sqrt)

lemma rescale_invariant (r : ℝ) (t : Site l → g.image) (h : ∀ U, F (gauge t U) = F U)
    (U : Configuration g l) : rescale μ β I F r (gauge t U) = rescale μ β I F r U := by
  have he (V : Configuration g l) : centered μ β I F (gauge t V) = centered μ β I F V := by
    unfold centered
    rw [h,expect_invariant μ β I t h]
  have hs (V : Configuration g l) :
      (sizeSq ∘ centered μ β I F) (gauge t V) = (sizeSq ∘ centered μ β I F) V :=
    congrArg sizeSq (he V)
  unfold rescale dispersion
  rw [he,expect_invariant μ β I t hs]

omit [μ.IsHaarMeasure] in
lemma rescale_support (r : ℝ) (hf : depends I F) :
    depends (I ∪ rim I) (rescale μ β I F r) := by
  intro U V huv
  have hh : EqOn U V (rim I) := huv.mono subset_union_right
  have ha := Complex.ofReal_injective (dispersion_depends μ β I F hf U V hh)
  unfold rescale centered
  rw [hf U V (huv.mono subset_union_left),markov μ β hf U V hh,ha]

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

lemma exp_commute {X Y : Mat g}
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) * Y = Y * NormedSpace.exp (t • X)) :
    X * Y = Y * X := by
  have hd : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • X)) X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using!
      hasDerivAt_exp_smul_const X (0:ℝ)
  have he := hd.mul_const Y
  rw [show (fun t : ℝ => NormedSpace.exp (t • X) * Y) =
    (fun t : ℝ => Y * NormedSpace.exp (t • X)) from funext h] at he
  exact he.unique (hd.const_mul Y)

lemma nonabelian (hg : g.IsSimple) : ∃ a b : g.image, a*b ≠ b*a := by
  obtain ⟨X,hX,Y,hY,hXY⟩ := hg.1
  by_contra! h
  apply hXY
  apply sub_eq_zero.mpr
  apply exp_commute
  intro t
  apply Eq.symm
  apply exp_commute
  intro s
  obtain ⟨a,ha⟩ := (g.generates X).mp hX t
  obtain ⟨b,hb⟩ := (g.generates Y).mp hY s
  rw [← ha,← hb]
  exact congrArg mat (h b a)

def tile (C : WilsonFamily g) : Rule C where
  stencil := corners
  eval _ _ x U := (leaf U x ⟨(0,1), by decide⟩ : ℂ)
  continuous _ _ x := Complex.continuous_ofReal.comp
    (cost_cont.comp (YMUnit.plaquette_continuous g _ x 0 1))
  invariant _ _ _ _ _ := congrArg Complex.ofReal (gauge_leaf _ _ _ _)
  footprint _ _ x _ _ h := congrArg Complex.ofReal (face_equal x _ (h.mono (face_corner x _)))

/-- Constant links in the two directions can have nontrivial commutator.
This works even on a one-site torus. -/
theorem tile_varies (hg : g.IsSimple) (C : WilsonFamily g) (N p : ℕ)
    (x : Site (side C N p)) : ∃ U V, (tile C).eval N p x U ≠ (tile C).eval N p x V := by
  obtain ⟨a,b,hab⟩ := nonabelian hg
  let U : Configuration g (side C N p) := fun e => if e.2 = 0 then a else b
  have he : plaquette U x 0 1 = a * (b * (a⁻¹ * b⁻¹)) := by
    simp [plaquette,U]
  have h1 : plaquette (1 : Configuration g (side C N p)) x 0 1 = 1 := by simp [plaquette]
  refine ⟨U,1,fun h => hab ?_⟩
  change (cost (plaquette U x 0 1) : ℂ) =
    (cost (plaquette (1 : Configuration g (side C N p)) x 0 1) : ℂ) at h
  rw [he,h1,cost_one,Complex.ofReal_inj,cost_zero] at h
  calc
    _ = a * (b * (a⁻¹ * b⁻¹)) * (b * a) := by group
    _ = _ := by rw [h,one_mul]

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
  (I : Set (Edge l))

lemma add_fixed {F G : Configuration g l → ℂ}
    (hc : Continuous F) (h : ∀ U V, G (splice I U V) = G U) (U : Configuration g l) :
    expect μ β I (fun V => F V + G V) U = expect μ β I F U + G U := by
  have ha : Continuous (fun V => density β (splice I U V) * F (splice I U V)) :=
    ((density_cont β).mul hc).comp (fixed_cont _ _)
  have hb : Continuous (fun V => density β (splice I U V) * G U) :=
    ((density_cont β).comp (fixed_cont _ _)).mul continuous_const
  rw [expect,expect]
  simp only [h,mul_add]
  rw [integral_add (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),integral_mul_const,add_div]
  erw [mul_div_cancel_left₀ _ (den_ne μ β I U)]

lemma expect_scalar (c : ℂ) (U : Configuration g l) :
    expect μ β I (fun _ => c) U = c := by
  rw [expect,integral_mul_const]
  exact mul_div_cancel_left₀ _ (den_ne μ β I U)

abbrev Profile (C : WilsonFamily g) := (N p : ℕ) → Site (side C N p) → ℝ

namespace Rule

variable (f : Rule C) (hg : g.IsSimple) (r : Profile C)

def pad : Rule C :=
  { f with
    stencil := f.stencil ∪ corners
    footprint := fun N p x => (f.footprint N p x).mono
      (int_mono (nodes_mono Finset.subset_union_left x)) }

lemma tile_support (N p : ℕ) (x : Site (side C N p)) :
    depends (f.pad.block N p x) ((tile C).eval N p x) :=
  ((tile C).footprint N p x).mono
    ((int_mono (nodes_mono (show corners ⊆ f.pad.stencil from Finset.subset_union_right) x)).trans
      int_sub)

def fluctuation (hg : g.IsSimple) (r : Profile C) : Rule C where
  stencil := thicken f.pad.stencil
  eval N p x := rescale C.haar (C.beta N p) (f.pad.block N p x)
    ((tile C).eval N p x) (r N p x)
  continuous N p x := by
    have := C.probability
    have := C.invariantHaar
    exact rescale_cont _ _ _ _ _ ((tile C).continuous N p x) (f.tile_support N p x)
      (tile_varies hg C N p x)
  invariant N p x t := by
    have := C.probability
    have := C.invariantHaar
    exact rescale_invariant _ _ _ _ _ t ((tile C).invariant _ _ _ t)
  footprint N p x := by
    have := C.probability
    apply (rescale_support C.haar (C.beta N p) _ _ _ (f.tile_support N p x)).mono
    exact union_subset (star_thick _ _) ((rim_boundary _ _).trans (int_boundary _ _))

def dressed (hg : g.IsSimple) (r : Profile C) : Rule C where
  stencil := thicken f.pad.stencil
  eval N p x U := (f.fluctuation hg r).eval N p x U + f.pad.shell.eval N p x U
  continuous N p x := ((f.fluctuation hg r).continuous N p x).add
    (f.pad.shell.continuous N p x)
  invariant N p x t U := congrArg₂ (· + ·) ((f.fluctuation hg r).invariant N p x t U)
    (f.pad.shell.invariant N p x t U)
  footprint N p x U V h := congrArg₂ (· + ·)
    ((f.fluctuation hg r).footprint N p x U V h)
    ((f.pad.exterior N p x).mono (int_boundary _ _) U V h)

theorem conditional_mean (N p : ℕ) (x : Site (side C N p)) (U : Configuration g (side C N p)) :
    expect C.haar (C.beta N p) (f.pad.block N p x) ((f.dressed hg r).eval N p x) U =
      f.pad.shell.eval N p x U := by
  have := C.probability
  change expect _ _ _ (fun V => (f.fluctuation hg r).eval N p x V + f.pad.shell.eval N p x V) U = _
  rw [add_fixed C.haar (C.beta N p) (f.pad.block N p x) (G := f.pad.shell.eval N p x)
    ((f.fluctuation hg r).continuous N p x) (fun V W =>
      expect_splice C.haar (C.beta N p) (f.pad.block N p x) (f.pad.eval N p x) V W)]
  exact congrArg (· + f.pad.shell.eval N p x U)
    (rescale_mean _ _ _ _ _ ((tile C).continuous N p x) U) |>.trans (zero_add _)

theorem conditional_variance (hr : ∀ N p x, 0 ≤ r N p x) (N p : ℕ)
    (x : Site (side C N p)) (U : Configuration g (side C N p)) :
    expect C.haar (C.beta N p) (f.pad.block N p x)
      (fun V => sizeSq ((f.dressed hg r).eval N p x V - f.pad.shell.eval N p x V)) U =
      (r N p x : ℂ) := by
  have := C.invariantHaar
  simp only [dressed,add_sub_cancel_right]
  exact rescale_second _ _ _ _ (hr N p x) ((tile C).continuous N p x)
    (f.tile_support N p x) (tile_varies hg C N p x) U

end Rule

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

theorem dress_transfer (hg : g.IsSimple) (F : A → Rule C) (r : A → Profile C)
    (order : ℕ → ℕ) (K : {m : ℕ} → (Fin m → A) → Points m → ℂ) :
    (build F).Converges order K ↔
      (build (fun a => (F a).dressed hg (r a))).Converges order K := by
  let H := fun a => (F a).pad.shell
  have he (a : A) : Replaces (F a) (H a) := ⟨(F a).pad.stencil,fun _ _ _ _ => rfl⟩
  have hr (a : A) : Replaces ((F a).dressed hg (r a)) (H a) :=
    ⟨(F a).pad.stencil,(F a).conditional_mean hg (r a)⟩
  exact (transfer he order K).trans (transfer hr order K).symm

def modify (hc : WilsonRegularity C) (hg : g.IsSimple) (r : C.Token → Profile C) :=
  build (fun v => (original hc v).dressed hg (r v))

/-- The diagonal freedom applies even to a family with a prescribed limit
that has already been reconstructed, regardless of the character sector. -/
theorem general_freedom (hc : WilsonRegularity C) (hg : g.IsSimple)
    (r : C.Token → Profile C) (hr : ∀ a N p x, 0 ≤ r a N p x)
    (order : ℕ → ℕ) (K : {m : ℕ} → (Fin m → C.Token) → Points m → ℂ) :
    WilsonRegularity (modify hc hg r) ∧
    (C.Converges order K ↔ (modify hc hg r).Converges order K) ∧
    ∀ a : C.Token, ∀ N p x U,
      let I := (original hc a).pad.block N p x
      let F := (modify hc hg r).insertion N p a x
      let M := expect C.haar (C.beta N p) I (C.insertion N p a x)
      expect C.haar (C.beta N p) I F U = M U ∧
      expect C.haar (C.beta N p) I (fun V => sizeSq (F V - M V)) U = (r a N p x : ℂ) := by
  refine ⟨build_regular hc _, dress_transfer hg (original hc) r order K,?_⟩
  exact fun a N p x U => ⟨(original hc a).conditional_mean hg (r a) N p x U,
    (original hc a).conditional_variance hg (r a) (hr a) N p x U⟩

/-- Equality is exact at all sufficiently fine mesh sizes, even when the
specified variances grow faster than every power of the inverse mesh. -/
theorem same_smears (hc : WilsonRegularity C) (hg : g.IsSimple)
    (r : C.Token → Profile C) {p : ℕ} (v : Fin n → C.Token)
    {t : WilsonFamily.SeparatedTest n} (hp : C.suitable p t) :
    (fun N => C.smear N p v t) =ᶠ[atTop] fun N => (modify hc hg r).smear N p v t := by
  let F := original hc
  let H := fun a => (F a).pad.shell
  have he (a : C.Token) : Replaces (F a) (H a) := ⟨(F a).pad.stencil,fun _ _ _ _ => rfl⟩
  have hr (a : C.Token) : Replaces ((F a).dressed hg (r a)) (H a) :=
    ⟨(F a).pad.stencil,(F a).conditional_mean hg (r a)⟩
  exact (exact_exchange he v hp).trans (exact_exchange hr v hp).symm

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

variable (hc : WilsonRegularity C) (hg : g.IsSimple) (r : C.Token → Profile C)
  (T : Hierarchy C)

/-- Reattach the same continuum fields to the modified Wilson insertions. -/
def retain (hc : WilsonRegularity C) (hg : g.IsSimple)
    (r : C.Token → Profile C) (T : Hierarchy C) : Hierarchy (modify hc hg r) where
  H := T.H
  labels := T.labels
  theory := T.theory
  Field := T.Field
  fieldAdd := T.fieldAdd
  fieldSpace := T.fieldSpace
  fieldFinite := T.fieldFinite
  toLabel := T.toLabel
  project := T.project
  Character := T.Character
  characterMetric := T.characterMetric
  characterSets := T.characterSets
  characterBorel := T.characterBorel
  characterCompact := T.characterCompact
  phaseMeasure := T.phaseMeasure
  selected := T.selected
  correlation := T.correlation
  continuation := T.continuation
  Channel := T.Channel
  finiteChannels := T.finiteChannels
  actor := T.actor
  coefficient := T.coefficient
  centeredTrace := T.centeredTrace

theorem retain_reconstruction (h : T.Reconstructed) : (retain hc hg r T).Reconstructed :=
  ⟨h.wightman,h.faithful,h.injective,h.acts,h.covers,h.represents,h.normalized,
    h.fullSupport,h.permutation,h.smooth,h.characterContinuity,h.mixture,h.analytic,h.root,
    h.boundary⟩

theorem retain_limit {order : ℕ → ℕ}
    (h : C.Converges order (fun v => T.correlation none (T.project ∘ v))) :
    (modify hc hg r).Converges order
      (fun v => (retain hc hg r T).correlation none ((retain hc hg r T).project ∘ v)) :=
  (dress_transfer hg (original hc) r order (fun v => T.correlation none (T.project ∘ v))).mp h

/-- In particular the freedom survives the structural conditions of the full
problem whenever such a hierarchy exists. The spectral resolution is unchanged. -/
theorem retain_full {order : ℕ → ℕ}
    (h : T.Properties order) (ha : HasCurvatureFieldContent T)
    (hb : HasTranslationStressTensor T) :
    WilsonRegularity (modify hc hg r) ∧ (retain hc hg r T).Properties order ∧
    HasCurvatureFieldContent (retain hc hg r T) ∧
    HasTranslationStressTensor (retain hc hg r T) ∧
    (retain hc hg r T).theory = T.theory :=
  ⟨build_regular hc _,⟨retain_limit hc hg r T h.wilson,
    retain_reconstruction hc hg r T h.reconstruction,
    ⟨h.ope.coefficients,h.ope.remainder⟩,
    ⟨h.nonfree.centered,h.nonfree.amplitudePositive,h.nonfree.shortDistance,h.nonfree.excludes⟩⟩,
   ha,hb,rfl⟩

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (β : ℝ)
  (I : Set (Edge l))

lemma mean_constant {F : Configuration g l → ℂ} (hc : Continuous F)
    {c : ℂ} (he : ∀ U, expect μ β I F U = c) :
    ∫ U, F U ∂wilsonLaw g l β μ = c := by
  have := law_prob μ l β
  rw [← law μ β I hc]
  simp only [he]
  simp

/-- The measured squared discrepancy from the conditional mean can be
specified at every insertion, spacing, period and lattice position. -/
theorem arbitrary_diagonal (hc : WilsonRegularity C) (hg : g.IsSimple)
    (r : C.Token → Profile C) (hr : ∀ a N p x, 0 ≤ r a N p x)
    (a : C.Token) (N p : ℕ) (x : Site (side C N p)) :
    let I := (original hc a).pad.block N p x
    let F := (modify hc hg r).insertion N p a x
    let M := expect C.haar (C.beta N p) I (C.insertion N p a x)
    ∫ U, sizeSq (F U - M U) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar =
      (r a N p x : ℂ) := by
  have := C.probability
  have := C.invariantHaar
  have h := (original hc a).conditional_variance hg (r a) (hr a) N p x
  exact mean_constant C.haar (C.beta N p) ((original hc a).pad.block N p x)
    (size_cont.comp ((((original hc a).dressed hg (r a)).continuous N p x).sub
      ((original hc a).pad.shell.continuous N p x))) h

omit [μ.IsHaarMeasure] in
/-- A request for a large variance really forces large individual values.
This inequality does not use a uniform bound on the conditional mean. -/
lemma dispersion_cap {F : Configuration g l → ℂ} (hc : Continuous F) {B : ℝ}
    (hB : ∀ U, ‖F U‖ ≤ B) (U : Configuration g l) :
    dispersion μ β I F U ≤ B ^ 2 := by
  let c := expect μ β I F U
  let W := fun V => weight β (splice I U V)
  let A := fun V => F (splice I U V)
  have hw : Continuous W := (weight_cont _).comp (fixed_cont _ _)
  have ha : Continuous A := hc.comp (fixed_cont _ _)
  have hz : 0 < ∫ V, W V ∂prior l μ := integral_exp_pos (wintegrable hw)
  have hd : (∫ V, (W V : ℂ) * (A V - c) ∂prior l μ) = 0 := by
    have hh := mean_zero μ β I F hc U
    rw [expect,div_eq_zero_iff] at hh
    simpa only [centered,expect_splice] using! hh.resolve_right (den_ne μ β I U)
  have he : (∫ V, (W V : ℂ) * (A V - c) * star c ∂prior l μ) = 0 := by
    rw [integral_mul_const,hd,zero_mul]
  have hi : Continuous (fun V => (W V : ℂ) * (A V - c) * star c) :=
    ((Complex.continuous_ofReal.comp hw).mul (ha.sub continuous_const)).mul continuous_const
  have he' : (∫ V, ((W V : ℂ) * (A V - c) * star c).re ∂prior l μ) = 0 := by
    erw [integral_re (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      he]
    rfl
  have hq : Continuous (fun V => W V * ‖A V - c‖ ^ 2) :=
    hw.mul ((ha.sub continuous_const).norm.pow _)
  have hk : Continuous (fun V => 2 * ((W V : ℂ) * (A V - c) * star c).re) :=
    continuous_const.mul (Complex.continuous_re.comp hi)
  have hl : Continuous (fun V => B ^ 2 * W V) := continuous_const.mul hw
  unfold dispersion
  rw [second_identity,Complex.ofReal_re,div_le_iff₀ hz]
  change (∫ V, W V * ‖A V - c‖ ^ 2 ∂prior l μ) ≤ B ^ 2 * ∫ V, W V ∂prior l μ
  rw [← integral_const_mul,← add_zero (∫ V, W V * ‖A V - c‖ ^ 2 ∂prior l μ),
    ← mul_zero (2:ℝ),← he',← integral_const_mul,
    ← integral_add (wintegrable hq) (wintegrable hk)]
  apply integral_mono (wintegrable (hq.add hk)) (wintegrable hl)
  intro V
  have hp : 0 ≤ W V := Real.exp_nonneg _
  have hx : ‖A V‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx hp)
  change W V * ‖A V - c‖ ^ 2 + 2 * ((W V : ℂ) * (A V - c) * star c).re ≤ _
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  nlinarith [mul_nonneg hp (sq_nonneg c.re),mul_nonneg hp (sq_nonneg c.im)]

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

variable (hc : WilsonRegularity C) (hg : g.IsSimple)

theorem dispersion_requested (r : C.Token → Profile C) (hr : ∀ a N p x, 0 ≤ r a N p x)
    (a : C.Token) (N p : ℕ) (x : Site (side C N p)) (U : Configuration g (side C N p)) :
    dispersion C.haar (C.beta N p) ((original hc a).pad.block N p x)
      ((modify hc hg r).insertion N p a x) U = r a N p x := by
  let f := original hc a
  change dispersion _ _ (f.pad.block N p x) ((f.dressed hg (r a)).eval N p x) U = _
  unfold dispersion centered
  simp only [Function.comp_def, f.conditional_mean hg (r a) N p x]
  erw [f.conditional_variance hg (r a) (hr a) N p x,Complex.ofReal_re]

def large (B : C.Token → Profile C) (v : C.Token) : Profile C :=
  fun N p x => (|B v N p x| + 1)^2

/-- No prescribed bound on all lattice insertion magnitudes follows from a
continuum theory, even with its Wilson law and period sequence fixed. -/
theorem beyond_every_bound (B : C.Token → Profile C) (a : C.Token) (N p : ℕ)
    (x : Site (side C N p)) :
    ∃ U, B a N p x < ‖(modify hc hg (large B)).insertion N p a x U‖ := by
  have := C.probability
  by_contra! h
  have hh := dispersion_cap C.haar (C.beta N p) ((original hc a).pad.block N p x)
    ((build_regular hc _).continuous N p a x) h 1
  erw [dispersion_requested hc hg (large B) (fun _ _ _ _ => sq_nonneg _) a N p x 1] at hh
  unfold large at hh
  nlinarith [abs_nonneg (B a N p x), sq_abs (B a N p x)]

/-- A simultaneous statement for every token and lattice point, preserving
the entire continuum hierarchy and every separated limiting experiment. -/
theorem arbitrary_growth (B : C.Token → Profile C) (T : Hierarchy C) {order : ℕ → ℕ}
    (h : C.Converges order (fun v => T.correlation none (T.project ∘ v)))
    (ht : T.Reconstructed) :
    let D := modify hc hg (large B)
    let S := retain hc hg (large B) T
    WilsonRegularity D ∧ D.Converges order (fun v => S.correlation none (S.project ∘ v)) ∧
    S.Reconstructed ∧ S.theory = T.theory ∧
    ∀ a : C.Token, ∀ N p x, ∃ U, B a N p x < ‖D.insertion N p a x U‖ :=
  ⟨build_regular hc _,retain_limit hc hg _ T h,retain_reconstruction hc hg _ T ht,rfl,
    beyond_every_bound hc hg B⟩

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L2293-L2323 (via LTS Wiki)
open YMUnit YMScaling
abbrev Mark := Σ _ : ℕ, ℂ
def scalar (z : Mark) : ℂ := z.2
variable (C : WilsonFamily g)
def family := build (fun z : Mark => scalarRule C z.2)

def stack : Hierarchy (family C) where
  H := Hone
  labels := Lone
  theory := theoryOne
  Field _ := ℂ
  fieldAdd _ := inferInstance
  fieldSpace _ := inferInstance
  fieldFinite _ := inferInstance
  toLabel _ := LinearMap.id
  project z := z
  Character := PUnit
  characterMetric := inferInstance
  characterSets := inferInstance
  characterBorel := inferInstance
  characterCompact := inferInstance
  phaseMeasure := Measure.dirac PUnit.unit
  selected := PUnit.unit
  correlation {_} _ a _ := ∏ i, (a i).2
  continuation {_} a _ _ := ∏ i, (a i).2
  Channel _ := PUnit
  finiteChannels _ := inferInstance
  actor j _ := if j = 0 then 1 else 0
  coefficient {_} {_} a j _ _ _ := if j = 0 then ∏ i, (a i).2 else 0
  centeredTrace := 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L2357-L2397 (via LTS Wiki)
lemma vector_product (w : List (ℂ × YangMills.TestFunction)) :
    (fieldsOne.vector w).1 = (w.map (fun p => p.1 * Iₗ p.2)).prod := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change p.1 * Iₗ p.2 * (fieldsOne.vector w).1 = _
    rw [ih, List.map_cons, List.prod_cons]

lemma vacuum_product {n : ℕ} (a : Fin n → ℂ) (f : Fin n → YangMills.TestFunction) :
    fieldsOne.vacuumExpectation a f = (∏ i, a i) * ∏ i, ∫ z : Spacetime, f i z := by
  unfold FieldSystem.vacuumExpectation
  rw [vector_product]
  change inner ℂ (1:ℂ) _ = _
  rw [RCLike.inner_apply, map_one, mul_one, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, Finset.prod_mul_distrib]
  rfl

theorem reconstructed : (stack C).Reconstructed where
  wightman := theoryOne_Axioms
  faithful := fieldsOne_faithful
  injective _ := fun _ _ h => h
  acts := ⟨⟨0,(1:ℂ)⟩, bumpTest, fieldsOne_acts⟩
  covers := fun z => ⟨⟨0,z⟩,rfl⟩
  represents := fun z => ⟨z,rfl⟩
  normalized := by change IsProbabilityMeasure (Measure.dirac PUnit.unit); infer_instance
  fullSupport := pUnitDiracOpenPos'
  permutation _ {_} a _ _ π := Equiv.prod_comp π (fun i => scalar (a i))
  smooth _ {_} _ := contDiffOn_const
  characterContinuity {_} _ _ _ := continuous_const
  mixture {_} a _ _ := by
    change (∫ _ : PUnit, ∏ i, scalar (a i) ∂Measure.dirac PUnit.unit) = _
    rw [integral_dirac]
    rfl
  analytic {_} _ _ := differentiableOn_const _
  root {_} _ _ _ := rfl
  boundary {n} a height _ f := by
    change Tendsto (fun _ : ℝ => ∫ x, (∏ i, scalar (a i)) * Hierarchy.tensorTest f x)
      (𝓝[>] 0) (𝓝 (fieldsOne.vacuumExpectation (fun i => scalar (a i)) f))
    rw [vacuum_product (fun i => scalar (a i)) f]
    simp only [integral_const_mul, tensor_integral]
    exact tendsto_const_nhds

lemma ref_moment (N p : ℕ) (v : Fin n → Mark) (x : Fin n → Site (side C N p)) :
    (family C).finiteMoment N p v x = ∏ i, scalar (v i) := by
  have := C.probability
  have := law_prob C.haar (side C N p) (C.beta N p)
  change (∫ _ : Configuration g (side C N p), ∏ i, scalar (v i)
    ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) = _
  exact integral_const _ |>.trans (by simp)

theorem ref_limit (order : ℕ → ℕ) (hm : StrictMono order) : (family C).Converges order
    (fun v => (stack C).correlation none ((stack C).project ∘ v)) := by
  intro m v t
  let K := fun _ : Points m => ∏ i, scalar (v i)
  refine ⟨hm.tendsto_atTop.eventually (suitable_eventually (family C) t),
    fun _ => ∫ y, t y * K y, ?_, tendsto_const_nhds⟩
  intro p hp
  apply wilson_limit (family C) p v t hp K (t.continuous.mul continuous_const)
  intro ε hε
  refine Eventually.of_forall fun N x => ?_
  erw [ref_moment C N p v x]
  exact (dist_self _).trans_lt hε

end YMWilson.Block
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Block
variable {g : GaugeGroup} {l : ℕ+}

open YMScaling
variable {n : ℕ} {C : WilsonFamily g} {A : Type}

open YMUnit

lemma family_regular (hc : WilsonRegularity C) : WilsonRegularity (family C) :=
  build_regular hc _

variable (hc : WilsonRegularity C) (hg : g.IsSimple)
  (B : Mark → Profile C)

/-- A limit witness for the requested H2, with no restriction on the
size of contact fluctuations and the original order of volumes. -/
def exampleFamily (hc : WilsonRegularity C) (hg : g.IsSimple) (B : Mark → Profile C) :=
  modify (family_regular hc) hg (large (C := family C) B)

def exampleHierarchy (hc : WilsonRegularity C) (hg : g.IsSimple) (B : Mark → Profile C) :=
  retain (family_regular hc) hg (large (C := family C) B) (stack C)

theorem example_contact (a : Mark) (N p : ℕ) (x : Site (side C N p)) :
    let F := (exampleFamily hc hg B).insertion N p a x
    let lawC := wilsonLaw g (side C N p) (C.beta N p) C.haar
    (∫ U, F U ∂lawC) = scalar a ∧
    (∫ U, sizeSq (F U - scalar a) ∂lawC) = ((↑((|B a N p x| + 1)^2 : ℝ) : ℂ)) := by
  have := C.probability
  have := C.invariantHaar
  let f := original (family_regular hc) a
  let r := large (C := family C) B
  have he (U : Configuration g (side C N p)) : f.pad.shell.eval N p x U = scalar a :=
    expect_scalar C.haar (C.beta N p) (f.pad.block N p x) (scalar a) U
  have h := (f.dressed hg (r a)).continuous N p x
  intro F lawC
  constructor
  · exact mean_constant C.haar (C.beta N p) (f.pad.block N p x) h
      (fun U => (f.conditional_mean hg (r a) N p x U).trans (he U))
  · have hs : Continuous (fun U => sizeSq ((f.dressed hg (r a)).eval N p x U - scalar a)) :=
      size_cont.comp (h.sub continuous_const)
    apply mean_constant C.haar (C.beta N p) (f.pad.block N p x) hs
    intro U
    have hh := f.conditional_variance hg (r a) (fun _ _ _ => sq_nonneg _) N p x U
    have heq : f.pad.shell.eval N p x = fun _ => scalar a := funext he
    erw [heq] at hh
    exact hh

theorem reconstruction_with_growth {order : ℕ → ℕ} (hm : StrictMono order) :
    let D := exampleFamily hc hg B
    let T := exampleHierarchy hc hg B
    WilsonRegularity D ∧ D.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
    T.Reconstructed ∧ (∀ a : Mark, ∀ N p x, ∃ U, B a N p x < ‖D.insertion N p a x U‖) ∧
    (∀ a : Mark, ∀ N p x,
      let F := D.insertion N p a x
      let lawC := wilsonLaw g (side C N p) (C.beta N p) C.haar
      (∫ U, F U ∂lawC) = scalar a ∧
      (∫ U, sizeSq (F U - scalar a) ∂lawC) = (↑((|B a N p x| + 1)^2 : ℝ) : ℂ)) := by
  intro D T
  obtain ⟨hr,hw,ht,_,hb⟩ := arbitrary_growth (family_regular hc) hg B (stack C)
    (ref_limit C order hm) (reconstructed C)
  exact ⟨hr,hw,ht,hb,example_contact hc hg B⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e5c894c36d15ec2e016246c7c8d151a3cb4dbfb/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3.lean#L2455-L2471 (via LTS Wiki)
/-- This witness does not solve the nonfree or positive-energy clauses. -/
theorem scope : ¬ (exampleHierarchy hc hg B).TraceTest ∧
    ¬ PositiveFiniteMassGap (exampleHierarchy hc hg B).theory := by
  constructor
  · intro ht
    apply ht.excludes []
    exact Eventually.of_forall fun _ => by
      change (∏ _ : Fin 2, (0:ℂ)) = ([] : List ℂ).sum
      simp
  · rintro ⟨_,cutoff,_,_,_,hne⟩
    apply hne
    change projAt {p | 0 < time p ∧ time p < cutoff} = 0
    apply ContinuousLinearMap.ext
    intro s
    rw [projAt_apply, if_neg]
    · rfl
    · simp [time]

end YMWilson.Block
end

open YMWilson.Block

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H2 := by
  intro g _ hg hex
  obtain ⟨C,hc,order,hm,_⟩ := hex
  let B : Mark → Profile C := fun _ N _ _ => (N : ℝ)
  obtain ⟨hr,hw,ht,_⟩ := reconstruction_with_growth hc hg B hm
  exact ⟨exampleFamily hc hg B,hr,order,hm,exampleHierarchy hc hg B,hw,ht⟩
