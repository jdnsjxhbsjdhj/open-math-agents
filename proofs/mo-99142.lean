import OMAStatements.S_mo_99142

/-!
# Disproof of `mo-99142`: Kakeya sets on surfaces

We show that on the circular paraboloid of revolution
`S = {(x, y, x² + y²) ∈ ℝ³}`, which is a smooth, connected, noncompact, complete open surface in
`ℝ³`, there is **no** Kakeya set `K ⊆ S` of two-dimensional Hausdorff (surface area) measure zero
(in fact every Kakeya set `K ⊆ S`, measurable or not, has strictly positive outer surface area).

Proof outline:
1. Smoothness, openness, and Cauchy completeness of `(S, surfaceDist S)`: `S` is globally
   parametrized by the `C^∞` embedding `chart (x, y) = (x, y, x² + y²)`, and `surfaceDist S`
   dominates ambient Euclidean distance while being locally Lipschitz-equivalent to it on bounded
   subsets.
2. Meridian rays: inverting the exact meridian arc-length function
   `arcLen r = (1/2) r √(1 + 4 r²) + (1/4) arsinh(2 r)` yields a `C²` unit-speed geodesic ray
   `meridianRay φ : [0, ∞) → S` along every angle `φ ∈ ℝ`.
3. Logarithmic Clairaut spiraling and isolation of meridian directions: for every unit-speed
   geodesic ray `η : [0, ∞) → S`, the planar angular momentum `c = x y' - y x'` is constant and
   `z = x² + y²` is strictly convex with `z(t) → +∞`. If `c ≠ 0`, the lifted polar angle obeys
   `|θ(t) - θ(t₁)| ≥ 2 |c| log(r(t) / r(t₁)) → +∞`, so `η(t)` repeatedly crosses the antipodal
   angle `φ + π` at arbitrarily large radii, forcing `surfaceDist S (η t) (meridianRay φ s) ≥ r(t)`
   to be unbounded. Thus any geodesic ray `η` with `SameDirection S η (meridianRay φ)` has `c = 0`,
   asymptotic angle `φ mod 2π`, and—by a Grönwall energy estimate on the transverse coordinate
   `q(t) = -x(t) sin φ + y(t) cos φ`, which satisfies `q'' = -2 z'' q`—lies entirely on the single
   meridian line `{(u cos φ, u sin φ, u²) : u ∈ ℝ}` for all `t ≥ 0`.
4. Polar-coordinate Tonelli contradiction: if `μH[2] K = 0`, the 1-Lipschitz horizontal projection
   `proj '' K ⊆ ℝ × ℝ` has two-dimensional Lebesgue measure zero; enclosing it in a measurable null
   set `E` and applying `lintegral_comp_polarCoord_symm` yields an angle `φ₀ ∈ (-π, 0)` for which
   both opposite radial slices `{r > 0 : (r cos φ₀, r sin φ₀) ∈ E}` and
   `{r > 0 : (r cos(φ₀ + π), r sin(φ₀ + π)) ∈ E}` are weighted-null, contradicting the
   nondegenerate meridian segment contained in `K` for direction `meridianRay φ₀`.
-/

namespace Mo99142

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

open OMA.S_mo_99142

/-! ### Section 1. The paraboloid `S = {(x, y, x² + y²)}` and its complete metric -/

noncomputable def mkR2 (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]

noncomputable def mkR3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

lemma mkR3_apply_zero (x y z : ℝ) : (mkR3 x y z) 0 = x := rfl
lemma mkR3_apply_one (x y z : ℝ) : (mkR3 x y z) 1 = y := rfl
lemma mkR3_apply_two (x y z : ℝ) : (mkR3 x y z) 2 = z := rfl

lemma r2_norm_sq (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma r3_norm_sq (p : R3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma r3_inner (p q : R3) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

lemma coord_contDiff (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : R3 => p i) :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff

lemma coord2_contDiff (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun u : R2 => u i) :=
  (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff

lemma mkR3_eq_single (x y z : ℝ) :
    mkR3 x y z = x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
      z • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [mkR3]

lemma mkR2_eq_single (x y : ℝ) :
    mkR2 x y = x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [mkR2]

lemma hasDerivAt_mkR3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => mkR3 (f s) (g s) (h s)) (mkR3 f' g' h') t := by
  simp_rw [mkR3_eq_single]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

lemma contDiff_mkR3 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : WithTop ℕ∞} {f g h : α → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun s => mkR3 (f s) (g s) (h s)) := by
  simp_rw [mkR3_eq_single]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

lemma deriv_coord (γ : ℝ → R3) {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (i : Fin 3) :
    deriv (fun s => γ s i) t = deriv γ t i := by
  have h := ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt)
  exact h.deriv

/-- Global chart `chart (x, y) = (x, y, x² + y²)` of the circular paraboloid. -/
noncomputable def chart (u : R2) : R3 :=
  mkR3 (u 0) (u 1) (u 0 ^ 2 + u 1 ^ 2)

/-- Inverse horizontal projection `projR2 (x, y, z) = (x, y)`. -/
noncomputable def projR2 (p : R3) : R2 :=
  mkR2 (p 0) (p 1)

/-- The circular paraboloid `S = {(x, y, z) ∈ ℝ³ : z = x² + y²}`. -/
def paraboloid : Set R3 :=
  {p : R3 | p 2 = p 0 ^ 2 + p 1 ^ 2}

lemma chart_mem (u : R2) : chart u ∈ paraboloid := rfl

lemma projR2_chart (u : R2) : projR2 (chart u) = u := by
  ext i; fin_cases i <;> rfl

lemma chart_projR2 {p : R3} (hp : p ∈ paraboloid) : chart (projR2 p) = p := by
  ext i; fin_cases i
  · rfl
  · rfl
  · exact hp.symm

lemma range_chart : Set.range chart = paraboloid := by
  ext p
  exact ⟨by rintro ⟨u, rfl⟩; exact chart_mem u, fun hp => ⟨projR2 p, chart_projR2 hp⟩⟩

lemma contDiff_chart : ContDiff ℝ (⊤ : ℕ∞) chart :=
  contDiff_mkR3 (coord2_contDiff 0) (coord2_contDiff 1)
    (((coord2_contDiff 0).pow 2).add ((coord2_contDiff 1).pow 2))

lemma contDiff_projR2 : ContDiff ℝ (⊤ : ℕ∞) projR2 := by
  unfold projR2; simp_rw [mkR2_eq_single]
  exact ((coord_contDiff 0).smul contDiff_const).add ((coord_contDiff 1).smul contDiff_const)

lemma isClosed_paraboloid : IsClosed paraboloid :=
  isClosed_eq (coord_contDiff 2).continuous
    (((coord_contDiff 0).continuous.pow 2).add ((coord_contDiff 1).continuous.pow 2))

lemma paraboloid_isSmoothOpenSurface : IsSmoothOpenSurface paraboloid := by
  refine ⟨⟨chart 0, chart_mem 0⟩, ?_, ?_, ?_⟩
  · rw [← range_chart]
    exact isConnected_range contDiff_chart.continuous
  · intro hcomp
    have himg : IsCompact ((fun p : R3 => p 2) '' paraboloid) :=
      hcomp.image (coord_contDiff 2).continuous
    obtain ⟨M, hM⟩ := himg.isBounded.exists_norm_le
    let r : ℝ := Real.sqrt (max 0 M + 1)
    have hmem : r ^ 2 ∈ (fun p : R3 => p 2) '' paraboloid :=
      ⟨mkR3 r 0 (r ^ 2), show r ^ 2 = r ^ 2 + 0 ^ 2 by ring, rfl⟩
    have hle := hM (r ^ 2) hmem
    have hr2 : r ^ 2 = max 0 M + 1 := Real.sq_sqrt (by positivity)
    rw [Real.norm_of_nonneg (sq_nonneg r), hr2] at hle
    linarith [le_max_right (0 : ℝ) M]
  · intro p _
    refine ⟨Set.univ, Set.univ, chart, isOpen_univ, isOpen_univ, trivial, contDiff_chart, ?_, ?_,
      ?_⟩
    · refine ⟨fun u _ => ⟨chart_mem u, trivial⟩, fun u _ v _ huv => by
        simpa only [projR2_chart] using congrArg projR2 huv,
        fun q ⟨hq, _⟩ => ⟨projR2 q, trivial, chart_projR2 hq⟩⟩
    · have heq : Set.EqOn (Function.invFunOn chart Set.univ) projR2 (paraboloid ∩ Set.univ) := by
        intro q ⟨hq, _⟩
        have hex : ∃ u ∈ (Set.univ : Set R2), chart u = q := ⟨projR2 q, trivial, chart_projR2 hq⟩
        have hspec := Function.invFunOn_eq hex
        simpa only [projR2_chart] using congrArg projR2 hspec
      exact contDiff_projR2.continuous.continuousOn.congr heq
    · intro u _ w₁ w₂ hw
      have hcomp : fderiv ℝ (projR2 ∘ chart) u =
          (fderiv ℝ projR2 (chart u)).comp (fderiv ℝ chart u) :=
        fderiv_comp u (contDiff_projR2.differentiable (by simp)).differentiableAt
          (contDiff_chart.differentiable (by simp)).differentiableAt
      have hid : fderiv ℝ (projR2 ∘ chart) u = ContinuousLinearMap.id ℝ R2 := by
        have : projR2 ∘ chart = id := funext projR2_chart
        rw [this]; exact fderiv_id
      have h1 := congrArg (fun L : R2 →L[ℝ] R2 => L w₁) hid
      have h2 := congrArg (fun L : R2 →L[ℝ] R2 => L w₂) hid
      rw [hcomp] at h1 h2
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hw]

/-- Linear chart path between two points on `paraboloid`. -/
noncomputable def chartSeg (p q : R3) (t : ℝ) : R3 :=
  chart ((1 - t) • projR2 p + t • projR2 q)

lemma chartSeg_isSurfaceCurve {p q : R3} (hp : p ∈ paraboloid) (hq : q ∈ paraboloid) :
    IsSurfaceCurve paraboloid p q (chartSeg p q) := by
  refine ⟨?_, fun t _ => chart_mem _, ?_, ?_⟩
  · have hlin : ContDiff ℝ 1 (fun t : ℝ => (1 - t) • projR2 p + t • projR2 q) :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    exact (contDiff_chart.of_le (by simp)).comp hlin
  · simp [chartSeg, chart_projR2 hp]
  · simp [chartSeg, chart_projR2 hq]

lemma norm_sub_le_curveLength {S : Set R3} {p q : R3} {α : ℝ → R3} (hα : IsSurfaceCurve S p q α) :
    ‖p - q‖ ≤ curveLength α := by
  rcases hα with ⟨hcd, _, h0, h1⟩
  have hdiff : Differentiable ℝ α := hcd.differentiable one_ne_zero
  have hcd' : Continuous (deriv α) := hcd.continuous_deriv le_rfl
  have hftc : ∫ t in (0 : ℝ)..1, deriv α t = q - p := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hdiff t).hasDerivAt)
      (hcd'.intervalIntegrable 0 1), h0, h1]
  rw [norm_sub_rev, ← hftc, curveLength]
  exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)

lemma norm_sub_le_surfaceDist {p q : R3} (hp : p ∈ paraboloid) (hq : q ∈ paraboloid) :
    ‖p - q‖ ≤ surfaceDist paraboloid p q := by
  refine le_csInf ⟨curveLength (chartSeg p q), chartSeg p q, chartSeg_isSurfaceCurve hp hq, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  exact norm_sub_le_curveLength hα

lemma surfaceDist_le_local {p q : R3} {R : ℝ} (hp : p ∈ paraboloid) (hq : q ∈ paraboloid)
    (hR : 0 ≤ R) (hup : ‖projR2 p‖ ≤ R) (huq : ‖projR2 q‖ ≤ R) :
    surfaceDist paraboloid p q ≤ (1 + 2 * R) * ‖p - q‖ := by
  let u := projR2 p
  let v := projR2 q
  have hbdd : BddBelow (curveLength '' {α : ℝ → R3 | IsSurfaceCurve paraboloid p q α}) :=
    ⟨0, by rintro _ ⟨α, hα, rfl⟩; exact (norm_nonneg (p - q)).trans (norm_sub_le_curveLength hα)⟩
  refine (csInf_le hbdd ⟨chartSeg p q, chartSeg_isSurfaceCurve hp hq, rfl⟩).trans ?_
  let w : ℝ → R2 := fun t => (1 - t) • u + t • v
  have hderiv : ∀ t : ℝ, HasDerivAt (chartSeg p q)
      (mkR3 (v 0 - u 0) (v 1 - u 1)
        (2 * w t 0 * (v 0 - u 0) + 2 * w t 1 * (v 1 - u 1))) t := fun t => by
    have hw0 : HasDerivAt (fun s : ℝ => w s 0) (v 0 - u 0) t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (u 0)).add
        ((hasDerivAt_id t).mul_const (v 0))
      exact h.congr_deriv (by push_cast; ring)
    have hw1 : HasDerivAt (fun s : ℝ => w s 1) (v 1 - u 1) t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (u 1)).add
        ((hasDerivAt_id t).mul_const (v 1))
      exact h.congr_deriv (by push_cast; ring)
    have hw2 : HasDerivAt (fun s : ℝ => w s 0 ^ 2 + w s 1 ^ 2)
        (2 * w t 0 * (v 0 - u 0) + 2 * w t 1 * (v 1 - u 1)) t := by
      have h := (hw0.pow 2).add (hw1.pow 2)
      exact h.congr_deriv (by push_cast; ring)
    exact hasDerivAt_mkR3 hw0 hw1 hw2
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv (chartSeg p q) t‖ ≤ (1 + 2 * R) * ‖p - q‖ := by
    intro t ⟨ht0, ht1⟩
    rw [(hderiv t).deriv]
    have hwt : ‖w t‖ ≤ R := by
      calc ‖(1 - t) • u + t • v‖
          ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
        _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * R + t * R := by nlinarith
        _ = R := by ring
    have hwt_sq : w t 0 ^ 2 + w t 1 ^ 2 ≤ R ^ 2 := by
      rw [← r2_norm_sq (w t)]; nlinarith [norm_nonneg (w t)]
    have huv_sq : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≤ ‖p - q‖ ^ 2 := by
      rw [r3_norm_sq (p - q)]
      have h0 : (p - q) 0 = u 0 - v 0 := rfl
      have h1 : (p - q) 1 = u 1 - v 1 := rfl
      rw [h0, h1]; nlinarith [sq_nonneg ((p - q) 2)]
    have hcs : (2 * w t 0 * (v 0 - u 0) + 2 * w t 1 * (v 1 - u 1)) ^ 2 ≤
        4 * (w t 0 ^ 2 + w t 1 ^ 2) * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) := by
      nlinarith [sq_nonneg (w t 0 * (v 1 - u 1) - w t 1 * (v 0 - u 0))]
    have hnsq : ‖mkR3 (v 0 - u 0) (v 1 - u 1)
        (2 * w t 0 * (v 0 - u 0) + 2 * w t 1 * (v 1 - u 1))‖ ^ 2 ≤
        ((1 + 2 * R) * ‖p - q‖) ^ 2 := by
      rw [r3_norm_sq]
      dsimp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
      have h1 : (2 * w t 0 * (v 0 - u 0) + 2 * w t 1 * (v 1 - u 1)) ^ 2 ≤
          4 * R ^ 2 * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h2 : (1 + 4 * R ^ 2) * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) ≤
          (1 + 4 * R ^ 2) * ‖p - q‖ ^ 2 :=
        mul_le_mul_of_nonneg_left huv_sq (by positivity)
      have h3 : (1 + 4 * R ^ 2) * ‖p - q‖ ^ 2 ≤ ((1 + 2 * R) * ‖p - q‖) ^ 2 := by
        have : 1 + 4 * R ^ 2 ≤ (1 + 2 * R) ^ 2 := by nlinarith
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      linarith
    have hrhs : 0 ≤ (1 + 2 * R) * ‖p - q‖ := by positivity
    nlinarith [norm_nonneg (mkR3 (v 0 - u 0) (v 1 - u 1)
      (2 * w t 0 * (v 0 - u 0) + 2 * w t 1 * (v 1 - u 1)))]
  have hcont : Continuous (fun t => ‖deriv (chartSeg p q) t‖) :=
    ((chartSeg_isSurfaceCurve hp hq).1.continuous_deriv le_rfl).norm
  rw [curveLength]
  calc ∫ t in (0 : ℝ)..1, ‖deriv (chartSeg p q) t‖
      ≤ ∫ _ in (0 : ℝ)..1, (1 + 2 * R) * ‖p - q‖ :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
          intervalIntegrable_const hbound
    _ = (1 + 2 * R) * ‖p - q‖ := by simp

lemma paraboloid_isCompleteSurfaceMetric : IsCompleteSurfaceMetric paraboloid := by
  refine ⟨fun p hp q hq => ⟨chartSeg p q, chartSeg_isSurfaceCurve hp hq⟩, ?_⟩
  intro x hx hcauchy
  have hcR3 : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm]
      exact (norm_sub_le_surfaceDist (hx m) (hx n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcR3
  have hp : p ∈ paraboloid := isClosed_paraboloid.mem_of_tendsto hp_lim (Eventually.of_forall hx)
  refine ⟨p, hp, ?_⟩
  have hproj_le : ∀ q : R3, ‖projR2 q‖ ≤ ‖q‖ := fun q => by
    have hsq : ‖projR2 q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [r2_norm_sq, r3_norm_sq]; exact le_add_of_nonneg_right (sq_nonneg (q 2))
    nlinarith [norm_nonneg (projR2 q), norm_nonneg q]
  let R : ℝ := ‖p‖ + 1
  have hR : 0 ≤ R := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < 1 + 2 * R := by positivity
  let δ : ℝ := min 1 (ε / (1 + 2 * R))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hpos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_lim δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hxn : ‖x n - p‖ < δ := by simpa only [dist_eq_norm] using hN n hn
  have huxn : ‖projR2 (x n)‖ ≤ R := by
    have h1 : ‖x n‖ ≤ ‖p‖ + 1 := by
      have := norm_sub_norm_le (x n) p
      have : ‖x n - p‖ < 1 := hxn.trans_le (min_le_left _ _)
      linarith
    exact (hproj_le (x n)).trans h1
  have hsd_nn : 0 ≤ surfaceDist paraboloid (x n) p :=
    (norm_nonneg _).trans (norm_sub_le_surfaceDist (hx n) hp)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsd_nn]
  calc surfaceDist paraboloid (x n) p
      ≤ (1 + 2 * R) * ‖x n - p‖ :=
        surfaceDist_le_local (hx n) hp hR huxn ((hproj_le p).trans (by simp [R]))
    _ < (1 + 2 * R) * (ε / (1 + 2 * R)) :=
        mul_lt_mul_of_pos_left (hxn.trans_le (min_le_right _ _)) hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-! ### Section 2. Tangent planes and unit-speed meridian geodesic rays -/

lemma tangent_basis_mem {p : R3} (hp : p ∈ paraboloid) :
    mkR3 1 0 (2 * p 0) ∈ TangentPlane paraboloid p ∧
    mkR3 0 1 (2 * p 1) ∈ TangentPlane paraboloid p := by
  constructor
  · let γ : ℝ → R3 := fun t => mkR3 (p 0 + t) (p 1) ((p 0 + t) ^ 2 + p 1 ^ 2)
    have hd : HasDerivAt γ (mkR3 1 0 (2 * p 0)) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) (p 0)).add (hasDerivAt_id 0)).congr_deriv (by push_cast; ring)
      have h1 : HasDerivAt (fun _ : ℝ => p 1) 0 0 := hasDerivAt_const 0 (p 1)
      have h2 : HasDerivAt (fun t : ℝ => (p 0 + t) ^ 2 + p 1 ^ 2) (2 * p 0) 0 :=
        ((h0.pow 2).add (hasDerivAt_const (0 : ℝ) (p 1 ^ 2))).congr_deriv (by push_cast; ring)
      exact hasDerivAt_mkR3 h0 h1 h2
    exact ⟨γ, hd.differentiableAt, by
      ext i; fin_cases i
      · simp [γ, mkR3]
      · simp [γ, mkR3]
      · change (p 0 + 0) ^ 2 + p 1 ^ 2 = p 2; rw [hp]; ring,
      fun t => rfl, hd.deriv⟩
  · let γ : ℝ → R3 := fun t => mkR3 (p 0) (p 1 + t) (p 0 ^ 2 + (p 1 + t) ^ 2)
    have hd : HasDerivAt γ (mkR3 0 1 (2 * p 1)) 0 := by
      have h0 : HasDerivAt (fun _ : ℝ => p 0) 0 0 := hasDerivAt_const 0 (p 0)
      have h1 : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) (p 1)).add (hasDerivAt_id 0)).congr_deriv (by push_cast; ring)
      have h2 : HasDerivAt (fun t : ℝ => p 0 ^ 2 + (p 1 + t) ^ 2) (2 * p 1) 0 :=
        ((hasDerivAt_const (0 : ℝ) (p 0 ^ 2)).add (h1.pow 2)).congr_deriv (by push_cast; ring)
      exact hasDerivAt_mkR3 h0 h1 h2
    exact ⟨γ, hd.differentiableAt, by
      ext i; fin_cases i
      · simp [γ, mkR3]
      · simp [γ, mkR3]
      · change p 0 ^ 2 + (p 1 + 0) ^ 2 = p 2; rw [hp]; ring,
      fun t => rfl, hd.deriv⟩

lemma mem_tangentPlane_eq {p v : R3} (hv : v ∈ TangentPlane paraboloid p) :
    v 2 = 2 * p 0 * v 0 + 2 * p 1 * v 1 := by
  rcases hv with ⟨γ, hdiff, h0, hmem, rfl⟩
  have hz : (fun t : ℝ => γ t 2) = fun t : ℝ => γ t 0 ^ 2 + γ t 1 ^ 2 :=
    funext fun t => hmem t
  have hd0 : HasDerivAt (fun t => γ t 0) (deriv γ 0 0) 0 := by
    rw [← deriv_coord γ hdiff 0]
    exact ((EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ).differentiableAt.comp 0 hdiff).hasDerivAt
  have hd1 : HasDerivAt (fun t => γ t 1) (deriv γ 0 1) 0 := by
    rw [← deriv_coord γ hdiff 1]
    exact ((EuclideanSpace.proj 1 : R3 →L[ℝ] ℝ).differentiableAt.comp 0 hdiff).hasDerivAt
  have hd2 : HasDerivAt (fun t => γ t 2) (deriv γ 0 2) 0 := by
    rw [← deriv_coord γ hdiff 2]
    exact ((EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ).differentiableAt.comp 0 hdiff).hasDerivAt
  rw [hz] at hd2
  have hrhs : HasDerivAt (fun t => γ t 0 ^ 2 + γ t 1 ^ 2)
      (2 * p 0 * deriv γ 0 0 + 2 * p 1 * deriv γ 0 1) 0 := by
    have := (hd0.pow 2).add (hd1.pow 2)
    rw [h0] at this
    exact this.congr_deriv (by push_cast; ring)
  exact hd2.unique hrhs

/-- Exact meridian arc-length function `arcLen r = (1/2) r √(1 + 4 r²) + (1/4) arsinh(2 r)`. -/
noncomputable def arcLen (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (r * Real.sqrt (1 + 4 * r ^ 2)) + (1 / 4 : ℝ) * Real.arsinh (2 * r)

lemma hasStrictDerivAt_arcLen (r : ℝ) :
    HasStrictDerivAt arcLen (Real.sqrt (1 + 4 * r ^ 2)) r := by
  have hpos : (0 : ℝ) < 1 + 4 * r ^ 2 := by positivity
  have hsq : HasStrictDerivAt (fun x : ℝ => 1 + 4 * x ^ 2) (8 * r) r := by
    have h1 := (hasStrictDerivAt_const r (1 : ℝ)).add (((hasStrictDerivAt_id r).pow 2).const_mul 4)
    exact h1.congr_deriv (by dsimp only [id]; norm_num; ring)
  have hsqrt : HasStrictDerivAt (fun x : ℝ => Real.sqrt (1 + 4 * x ^ 2))
      (1 / (2 * Real.sqrt (1 + 4 * r ^ 2)) * (8 * r)) r :=
    (Real.hasStrictDerivAt_sqrt hpos.ne').comp r hsq
  have hprod : HasStrictDerivAt (fun x : ℝ => x * Real.sqrt (1 + 4 * x ^ 2))
      (1 * Real.sqrt (1 + 4 * r ^ 2) + r * (1 / (2 * Real.sqrt (1 + 4 * r ^ 2)) * (8 * r))) r :=
    (hasStrictDerivAt_id r).mul hsqrt
  have h2x : HasStrictDerivAt (fun x : ℝ => 2 * x) (2 * 1) r := (hasStrictDerivAt_id r).const_mul 2
  have hars : HasStrictDerivAt (fun x : ℝ => Real.arsinh (2 * x))
      ((Real.sqrt (1 + (2 * r) ^ 2))⁻¹ * (2 * 1)) r :=
    (Real.hasStrictDerivAt_arsinh (2 * r)).comp r h2x
  have htot : HasStrictDerivAt arcLen
      ((1 / 2 : ℝ) * (1 * Real.sqrt (1 + 4 * r ^ 2) +
          r * (1 / (2 * Real.sqrt (1 + 4 * r ^ 2)) * (8 * r))) +
        (1 / 4 : ℝ) * ((Real.sqrt (1 + (2 * r) ^ 2))⁻¹ * (2 * 1))) r :=
    (hprod.const_mul (1 / 2 : ℝ)).add (hars.const_mul (1 / 4 : ℝ))
  have hsne : Real.sqrt (1 + 4 * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hval : (1 / 2 : ℝ) * (1 * Real.sqrt (1 + 4 * r ^ 2) +
        r * (1 / (2 * Real.sqrt (1 + 4 * r ^ 2)) * (8 * r))) +
      (1 / 4 : ℝ) * ((Real.sqrt (1 + (2 * r) ^ 2))⁻¹ * (2 * 1)) =
      Real.sqrt (1 + 4 * r ^ 2) := by
    rw [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
    field_simp [hsne]
    nlinarith [Real.sq_sqrt hpos.le]
  rwa [hval] at htot

lemma hasDerivAt_arcLen (r : ℝ) : HasDerivAt arcLen (Real.sqrt (1 + 4 * r ^ 2)) r :=
  (hasStrictDerivAt_arcLen r).hasDerivAt

lemma arcLen_zero : arcLen 0 = 0 := by simp [arcLen]

lemma arcLen_strictMono : StrictMono arcLen :=
  strictMono_of_deriv_pos fun r => by
    rw [(hasDerivAt_arcLen r).deriv]
    exact Real.sqrt_pos.mpr (by positivity)

lemma arcLen_surjective : Function.Surjective arcLen := by
  have hcont : Continuous arcLen :=
    (show Differentiable ℝ arcLen from fun r => (hasDerivAt_arcLen r).differentiableAt).continuous
  have hsub : ∀ a b : ℝ, a ≤ b → b - a ≤ arcLen b - arcLen a := fun a b hab => by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope arcLen hlt hcont.continuousOn
        (fun x _ => (hasDerivAt_arcLen x).differentiableAt.differentiableWithinAt)
      rw [(hasDerivAt_arcLen c).deriv] at hc
      have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 4 * c ^ 2) :=
        Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg c])
      have hba : 0 < b - a := sub_pos.mpr hlt
      rw [eq_div_iff hba.ne'] at hc
      have hm := mul_le_mul_of_nonneg_right h1 hba.le
      rw [one_mul, mul_comm] at hm; linarith
  intro y
  by_cases hy : 0 ≤ y
  · have hge : y ≤ arcLen y := by simpa [arcLen_zero] using hsub 0 y hy
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hy hcont.continuousOn ⟨by rw [arcLen_zero]; exact hy, hge⟩
    exact ⟨x, hx⟩
  · push Not at hy
    have hle : arcLen y ≤ y := by
      have := hsub y 0 hy.le
      rw [arcLen_zero] at this; linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hy.le hcont.continuousOn ⟨hle, by rw [arcLen_zero]; exact hy.le⟩
    exact ⟨x, hx⟩

/-- Inverse `meridianRad : ℝ → ℝ` of `arcLen`, mapping arc length `t` to radius `r`. -/
noncomputable def meridianIso : ℝ ≃o ℝ :=
  arcLen_strictMono.orderIsoOfSurjective arcLen arcLen_surjective

noncomputable def meridianRad (t : ℝ) : ℝ := meridianIso.symm t

lemma arcLen_meridianRad (t : ℝ) : arcLen (meridianRad t) = t :=
  meridianIso.apply_symm_apply t

lemma meridianRad_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ meridianRad t := by
  have h0 : meridianRad 0 = 0 := by
    apply arcLen_strictMono.injective
    rw [arcLen_meridianRad, arcLen_zero]
  rw [← h0]
  exact meridianIso.symm.monotone ht

lemma hasDerivAt_meridianRad (t : ℝ) :
    HasDerivAt meridianRad ((Real.sqrt (1 + 4 * meridianRad t ^ 2))⁻¹) t := by
  have hsne : Real.sqrt (1 + 4 * meridianRad t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont : ContinuousAt meridianRad t :=
    meridianIso.toHomeomorph.continuous_symm.continuousAt
  have hdA : HasDerivAt arcLen (Real.sqrt (1 + 4 * meridianRad t ^ 2)) (meridianRad t) :=
    hasDerivAt_arcLen (meridianRad t)
  rw [hasDerivAt_iff_tendsto_slope] at hdA ⊢
  have hmap : Tendsto meridianRad (𝓝[≠] t) (𝓝[≠] (meridianRad t)) :=
    tendsto_inf.mpr ⟨hcont.mono_left nhdsWithin_le_nhds, tendsto_principal.mpr <|
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s (hs : s ≠ t) hmr =>
        hs (by simpa only [arcLen_meridianRad] using congrArg arcLen hmr)⟩
  have hcomp := (hdA.comp hmap).inv₀ hsne
  refine hcomp.congr' (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s (_ : s ≠ t) => ?_)
  simp only [Function.comp_apply, slope_def_field, arcLen_meridianRad, inv_div]

lemma hasDerivAt_deriv_meridianRad (t : ℝ) :
    HasDerivAt (deriv meridianRad)
      (-4 * meridianRad t / (1 + 4 * meridianRad t ^ 2) ^ 2) t := by
  have hdeq : deriv meridianRad = fun s => (Real.sqrt (1 + 4 * meridianRad s ^ 2))⁻¹ :=
    funext fun s => (hasDerivAt_meridianRad s).deriv
  rw [hdeq]
  set r := meridianRad t
  have hpos : (0 : ℝ) < 1 + 4 * r ^ 2 := by positivity
  have hspos : (0 : ℝ) < Real.sqrt (1 + 4 * r ^ 2) := Real.sqrt_pos.mpr hpos
  have hr : HasDerivAt meridianRad (Real.sqrt (1 + 4 * r ^ 2))⁻¹ t := hasDerivAt_meridianRad t
  have hpoly : HasDerivAt (fun s => 1 + 4 * meridianRad s ^ 2)
      (8 * r * (Real.sqrt (1 + 4 * r ^ 2))⁻¹) t := by
    exact (((hr.pow 2).const_mul 4).const_add 1).congr_deriv (by push_cast; ring)
  have hsqrt : HasDerivAt (fun s => Real.sqrt (1 + 4 * meridianRad s ^ 2))
      (8 * r * (Real.sqrt (1 + 4 * r ^ 2))⁻¹ / (2 * Real.sqrt (1 + 4 * r ^ 2))) t :=
    hpoly.sqrt hpos.ne'
  refine (hsqrt.inv hspos.ne').congr_deriv ?_
  have hsq : Real.sqrt (1 + 4 * r ^ 2) ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt hpos.le
  have h2s : 2 * Real.sqrt (1 + 4 * r ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hspos.ne'
  field_simp [hspos.ne', hpos.ne', h2s]
  have hsq' : Real.sqrt (1 + meridianRad t ^ 2 * 4) ^ 2 = 1 + 4 * r ^ 2 := by
    change Real.sqrt (1 + r ^ 2 * 4) ^ 2 = 1 + 4 * r ^ 2
    rw [show 1 + r ^ 2 * 4 = 1 + 4 * r ^ 2 by ring]; exact hsq
  dsimp only [r] at hsq hsq' ⊢; simp only [hsq', hsq]; ring

lemma contDiff_meridianRad : ContDiff ℝ 2 meridianRad := by
  have hcont_r : Continuous meridianRad := meridianIso.toHomeomorph.continuous_symm
  have hd1 : Differentiable ℝ meridianRad := fun t => (hasDerivAt_meridianRad t).differentiableAt
  have hd2 : Differentiable ℝ (deriv meridianRad) :=
    fun t => (hasDerivAt_deriv_meridianRad t).differentiableAt
  have hc2 : Continuous (deriv (deriv meridianRad)) := by
    have heq : deriv (deriv meridianRad) =
        fun t => -4 * meridianRad t / (1 + 4 * meridianRad t ^ 2) ^ 2 :=
      funext fun t => (hasDerivAt_deriv_meridianRad t).deriv
    rw [heq]
    exact (continuous_const.mul hcont_r).div
      ((continuous_const.add (continuous_const.mul (hcont_r.pow 2))).pow 2)
      fun t => by positivity
  have hcd1 : ContDiff ℝ 1 (deriv meridianRad) :=
    contDiff_one_iff_deriv.mpr ⟨hd2, hc2⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd1, by simp, hcd1⟩

/-- The unit-speed meridian geodesic ray at angle `φ` starting from the vertex `(0, 0, 0)`. -/
noncomputable def meridianRay (φ t : ℝ) : R3 :=
  mkR3 (meridianRad t * Real.cos φ) (meridianRad t * Real.sin φ) (meridianRad t ^ 2)

lemma hasDerivAt_meridianRay (φ t : ℝ) :
    HasDerivAt (meridianRay φ)
      (mkR3 (deriv meridianRad t * Real.cos φ) (deriv meridianRad t * Real.sin φ)
        (2 * meridianRad t * deriv meridianRad t)) t := by
  have hr : HasDerivAt meridianRad (deriv meridianRad t) t :=
    (hasDerivAt_meridianRad t).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s => meridianRad s ^ 2) (2 * meridianRad t * deriv meridianRad t) t :=
    (hr.pow 2).congr_deriv (by push_cast; ring)
  exact hasDerivAt_mkR3 (hr.mul_const _) (hr.mul_const _) h2

lemma meridianRay_isGeodesicRay (φ : ℝ) : IsGeodesicRay paraboloid (meridianRay φ) := by
  have hcd : ContDiff ℝ 2 (meridianRay φ) :=
    contDiff_mkR3 (contDiff_meridianRad.mul contDiff_const)
      (contDiff_meridianRad.mul contDiff_const) (contDiff_meridianRad.pow 2)
  have hd1 : deriv (meridianRay φ) = fun t =>
      mkR3 (deriv meridianRad t * Real.cos φ) (deriv meridianRad t * Real.sin φ)
        (2 * meridianRad t * deriv meridianRad t) :=
    funext fun t => (hasDerivAt_meridianRay φ t).deriv
  refine ⟨hcd.continuous.continuousOn, hcd.contDiffOn, ?_, ?_, ?_⟩
  · intro t _
    show meridianRad t ^ 2 =
      (meridianRad t * Real.cos φ) ^ 2 + (meridianRad t * Real.sin φ) ^ 2
    linear_combination meridianRad t ^ 2 * (Real.cos_sq_add_sin_sq φ).symm
  · intro t _
    rw [hd1]
    set r := meridianRad t
    have hpos : (0 : ℝ) < 1 + 4 * r ^ 2 := by positivity
    have hdr : deriv meridianRad t = (Real.sqrt (1 + 4 * r ^ 2))⁻¹ :=
      (hasDerivAt_meridianRad t).deriv
    have hsq : ‖mkR3 (deriv meridianRad t * Real.cos φ) (deriv meridianRad t * Real.sin φ)
        (2 * r * deriv meridianRad t)‖ ^ 2 = 1 := by
      rw [r3_norm_sq, hdr]
      dsimp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
      have h1 : (Real.sqrt (1 + 4 * r ^ 2))⁻¹ ^ 2 * (1 + 4 * r ^ 2) = 1 := by
        rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hcs := Real.cos_sq_add_sin_sq φ
      calc ((Real.sqrt (1 + 4 * r ^ 2))⁻¹ * Real.cos φ) ^ 2 +
            ((Real.sqrt (1 + 4 * r ^ 2))⁻¹ * Real.sin φ) ^ 2 +
            (2 * r * (Real.sqrt (1 + 4 * r ^ 2))⁻¹) ^ 2
          = (Real.sqrt (1 + 4 * r ^ 2))⁻¹ ^ 2 *
              ((Real.cos φ ^ 2 + Real.sin φ ^ 2) + 4 * r ^ 2) := by ring
        _ = (Real.sqrt (1 + 4 * r ^ 2))⁻¹ ^ 2 * (1 + 4 * r ^ 2) := by rw [hcs]
        _ = 1 := h1
    nlinarith [norm_nonneg (mkR3 (deriv meridianRad t * Real.cos φ)
      (deriv meridianRad t * Real.sin φ) (2 * r * deriv meridianRad t))]
  · intro t _ v hv
    set r := meridianRad t
    set r' := deriv meridianRad t
    set r'' := -4 * r / (1 + 4 * r ^ 2) ^ 2
    have hr1 : HasDerivAt meridianRad r' t := by
      simpa only [r', (hasDerivAt_meridianRad t).deriv] using hasDerivAt_meridianRad t
    have hr2 : HasDerivAt (deriv meridianRad) r'' t := hasDerivAt_deriv_meridianRad t
    have hd2 : HasDerivAt (deriv (meridianRay φ))
        (mkR3 (r'' * Real.cos φ) (r'' * Real.sin φ) (2 * r' ^ 2 + 2 * r * r'')) t := by
      rw [hd1]
      have hz2 : HasDerivAt (fun s => 2 * meridianRad s * deriv meridianRad s)
          (2 * r' ^ 2 + 2 * r * r'') t := by
        exact ((hr1.const_mul 2).mul hr2).congr_deriv (by ring)
      exact hasDerivAt_mkR3 (hr2.mul_const _) (hr2.mul_const _) hz2
    rw [hd2.deriv, r3_inner, mem_tangentPlane_eq hv]
    dsimp only [meridianRay, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
    have hpos : (0 : ℝ) < 1 + 4 * r ^ 2 := by positivity
    have hr'_sq : r' ^ 2 = (1 + 4 * r ^ 2)⁻¹ := by
      have : r' = (Real.sqrt (1 + 4 * r ^ 2))⁻¹ := (hasDerivAt_meridianRad t).deriv
      rw [this, inv_pow, Real.sq_sqrt hpos.le]
    have hode : (1 + 4 * r ^ 2) * r'' + 4 * r * r' ^ 2 = 0 := by
      rw [hr'_sq]; dsimp only [r'']; field_simp [hpos.ne']; ring
    calc r'' * Real.cos φ * v 0 + r'' * Real.sin φ * v 1 +
          (2 * r' ^ 2 + 2 * r * r'') * (2 * (r * Real.cos φ) * v 0 + 2 * (r * Real.sin φ) * v 1)
        = (v 0 * Real.cos φ + v 1 * Real.sin φ) * ((1 + 4 * r ^ 2) * r'' + 4 * r * r' ^ 2) := by
          ring
      _ = 0 := by rw [hode, mul_zero]

/-! ### Section 3. Clairaut invariant and meridian rigidity for `SameDirection` -/

/-- Componentwise geodesic ODE and Clairaut conservation for a unit-speed ray on `paraboloid`. -/
lemma eq_of_hasDerivAt_zero_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ∈ Ioi a, HasDerivAt f 0 t) {s t : ℝ} (hs : a < s) (ht : a < t) : f s = f t := by
  have hle : ∀ {u v : ℝ}, a < u → u < v → f u = f v := fun {u v} hu huv => by
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope f huv
      (fun r hr => (hf r (hu.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hf r (hu.trans hr.1)).differentiableAt.differentiableWithinAt)
    rw [(hf ξ (hu.trans hξ.1)).deriv, eq_div_iff (sub_pos.mpr huv).ne', zero_mul] at hmv
    linarith
  rcases lt_trichotomy s t with h | rfl | h
  · exact hle hs h
  · rfl
  · exact (hle ht h).symm

lemma geodesicRay_equations {η : ℝ → R3} (hη : IsGeodesicRay paraboloid η) :
    let x : ℝ → ℝ := fun t => η t 0
    let y : ℝ → ℝ := fun t => η t 1
    let z : ℝ → ℝ := fun t => η t 2
    ContDiffOn ℝ 2 x (Ioi 0) ∧ ContDiffOn ℝ 2 y (Ioi 0) ∧ ContDiffOn ℝ 2 z (Ioi 0) ∧
    (∀ t ≥ 0, z t = x t ^ 2 + y t ^ 2) ∧
    (∀ t > 0, deriv x t ^ 2 + deriv y t ^ 2 + deriv z t ^ 2 = 1) ∧
    (∀ t > 0, deriv (deriv x) t = -2 * x t * deriv (deriv z) t) ∧
    (∀ t > 0, deriv (deriv y) t = -2 * y t * deriv (deriv z) t) ∧
    (∀ t > 0, (1 + 4 * z t) * deriv (deriv z) t = 2 * (deriv x t ^ 2 + deriv y t ^ 2)) ∧
    (∃ c₀ : ℝ, ∀ t > 0, x t * deriv y t - y t * deriv x t = c₀) := by
  rcases hη with ⟨_, hcd, hmem, hspd, horth⟩
  dsimp only
  have hcx : ContDiffOn ℝ 2 (fun t => η t 0) (Ioi 0) := ((coord_contDiff 0).of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn hcd
  have hcy : ContDiffOn ℝ 2 (fun t => η t 1) (Ioi 0) := ((coord_contDiff 1).of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn hcd
  have hcz : ContDiffOn ℝ 2 (fun t => η t 2) (Ioi 0) := ((coord_contDiff 2).of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn hcd
  have hdiff1 : ∀ t > 0, DifferentiableAt ℝ η t := fun t ht =>
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hcd1 : ContDiffOn ℝ 1 (deriv η) (Ioi 0) := by
    exact hcd.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)
  have hdiff2 : ∀ t > 0, DifferentiableAt ℝ (deriv η) t := fun t ht =>
    (hcd1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hd2_coord : ∀ (i : Fin 3), ∀ t > 0,
      deriv (deriv (fun s => η s i)) t = deriv (deriv η) t i := fun i t ht => by
    have hev : (fun s => deriv (fun u => η u i) s) =ᶠ[𝓝 t] fun s => deriv η s i := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact deriv_coord η (hdiff1 s hs) i
    rw [hev.deriv_eq]
    exact deriv_coord (deriv η) (hdiff2 t ht) i
  have hxeq : ∀ t > 0,
      deriv (deriv (fun s => η s 0)) t = -2 * η t 0 * deriv (deriv (fun s => η s 2)) t := by
    intro t ht
    have h0 := horth t ht _ (tangent_basis_mem (hmem t ht.le)).1
    rw [r3_inner] at h0
    simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two] at h0
    rw [hd2_coord 0 t ht, hd2_coord 2 t ht]
    linarith
  have hyeq : ∀ t > 0,
      deriv (deriv (fun s => η s 1)) t = -2 * η t 1 * deriv (deriv (fun s => η s 2)) t := by
    intro t ht
    have h0 := horth t ht _ (tangent_basis_mem (hmem t ht.le)).2
    rw [r3_inner] at h0
    simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two] at h0
    rw [hd2_coord 1 t ht, hd2_coord 2 t ht]
    linarith
  have hsp : ∀ t > 0, deriv (fun s => η s 0) t ^ 2 + deriv (fun s => η s 1) t ^ 2 +
      deriv (fun s => η s 2) t ^ 2 = 1 := fun t ht => by
    rw [deriv_coord η (hdiff1 t ht) 0, deriv_coord η (hdiff1 t ht) 1,
      deriv_coord η (hdiff1 t ht) 2, ← r3_norm_sq, hspd t ht, one_pow]
  have hdx1 : ∀ t > 0, DifferentiableAt ℝ (fun s => η s 0) t := fun t ht =>
    (hcx.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdy1 : ∀ t > 0, DifferentiableAt ℝ (fun s => η s 1) t := fun t ht =>
    (hcy.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdx2 : ∀ t > 0, DifferentiableAt ℝ (deriv (fun s => η s 0)) t := fun t ht =>
    ((hcx.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds ht)
  have hdy2 : ∀ t > 0, DifferentiableAt ℝ (deriv (fun s => η s 1)) t := fun t ht =>
    ((hcy.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds ht)
  have hzeq : ∀ t > 0, (1 + 4 * η t 2) * deriv (deriv (fun s => η s 2)) t =
      2 * (deriv (fun s => η s 0) t ^ 2 + deriv (fun s => η s 1) t ^ 2) := fun t ht => by
    have hz1 : ∀ᶠ s in 𝓝 t, deriv (fun u => η u 2) s =
        2 * η s 0 * deriv (fun u => η u 0) s + 2 * η s 1 * deriv (fun u => η u 1) s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have hev : (fun u => η u 2) =ᶠ[𝓝 s] fun u => η u 0 ^ 2 + η u 1 ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu using hmem u hu.le
      rw [hev.deriv_eq]
      have hd := ((hdx1 s hs).hasDerivAt.pow 2).add ((hdy1 s hs).hasDerivAt.pow 2)
      exact (hd.congr_deriv (by push_cast; ring)).deriv
    have hd2 : HasDerivAt (deriv (fun u => η u 2))
        (2 * deriv (fun u => η u 0) t ^ 2 + 2 * η t 0 * deriv (deriv (fun u => η u 0)) t +
         2 * deriv (fun u => η u 1) t ^ 2 + 2 * η t 1 * deriv (deriv (fun u => η u 1)) t) t := by
      have hr := (((hdx1 t ht).hasDerivAt.const_mul 2).mul (hdx2 t ht).hasDerivAt).add
        (((hdy1 t ht).hasDerivAt.const_mul 2).mul (hdy2 t ht).hasDerivAt)
      refine (hr.congr_of_eventuallyEq hz1).congr_deriv ?_
      ring
    have hzdd := hd2.deriv
    rw [hxeq t ht, hyeq t ht] at hzdd
    have hzt : η t 2 = η t 0 ^ 2 + η t 1 ^ 2 := hmem t ht.le
    linear_combination hzdd + 4 * deriv (deriv (fun s => η s 2)) t * hzt
  have hclairaut : ∃ c₀ : ℝ, ∀ t > 0,
      η t 0 * deriv (fun s => η s 1) t - η t 1 * deriv (fun s => η s 0) t = c₀ := by
    let c : ℝ → ℝ := fun t => η t 0 * deriv (fun s => η s 1) t - η t 1 * deriv (fun s => η s 0) t
    have hc_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt c 0 t := fun t ht => by
      have hd := ((hdx1 t ht).hasDerivAt.mul (hdy2 t ht).hasDerivAt).sub
        ((hdy1 t ht).hasDerivAt.mul (hdx2 t ht).hasDerivAt)
      refine hd.congr_deriv ?_
      rw [hxeq t ht, hyeq t ht]; ring
    refine ⟨c 1, fun t ht => ?_⟩
    exact eq_of_hasDerivAt_zero_Ioi hc_deriv ht zero_lt_one
  exact ⟨hcx, hcy, hcz, hmem, hsp, hxeq, hyeq, hzeq, hclairaut⟩

/-- Height `z(t) = x(t)² + y(t)²` along any unit-speed geodesic ray eventually has `z'(t) > 0`,
`z(t) > 0`, and `z(t) → +∞`. -/
lemma geodesicRay_escape {η : ℝ → R3} (hη : IsGeodesicRay paraboloid η) :
    ∃ (t₁ δ : ℝ), 0 < t₁ ∧ 0 < δ ∧
      (∀ t ≥ t₁, δ ≤ deriv (fun s => η s 2) t ∧ 0 < η t 2) ∧
      Tendsto (fun t => η t 2) atTop atTop := by
  obtain ⟨hcx, hcy, hcz, hz_eq, hspd, _, _, hzdd_eq, _⟩ := geodesicRay_equations hη
  set x : ℝ → ℝ := fun t => η t 0
  set y : ℝ → ℝ := fun t => η t 1
  set z : ℝ → ℝ := fun t => η t 2
  have hdx : ∀ t > 0, DifferentiableAt ℝ x t := fun t ht =>
    (hcx.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdy : ∀ t > 0, DifferentiableAt ℝ y t := fun t ht =>
    (hcy.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdz : ∀ t > 0, DifferentiableAt ℝ z t := fun t ht =>
    (hcz.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdz2 : ∀ t > 0, DifferentiableAt ℝ (deriv z) t := fun t ht =>
    ((hcz.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds ht)
  have hz_nn : ∀ t > 0, 0 ≤ z t := fun t ht => by rw [hz_eq t ht.le]; positivity
  have hzdd_lb : ∀ t > 0, 2 / (1 + 4 * z t) ^ 2 ≤ deriv (deriv z) t := fun t ht => by
    have hz1 : deriv z t = 2 * x t * deriv x t + 2 * y t * deriv y t := by
      have hev : z =ᶠ[𝓝 t] fun s => x s ^ 2 + y s ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using hz_eq s hs.le
      rw [hev.deriv_eq]
      exact ((((hdx t ht).hasDerivAt.pow 2).add ((hdy t ht).hasDerivAt.pow 2)).congr_deriv (by push_cast; ring)).deriv
    have hcs : deriv z t ^ 2 ≤ 4 * z t * (deriv x t ^ 2 + deriv y t ^ 2) := by
      rw [hz1, hz_eq t ht.le]
      nlinarith [sq_nonneg (x t * deriv y t - y t * deriv x t)]
    have h1 : 1 ≤ (1 + 4 * z t) * (deriv x t ^ 2 + deriv y t ^ 2) := by
      nlinarith [hspd t ht, hcs]
    have hpos : 0 < 1 + 4 * z t := by linarith [hz_nn t ht]
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    have := hzdd_eq t ht
    calc (2 : ℝ) ≤ 2 * ((1 + 4 * z t) * (deriv x t ^ 2 + deriv y t ^ 2)) := by linarith
      _ = (1 + 4 * z t) * ((1 + 4 * z t) * deriv (deriv z) t) := by rw [this]; ring
      _ = deriv (deriv z) t * (1 + 4 * z t) ^ 2 := by ring
  have hdz_mono : ∀ {a b : ℝ}, 0 < a → a ≤ b → deriv z a ≤ deriv z b := fun {a b} ha hab => by
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv z) hlt
        (fun s hs => (hdz2 s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => (hdz2 s (ha.trans hs.1)).differentiableWithinAt)
      have hξp : 0 < ξ := ha.trans hξ.1
      have hnn : 0 ≤ deriv (deriv z) ξ :=
        (by have := hz_nn ξ hξp; positivity : (0 : ℝ) ≤ 2 / (1 + 4 * z ξ) ^ 2).trans
          (hzdd_lb ξ hξp)
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
      nlinarith [sub_pos.mpr hlt]
  have hex_pos : ∃ t₀ > (0 : ℝ), 0 < deriv z t₀ := by
    by_contra hall
    push Not at hall
    have hz_le : ∀ t ≥ (1 : ℝ), z t ≤ z 1 := fun t ht => by
      rcases ht.eq_or_lt with rfl | hlt
      · exact le_rfl
      · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope z hlt
          (fun s hs => (hdz s (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt)
          (fun s hs => (hdz s (zero_lt_one.trans hs.1)).differentiableWithinAt)
        have hle : deriv z ξ ≤ 0 := hall ξ (zero_lt_one.trans hξ.1)
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
        nlinarith [sub_pos.mpr hlt]
    let α : ℝ := 2 / (1 + 4 * z 1) ^ 2
    have hα : 0 < α := by have := hz_nn 1 zero_lt_one; positivity
    let T : ℝ := 2 + max 0 (-deriv z 1) / α
    have hT : 1 < T := lt_of_lt_of_le one_lt_two (le_add_of_nonneg_right (by positivity))
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv z) hT
      (fun s hs => (hdz2 s (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => (hdz2 s (zero_lt_one.trans hs.1)).differentiableWithinAt)
    have hξp : 0 < ξ := zero_lt_one.trans hξ.1
    have hα_le : α ≤ deriv (deriv z) ξ := by
      have hp1 : 0 < (1 + 4 * z ξ) ^ 2 := sq_pos_of_pos (by linarith [hz_nn ξ hξp])
      have hle_sq : (1 + 4 * z ξ) ^ 2 ≤ (1 + 4 * z 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hz_nn ξ hξp]) (by linarith [hz_le ξ hξ.1.le]) 2
      have hdiv : 2 / (1 + 4 * z 1) ^ 2 ≤ 2 / (1 + 4 * z ξ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) hp1 hle_sq
      exact hdiv.trans (hzdd_lb ξ hξp)
    rw [eq_div_iff (sub_pos.mpr hT).ne'] at hmv
    have hmul : α * (T - 1) ≤ deriv z T - deriv z 1 := by
      have := mul_le_mul_of_nonneg_right hα_le (sub_pos.mpr hT).le; linarith
    have hcalc : α * (T - 1) = α + max 0 (-deriv z 1) := by
      dsimp only [T]; field_simp [hα.ne']; ring
    have hdzT : deriv z T ≤ 0 := hall T (zero_lt_one.trans hT)
    linarith [le_max_right (0 : ℝ) (-deriv z 1)]
  obtain ⟨t₀, ht₀, hδ⟩ := hex_pos
  let δ := deriv z t₀
  let t₁ := t₀ + 1
  have ht₁ : 0 < t₁ := by linarith
  have hlin : ∀ t ≥ t₀, z t₀ + δ * (t - t₀) ≤ z t := fun t ht => by
    rcases ht.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope z hlt
        (fun s hs => (hdz s (ht₀.trans_le hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => (hdz s (ht₀.trans hs.1)).differentiableWithinAt)
      have hge : δ ≤ deriv z ξ := hdz_mono ht₀ hξ.1.le
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
      have := mul_le_mul_of_nonneg_right hge (sub_pos.mpr hlt).le
      linarith
  refine ⟨t₁, δ, ht₁, hδ, fun t ht => ⟨hdz_mono ht₀ (by linarith), ?_⟩, ?_⟩
  · have := hlin t (by linarith)
    have := hz_nn t₀ ht₀
    nlinarith
  · rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max t₀ (t₀ + max 0 (B - z t₀) / δ), fun t ht => ?_⟩
    have h1 : t₀ ≤ t := (le_max_left _ _).trans ht
    have h2 : max 0 (B - z t₀) / δ ≤ t - t₀ := by linarith [le_max_right t₀ (t₀ + max 0 (B - z t₀) / δ)]
    have h3 : max 0 (B - z t₀) ≤ δ * (t - t₀) := by have := (div_le_iff₀ hδ).mp h2; linarith
    linarith [hlin t h1, le_max_right (0 : ℝ) (B - z t₀)]

/-- Polar-angle representation `(x t, y t) = √(z t) (cos (θ t), sin (θ t))` for `t ≥ t₁`. -/
lemma polar_lift {x y z : ℝ → ℝ} {t₁ c₀ : ℝ} (ht₁ : 0 < t₁)
    (hx : ∀ t > 0, DifferentiableAt ℝ x t)
    (hy : ∀ t > 0, DifferentiableAt ℝ y t)
    (hz_eq : ∀ t ≥ 0, z t = x t ^ 2 + y t ^ 2)
    (hz_pos : ∀ t > t₁ / 2, 0 < z t)
    (hcl : ∀ t > 0, x t * deriv y t - y t * deriv x t = c₀) :
    ∃ θ₁ : ℝ,
      let θ : ℝ → ℝ := fun t => θ₁ + ∫ τ in t₁..t, c₀ / z τ
      ∀ t ≥ t₁, x t = Real.sqrt (z t) * Real.cos (θ t) ∧
        y t = Real.sqrt (z t) * Real.sin (θ t) := by
  have ht₁h : t₁ / 2 < t₁ := by linarith
  have hr1 : 0 < Real.sqrt (z t₁) := Real.sqrt_pos.mpr (hz_pos t₁ ht₁h)
  let ζ : ℂ := ⟨x t₁ / Real.sqrt (z t₁), y t₁ / Real.sqrt (z t₁)⟩
  let θ₁ : ℝ := Complex.arg ζ
  have hnormζ : ‖ζ‖ = 1 := by
    have hsq : (x t₁ / Real.sqrt (z t₁)) ^ 2 + (y t₁ / Real.sqrt (z t₁)) ^ 2 = 1 := by
      field_simp [hr1.ne']
      rw [Real.sq_sqrt (hz_pos t₁ ht₁h).le, hz_eq t₁ ht₁.le]
    rw [Complex.norm_def, Complex.normSq_mk]
    have hsq' : x t₁ / Real.sqrt (z t₁) * (x t₁ / Real.sqrt (z t₁)) +
        y t₁ / Real.sqrt (z t₁) * (y t₁ / Real.sqrt (z t₁)) = 1 := by linear_combination hsq
    rw [hsq', Real.sqrt_one]
  have hζ_ne : ζ ≠ 0 := fun h => by simp [h] at hnormζ
  have hcos1 : Real.cos θ₁ = x t₁ / Real.sqrt (z t₁) := by
    simpa [θ₁, hnormζ, ζ] using Complex.cos_arg hζ_ne
  have hsin1 : Real.sin θ₁ = y t₁ / Real.sqrt (z t₁) := by
    simpa [θ₁, hnormζ, ζ] using Complex.sin_arg ζ
  have hzd : ∀ t > 0, HasDerivAt z (2 * x t * deriv x t + 2 * y t * deriv y t) t := fun t ht => by
    have hev : z =ᶠ[𝓝 t] fun s => x s ^ 2 + y s ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using hz_eq s hs.le
    have hd := ((hx t ht).hasDerivAt.pow 2).add ((hy t ht).hasDerivAt.pow 2)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hf_cont : ContinuousOn (fun τ => c₀ / z τ) (Ioi (t₁ / 2)) :=
    continuousOn_const.div
      (fun τ hτ => (hzd τ (by linarith [mem_Ioi.mp hτ])).continuousAt.continuousWithinAt)
      (fun τ hτ => (hz_pos τ hτ).ne')
  let θ : ℝ → ℝ := fun t => θ₁ + ∫ τ in t₁..t, c₀ / z τ
  have hθd : ∀ t ∈ Ioi (t₁ / 2), HasDerivAt θ (c₀ / z t) t := fun t ht => by
    have hnhds : Ioi (t₁ / 2) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
    have hint : IntervalIntegrable (fun τ => c₀ / z τ) volume t₁ t :=
      (hf_cont.mono (by
        intro s hs; rw [mem_uIcc] at hs; rw [mem_Ioi]
        rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [mem_Ioi.mp ht])).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun τ => c₀ / z τ) (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hf_cont t ht
    have h0 := intervalIntegral.integral_hasDerivAt_right hint hmeas (hf_cont.continuousAt hnhds)
    exact ((hasDerivAt_const t θ₁).add h0).congr_deriv (zero_add _)
  let u : ℝ → ℝ := fun t => (x t * Real.cos (θ t) + y t * Real.sin (θ t)) / Real.sqrt (z t)
  let w : ℝ → ℝ := fun t => (-x t * Real.sin (θ t) + y t * Real.cos (θ t)) / Real.sqrt (z t)
  have huw_d : ∀ t ∈ Ioi (t₁ / 2), HasDerivAt u 0 t ∧ HasDerivAt w 0 t := fun t ht => by
    have htp : 0 < t := by linarith [mem_Ioi.mp ht]
    have hzp : 0 < z t := hz_pos t ht
    have hrp : 0 < Real.sqrt (z t) := Real.sqrt_pos.mpr hzp
    have hrd : HasDerivAt (fun s => Real.sqrt (z s))
        ((2 * x t * deriv x t + 2 * y t * deriv y t) / (2 * Real.sqrt (z t))) t :=
      (hzd t htp).sqrt hzp.ne'
    have hcd : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * (c₀ / z t)) t :=
      (hθd t ht).cos
    have hsd : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * (c₀ / z t)) t :=
      (hθd t ht).sin
    have hnum_u := ((hx t htp).hasDerivAt.mul hcd).add ((hy t htp).hasDerivAt.mul hsd)
    have hnum_w := ((hx t htp).hasDerivAt.neg.mul hsd).add ((hy t htp).hasDerivAt.mul hcd)
    have hsq : Real.sqrt (z t) ^ 2 = z t := Real.sq_sqrt hzp.le
    have hzt : z t = x t ^ 2 + y t ^ 2 := hz_eq t htp.le
    have hct : c₀ = x t * deriv y t - y t * deriv x t := (hcl t htp).symm
    constructor
    · refine (hnum_u.div hrd hrp.ne').congr_deriv ?_
      set r := Real.sqrt (z t)
      have hr2 : z t = r ^ 2 := hsq.symm
      have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hrp.ne'
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hrp.ne'
      rw [hr2]
      field_simp [hrp.ne', h2r, hr2_ne]
      have he1 : Real.sqrt (z t) ^ 2 = x t ^ 2 + y t ^ 2 := hsq.trans hzt
      simp only [Pi.add_apply, Pi.mul_apply]; dsimp only [r]; rw [hct, he1]; ring
    · refine (hnum_w.div hrd hrp.ne').congr_deriv ?_
      set r := Real.sqrt (z t)
      have hr2 : z t = r ^ 2 := hsq.symm
      have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hrp.ne'
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hrp.ne'
      rw [hr2]
      field_simp [hrp.ne', h2r, hr2_ne]
      have he1 : Real.sqrt (z t) ^ 2 = x t ^ 2 + y t ^ 2 := hsq.trans hzt
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; dsimp only [r]; rw [hct, he1]; ring
  have hθ_t1 : θ t₁ = θ₁ := by simp [θ]
  have hu1 : u t₁ = 1 := by
    simp only [u, hθ_t1, hcos1, hsin1]
    field_simp [hr1.ne']
    rw [Real.sq_sqrt (hz_pos t₁ ht₁h).le, hz_eq t₁ ht₁.le]
  have hw1 : w t₁ = 0 := by
    simp only [w, hθ_t1, hcos1, hsin1]; ring
  refine ⟨θ₁, fun t ht => ?_⟩
  have hti : t ∈ Ioi (t₁ / 2) := mem_Ioi.mpr (by linarith)
  have hut : u t = 1 := by
    rw [← hu1]
    exact eq_of_hasDerivAt_zero_Ioi (fun s hs => (huw_d s hs).1) hti ht₁h
  have hwt : w t = 0 := by
    rw [← hw1]
    exact eq_of_hasDerivAt_zero_Ioi (fun s hs => (huw_d s hs).2) hti ht₁h
  have hrp : 0 < Real.sqrt (z t) := Real.sqrt_pos.mpr (hz_pos t hti)
  have h1 : x t * Real.cos (θ t) + y t * Real.sin (θ t) = Real.sqrt (z t) := by
    dsimp only [u] at hut; rwa [div_eq_iff hrp.ne', one_mul] at hut
  have h2 : -x t * Real.sin (θ t) + y t * Real.cos (θ t) = 0 := by
    dsimp only [w] at hwt; rwa [div_eq_zero_iff, or_iff_left hrp.ne'] at hwt
  have hcs := Real.cos_sq_add_sin_sq (θ t)
  exact ⟨by linear_combination Real.cos (θ t) * h1 - Real.sin (θ t) * h2 - x t * hcs,
         by linear_combination Real.sin (θ t) * h1 + Real.cos (θ t) * h2 - y t * hcs⟩

/-- Backward Grönwall uniqueness for `q'' = a(t) q` on `(0, ∞)` when `q ≡ 0` on `[t₁, ∞)`. -/
lemma backward_gronwall_zero {q a : ℝ → ℝ} {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hq : ContDiffOn ℝ 2 q (Ioi 0)) (ha : ContinuousOn a (Ioi 0))
    (hode : ∀ t > 0, deriv (deriv q) t = a t * q t)
    (hge : ∀ t ≥ t₁, q t = 0) :
    ∀ t > 0, q t = 0 := by
  have hdq1 : ∀ t > 0, DifferentiableAt ℝ q t := fun t ht =>
    (hq.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdq2 : ∀ t > 0, DifferentiableAt ℝ (deriv q) t := fun t ht =>
    ((hq.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hqt1 : q t₁ = 0 := hge t₁ le_rfl
  have hdqt1 : deriv q t₁ = 0 := by
    have hsl := hasDerivAt_iff_tendsto_slope.mp (hdq1 t₁ ht₁).hasDerivAt
    have hseq : Tendsto (fun n : ℕ => t₁ + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] t₁) := by
      refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (Eventually.of_forall fun n => ?_)⟩
      · have h0 := (tendsto_const_nhds (x := t₁)).add tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at h0
      · exact ne_of_gt (lt_add_of_pos_right t₁ (by positivity))
    have hcomp := hsl.comp hseq
    have hz0 : (slope q t₁ ∘ fun n : ℕ => t₁ + 1 / ((n : ℝ) + 1)) = fun _ => 0 := by
      funext n
      have hgt : t₁ ≤ t₁ + 1 / ((n : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
      rw [Function.comp_apply, slope_def_field, hge _ hgt, hqt1, sub_zero, zero_div]
    rw [hz0] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds
  intro t ht
  by_cases hle : t₁ ≤ t
  · exact hge t hle
  · push Not at hle
    have hcont : ContinuousOn (fun s => |1 + a s|) (Icc t t₁) :=
      (continuousOn_const.add (ha.mono fun s hs => ht.trans_le hs.1)).abs
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.exists_norm_le
    let K : ℝ := max 1 M
    let g : ℝ → ℝ := fun s => Real.exp (K * s) * (q s ^ 2 + deriv q s ^ 2)
    have hgd : ∀ s ∈ Icc t t₁, HasDerivAt g
        (Real.exp (K * s) *
          (K * (q s ^ 2 + deriv q s ^ 2) + 2 * q s * deriv q s * (1 + a s))) s := fun s hs => by
      have hsp : 0 < s := ht.trans_le hs.1
      have hexp : HasDerivAt (fun u => Real.exp (K * u)) (Real.exp (K * s) * K) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul K).exp
      have hen : HasDerivAt (fun u => q u ^ 2 + deriv q u ^ 2)
          (2 * q s * deriv q s + 2 * deriv q s * deriv (deriv q) s) s :=
        (((hdq1 s hsp).hasDerivAt.pow 2).add ((hdq2 s hsp).hasDerivAt.pow 2)).congr_deriv
          (by push_cast; ring)
      refine (hexp.mul hen).congr_deriv ?_
      rw [hode s hsp]; ring
    have hgnn : ∀ s ∈ Icc t t₁, 0 ≤ deriv g s := fun s hs => by
      rw [(hgd s hs).deriv]
      refine mul_nonneg (Real.exp_pos _).le ?_
      have ha_le : |1 + a s| ≤ K := by
        have hm := hM _ ⟨s, hs, rfl⟩
        rw [Real.norm_of_nonneg (abs_nonneg _)] at hm
        exact hm.trans (le_max_right 1 M)
      have h2ab : |2 * q s * deriv q s| ≤ q s ^ 2 + deriv q s ^ 2 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (q s + deriv q s)],
          by nlinarith [sq_nonneg (q s - deriv q s)]⟩
      have hprod : |2 * q s * deriv q s * (1 + a s)| ≤ K * (q s ^ 2 + deriv q s ^ 2) := by
        rw [abs_mul, mul_comm K]
        exact mul_le_mul h2ab ha_le (abs_nonneg _) (by positivity)
      linarith [(abs_le.mp hprod).1]
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope g hle
      (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hgd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    have hge0 : 0 ≤ deriv g ξ := hgnn ξ ⟨hξ.1.le, hξ.2.le⟩
    rw [eq_div_iff (sub_pos.mpr hle).ne'] at hmv
    have hgt1 : g t₁ = 0 := by simp [g, hqt1, hdqt1]
    have hgle : g t ≤ 0 := by
      have hm : 0 ≤ deriv g ξ * (t₁ - t) := mul_nonneg hge0 (sub_pos.mpr hle).le
      linarith
    have hq2 : q t ^ 2 + deriv q t ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hgle (Real.exp_pos _)
    exact sq_eq_zero_iff.mp
      (le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans hq2) (sq_nonneg _))

/-- Every unit-speed geodesic ray `η` having the same direction as `meridianRay φ` lies entirely on
the meridian plane `-x sin φ + y cos φ = 0` (so `η t = (u t cos φ, u t sin φ, (u t)²)`). -/
lemma sameDirection_meridian_rigid {φ : ℝ} {η : ℝ → R3}
    (hη : IsGeodesicRay paraboloid η) (hsd : SameDirection paraboloid η (meridianRay φ)) :
    ∀ t ≥ 0, η t 0 = (η t 0 * Real.cos φ + η t 1 * Real.sin φ) * Real.cos φ ∧
      η t 1 = (η t 0 * Real.cos φ + η t 1 * Real.sin φ) * Real.sin φ := by
  obtain ⟨hcx, hcy, hcz, hz_eq, hspd, hxeq, hyeq, _, ⟨c₀, hcl⟩⟩ := geodesicRay_equations hη
  obtain ⟨t₀, _, ht₀, hδ, hz_grow, hz_top⟩ := geodesicRay_escape hη
  rcases hsd with ⟨C, hC, hdist, _⟩
  set x : ℝ → ℝ := fun t => η t 0
  set y : ℝ → ℝ := fun t => η t 1
  set z : ℝ → ℝ := fun t => η t 2
  let t₁ : ℝ := 2 * t₀
  have ht₁ : 0 < t₁ := by linarith
  have hdx : ∀ t > 0, DifferentiableAt ℝ x t := fun t ht =>
    (hcx.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdy : ∀ t > 0, DifferentiableAt ℝ y t := fun t ht =>
    (hcy.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdz : ∀ t > 0, DifferentiableAt ℝ z t := fun t ht =>
    (hcz.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hz_pos : ∀ t > t₁ / 2, 0 < z t := fun t ht =>
    (hz_grow t (by have he : t₁ / 2 = t₀ := by dsimp only [t₁]; ring
                   linarith)).2
  obtain ⟨θ₁, hpol⟩ := polar_lift ht₁ hdx hdy hz_eq hz_pos hcl
  set θ : ℝ → ℝ := fun t => θ₁ + ∫ τ in t₁..t, c₀ / z τ
  have hxy_le : ∀ t ≥ t₁, ∃ ρ ≥ (0 : ℝ),
      (Real.sqrt (z t) * Real.cos (θ t) - ρ * Real.cos φ) ^ 2 +
      (Real.sqrt (z t) * Real.sin (θ t) - ρ * Real.sin φ) ^ 2 ≤ C ^ 2 := fun t ht => by
    have htp : 0 ≤ t := (ht₁.trans_le ht).le
    obtain ⟨s, hs, hle⟩ := hdist t htp
    refine ⟨meridianRad s, meridianRad_nonneg hs, ?_⟩
    have hn : ‖η t - meridianRay φ s‖ ≤ C :=
      (norm_sub_le_surfaceDist (hη.2.2.1 t htp)
        ((meridianRay_isGeodesicRay φ).2.2.1 s hs)).trans hle
    have hnsq : ‖η t - meridianRay φ s‖ ^ 2 ≤ C ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (η t - meridianRay φ s)]) hn
    rw [r3_norm_sq] at hnsq
    have h0 : (η t - meridianRay φ s) 0 =
        Real.sqrt (z t) * Real.cos (θ t) - meridianRad s * Real.cos φ := by
      change x t - meridianRad s * Real.cos φ = _; rw [(hpol t ht).1]
    have h1 : (η t - meridianRay φ s) 1 =
        Real.sqrt (z t) * Real.sin (θ t) - meridianRad s * Real.sin φ := by
      change y t - meridianRad s * Real.sin φ = _; rw [(hpol t ht).2]
    have h2nn : 0 ≤ (η t - meridianRay φ s) 2 ^ 2 := sq_nonneg _
    rw [h0, h1] at hnsq; linarith
  -- Step 1: `c₀ = 0` (otherwise logarithmic spiraling hits `φ + π mod 2π` at radius `≥ C + 1`).
  have hc0 : c₀ = 0 := by
    by_contra hc_ne
    have hc_abs : 0 < |c₀| := abs_pos.mpr hc_ne
    obtain ⟨T₂, hT₂⟩ := tendsto_atTop_atTop.mp hz_top ((C + 1) ^ 2)
    let t₂ : ℝ := max t₁ T₂
    have ht₂1 : t₁ ≤ t₂ := le_max_left _ _
    have hz_t2 : (C + 1) ^ 2 ≤ z t₂ := hT₂ t₂ (le_max_right _ _)
    have hf_cont : ContinuousOn (fun τ => 1 / z τ) (Ici t₁) :=
      continuousOn_const.div
        (fun τ hτ => (hdz τ (ht₁.trans_le hτ)).continuousAt.continuousWithinAt)
        (fun τ hτ => (hz_pos τ (by linarith [mem_Ici.mp hτ])).ne')
    have hlog_le : ∀ t ≥ t₂, Real.log (z t) - Real.log (z t₂) ≤ ∫ τ in t₂..t, 1 / z τ := by
      intro t ht
      have hsub : ∀ τ ∈ Icc t₂ t, deriv z τ / z τ ≤ 1 / z τ := fun τ hτ => by
        have hτp : 0 < τ := ht₁.trans_le (ht₂1.trans hτ.1)
        have hdz_le : deriv z τ ≤ 1 := by
          nlinarith [hspd τ hτp, sq_nonneg (deriv x τ), sq_nonneg (deriv y τ)]
        exact div_le_div_of_nonneg_right hdz_le (hz_pos τ (by linarith [ht₂1, hτ.1])).le
      have hlogd : ∀ τ ∈ uIcc t₂ t, HasDerivAt (fun s => Real.log (z s)) (deriv z τ / z τ) τ := by
        intro τ hτ; rw [uIcc_of_le ht] at hτ
        have hτp : 0 < τ := ht₁.trans_le (ht₂1.trans hτ.1)
        exact (hdz τ hτp).hasDerivAt.log (hz_pos τ (by linarith [ht₂1, hτ.1])).ne'
      have hdz_cont : ContinuousOn (fun τ => deriv z τ / z τ) (Icc t₂ t) := by
        have hcd' : ContinuousOn (deriv z) (Ioi 0) :=
          (hcz.deriv_of_isOpen isOpen_Ioi
            (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)).continuousOn
        exact (hcd'.mono fun τ hτ => ht₁.trans_le (ht₂1.trans hτ.1)).div
          (fun τ hτ => (hdz τ (ht₁.trans_le (ht₂1.trans hτ.1))).continuousAt.continuousWithinAt)
          (fun τ hτ => (hz_pos τ (by linarith [ht₂1, hτ.1])).ne')
      have hdz_int : IntervalIntegrable (fun τ => deriv z τ / z τ) volume t₂ t :=
        ContinuousOn.intervalIntegrable_of_Icc ht hdz_cont
      have hf_int : IntervalIntegrable (fun τ => 1 / z τ) volume t₂ t :=
        ContinuousOn.intervalIntegrable_of_Icc ht (hf_cont.mono fun τ hτ => ht₂1.trans hτ.1)
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hlogd hdz_int]
      exact intervalIntegral.integral_mono_on ht hdz_int hf_int hsub
    have hθ_diff : ∀ t ≥ t₂, |θ t - θ t₂| = |c₀| * ∫ τ in t₂..t, 1 / z τ := fun t ht => by
      have hcf : ContinuousOn (fun τ => c₀ / z τ) (Ici t₁) :=
        (continuousOn_const.mul hf_cont).congr fun τ _ => div_eq_mul_one_div c₀ (z τ)
      have hi1 : IntervalIntegrable (fun τ => c₀ / z τ) volume t₁ t₂ :=
        ContinuousOn.intervalIntegrable_of_Icc ht₂1 (hcf.mono fun τ hτ => hτ.1)
      have hi2 : IntervalIntegrable (fun τ => c₀ / z τ) volume t₂ t :=
        ContinuousOn.intervalIntegrable_of_Icc ht (hcf.mono fun τ hτ => ht₂1.trans hτ.1)
      have hsplit : θ t - θ t₂ = c₀ * ∫ τ in t₂..t, 1 / z τ := by
        have hadd : (∫ τ in t₁..t₂, c₀ / z τ) + (∫ τ in t₂..t, c₀ / z τ) =
            ∫ τ in t₁..t, c₀ / z τ := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hcm : (∫ τ in t₂..t, c₀ / z τ) = c₀ * ∫ τ in t₂..t, 1 / z τ := by
          have hfn : (fun τ => c₀ / z τ) = fun τ => c₀ * (1 / z τ) :=
            funext fun τ => div_eq_mul_one_div c₀ (z τ)
          rw [hfn]; exact intervalIntegral.integral_const_mul c₀ _
        dsimp only [θ]; linarith
      have hnn : 0 ≤ ∫ τ in t₂..t, 1 / z τ :=
        intervalIntegral.integral_nonneg ht fun τ hτ =>
          (one_div_pos.mpr (hz_pos τ (by linarith [ht₂1, hτ.1]))).le
      rw [hsplit, abs_mul, abs_of_nonneg hnn]
    let B : ℝ := z t₂ * Real.exp ((2 * Real.pi + 1) / |c₀|)
    obtain ⟨T₃, hT₃⟩ := tendsto_atTop_atTop.mp hz_top B
    let t₃ : ℝ := max t₂ T₃
    have ht₃ : t₂ ≤ t₃ := le_max_left _ _
    have hzt3 : B ≤ z t₃ := hT₃ t₃ (le_max_right _ _)
    have hzt2_pos : 0 < z t₂ := hz_pos t₂ (by linarith)
    have hlog_big : (2 * Real.pi + 1) / |c₀| ≤ Real.log (z t₃) - Real.log (z t₂) := by
      have h1 : Real.log B ≤ Real.log (z t₃) := Real.log_le_log (by positivity) hzt3
      rw [Real.log_mul hzt2_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
    have hspan : 2 * Real.pi < |θ t₃ - θ t₂| := by
      rw [hθ_diff t₃ ht₃]
      have h1 := (div_le_iff₀ hc_abs).mp hlog_big
      have h2 := mul_le_mul_of_nonneg_left (hlog_le t₃ ht₃) hc_abs.le
      linarith
    have hθ_cont : ContinuousOn θ (Icc t₂ t₃) := by
      refine continuousOn_const.add fun s hs => ?_
      have hfc : ContinuousOn (fun τ => c₀ / z τ) (Ioi (t₁ / 2)) :=
        continuousOn_const.div
          (fun τ hτ => (hdz τ (by linarith [mem_Ioi.mp hτ])).continuousAt.continuousWithinAt)
          (fun τ hτ => (hz_pos τ hτ).ne')
      have hci : ContinuousOn (fun t => ∫ τ in t₁..t, c₀ / z τ) (Ioi (t₁ / 2)) := fun t ht => by
        have hnhds : Ioi (t₁ / 2) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
        have hint : IntervalIntegrable (fun τ => c₀ / z τ) volume t₁ t :=
          (hfc.mono (by
            intro τ hτ; rw [mem_uIcc] at hτ; rw [mem_Ioi]
            rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [mem_Ioi.mp ht])).intervalIntegrable
        have hmeas : StronglyMeasurableAtFilter (fun τ => c₀ / z τ) (𝓝 t) volume :=
          ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hfc t ht
        exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
          (hfc.continuousAt hnhds)).continuousAt.continuousWithinAt
      exact (hci.mono fun t ht => mem_Ioi.mpr (by linarith [ht.1, ht₂1])) s hs
    have h2pi : 0 < 2 * Real.pi := by positivity
    let a := min (θ t₂) (θ t₃)
    let b := max (θ t₂) (θ t₃)
    have hab : 2 * Real.pi < b - a := by
      have hba : b - a = |θ t₃ - θ t₂| := by
        rcases le_total (θ t₂) (θ t₃) with h | h
        · simp only [a, b, min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        · simp only [a, b, min_eq_right h, max_eq_left h, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr h)]
      rwa [hba]
    let k : ℤ := ⌊(a - (φ + Real.pi)) / (2 * Real.pi)⌋ + 1
    let target : ℝ := φ + Real.pi + (k : ℝ) * (2 * Real.pi)
    have hta : a ≤ target := by
      have hk : (a - (φ + Real.pi)) / (2 * Real.pi) < (k : ℝ) := by
        dsimp only [k]; push_cast; exact Int.lt_floor_add_one _
      linarith [(div_lt_iff₀ h2pi).mp hk]
    have htb : target ≤ b := by
      have hk : (k : ℝ) ≤ (a - (φ + Real.pi)) / (2 * Real.pi) + 1 := by
        dsimp only [k]; push_cast; linarith [Int.floor_le ((a - (φ + Real.pi)) / (2 * Real.pi))]
      have hm := mul_le_mul_of_nonneg_right hk h2pi.le
      rw [add_mul, div_mul_cancel₀ _ h2pi.ne', one_mul] at hm; linarith
    have hmem : target ∈ θ '' Icc t₂ t₃ := by
      rcases le_total (θ t₂) (θ t₃) with h | h
      · exact intermediate_value_Icc ht₃ hθ_cont
          ⟨by simpa [a, h] using hta, by simpa [b, h] using htb⟩
      · exact intermediate_value_Icc' ht₃ hθ_cont
          ⟨by simpa [a, h] using hta, by simpa [b, h] using htb⟩
    rcases hmem with ⟨ts, hts, hθs⟩
    have hcos_s : Real.cos (θ ts) = -Real.cos φ := by
      rw [hθs, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have hsin_s : Real.sin (θ ts) = -Real.sin φ := by
      rw [hθs, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    obtain ⟨ρ, hρ, hle⟩ := hxy_le ts (ht₂1.trans hts.1)
    rw [hcos_s, hsin_s] at hle
    have hsum_sq : (Real.sqrt (z ts) * -Real.cos φ - ρ * Real.cos φ) ^ 2 +
        (Real.sqrt (z ts) * -Real.sin φ - ρ * Real.sin φ) ^ 2 =
        (Real.sqrt (z ts) + ρ) ^ 2 := by
      linear_combination (Real.sqrt (z ts) + ρ) ^ 2 * Real.cos_sq_add_sin_sq φ
    have hz_mono : z t₂ ≤ z ts := by
      rcases hts.1.eq_or_lt with rfl | hlt
      · exact le_rfl
      · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope z hlt
          (fun s hs => (hdz s (ht₁.trans_le (ht₂1.trans hs.1))).continuousAt.continuousWithinAt)
          (fun s hs =>
            (hdz s (ht₁.trans_le (ht₂1.trans hs.1.le))).differentiableWithinAt)
        have hd_pos : 0 < deriv z ξ :=
          hδ.trans_le (hz_grow ξ (by have : t₁ = 2 * t₀ := rfl; linarith [hξ.1])).1
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
        have := mul_pos hd_pos (sub_pos.mpr hlt); linarith
    have hr_ge : C + 1 ≤ Real.sqrt (z ts) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ C + 1)]
      exact Real.sqrt_le_sqrt (hz_t2.trans hz_mono)
    nlinarith
  -- Step 2: `θ ≡ θ₁` on `[t₁, ∞)` with `(cos θ₁, sin θ₁) = (cos φ, sin φ)`.
  have hθ_const : ∀ t ≥ t₁, θ t = θ₁ := fun t _ => by simp [θ, hc0]
  have hsin_diff : Real.sin (θ₁ - φ) = 0 := by
    by_contra hne
    have hs2 : 0 < Real.sin (θ₁ - φ) ^ 2 := sq_pos_of_ne_zero hne
    obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hz_top ((C ^ 2 + 1) / Real.sin (θ₁ - φ) ^ 2)
    let t := max t₁ T
    obtain ⟨ρ, _, hle⟩ := hxy_le t (le_max_left _ _)
    rw [hθ_const t (le_max_left _ _)] at hle
    set r := Real.sqrt (z t)
    have hzt_nn : 0 ≤ z t := (hz_pos t (by linarith [le_max_left t₁ T])).le
    have hid : (r * Real.cos θ₁ - ρ * Real.cos φ) ^ 2 + (r * Real.sin θ₁ - ρ * Real.sin φ) ^ 2 =
        (r * Real.cos (θ₁ - φ) - ρ) ^ 2 + r ^ 2 * Real.sin (θ₁ - φ) ^ 2 := by
      rw [Real.cos_sub, Real.sin_sub]
      linear_combination r ^ 2 * (1 - Real.cos φ ^ 2 - Real.sin φ ^ 2) * Real.cos_sq_add_sin_sq θ₁
        + (ρ ^ 2 - r ^ 2) * Real.cos_sq_add_sin_sq φ
    have hlb : z t * Real.sin (θ₁ - φ) ^ 2 ≤ C ^ 2 := by
      rw [← Real.sq_sqrt hzt_nn]; nlinarith [sq_nonneg (r * Real.cos (θ₁ - φ) - ρ)]
    linarith [(div_le_iff₀ hs2).mp (hT t (le_max_right _ _))]
  have hcos_pos : 0 < Real.cos (θ₁ - φ) := by
    by_contra hle0; push Not at hle0
    obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hz_top (C ^ 2 + 1)
    let t := max t₁ T
    obtain ⟨ρ, hρ, hle⟩ := hxy_le t (le_max_left _ _)
    rw [hθ_const t (le_max_left _ _)] at hle
    set r := Real.sqrt (z t)
    have hzt_pos : 0 < z t := hz_pos t (by linarith [le_max_left t₁ T])
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hid : (r * Real.cos θ₁ - ρ * Real.cos φ) ^ 2 + (r * Real.sin θ₁ - ρ * Real.sin φ) ^ 2 =
        r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos (θ₁ - φ) := by
      rw [Real.cos_sub]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ₁ + ρ ^ 2 * Real.cos_sq_add_sin_sq φ
    have hprod_le : 2 * r * ρ * Real.cos (θ₁ - φ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
    have hzt : C ^ 2 + 1 ≤ r ^ 2 := by rw [Real.sq_sqrt hzt_pos.le]; exact hT t (le_max_right _ _)
    nlinarith [sq_nonneg ρ]
  have hcos_diff : Real.cos (θ₁ - φ) = 1 := by
    have hsq : Real.cos (θ₁ - φ) ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq (θ₁ - φ); rw [hsin_diff] at this; linarith
    nlinarith
  have hcos_eq : Real.cos θ₁ = Real.cos φ := by
    rw [show θ₁ = (θ₁ - φ) + φ by ring, Real.cos_add, hcos_diff, hsin_diff]; ring
  have hsin_eq : Real.sin θ₁ = Real.sin φ := by
    rw [show θ₁ = (θ₁ - φ) + φ by ring, Real.sin_add, hcos_diff, hsin_diff]; ring
  -- Step 3: Backward Grönwall on `q t = -x t sin φ + y t cos φ` extends `q = 0` to all `t ≥ 0`.
  let q : ℝ → ℝ := fun t => -x t * Real.sin φ + y t * Real.cos φ
  have hq_ge : ∀ t ≥ t₁, q t = 0 := fun t ht => by
    dsimp only [q]; rw [(hpol t ht).1, (hpol t ht).2, hθ_const t ht, hcos_eq, hsin_eq]; ring
  have hcq : ContDiffOn ℝ 2 q (Ioi 0) :=
    (hcx.neg.mul contDiffOn_const).add (hcy.mul contDiffOn_const)
  have hq_d1 : ∀ t > 0, deriv q t = -deriv x t * Real.sin φ + deriv y t * Real.cos φ := by
    intro t ht
    have h1 : HasDerivAt (fun s => -x s * Real.sin φ) (-deriv x t * Real.sin φ) t :=
      (hdx t ht).hasDerivAt.neg.mul_const (Real.sin φ)
    have h2 : HasDerivAt (fun s => y s * Real.cos φ) (deriv y t * Real.cos φ) t :=
      (hdy t ht).hasDerivAt.mul_const (Real.cos φ)
    exact (h1.add h2).deriv
  have hq_ode : ∀ t > 0, deriv (deriv q) t = (-2 * deriv (deriv z) t) * q t := fun t ht => by
    have hdx2 : DifferentiableAt ℝ (deriv x) t :=
      ((hcx.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hdy2 : DifferentiableAt ℝ (deriv y) t :=
      ((hcy.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hev : deriv q =ᶠ[𝓝 t] fun s => -deriv x s * Real.sin φ + deriv y s * Real.cos φ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using hq_d1 s hs
    have h1 : HasDerivAt (fun s => -deriv x s * Real.sin φ) (-deriv (deriv x) t * Real.sin φ) t :=
      hdx2.hasDerivAt.neg.mul_const (Real.sin φ)
    have h2 : HasDerivAt (fun s => deriv y s * Real.cos φ) (deriv (deriv y) t * Real.cos φ) t :=
      hdy2.hasDerivAt.mul_const (Real.cos φ)
    have h12 : deriv (fun s => -deriv x s * Real.sin φ + deriv y s * Real.cos φ) t =
        -deriv (deriv x) t * Real.sin φ + deriv (deriv y) t * Real.cos φ := (h1.add h2).deriv
    rw [hev.deriv_eq, h12, hxeq t ht, hyeq t ht]; dsimp only [q]; ring
  have ha_cont : ContinuousOn (fun t => -2 * deriv (deriv z) t) (Ioi 0) := by
    have hc1 : ContDiffOn ℝ 1 (deriv z) (Ioi 0) :=
      hcz.deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)
    exact continuousOn_const.mul
      (hc1.deriv_of_isOpen isOpen_Ioi (show (0 : WithTop ℕ∞) + 1 ≤ 1 from le_rfl)).continuousOn
  have hq_pos : ∀ t > 0, q t = 0 := backward_gronwall_zero ht₁ hcq ha_cont hq_ode hq_ge
  have hq_all : ∀ t ≥ 0, q t = 0 := fun t ht => by
    rcases ht.eq_or_lt with rfl | hlt
    · have hqc : ContinuousOn q (Ici 0) :=
        (((coord_contDiff 0).continuous.comp_continuousOn hη.1).neg.mul continuousOn_const).add
          (((coord_contDiff 1).continuous.comp_continuousOn hη.1).mul continuousOn_const)
      have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hseq_mem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ Ici (0 : ℝ) := fun _ => mem_Ici.mpr (by positivity)
      have htend : Tendsto (fun n : ℕ => q ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (q 0)) :=
        (hqc 0 (mem_Ici.mpr le_rfl)).tendsto.comp
          (tendsto_inf.mpr ⟨hseq, tendsto_principal.mpr (Eventually.of_forall hseq_mem)⟩)
      have hzero : (fun n : ℕ => q ((1 : ℝ) / ((n : ℝ) + 1))) = fun _ => 0 :=
        funext fun _ => hq_pos _ (by positivity)
      rw [hzero] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    · exact hq_pos t hlt
  intro t ht
  have hq0 := hq_all t ht
  dsimp only [q] at hq0
  have hcs := Real.cos_sq_add_sin_sq φ
  exact ⟨by linear_combination -Real.sin φ * hq0 - x t * hcs,
         by linear_combination Real.cos φ * hq0 - y t * hcs⟩

/-! ### Section 4. Positive surface area of every Kakeya set on the paraboloid -/

/-- Horizontal projection `projProd (x, y, z) = (x, y) ∈ ℝ × ℝ` is `1`-Lipschitz. -/
def projProd (p : R3) : ℝ × ℝ := (p 0, p 1)

lemma lipschitzWith_projProd : LipschitzWith 1 projProd := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
  have hsq := r3_norm_sq (p - q)
  have h0 : |p 0 - q 0| ≤ ‖p - q‖ := by
    have : (p 0 - q 0) ^ 2 ≤ ‖p - q‖ ^ 2 := by
      change (p - q) 0 ^ 2 ≤ _; linarith [sq_nonneg ((p - q) 1), sq_nonneg ((p - q) 2)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0 - q 0), norm_nonneg (p - q)]
  have h1 : |p 1 - q 1| ≤ ‖p - q‖ := by
    have : (p 1 - q 1) ^ 2 ≤ ‖p - q‖ ^ 2 := by
      change (p - q) 1 ^ 2 ≤ _; linarith [sq_nonneg ((p - q) 0), sq_nonneg ((p - q) 2)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (p 1 - q 1), norm_nonneg (p - q)]
  rw [dist_eq_norm]
  exact ⟨by change |p 0 - q 0| ≤ ‖p - q‖; exact h0,
         by change |p 1 - q 1| ≤ ‖p - q‖; exact h1⟩

lemma weighted_interval_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) (φ : ℝ)
    (hsub : ∀ r ∈ Icc a b, (r * Real.cos φ, r * Real.sin φ) ∈ E) :
    0 < ∫⁻ r : ℝ in Ioi (0 : ℝ),
      ENNReal.ofReal r * E.indicator 1 (r * Real.cos φ, r * Real.sin φ) := by
  let m : ℝ := (a + b) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  have hsub_ioi : Ioc m b ⊆ Ioi (0 : ℝ) := fun r hr => hm_pos.trans hr.1
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal m * volume (Ioc m b) := by
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm_pos).ne' ?_
        rw [Real.volume_Ioc]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hmb)).ne'
    _ = ∫⁻ _ : ℝ in Ioc m b, ENNReal.ofReal m := (setLIntegral_const (Ioc m b) _).symm
    _ ≤ ∫⁻ r : ℝ in Ioc m b,
          ENNReal.ofReal r * E.indicator 1 (r * Real.cos φ, r * Real.sin φ) := by
        have hgm : Measurable (fun r : ℝ =>
            ENNReal.ofReal r * E.indicator 1 (r * Real.cos φ, r * Real.sin φ)) :=
          ENNReal.measurable_ofReal.mul ((measurable_one.indicator hE).comp
            ((measurable_id.mul measurable_const).prodMk (measurable_id.mul measurable_const)))
        refine setLIntegral_mono hgm fun r hr => ?_
        have hmem : (r * Real.cos φ, r * Real.sin φ) ∈ E := hsub r ⟨by have : m < r := hr.1; dsimp only [m] at this; linarith, hr.2⟩
        rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_le_ofReal hr.1.le
    _ ≤ ∫⁻ r : ℝ in Ioi (0 : ℝ),
          ENNReal.ofReal r * E.indicator 1 (r * Real.cos φ, r * Real.sin φ) :=
        lintegral_mono_set hsub_ioi

theorem paraboloid_no_measure_zero_kakeya (K : Set R3) (hK : IsKakeyaSet paraboloid K) :
    (Measure.hausdorffMeasure 2 : Measure R3) K ≠ 0 := by
  intro hnull
  -- Project `K` horizontally to `ℝ × ℝ` via `1`-Lipschitz `projProd`
  have hvol0 : volume (projProd '' K) = 0 := by
    rw [← MeasureTheory.hausdorffMeasure_prod_real]
    have hle := lipschitzWith_projProd.lipschitzOnWith.hausdorffMeasure_image_le
      (s := K) (d := 2) (by norm_num)
    rw [hnull, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  -- Enclose `projProd '' K` in a measurable Lebesgue-null set `E ⊆ ℝ × ℝ`
  let E : Set (ℝ × ℝ) := toMeasurable volume (projProd '' K)
  have hE_meas : MeasurableSet E := measurableSet_toMeasurable volume _
  have hE_sub : projProd '' K ⊆ E := subset_toMeasurable volume _
  have hE_vol : volume E = 0 := by rw [measure_toMeasurable, hvol0]
  -- Apply polar-coordinate Tonelli on `(0, ∞) × (-π, π)`
  let g : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal p.1 * E.indicator 1 (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  have hg_meas : Measurable g := by
    have hpm : Measurable (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
      (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
        (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_one.indicator hE_meas).comp hpm)
  have hpol0 : ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g p = 0 := by
    have h1 := lintegral_comp_polarCoord_symm (E.indicator (1 : ℝ × ℝ → ℝ≥0∞))
    have h2 : ∫⁻ q : ℝ × ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) q = 0 := by
      rw [lintegral_indicator_one hE_meas, hE_vol]
    rw [h2] at h1
    exact h1
  let slice : ℝ → ℝ≥0∞ := fun φ => ∫⁻ r : ℝ in Ioi (0 : ℝ), g (r, φ)
  have hslice_m : Measurable slice := hg_meas.lintegral_prod_left'
  have hint_slice : ∫⁻ φ : ℝ in Ioo (-Real.pi) Real.pi, slice φ = 0 := by
    have hswap : ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g p =
        ∫⁻ φ : ℝ in Ioo (-Real.pi) Real.pi, ∫⁻ r : ℝ in Ioi (0 : ℝ), g (r, φ) := by
      change ∫⁻ p : ℝ × ℝ, g p ∂((volume.prod volume).restrict (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) = _
      rw [← Measure.prod_restrict, lintegral_prod_symm _ hg_meas.aemeasurable]
    exact hswap.symm.trans hpol0
  have hae_all : ∀ᵐ φ : ℝ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), slice φ = 0 :=
    (lintegral_eq_zero_iff hslice_m).mp hint_slice
  have hae_neg : ∀ᵐ φ : ℝ ∂(volume.restrict (Ioo (-Real.pi) 0)), slice φ = 0 :=
    ae_restrict_of_ae_restrict_of_subset (show Ioo (-Real.pi) 0 ⊆ Ioo (-Real.pi) Real.pi from fun φ hφ => ⟨hφ.1, hφ.2.trans Real.pi_pos⟩) hae_all
  have hae_opp : ∀ᵐ φ : ℝ ∂(volume.restrict (Ioo (-Real.pi) 0)), slice (φ + Real.pi) = 0 := by
    have hpos_int : ∫⁻ ψ : ℝ in Ioo 0 Real.pi, slice ψ = 0 :=
      nonpos_iff_eq_zero.mp ((lintegral_mono_set
        (show Ioo (0 : ℝ) Real.pi ⊆ Ioo (-Real.pi) Real.pi from fun ψ hψ => ⟨(neg_lt_zero.mpr Real.pi_pos).trans hψ.1, hψ.2⟩)).trans hint_slice.le)
    have hshift : ∫⁻ φ : ℝ in Ioo (-Real.pi) 0, slice (φ + Real.pi) = 0 := by
      have hmp : MeasurePreserving (fun φ : ℝ => φ + Real.pi) volume volume :=
        measurePreserving_add_right volume Real.pi
      have himg : (fun φ : ℝ => φ + Real.pi) ⁻¹' Ioo (0 : ℝ) Real.pi = Ioo (-Real.pi) 0 := by
        ext φ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      have h := lintegral_map (μ := volume) (f := (Ioo (0 : ℝ) Real.pi).indicator slice)
        (hslice_m.indicator measurableSet_Ioo) (measurable_add_const Real.pi)
      rw [hmp.map_eq] at h
      rw [← lintegral_indicator measurableSet_Ioo] at hpos_int
      rw [← lintegral_indicator measurableSet_Ioo]
      have hcongr : (Ioo (-Real.pi) 0).indicator (fun φ => slice (φ + Real.pi)) =
          fun φ => (Ioo 0 Real.pi).indicator slice (φ + Real.pi) := by
        funext φ
        by_cases hφ : φ ∈ Ioo (-Real.pi) 0
        · have hφ' : φ + Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
          rw [indicator_of_mem hφ, indicator_of_mem hφ']
        · have hφ' : φ + Real.pi ∉ Ioo 0 Real.pi := fun h' => hφ (by rw [← himg]; exact h')
          rw [indicator_of_notMem hφ, indicator_of_notMem hφ']
      rw [hcongr, ← h, hpos_int]
    exact (lintegral_eq_zero_iff (hslice_m.comp (measurable_add_const Real.pi))).mp hshift
  -- Pick `φ₀ ∈ (-π, 0)` with both `slice φ₀ = 0` and `slice (φ₀ + π) = 0`
  have hvol_pos : volume.restrict (Ioo (-Real.pi) 0) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have : NeBot (ae (volume.restrict (Ioo (-Real.pi) 0))) := ae_neBot.mpr (by
    intro h; apply hvol_pos; simp [h])
  have hboth : ∀ᵐ φ : ℝ ∂(volume.restrict (Ioo (-Real.pi) 0)),
      φ ∈ Ioo (-Real.pi) 0 ∧ slice φ = 0 ∧ slice (φ + Real.pi) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_neg, hae_opp] with φ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨φ₀, _, hs0, hspi⟩ := hboth.exists
  -- Apply the Kakeya property to `meridianRay φ₀`
  obtain ⟨η, a, hη, hsd, ha, hseg⟩ := hK.2 (meridianRay φ₀) (meridianRay_isGeodesicRay φ₀)
  have hrig := sameDirection_meridian_rigid hη hsd
  let u : ℝ → ℝ := fun t => η t 0 * Real.cos φ₀ + η t 1 * Real.sin φ₀
  have hu_cont : ContinuousOn u (Icc a (a + 1)) := by
    have hc : ContinuousOn η (Icc a (a + 1)) := hη.1.mono fun t ht => ha.trans ht.1
    exact (((coord_contDiff 0).continuous.comp_continuousOn hc).mul continuousOn_const).add
      (((coord_contDiff 1).continuous.comp_continuousOn hc).mul continuousOn_const)
  have hu_ne : u a ≠ u (a + 1) := by
    intro heq
    have hlt : a < a + 1 := by linarith
    have hud : ∀ t > 0, DifferentiableAt ℝ u t := fun t ht => by
      have h1 : DifferentiableAt ℝ η t :=
        (hη.2.1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
      exact (((EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ).differentiableAt.comp t h1).mul_const _).add
        (((EuclideanSpace.proj 1 : R3 →L[ℝ] ℝ).differentiableAt.comp t h1).mul_const _)
    obtain ⟨ξ, hξ, hrole⟩ := exists_deriv_eq_zero hlt hu_cont heq
    have hξp : 0 < ξ := ha.trans_lt hξ.1
    have hdη : DifferentiableAt ℝ η ξ :=
      (hη.2.1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hξp)
    have hdx : deriv (fun t => η t 0) ξ = deriv u ξ * Real.cos φ₀ := by
      have hev : (fun t => η t 0) =ᶠ[𝓝 ξ] fun t => u t * Real.cos φ₀ := by
        filter_upwards [isOpen_Ioi.mem_nhds hξp] with t ht using (hrig t ht.le).1
      rw [hev.deriv_eq, ((hud ξ hξp).hasDerivAt.mul_const _).deriv]
    have hdy : deriv (fun t => η t 1) ξ = deriv u ξ * Real.sin φ₀ := by
      have hev : (fun t => η t 1) =ᶠ[𝓝 ξ] fun t => u t * Real.sin φ₀ := by
        filter_upwards [isOpen_Ioi.mem_nhds hξp] with t ht using (hrig t ht.le).2
      rw [hev.deriv_eq, ((hud ξ hξp).hasDerivAt.mul_const _).deriv]
    have hdz : deriv (fun t => η t 2) ξ = 2 * u ξ * deriv u ξ := by
      have hev : (fun t => η t 2) =ᶠ[𝓝 ξ] fun t => u t ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds hξp] with t ht
        have hm : η t 2 = η t 0 ^ 2 + η t 1 ^ 2 := hη.2.2.1 t ht.le
        have hx' : η t 0 = u t * Real.cos φ₀ := (hrig t ht.le).1
        have hy' : η t 1 = u t * Real.sin φ₀ := (hrig t ht.le).2
        calc η t 2 = (u t * Real.cos φ₀) ^ 2 + (u t * Real.sin φ₀) ^ 2 := by rw [hm, hx', hy']
          _ = u t ^ 2 * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) := by ring
          _ = u t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hev.deriv_eq]
      exact (((hud ξ hξp).hasDerivAt.pow 2).congr_deriv (by push_cast; ring)).deriv
    rw [hrole] at hdx hdy hdz
    simp only [zero_mul, mul_zero] at hdx hdy hdz
    have hsp : ‖deriv η ξ‖ ^ 2 = 0 := by
      rw [r3_norm_sq, ← deriv_coord η hdη 0, ← deriv_coord η hdη 1, ← deriv_coord η hdη 2,
        hdx, hdy, hdz]; ring
    rw [hη.2.2.2.1 ξ hξp] at hsp
    norm_num at hsp
  have hu_memE : ∀ r ∈ Icc (min (u a) (u (a + 1))) (max (u a) (u (a + 1))),
      (r * Real.cos φ₀, r * Real.sin φ₀) ∈ E := by
    intro r hr
    have himg : r ∈ u '' Icc a (a + 1) := by
      rcases le_total (u a) (u (a + 1)) with h | h
      · exact intermediate_value_Icc (by linarith) hu_cont
          ⟨by simpa [h] using hr.1, by simpa [h] using hr.2⟩
      · exact intermediate_value_Icc' (by linarith) hu_cont
          ⟨by simpa [h] using hr.1, by simpa [h] using hr.2⟩
    rcases himg with ⟨t, ht, rfl⟩
    refine hE_sub ⟨η t, hseg t ht, ?_⟩
    have hr' := hrig t (ha.trans ht.1)
    exact Prod.ext hr'.1 hr'.2
  set umin := min (u a) (u (a + 1))
  set umax := max (u a) (u (a + 1))
  have hlt_u : umin < umax := by
    rcases lt_or_gt_of_ne hu_ne with h | h
    · simp [umin, umax, min_eq_left h.le, max_eq_right h.le, h]
    · simp [umin, umax, min_eq_right h.le, max_eq_left h.le, h]
  by_cases hpos : 0 < umax
  · have hgt := weighted_interval_pos (a := max 0 umin) (b := umax) (le_max_left 0 umin)
      (max_lt hpos hlt_u) hE_meas φ₀ fun r hr =>
        hu_memE r ⟨(le_max_right 0 umin).trans hr.1, hr.2⟩
    exact hgt.ne' hs0
  · push Not at hpos
    have hneg : umin < 0 := hlt_u.trans_le hpos
    have hgt := weighted_interval_pos (a := max 0 (-umax)) (b := -umin) (le_max_left 0 (-umax))
      (max_lt (by linarith) (by linarith)) hE_meas (φ₀ + Real.pi) fun r hr => by
        have h1 : (-r) * Real.cos φ₀ = r * Real.cos (φ₀ + Real.pi) := by
          rw [Real.cos_add_pi]; ring
        have h2 : (-r) * Real.sin φ₀ = r * Real.sin (φ₀ + Real.pi) := by
          rw [Real.sin_add_pi]; ring
        rw [← h1, ← h2]
        exact hu_memE (-r) ⟨by linarith [hr.2], by linarith [le_max_right (0 : ℝ) (-umax), hr.1]⟩
    exact hgt.ne' hspi

theorem main_disproof : ¬ (type_of% @OMA.S_mo_99142.main) := by
  intro hmain
  obtain ⟨K, hK, hnull⟩ :=
    hmain paraboloid paraboloid_isSmoothOpenSurface paraboloid_isCompleteSurfaceMetric
  exact paraboloid_no_measure_zero_kakeya K hK hnull

end Mo99142

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99142.main) := Mo99142.main_disproof
