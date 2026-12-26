import OMAStatements.S_mo_479441
import Mathlib

-- Credit: @mjkang-estrella (Codex)

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set OMA.S_mo_479441
open scoped BigOperators ContDiff NNReal Topology ENNReal

namespace DyadicCutoff

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {I J : Type} [Fintype I] [Fintype J]

/-- A centered Gaussian weighted sum, including vanishing coefficients. -/
lemma weighted {X : J → Ω → ℝ} (v : ℝ) (hv : 0 ≤ v)
    (hi : iIndepFun X μ) (hm : ∀ j, Measurable (X j))
    (hl : ∀ j, μ.map (X j) = gaussianReal 0 v.toNNReal) (a : J → ℝ) :
    μ.map (fun x => ∑ j, a j * X j x) =
      gaussianReal 0 (∑ j, (a j)^2 * v).toNNReal := by
  let Z : J → Ω → ℝ := fun j x => a j * X j x
  have mZ : ∀ j, Measurable (Z j) := fun j => measurable_const.mul (hm j)
  have iZ : iIndepFun Z μ :=
    hi.comp (fun j y => a j * y) (by intro j; fun_prop)
  have law : ∀ j, μ.map (Z j) = gaussianReal 0 ((a j)^2 * v).toNNReal := by
    intro j
    change μ.map ((fun y => a j * y) ∘ X j) = _
    rw [← Measure.map_map (by fun_prop) (hm j), hl, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [hv, mul_nonneg, sq_nonneg]
  have aux (s : Finset J) :
      μ.map (∑ j ∈ s, Z j) = gaussianReal 0 (∑ j ∈ s, (a j)^2 * v).toNNReal := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
      change μ.map (fun _ => (0 : ℝ)) = _
      simp
    | @insert i s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, Real.toNNReal_add (by positivity)
        (Finset.sum_nonneg fun j _ => by positivity)]
      simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
        (iZ.indepFun_finsetSum_of_notMem mZ h).symm (law i) ih
  rw [← aux Finset.univ]
  congr 1
  funext x
  simp only [Finset.sum_apply, Z]

/-- Regroup the independent increments into independent frequency blocks. -/
lemma blocks {X : I × J → Ω → ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : iIndepFun X μ) (hm : ∀ j, Measurable (X j))
    (hl : ∀ j, μ.map (X j) = ν) :
    iIndepFun (fun i x (j : J) => X (i,j) x) μ := by
  let Y : I → Ω → J → ℝ := fun i x j => X (i,j) x
  let P := Measure.pi (fun _ : J => ν)
  have hY (i : I) : HasLaw (Y i) P μ := by
    have hi' : iIndepFun (fun j => X (i,j)) μ :=
      hi.precomp (g := fun j => (i,j)) (by intro a b h; simpa using h)
    exact hi'.hasLaw_pi (fun j => ⟨(hm _).aemeasurable, hl _⟩)
  apply (iIndepFun_iff_hasLaw_pi_pi hY).mpr
  have hX : HasLaw (fun x ij => X ij x) (Measure.pi (fun _ : I × J => ν)) μ :=
    hi.hasLaw_pi (fun j => ⟨(hm _).aemeasurable, hl _⟩)
  let u : (I → J → ℝ) → I × J → ℝ := fun f ij => f ij.1 ij.2
  let c : (I × J → ℝ) → I → J → ℝ := fun f i j => f (i,j)
  have hu : Measurable u := by unfold u; fun_prop
  have hc : Measurable c := by unfold c; fun_prop
  have eq : Measure.pi (fun _ : I × J => ν) =
      (Measure.pi (fun _ : I => P)).map u := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hu ((measurableSet_pi Set.countable_univ).mpr (.inl (fun k _ => hs k)))]
    have he : u ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi (fun j => s (i,j))) := by
      ext x
      simp [u, Set.mem_pi, Prod.forall]
    rw [he, Measure.pi_pi, Fintype.prod_prod_type]
    simp only [P, Measure.pi_pi]
  refine ⟨(hc.comp_aemeasurable hX.aemeasurable), ?_⟩
  change μ.map (c ∘ (fun x ij => X ij x)) = _
  rw [← Measure.map_map hc (measurable_pi_lambda _ hm), hX.map_eq, eq, Measure.map_map hc hu]
  exact Measure.map_id

lemma joint {X : I × J → Ω → ℝ} (v : ℝ) (hv : 0 ≤ v)
    (hi : iIndepFun X μ) (hm : ∀ j, Measurable (X j))
    (hl : ∀ j, μ.map (X j) = gaussianReal 0 v.toNNReal) (a : I → J → ℝ) :
    μ.map (fun x i => ∑ j, a i j * X (i,j) x) =
      Measure.pi (fun i => gaussianReal 0 (∑ j, (a i j)^2 * v).toNNReal) := by
  let f (i : I) (y : J → ℝ) := ∑ j, a i j * y j
  have hh : iIndepFun (fun i x => ∑ j, a i j * X (i,j) x) μ :=
    (blocks _ hi hm hl).comp f (by intro i; unfold f; fun_prop)
  apply (hh.hasLaw_pi (μ := fun i => gaussianReal 0 (∑ j, (a i j)^2 * v).toNNReal) _).map_eq
  intro i
  have hi' : iIndepFun (fun j => X (i,j)) μ :=
    hi.precomp (g := fun j => (i,j)) (by intro a b h; simpa using h)
  exact ⟨(show Measurable (fun x => ∑ j, a i j * X (i,j) x) by fun_prop).aemeasurable,
    weighted v hv hi' (fun j => hm _) (fun j => hl _) (a i)⟩

omit [IsProbabilityMeasure μ] in
lemma normLaw {X : Ω → ℝ} {v : ℝ≥0} (hX : Measurable X)
    (hl : μ.map X = gaussianReal 0 v) (z : Lp ℝ 2 μ) (hz : ⇑z =ᵐ[μ] X) :
    ‖z‖ ^ 2 = (v : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable, integral_id_gaussianReal] at hv
  simp only [sub_zero] at hv
  rw [← hv, ← hl, integral_map hX.aemeasurable (by fun_prop)]
  refine integral_congr_ae (hz.mono ?_)
  intro x hx
  simp only [Real.inner_apply, hx, sq]

omit [IsProbabilityMeasure μ] in
lemma vectorLimit {Y : Ω → I → ℝ} {X : ℕ → Ω → I → ℝ}
    (h : ∀ i, TendstoInMeasure μ (fun n x => X n x i) atTop (fun x => Y x i)) :
    TendstoInMeasure μ X atTop Y := by
  refine tendstoInMeasure_iff_dist.mpr fun ε he => ?_
  let s (i : I) (n : ℕ) := {x | ε ≤ dist (X n x i) (Y x i)}
  have hs : Tendsto (fun n => ∑ i, μ (s i n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => tendstoInMeasure_iff_dist.mp (h i) ε he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun n => zero_le) fun n => le_trans (measure_mono ?_) (measure_biUnion_finset_le _
      (fun i => s i n))
  intro x hx
  by_contra hn
  exact (not_lt.mpr hx) ((dist_pi_lt_iff he).mpr fun i => lt_of_not_ge fun hi =>
    hn <| Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩)

lemma scaleLaw (v : I → ℝ≥0) :
    (Measure.pi (fun _ : I => gaussianReal 0 1)).map
      (fun x i => Real.sqrt (v i) * x i) = Measure.pi (fun i => gaussianReal 0 (v i)) := by
  apply (measurePreserving_pi _ _ (f := fun i x => Real.sqrt (v i) * x) _).map_eq
  intro i
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  exact Real.sq_sqrt (v i).coe_nonneg

/-- Couple the sequence of finite-dimensional Gaussian laws by scaling a single
standard Gaussian vector, then use uniqueness of the limit in distribution. -/
lemma lawLimit {Y : Ω → I → ℝ} {X : ℕ → Ω → I → ℝ}
    (hX : ∀ n, Measurable (X n)) (h : TendstoInMeasure μ X atTop Y)
    (v : ℕ → I → ℝ≥0) (w : I → ℝ≥0)
    (hv : ∀ n, μ.map (X n) = Measure.pi (fun i => gaussianReal 0 (v n i)))
    (hw : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i))) :
    μ.map Y = Measure.pi (fun i => gaussianReal 0 (w i)) := by
  let P := Measure.pi (fun _ : I => gaussianReal 0 1)
  let Z (u : I → ℝ≥0) (x : I → ℝ) (i : I) := Real.sqrt (u i) * x i
  have hz : ∀ u, AEMeasurable (Z u) P := by intro u; apply Measurable.aemeasurable; unfold Z; fun_prop
  have ht : TendstoInDistribution (fun n => Z (v n)) atTop (Z w) (fun _ => P) P := by
    apply tendstoInDistribution_of_ae_tendsto (fun n => hz _) (hz w)
    exact ae_of_all _ fun x => tendsto_pi_nhds.mpr fun i =>
      (NNReal.tendsto_coe.mpr (hw i)).sqrt.mul_const (x i)
  rw [← scaleLaw w]
  apply tendstoInDistribution_unique X (h.tendstoInDistribution fun n => (hX n).aemeasurable)
  refine ⟨fun n => (hX n).aemeasurable, hz w, ?_⟩
  refine ht.tendsto.congr fun n => ?_
  exact Subtype.ext ((scaleLaw (v n)).trans (hv n).symm)

variable {T r : ℝ} {ρ : ℝ → ℝ}

lemma smooth (h : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hr : 0 ≤ r) :
    ContDiff ℝ ∞ (cutoff ρ r) := by
  rcases hr.eq_or_lt with e|hr
  · subst r
    have he : cutoff ρ 0 = fun _ => ρ 0 := by ext; simp [cutoff]
    rw [he]
    exact contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
    have hpos : 0 < |C| + 1 := by positivity
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    refine Metric.eventually_nhds_iff.mpr ⟨r / (|C| + 1), by positivity, ?_⟩
    intro y hy
    simp only [cutoff, if_neg hr.ne']
    split_ifs with hy0
    · rfl
    by_contra he
    have hh := hC _ (subset_tsupport ρ (show r / y ∈ Function.support ρ from he))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr, div_le_iff₀ (abs_pos.mpr hy0)] at hh
    rw [Real.dist_eq, sub_zero, lt_div_iff₀ hpos] at hy
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg y), abs_nonneg y]
  · have hh : ContDiffAt ℝ ∞ (fun y => ρ (r / y)) t :=
      h.comp_contDiffAt t (contDiffAt_const.div contDiffAt_id ht)
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht] with y hy
    simp [cutoff, hy]

lemma incSq (hr : 0 ≤ r) (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x)
    (ha : AntitoneOn ρ (Ici 0)) :
    MonotoneOn (fun t => cutoff ρ r t ^ 2) (Ici 0) := by
  intro x hx y hy hxy
  rcases hr.eq_or_lt with e|hr
  · subst r
    simp [cutoff]
  rcases (show 0 ≤ x from hx).eq_or_lt with ex|hx'
  · subst x
    simp [cutoff, hr.ne']
    split <;> positivity
  have hy' := hx'.trans_le hxy
  simp only [cutoff, if_neg hx'.ne', if_neg hy'.ne']
  exact pow_le_pow_left₀ (hn _ (by positivity)) (ha (show 0 ≤ r / y by positivity)
    (show 0 ≤ r / x by positivity) (div_le_div_of_nonneg_left hr.le hx' hxy)) _

lemma weightCont (h : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hr : 0 ≤ r) :
    Continuous (integratorWeight ρ r) :=
  (((smooth h hc hr).pow 2).continuous_deriv (by simp)).sqrt.div_const _

/-- On each interval the weighted variance of one increment is exactly
the change in the normalized squared cutoff at some sampling point. -/
lemma weightMVT (h : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x) (ha : AntitoneOn ρ (Ici 0))
    (hr : 0 ≤ r) {a b : ℝ} (hp : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Ioo a b, (integratorWeight ρ r c)^2 * (b-a) =
      cutoff ρ r b ^ 2 / (1+r^2) - cutoff ρ r a ^ 2 / (1+r^2) := by
  let F := fun t => cutoff ρ r t ^ 2
  have hs : ContDiff ℝ ∞ F := (smooth h hc hr).pow _
  obtain ⟨c, hmem, he⟩ := exists_deriv_eq_slope F hab hs.continuous.continuousOn
    (hs.differentiable (by simp)).differentiableOn
  have hnn : 0 ≤ deriv F c := he.symm ▸
    div_nonneg (sub_nonneg.mpr (incSq hr hn ha hp (hp.trans hab.le) hab.le))
      (sub_nonneg.mpr hab.le)
  refine ⟨c, hmem, ?_⟩
  change (Real.sqrt (deriv F c) / Real.sqrt (1+r^2))^2 * (b-a) =
    F b / (1+r^2) - F a / (1+r^2)
  rw [div_pow, Real.sq_sqrt hnn, Real.sq_sqrt (by positivity), he]
  have := sub_pos.mpr hab
  field_simp

def node (T : ℝ) (n j : ℕ) : ℝ := j * step T n

lemma meshPos (hT : 0 < T) (n : ℕ) : 0 < step T n := by
  unfold step
  positivity

@[simp] lemma lastNode (T : ℝ) (n : ℕ) : node T n (2 ^ n) = T := by
  unfold node step
  field_simp

@[simp] lemma nodeZero (T : ℝ) (n : ℕ) : node T n 0 = 0 := by simp [node]

lemma span (T : ℝ) (n j : ℕ) :
    node T n (j+1) - node T n j = step T n := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

lemma monoNode (hT : 0 < T) (n : ℕ) : StrictMono (node T n) :=
  strictMono_nat_of_lt_succ fun j => sub_pos.mp ((span T n j).symm ▸ meshPos hT n)

lemma nodeMem (hT : 0 < T) {n j : ℕ} (hj : j ≤ 2 ^ n) : node T n j ∈ Icc 0 T := by
  constructor
  · simpa using (monoNode hT n).monotone (Nat.zero_le j)
  · simpa using (monoNode hT n).monotone hj

lemma meshSmall (T : ℝ) : Tendsto (step T) atTop (𝓝 0) := by
  unfold step
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

lemma refineNode (T : ℝ) (n k j : ℕ) : node T (n+k) (j * 2^k) = node T n j := by
  simp only [node, step, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma nearNode (hT : 0 < T) (n k j : ℕ) :
    dist (node T (n+k) j) (node T n (j / 2^k)) < step T n := by
  have h1 := (monoNode hT (n+k)).monotone (Nat.mul_div_le j (2^k))
  have h2 := monoNode hT (n+k) (Nat.lt_mul_div_succ j (show 0 < 2^k by positivity))
  rw [Nat.mul_comm, refineNode] at h1
  rw [Nat.mul_comm, refineNode] at h2
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
  exact (sub_lt_sub_right h2 _).trans_eq (span _ _ _)

/-- A weighted sum of increments on the coarse dyadic grid, written on
the finer grid by telescoping each block. -/
lemma refineSum (B w : ℝ → ℝ) (T : ℝ) (n k : ℕ) :
    (∑ j ∈ Finset.range (2 ^ (n+k)), w (node T n (j / 2^k)) *
      (B (node T (n+k) (j+1)) - B (node T (n+k) j))) =
    ∑ i ∈ Finset.range (2 ^ n), w (node T n i) *
      (B (node T n (i+1)) - B (node T n i)) := by
  rw [pow_add]
  generalize 2 ^ n = N
  induction N with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    let g (r : ℕ) := B (node T (n+k) (i * 2^k + r))
    calc
      _ = ∑ j ∈ Finset.range (2^k), w (node T n i) * (g (j+1) - g j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hd : (i * 2^k + j) / 2^k = i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt (Finset.mem_range.mp hj), Nat.zero_add]
        simp only [hd, g, Nat.add_assoc]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
        simp only [g, Nat.add_zero, ← Nat.succ_mul, refineNode]

def delta (B : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (j : Fin (2^n)) (x : Ω) :=
  B (node T n (j.val+1)) x - B (node T n j.val) x

def run (B : ℝ → Ω → ℝ) (w : ℝ → ℝ) (T : ℝ) (n : ℕ) (x : Ω) :=
  ∑ j : Fin (2^n), w (node T n j.val) * delta B T n j x

omit [MeasurableSpace Ω] in
lemma runSub (B : ℝ → Ω → ℝ) (w : ℝ → ℝ) (T : ℝ) (n k : ℕ) :
    run B w T (n+k) - run B w T n = fun x =>
      ∑ j : Fin (2^(n+k)), (w (node T (n+k) j.val) - w (node T n (j.val / 2^k))) *
        delta B T (n+k) j x := by
  funext x
  simp only [Pi.sub_apply, run, sub_mul, Finset.sum_sub_distrib]
  congr 1
  unfold delta
  rw [Fin.sum_univ_eq_sum_range
    (fun j => w (node T n j) * (B (node T n (j+1)) x - B (node T n j) x)),
    Fin.sum_univ_eq_sum_range
      (fun j => w (node T n (j / 2^k)) * (B (node T (n+k) (j+1)) x - B (node T (n+k) j) x))]
  exact (refineSum (fun t => B t x) w T n k).symm

lemma total (T e : ℝ) (n : ℕ) : (∑ _j : Fin (2^n), e * step T n) = e * T := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold step
  field_simp

lemma scalarLimit (hT : 0 < T) {B : ℝ → Ω → ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hi : ∀ n, iIndepFun (delta B T n) μ)
    (hm : ∀ n j, Measurable (delta B T n j))
    (hl : ∀ n j, μ.map (delta B T n j) = gaussianReal 0 (step T n).toNNReal) :
    ∃ Y : Ω → ℝ, TendstoInMeasure μ (run B w T) atTop Y := by
  have mr (n : ℕ) : Measurable (run B w T n) := by unfold run; fun_prop
  have ml (n : ℕ) : MemLp (run B w T n) 2 μ := by
    have hl' : μ.map (run B w T n) =
        gaussianReal 0 (∑ j : Fin (2^n), (w (node T n j.val))^2 * step T n).toNNReal :=
      weighted _ (meshPos hT n).le (hi n) (hm n) (hl n) _
    exact (memLp_id_gaussianReal' _ (by norm_num)).comp_measurePreserving
      (show MeasurePreserving _ μ _ from ⟨mr n, hl'⟩)
  let Z := fun n => (ml n).toLp _
  have hz (n : ℕ) : ⇑(Z n) =ᵐ[μ] run B w T n := (ml n).coeFn_toLp
  have hc : CauchySeq Z := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    let e := ε^2 / (T+1)
    have ep : 0 < e := by unfold e; positivity
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (show ContinuousOn w (Icc 0 T) from hw.continuousOn))
        (Real.sqrt e) (Real.sqrt_pos.mpr ep)
    obtain ⟨n, hn⟩ := ((meshSmall T).eventually (gt_mem_nhds hη)).exists
    refine ⟨n, fun m hmn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    let a (j : Fin (2^(n+k))) := w (node T (n+k) j.val) - w (node T n (j.val / 2^k))
    let v := ∑ j, (a j)^2 * step T (n+k)
    have hstep := meshPos hT (n+k)
    have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => by positivity
    have ha (j : Fin (2^(n+k))) : (a j)^2 ≤ e := by
      have hj : j.val / 2^k < 2^n :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← pow_add]; exact j.isLt)
      have hx := hu _ (nodeMem hT j.isLt.le) _ (nodeMem hT hj.le)
        ((nearNode hT n k j).trans hn)
      rw [Real.dist_eq] at hx
      exact le_trans (le_of_eq (sq_abs (a j)).symm) <|
        (pow_le_pow_left₀ (abs_nonneg _) hx.le 2).trans_eq (Real.sq_sqrt ep.le)
    have hvlt : v < ε^2 := calc
      v ≤ ∑ _j : Fin (2^(n+k)), e * step T (n+k) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha j) hstep.le
      _ = e * T := total _ _ _
      _ < e * (T+1) := by nlinarith
      _ = ε^2 := div_mul_cancel₀ _ (by positivity)
    have hsub : μ.map (run B w T (n+k) - run B w T n) = gaussianReal 0 v.toNNReal := by
      rw [runSub]
      exact weighted _ hstep.le (hi _) (hm _) (hl _) a
    have hsq := normLaw ((mr (n+k)).sub (mr n)) hsub (Z (n+k) - Z n)
      ((Lp.coeFn_sub _ _).trans ((hz _).sub (hz _)))
    rw [Real.coe_toNNReal _ hv] at hsq
    rw [dist_eq_norm]
    nlinarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y, (tendstoInMeasure_of_tendsto_Lp hy).congr hz EventuallyEq.rfl⟩

def varGrid (ρ : ℝ → ℝ) (T r : ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin (2^n), (integratorWeight ρ r (node T n j.val))^2 * step T n

def varEnd (ρ : ℝ → ℝ) (T r : ℝ) : ℝ :=
  if r = 0 then 0 else cutoff ρ r T ^ 2 / (1 + r ^ 2)

lemma varLimit (hT : 0 < T) (hr : 0 ≤ r) (h : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x)
    (ha : AntitoneOn ρ (Ici 0)) :
    Tendsto (varGrid ρ T r) atTop (𝓝 (varEnd ρ T r)) := by
  let G (x : ℝ) := cutoff ρ r x ^ 2 / (1+r^2)
  let w (x : ℝ) := integratorWeight ρ r x ^ 2
  have heq : varEnd ρ T r = G T - G 0 := by
    by_cases hr0 : r = 0 <;> simp [varEnd, G, cutoff, hr0, hT.ne']
  rw [heq]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let e := ε / (T+1)
  have ep : 0 < e := by unfold e; positivity
  have hw : Continuous w := (weightCont h hc hr).pow _
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (show ContinuousOn w (Icc 0 T) from hw.continuousOn)) e ep
  filter_upwards [(meshSmall T).eventually (gt_mem_nhds hd)] with n hn'
  let F (j : ℕ) := G (node T n j)
  have tel : (∑ j : Fin (2^n), (F (j.val+1) - F j.val)) = G T - G 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1) - F j), Finset.sum_range_sub]
    unfold F
    rw [lastNode, nodeZero]
  have hp := meshPos hT n
  rw [Real.dist_eq, ← tel, varGrid, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  apply lt_of_le_of_lt (b := ∑ _j : Fin (2^n), e * step T n)
  · refine Finset.sum_le_sum fun j _ => ?_
    have hm := nodeMem hT j.isLt.le
    have hu' := nodeMem hT (show j.val+1 ≤ 2^n from j.isLt)
    obtain ⟨c, hmem, hh⟩ := weightMVT h hc hn ha hr hm.1
      (monoNode hT n (Nat.lt_succ_self j.val))
    rw [span] at hh
    have hdist : dist (node T n j.val) c < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hmem.1)]
      exact ((sub_lt_sub_right hmem.2 _).trans_eq (span T n j.val)).trans hn'
    have hd' := hu _ hm c ⟨hm.1.trans hmem.1.le, hmem.2.le.trans hu'.2⟩ hdist
    rw [Real.dist_eq] at hd'
    change |w (node T n j.val) * step T n - (G _ - G _)| ≤ _
    change w c * step T n = G _ - G _ at hh
    rw [← hh, ← sub_mul, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hd'.le hp.le
  · rw [total]
    exact (mul_lt_mul_of_pos_left (lt_add_one T) ep).trans_eq (div_mul_cancel₀ _ (by positivity))

lemma cutoffEq {m : ℕ} (r : Fin m → ℝ) (T : ℝ) (hρ : ρ 0 = 1) (hr : ∀ i, 0 ≤ r i) :
    Measure.pi (fun i => gaussianReal 0 (varEnd ρ T (r i)).toNNReal) = cutoffLaw ρ r T ↔
      ∀ i, 0 < r i := by
  let v (i : Fin m) := (cutoff ρ (r i) T ^ 2 / (1 + r i ^ 2)).toNNReal
  have he : cutoffLaw ρ r T = Measure.pi (fun i => gaussianReal 0 (v i)) := by
    unfold cutoffLaw
    apply (measurePreserving_pi _ _ (f := fun i x => cutoff ρ (r i) T * x) _).map_eq
    intro i
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [v, div_eq_mul_inv, show 0 ≤ (1 + r i ^ 2)⁻¹ by positivity, mul_nonneg, sq_nonneg]
  rw [he]
  constructor
  · intro h i
    by_contra! hn
    have hi := (hr i).antisymm hn
    have hh := (measurePreserving_eval
      (fun j => gaussianReal 0 (varEnd ρ T (r j)).toNNReal) i).map_eq
    rw [h, (measurePreserving_eval (fun j => gaussianReal 0 (v j)) i).map_eq] at hh
    have hne := (gaussianReal_ext_iff.mp hh).2
    simp [v, varEnd, hi.symm, cutoff, hρ] at hne
  · intro hp
    simp only [varEnd, if_neg (hp _).ne', v]

omit [MeasurableSpace Ω] in
lemma component {m : ℕ} (B : Fin m → ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (i : Fin m) :
    delta (B i) T n = fun j => increment B T n (i,j) := by
  ext j x
  simp [delta, node, increment]

end DyadicCutoff

open DyadicCutoff in
theorem OMA.solution : type_of% @OMA.S_mo_479441.main := by
  intro Ω mΩ μ hμ m B ρ r T hT hr h hc h₀ hn ha hin
  have hm (n : ℕ) : Measurable (integralSum B ρ r T n) := by
    have hi := fun j => ((hin n).2 j).1
    unfold integralSum
    fun_prop
  have hx (i : Fin m) : ∃ Y : Ω → ℝ, TendstoInMeasure μ
      (fun n x => integralSum B ρ r T n x i) atTop Y := by
    have hi (n : ℕ) : iIndepFun (delta (B i) T n) μ := by
      rw [component]
      exact (hin n).1.precomp (g := fun j => (i,j)) (by intro a b he; simpa using he)
    have hm' (n : ℕ) : ∀ j, Measurable (delta (B i) T n j) := by
      rw [component]
      exact fun j => ((hin n).2 _).1
    have hl (n : ℕ) : ∀ j, μ.map (delta (B i) T n j) =
        gaussianReal 0 (step T n).toNNReal := by
      rw [component]
      exact fun j => ((hin n).2 _).2
    have hrun : (fun n x => integralSum B ρ r T n x i) =
        run (B i) (integratorWeight ρ (r i)) T := by
      funext n x
      simp only [run, component, node, integralSum]
    rw [hrun]
    exact scalarLimit hT (weightCont h hc (hr i)) hi hm' hl
  choose Y hy using hx
  have hlim : TendstoInMeasure μ (integralSum B ρ r T) atTop (fun x i => Y i x) := vectorLimit hy
  refine ⟨_, hlim.aemeasurable (fun n => (hm n).aemeasurable), hlim, ?_⟩
  have hlaw := lawLimit hm hlim
    (fun n i => (varGrid ρ T (r i) n).toNNReal) (fun i => (varEnd ρ T (r i)).toNNReal)
    (fun n => joint (step T n) (meshPos hT n).le (hin n).1 (fun j => ((hin n).2 j).1)
      (fun j => ((hin n).2 j).2)
      (fun i j => integratorWeight ρ (r i) (node T n j.val)))
    (fun i => (continuous_real_toNNReal.tendsto _).comp (varLimit hT (hr i) h hc hn ha))
  exact ⟨hlaw, hlaw ▸ cutoffEq r T h₀ hr⟩

