import OMAReductions.R_aist_ovals_problem_benguria_loss_R2

-- Credit: @longvvy

noncomputable section

open Real Set Function MeasureTheory Filter Topology intervalIntegral

namespace OvalDirect

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev P := 2 * π
private abbrev μ := volume.restrict (Ioc (0 : ℝ) P)
private def ev (q : V) (h : ℝ → V) (s : ℝ) := q + ∫ t in (0 : ℝ)..s, h t
private def en (h : ℝ → V) := ∫ s in (0 : ℝ)..P, ‖h s‖ ^ 2
private def sg (v : V) := ‖v‖⁻¹ • v
private def loop (f : ℝ → V) :=
  ∃ u : ℝ → V, AEStronglyMeasurable u μ ∧ (∀ᵐ s ∂μ, ‖u s‖ ≤ 1) ∧
    (∀ᵐ s ∂μ, f s ≠ 0 → u s = sg (f s)) ∧ ∫ s in (0 : ℝ)..P, u s = 0
private def adm (q : V) (h : ℝ → V) :=
  Periodic h P ∧ MemLp h 2 μ ∧ ∫ t in (0 : ℝ)..P, h t = 0 ∧
  en (ev q h) = 1 ∧ loop (ev q h)

private lemma pp : 0 < P := by unfold P; positivity

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma en_eq (h : ℝ → V) : en h = ∫ s, ‖h s‖ ^ 2 ∂μ :=
  integral_of_le pp.le

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma en_nonneg (h : ℝ → V) : 0 ≤ en h := by
  rw [en_eq]
  exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _

omit [FiniteDimensional ℝ V] in
private lemma en_smul (h : ℝ → V) (c : ℝ) :
    en (fun s => c • h s) = c ^ 2 * en h := by
  simp only [en_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    MeasureTheory.integral_const_mul]

omit [FiniteDimensional ℝ V] in
private lemma sg_smul (v : V) {c : ℝ} (hc : 0 < c) : sg (c • v) = sg v := by
  rw [sg, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  rfl

omit [FiniteDimensional ℝ V] in
private lemma per_deriv {g : ℝ → V} (pg : Periodic g P) (dg : Differentiable ℝ g) :
    Periodic (deriv g) P := by
  intro t
  have h : HasDerivAt (fun x => g (x + P)) (deriv g (t + P)) t := by
    simpa [Function.comp_def] using (dg (t + P)).hasDerivAt.scomp t
      ((hasDerivAt_id t).add_const P)
  rw [show (fun x => g (x + P)) = g from funext pg] at h
  exact h.deriv.symm

omit [FiniteDimensional ℝ V] in
private lemma norm_prod {T : ℝ → V} (dt : Differentiable ℝ T) (ut : ∀ s, ‖T s‖ = 1)
    {f : ℝ → ℝ} (df : Differentiable ℝ f) (s : ℝ) :
    ‖deriv (fun x => f x • T x) s‖ ^ 2 =
      deriv f s ^ 2 + ‖deriv T s‖ ^ 2 * f s ^ 2 := by
  have hi := (dt s).hasDerivAt.inner ℝ (dt s).hasDerivAt
  rw [show (fun t => inner ℝ (T t) (T t)) = fun _ => (1 : ℝ) by
    ext t; rw [real_inner_self_eq_norm_sq, ut, one_pow]] at hi
  have hz := hi.unique (hasDerivAt_const s (1 : ℝ))
  have he : inner ℝ (T s) (deriv T s) = 0 := by
    linarith [real_inner_comm (T s) (deriv T s)]
  have he' : inner ℝ (deriv T s) (T s) = 0 := by rw [real_inner_comm, he]
  change ‖deriv (f • T) s‖ ^ 2 = _
  rw [((df s).hasDerivAt.smul (dt s).hasDerivAt).deriv, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, he, he', real_inner_self_eq_norm_sq, ut]
  ring

omit [FiniteDimensional ℝ V] in
private lemma normalize {q : V} {h : ℝ → V} (ph : Periodic h P)
    (mh : MemLp h 2 μ) (zh : ∫ s in (0 : ℝ)..P, h s = 0)
    (hf : loop (ev q h)) (hp : 0 < en (ev q h)) :
    ∃ (a : V) (b : ℝ → V), adm a b ∧ en b = en h / en (ev q h) := by
  let c := (√(en (ev q h)))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c ^ 2 = (en (ev q h))⁻¹ := by unfold c; rw [inv_pow, sq_sqrt hp.le]
  let b := fun s => c • h s
  have he : ev (c • q) b = fun s => c • ev q h s := by
    ext1 s
    simp only [ev, b, intervalIntegral.integral_smul, smul_add]
  refine ⟨c • q, b, ⟨fun s => congrArg (c • ·) (ph s), mh.const_smul c, ?_, ?_, ?_⟩, ?_⟩
  · simp only [b, intervalIntegral.integral_smul, zh, smul_zero]
  · rw [he, en_smul, hc2, inv_mul_cancel₀ hp.ne']
  · rw [he]
    obtain ⟨u, mu, bu, gu, zu⟩ := hf
    refine ⟨u, mu, bu, ?_, zu⟩
    filter_upwards [gu] with s hs hn
    rw [sg_smul _ hc]
    exact hs fun h0 => hn (by rw [h0, smul_zero])
  · unfold b
    rw [en_smul, hc2, div_eq_inv_mul]

private lemma from_positive {T : ℝ → V} (ct : ContDiff ℝ 1 T)
    (pt : Periodic T P) (ut : ∀ s, ‖T s‖ = 1) (zt : ∫ s in (0 : ℝ)..P, T s = 0)
    {f : ℝ → ℝ} (cf : ContDiff ℝ 1 f) (pf : Periodic f P) (hf : ∀ s, 0 < f s)
    (hlt : ∫ s in (0 : ℝ)..P, deriv f s ^ 2 + ‖deriv T s‖ ^ 2 * f s ^ 2 <
      ∫ s in (0 : ℝ)..P, f s ^ 2) :
    ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1 := by
  let F := fun t => f t • T t
  have cF : ContDiff ℝ 1 F := cf.smul ct
  have dF := cF.differentiable one_ne_zero
  have pF : Periodic F P := fun t => by simp only [F, pf t, pt t]
  have cd := cF.continuous_deriv le_rfl
  have hd (s : ℝ) : (∫ t in (0 : ℝ)..s, deriv F t) = F s - F 0 :=
    integral_eq_sub_of_hasDerivAt (fun t _ => (dF t).hasDerivAt) (cd.intervalIntegrable _ _)
  have he : ev (F 0) (deriv F) = F := by ext1 s; rw [ev, hd]; abel
  have hl : en (deriv F) < en (ev (F 0) (deriv F)) := by
    rw [he]
    simp only [en, F, norm_prod (ct.differentiable one_ne_zero) ut (cf.differentiable one_ne_zero),
      norm_smul, ut, mul_one, Real.norm_eq_abs, sq_abs]
    exact hlt
  have hp := lt_of_le_of_lt (en_nonneg _) hl
  have hm : MemLp (deriv F) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm cd.aestronglyMeasurable).2
    exact (cd.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz : ∫ s in (0 : ℝ)..P, deriv F s = 0 := by
    rw [hd, show F P = F 0 by simpa using pF 0, sub_self]
  have hg : loop (ev (F 0) (deriv F)) := by
    rw [he]
    refine ⟨T, ct.continuous.aestronglyMeasurable, ae_of_all _ fun s => (ut s).le,
      ae_of_all _ fun s _ => ?_, zt⟩
    rw [show F s = f s • T s from rfl, sg_smul _ (hf s), sg, ut, inv_one, one_smul]
  obtain ⟨q, h, ha, hb⟩ := normalize (q := F 0) (per_deriv pF dF) hm hz hg hp
  exact ⟨q, h, ha, hb.trans_lt ((div_lt_one hp).mpr hl)⟩

/-- The strict gap pays for replacing the absolute value by a smooth positive weight. -/
private lemma initial {γ : ℝ → V} (cg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ)
    (pg : Periodic γ P) (ug : ∀ s, ‖deriv γ s‖ = 1) {φ : ℝ → ℝ}
    (cf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (pf : Periodic φ P)
    (hlt : ∫ s in (0 : ℝ)..P, deriv φ s ^ 2 + ‖deriv (deriv γ) s‖ ^ 2 * φ s ^ 2 <
      ∫ s in (0 : ℝ)..P, φ s ^ 2) :
    ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1 := by
  let T := deriv γ
  have ct : ContDiff ℝ 1 T := (contDiff_infty_iff_deriv.mp cg).2.of_le (by simp)
  have dg := cg.differentiable (by simp)
  have zt : ∫ s in (0 : ℝ)..P, T s = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => (dg s).hasDerivAt)
      (ct.continuous.intervalIntegrable _ _), show γ P = γ 0 by simpa using pg 0, sub_self]
  let k := fun s => ‖deriv T s‖ ^ 2
  let E := fun s => deriv φ s ^ 2 + k s * φ s ^ 2
  have ck : Continuous k := (ct.continuous_deriv le_rfl).norm.pow 2
  have cE : Continuous E :=
    ((cf.continuous_deriv (by simp)).pow 2).add (ck.mul (cf.continuous.pow 2))
  have small : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      (∫ s in (0 : ℝ)..P, E s) + e * (∫ s in (0 : ℝ)..P, k s) <
        ∫ s in (0 : ℝ)..P, φ s ^ 2 := by
    have hc : Continuous (fun e : ℝ => (∫ s in (0 : ℝ)..P, E s) +
        e * (∫ s in (0 : ℝ)..P, k s)) := by fun_prop
    apply (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds _)
    simpa only [zero_mul, add_zero] using hlt
  obtain ⟨e, hgap, he⟩ := (small.and self_mem_nhdsWithin).exists
  change 0 < e at he
  let f := fun t => √(φ t ^ 2 + e)
  have pos (t : ℝ) : 0 < φ t ^ 2 + e := by positivity
  have fs (t : ℝ) : f t ^ 2 = φ t ^ 2 + e := sq_sqrt (pos t).le
  have hf : ContDiff ℝ 1 f := ((cf.of_le (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by
    simp) |>.pow 2).add contDiff_const).sqrt fun t => (pos t).ne'
  have df (t : ℝ) : deriv f t ^ 2 ≤ deriv φ t ^ 2 := by
    have hd := ((((cf.differentiable (by simp) t).hasDerivAt.pow 2).add_const e).sqrt
      (pos t).ne').deriv
    change deriv f t = _ at hd
    rw [hd, Pi.pow_apply, div_pow, mul_pow (2 : ℝ) (√_), sq_sqrt (pos t).le,
      div_le_iff₀ (by positivity)]
    norm_num
    nlinarith [mul_nonneg he.le (sq_nonneg (deriv φ t))]
  refine from_positive ct (per_deriv pg dg) ug zt hf
    (fun s => by simp only [f, pf s]) (fun t => sqrt_pos.mpr (pos t)) ?_
  refine lt_of_le_of_lt (intervalIntegral.integral_mono_on pp.le
    ((((hf.continuous_deriv le_rfl).pow 2).add (ck.mul (hf.continuous.pow 2))).intervalIntegrable _ _)
    ((cE.add (continuous_const.mul ck : Continuous (fun s => e * k s))).intervalIntegrable _ _)
    (fun t _ => ?_)) ?_
  · change deriv f t ^ 2 + k t * f t ^ 2 ≤ E t + e * k t
    rw [fs]
    unfold E
    linarith [df t]
  · change (∫ s in (0 : ℝ)..P, E s + e * k s) < _
    have ce : Continuous (fun s => e * k s) := continuous_const.mul ck
    rw [intervalIntegral.integral_add (cE.intervalIntegrable _ _)
      (ce.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    exact hgap.trans_le (intervalIntegral.integral_mono_on pp.le
      ((cf.continuous.pow 2).intervalIntegrable _ _) ((hf.continuous.pow 2).intervalIntegrable _ _)
      fun t _ => by rw [fs]; linarith)

/-- Sequential weak compactness, via the Riesz identification and Banach-Alaoglu. -/
private lemma weak_ball {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (x : ℕ → H) (b : ∀ n, ‖x n‖ ≤ 1) :
    ∃ y : H, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ z : H, Tendsto (fun n => inner ℝ z (x (j n))) atTop (𝓝 (inner ℝ z y)) := by
  let D := InnerProductSpace.toDual ℝ H
  let a := fun n => StrongDual.toWeakDual (D (x n))
  have ha (n) : a n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) 1 := by
    change dist (D (x n)) 0 ≤ 1
    rw [dist_zero_right, D.norm_map]
    exact b n
  obtain ⟨w, _, j, hj, ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ H 0 1) ha
  obtain ⟨y, hy⟩ := D.surjective (WeakDual.toStrongDual w)
  refine ⟨y, j, hj, fun z => ?_⟩
  simp_rw [real_inner_comm _ z]
  change Tendsto (fun n => D (x (j n)) z) atTop (𝓝 (D y z))
  rw [hy]
  exact ((WeakDual.eval_continuous z).tendsto w).comp ht

private lemma lower_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {y : H} {c : ℝ}
    (wt : ∀ z : H, Tendsto (fun n => inner ℝ z (x n)) atTop (𝓝 (inner ℝ z y)))
    (he : Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 c)) : ‖y‖ ^ 2 ≤ c := by
  have h := le_of_tendsto_of_tendsto' (((wt y).const_mul 2).sub_const (‖y‖ ^ 2)) he
    (fun n => by nlinarith [real_inner_le_norm y (x n), sq_nonneg (‖x n‖ - ‖y‖)])
  rw [real_inner_self_eq_norm_sq] at h
  linarith

private lemma finite_tendsto {x : ℕ → V} {y : V}
    (wt : ∀ z : V, Tendsto (fun n => inner ℝ z (x n)) atTop (𝓝 (inner ℝ z y))) :
    Tendsto x atTop (𝓝 y) := by
  let B := stdOrthonormalBasis ℝ V
  have a : Tendsto (fun n => ∑ i, inner ℝ (B i) (x n) • B i) atTop
      (𝓝 (∑ i, inner ℝ (B i) y • B i)) :=
    tendsto_finsetSum _ fun i _ => (wt (B i)).smul tendsto_const_nhds
  simpa only [B.sum_repr'] using a

omit [FiniteDimensional ℝ V] in
private lemma L2_norm {h : ℝ → V} (mh : MemLp h 2 μ) :
    ‖mh.toLp h‖ ^ 2 = en h := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, en_eq]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [mh.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

private lemma L2_test {h : ℝ → V} (mh : MemLp h 2 μ) {t : ℝ} (ht : t ∈ Icc 0 P)
    (v : V) :
    inner ℝ (indicatorConstLp 2 (measurableSet_Ioc (a := 0) (b := t))
      (measure_ne_top μ _) v) (mh.toLp h) =
      inner ℝ v (∫ s in (0 : ℝ)..t, h s) := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, integral_of_le ht.1]
  have eq : μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2)
  rw [← eq, ← integral_inner ((mh.integrable (by norm_num)).integrableOn)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_of_ae mh.coeFn_toLp] with s hs
  rw [hs]

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma periodic_rep (x : Lp V 2 μ) :
    ∃ h : ℝ → V, Periodic h P ∧ ∃ mh : MemLp h 2 μ, mh.toLp h = x := by
  have : Fact (0 < P) := ⟨pp⟩
  let h : ℝ → V := fun t => AddCircle.liftIoc P 0 (⇑x) t
  have eq : h =ᵐ[μ] ⇑x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    exact AddCircle.liftIoc_zero_coe_apply ht
  have mh := (Lp.memLp x).ae_eq eq.symm
  refine ⟨h, fun t => ?_, mh, Lp.ext (mh.coeFn_toLp.trans eq)⟩
  simp only [h, AddCircle.coe_add_period]

private lemma extract {h : ℕ → ℝ → V} (mh : ∀ n, MemLp (h n) 2 μ)
    (bh : ∀ n, en (h n) < 1) {c : ℝ} (hc : Tendsto (fun n => en (h n)) atTop (𝓝 c)) :
    ∃ g : ℝ → V, Periodic g P ∧ MemLp g 2 μ ∧ en g ≤ c ∧
      ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ t ∈ Icc 0 P,
        Tendsto (fun n => ∫ s in (0 : ℝ)..t, h (j n) s) atTop (𝓝 (∫ s in (0 : ℝ)..t, g s)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp V 2 μ) := by infer_instance
  let x := fun n => (mh n).toLp (h n)
  have bx (n : ℕ) : ‖x n‖ ≤ 1 := by
    have hx : ‖x n‖ ^ 2 = en (h n) := L2_norm (mh n)
    nlinarith [bh n]
  obtain ⟨y, j, hj, wt⟩ := weak_ball x bx
  obtain ⟨g, pg, mg, rfl⟩ := periodic_rep y
  refine ⟨g, pg, mg, ?_, j, hj, fun t ht => finite_tendsto fun v => ?_⟩
  · rw [← L2_norm mg]
    apply lower_bound wt
    simpa only [comp_def, x, L2_norm] using hc.comp hj.tendsto_atTop
  · have htest := wt (indicatorConstLp 2 (measurableSet_Ioc (a := 0) (b := t))
      (measure_ne_top μ _) v)
    simpa only [x, L2_test mg ht, L2_test (mh _) ht] using htest

omit [FiniteDimensional ℝ V] in
private lemma sg_bound (v : V) : ‖sg v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [sg, h]
  · rw [sg, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private lemma sg_int {f : ℝ → V} (cf : Continuous f) :
    Integrable (fun t => sg (f t)) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) _ (ae_of_all _ fun t => sg_bound (f t))
  exact cf.norm.measurable.inv.aestronglyMeasurable.smul cf.aestronglyMeasurable

private lemma complete_loop {f : ℝ → V} (cf : Continuous f)
    (hb : ‖∫ t in {s | f s ≠ 0}, sg (f t) ∂μ‖ ≤ μ.real {s | f s ≠ 0}ᶜ) : loop f := by
  classical
  let A := {s | f s ≠ 0}
  have ma : MeasurableSet A := (isOpen_ne_fun cf continuous_const).measurableSet
  let v := ∫ t in A, sg (f t) ∂μ
  let r := μ.real Aᶜ
  let w := r⁻¹ • (-v)
  change ‖v‖ ≤ r at hb
  have hw : ‖w‖ ≤ 1 ∧ v + r • w = 0 := by
    rcases (norm_nonneg v).trans hb |>.eq_or_lt with hr | hr
    · have hv : v = 0 := norm_le_zero_iff.mp (hb.trans hr.ge)
      simp [w, hv]
    · rw [show w = r⁻¹ • (-v) from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_neg_cancel]
      exact ⟨by rw [← div_eq_inv_mul, div_le_one hr]; exact hb, rfl⟩
  let g := fun t => sg (f t)
  have ig : Integrable g μ := sg_int cf
  refine ⟨A.piecewise g (fun _ => w), ?_, ?_, ?_, ?_⟩
  · exact AEStronglyMeasurable.piecewise ma ig.aestronglyMeasurable.restrict aestronglyMeasurable_const
  · apply ae_of_all
    intro s
    by_cases h : s ∈ A
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact sg_bound _
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact hw.1
  · exact ae_of_all _ fun s hs => piecewise_eq_of_mem _ _ _ (show s ∈ A from hs)
  · rw [integral_of_le pp.le, integral_piecewise ma ig.integrableOn
      (integrable_const w), setIntegral_const]
    exact hw.2

/-- Only test the directions on the nonzero set of the limit. On its complement
    the mean can be supplied by a single vector in the closed unit ball. -/
private lemma loop_limit {f : ℝ → V} (cf : Continuous f) {F : ℕ → ℝ → V}
    (hf : ∀ n, loop (F n))
    (ht : ∀ t ∈ Icc 0 P, Tendsto (fun n => F n t) atTop (𝓝 (f t))) : loop f := by
  let A := {s | f s ≠ 0}
  have ma : MeasurableSet A := (isOpen_ne_fun cf continuous_const).measurableSet
  unfold loop at hf
  choose u hu bu gu zu using hf
  have iu (n) : Integrable (u n) μ :=
    (integrable_const (1 : ℝ)).mono' (hu n) (bu n)
  have hb (n) : ‖∫ t in A, u n t ∂μ‖ ≤ μ.real Aᶜ := by
    have hz : ∫ t, u n t ∂μ = 0 := (integral_of_le pp.le).symm.trans (zu n)
    have h := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ Aᶜ)
      (ae_restrict_of_ae (bu n))
    rwa [setIntegral_compl ma (iu n), hz, zero_sub, norm_neg, one_mul] at h
  apply complete_loop cf
  have hi : Tendsto (fun n => ∫ t in A, u n t ∂μ) atTop (𝓝 (∫ t in A, sg (f t) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hu n).restrict) (integrable_const _) (fun n => ae_restrict_of_ae (bu n)) ?_
    apply (ae_restrict_iff' ma).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P)),
      ae_all_iff.mpr gu] with t ht' hgu hn
    change f t ≠ 0 at hn
    have h := ht t (Ioc_subset_Icc_self ht')
    apply ((h.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul h).congr'
    filter_upwards [h.eventually (isOpen_ne.mem_nhds hn)] with n hne
    exact (hgu n hne).symm
  exact le_of_tendsto hi.norm (Eventually.of_forall hb)

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma int_sq {h : ℝ → V} (mh : MemLp h 2 μ) :
    Integrable (fun t => ‖h t‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm mh.aestronglyMeasurable).mp mh

omit [FiniteDimensional ℝ V] in
private lemma ev_cont {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ) (q : V) :
    Continuous (ev q h) := by
  have ih := (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr
    (mh.integrable (by norm_num))
  exact continuous_const.add (continuous_primitive (ph.intervalIntegrable₀ pp.ne' ih) 0)

private lemma mass : μ.real univ = P := by
  unfold μ
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, max_eq_left pp.le]

omit [FiniteDimensional ℝ V] in
private lemma displacement {h : ℝ → V} (mh : MemLp h 2 μ) (b : en h ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 P) : ‖∫ s in (0 : ℝ)..t, h s‖ ≤ 1 + P := by
  have ih : IntegrableOn h (Ioc (0 : ℝ) P) := mh.integrable (by norm_num)
  rw [integral_of_le ht.1]
  calc
    _ ≤ ∫ s in Ioc (0 : ℝ) t, ‖h s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖h s‖ ∂μ := setIntegral_mono_set ih.norm (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ h => Ioc_subset_Ioc le_rfl ht.2 h)
    _ ≤ ∫ s, ‖h s‖ ^ 2 + 1 ∂μ := by
      apply MeasureTheory.integral_mono ih.norm ((int_sq mh).add (integrable_const _))
      exact fun s => by change ‖h s‖ ≤ ‖h s‖ ^ 2 + 1; nlinarith [sq_nonneg (‖h s‖ - 1)]
    _ ≤ _ := by
      rw [MeasureTheory.integral_add (int_sq mh) (integrable_const _),
        ← en_eq, MeasureTheory.integral_const, mass, smul_eq_mul, mul_one]
      exact add_le_add_left b P

omit [FiniteDimensional ℝ V] in
private lemma q_bound {q : V} {h : ℝ → V} (a : adm q h) (b : en h ≤ 1) :
    ‖q‖ ≤ 2 + P := by
  have cf := ev_cont a.1 a.2.1 q
  have ig : Integrable (fun t => ‖ev q h t‖ ^ 2) μ :=
    (cf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  by_contra! hq
  have le : (∫ _ : ℝ, (1 : ℝ) ∂μ) ≤ ∫ s, ‖ev q h s‖ ^ 2 ∂μ := by
    apply MeasureTheory.integral_mono_ae (integrable_const _) ig
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    have d := displacement a.2.1 b (Ioc_subset_Icc_self ht)
    have hn := norm_sub_le (ev q h t) (∫ s in (0 : ℝ)..t, h s)
    rw [ev, add_sub_cancel_right] at hn
    change 1 ≤ ‖ev q h t‖ ^ 2
    unfold ev
    nlinarith
  rw [← en_eq, a.2.2.2.1, MeasureTheory.integral_const, mass, smul_eq_mul, mul_one] at le
  unfold P at le
  linarith [Real.pi_gt_three]

private lemma energy_pos {q : V} {h : ℝ → V} (a : adm q h) : 0 < en h := by
  by_contra! he
  have hz := le_antisymm he (en_nonneg _)
  rw [en_eq] at hz
  have zero : h =ᵐ[μ] 0 := by
    have hsq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (int_sq a.2.1)).mp hz
    filter_upwards [hsq] with t ht
    simpa using ht
  have heq : ev q h =ᵐ[μ] fun _ => q := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    have hzt : h =ᵐ[volume.restrict (Ioc 0 t)] 0 :=
      zero.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    rw [ev, integral_of_le ht.1.le, MeasureTheory.integral_eq_zero_of_ae hzt, add_zero]
  have hq : q ≠ 0 := by
    intro h0
    have hn := a.2.2.2.1
    rw [en_eq, MeasureTheory.integral_eq_zero_of_ae] at hn
    · exact zero_ne_one hn
    · filter_upwards [heq] with s hs
      rw [hs, h0]; simp
  obtain ⟨u, _, _, gu, zu⟩ := a.2.2.2.2
  have hu : u =ᵐ[μ] fun _ => sg q := by
    filter_upwards [gu, heq] with s hs he'
    rw [he'] at hs
    exact hs hq
  rw [integral_of_le pp.le, MeasureTheory.integral_congr_ae hu, MeasureTheory.integral_const,
    mass] at zu
  exact (smul_ne_zero pp.ne' (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hq)) hq)) zu

private lemma adm_limit {q : ℕ → V} {h : ℕ → ℝ → V} (a : ∀ n, adm (q n) (h n))
    (b : ∀ n, en (h n) < 1) {r : V} (tr : Tendsto q atTop (𝓝 r))
    {g : ℝ → V} (pg : Periodic g P) (mg : MemLp g 2 μ)
    (tg : ∀ t ∈ Icc 0 P,
        Tendsto (fun n => ∫ s in (0 : ℝ)..t, h n s) atTop (𝓝 (∫ s in (0 : ℝ)..t, g s))) :
    adm r g := by
  have tt (s) (hs : s ∈ Icc 0 P) :
      Tendsto (fun n => ev (q n) (h n) s) atTop (𝓝 (ev r g s)) := tr.add (tg s hs)
  refine ⟨pg, mg, ?_, ?_, loop_limit (ev_cont pg mg r) (fun n => (a n).2.2.2.2) tt⟩
  · apply tendsto_nhds_unique (tg P (right_mem_Icc.mpr pp.le))
    simp only [fun n => (a n).2.2.1, tendsto_const_nhds]
  · have hi : Tendsto (fun n => en (ev (q n) (h n))) atTop (𝓝 (en (ev r g))) := by
      simp only [en_eq]
      apply tendsto_integral_of_dominated_convergence (fun _ => (2 + P + (1 + P)) ^ 2)
        (fun n => ((ev_cont (a n).1 (a n).2.1 (q n)).norm.pow 2).aestronglyMeasurable)
        (integrable_const _)
      · intro n
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
          with s hs
        rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
          (add_le_add (q_bound (a n) (b n).le)
            (displacement (a n).2.1 (b n).le (Ioc_subset_Icc_self hs)))) 2
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
          with s hs
        exact (tt s (Ioc_subset_Icc_self hs)).norm.pow 2
    apply tendsto_nhds_unique hi
    simp only [fun n => (a n).2.2.2.1, tendsto_const_nhds]

private def minimal (q : V) (h : ℝ → V) :=
  adm q h ∧ 0 < en h ∧ en h < 1 ∧ ∀ (q' : V) (h' : ℝ → V), adm q' h' → en h ≤ en h'

private lemma direct_method (init : ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1) :
    ∃ (q : V) (h : ℝ → V), minimal q h := by
  let S := {x : ℝ | ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1 ∧ en h = x}
  obtain ⟨v, f, av, bv⟩ := init
  have sv : en f ∈ S := ⟨v, f, av, bv, rfl⟩
  have bs : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, h, _, _, rfl⟩
    exact en_nonneg _
  obtain ⟨x, _, tx, ax⟩ := exists_seq_tendsto_sInf (show S.Nonempty from ⟨_, sv⟩) bs
  change ∀ n, ∃ (q : V) (h : ℝ → V), adm q h ∧ en h < 1 ∧ en h = x n at ax
  choose q h a b hx using ax
  have ht : Tendsto (fun n => en (h n)) atTop (𝓝 (sInf S)) := by simpa only [hx] using tx
  obtain ⟨g, pg, mg, bg, i, _, tg⟩ := extract (fun n => (a n).2.1) b ht
  have bq (n) : q (i n) ∈ Metric.closedBall (0 : V) (2 + P) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact q_bound (a _) (b _).le
  obtain ⟨r, _, j, sj, tj⟩ := (isCompact_closedBall (0 : V) (2 + P)).tendsto_subseq bq
  have ar := adm_limit (fun n => a (i (j n))) (fun n => b (i (j n))) tj pg mg
    (fun t ht' => (tg t ht').comp sj.tendsto_atTop)
  have bl := (bg.trans (csInf_le bs sv)).trans_lt bv
  refine ⟨r, g, ar, energy_pos ar, bl, fun q' h' a' => ?_⟩
  by_cases b' : en h' < 1
  · exact bg.trans (csInf_le bs ⟨q', h', a', b', rfl⟩)
  · exact bl.le.trans (le_of_not_gt b')

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma full_int {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ) :
    ∀ a b, IntervalIntegrable h volume a b :=
  ph.intervalIntegrable₀ pp.ne' ((intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr
    (mh.integrable (by norm_num)))

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma full_sq {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ) :
    ∀ a b, IntervalIntegrable (fun t => ‖h t‖ ^ 2) volume a b :=
  (ph.comp (fun v => ‖v‖ ^ 2)).intervalIntegrable₀ pp.ne'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (int_sq mh))

private lemma ev_sq_ac {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ)
    (b : ℝ) : AbsolutelyContinuousOnInterval (fun t => ‖ev 0 h t‖ ^ 2) 0 b := by
  let B := stdOrthonormalBasis ℝ V
  have ac (v : V) : AbsolutelyContinuousOnInterval (fun t => inner ℝ v (ev 0 h t)) 0 b := by
    let L := innerSL ℝ v
    have eq : (fun t => inner ℝ v (ev 0 h t)) = fun t => ∫ s in (0 : ℝ)..t, L (h s) := by
      ext1 t
      rw [ev, zero_add, L.intervalIntegral_comp_comm (full_int ph mh _ _)]
      rfl
    rw [eq]
    have ih : IntervalIntegrable (fun s => L (h s)) volume 0 b :=
      ⟨L.integrable_comp (full_int ph mh 0 b).1, L.integrable_comp (full_int ph mh 0 b).2⟩
    exact ih.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have e (s : Finset (Fin (Module.finrank ℝ V))) :
      AbsolutelyContinuousOnInterval
        (fun t => ∑ i ∈ s, inner ℝ (ev 0 h t) (B i) * inner ℝ (B i) (ev 0 h t)) 0 b := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have a := ac (B i)
      have a' : AbsolutelyContinuousOnInterval (fun t => inner ℝ (ev 0 h t) (B i)) 0 b := by
        simpa only [real_inner_comm _ (B i)] using a
      exact (a'.mul a).add ih
  simpa only [B.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq] using e Finset.univ

/-- A nonsingular logarithmic derivative of a positive cosine on the whole short arc. -/
private lemma riccati {b k : ℝ} (hb : 0 ≤ b) (hs : b ≤ π) (hk : 0 < k) (hlt : k < 1) :
    ∃ R : ℝ → ℝ, AbsolutelyContinuousOnInterval R 0 b ∧
      ∀ t ∈ Icc 0 b, HasDerivAt R (-(k ^ 2) - R t ^ 2) t := by
  let g := fun t => k * (t - b / 2)
  have cg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have c (t) (ht : t ∈ Icc 0 b) : cos (g t) ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    have hkb : k * b < π := (mul_le_mul_of_nonneg_left hs hk.le).trans_lt
      (by nlinarith [Real.pi_pos])
    unfold g
    constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨fun t => -k * tan (g t), ?_, ?_⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hb]
    intro t ht
    exact (contDiffAt_const.mul ((Real.contDiffAt_tan.mpr (c t ht)).comp t
      cg.contDiffAt)).contDiffWithinAt
  · intro t ht
    have dg : HasDerivAt g k t := by
      simpa [g, comp_def] using (((hasDerivAt_id' t).sub_const (b / 2)).const_mul k)
    have h := ((Real.hasDerivAt_tan (c t ht)).comp t dg).const_mul (-k)
    convert h using 1 <;> try rfl
    change -(k ^ 2) - (-k * tan (g t)) ^ 2 = -k * (1 / cos (g t) ^ 2 * k)
    rw [Real.tan_eq_sin_div_cos]
    have hc := c t ht
    field_simp
    linear_combination -1 * (Real.sin_sq_add_cos_sq (g t))

private lemma short_arc {h : ℝ → V} (ph : Periodic h P) (mh : MemLp h 2 μ)
    {b k : ℝ} (hb : 0 ≤ b) (hs : b ≤ π) (hk : 0 < k) (hlt : k < 1)
    (hz : ev 0 h b = 0) :
    k ^ 2 * (∫ t in (0 : ℝ)..b, ‖ev 0 h t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..b, ‖h t‖ ^ 2 := by
  obtain ⟨R, ac, dr⟩ := riccati hb hs hk hlt
  let F := ev 0 h
  let G := fun t => R t * ‖F t‖ ^ 2
  have ag : AbsolutelyContinuousOnInterval G 0 b := ac.mul (ev_sq_ac ph mh b)
  have eq : (∫ t in (0 : ℝ)..b, deriv G t) = 0 := by
    rw [ag.integral_deriv_eq_sub]
    simp [G, F, hz, show ev (0 : V) h 0 = 0 by simp [ev]]
  have cf := ev_cont ph mh (0 : V)
  have ci : IntervalIntegrable (fun t => k ^ 2 * ‖F t‖ ^ 2) volume 0 b :=
    (continuous_const.mul (cf.norm.pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← zero_add (∫ t in (0 : ℝ)..b, k ^ 2 * ‖F t‖ ^ 2)]
  nth_rw 1 [← eq]
  rw [← intervalIntegral.integral_add ag.intervalIntegrable_deriv ci]
  apply intervalIntegral.integral_mono_ae_restrict hb (ag.intervalIntegrable_deriv.add ci)
    (full_sq ph mh _ _)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [(full_int ph mh 0 b).ae_hasDerivAt_integral] with t ht ht'
  have df : HasDerivAt F (h t) t := by
    exact (ht (by rwa [uIcc_of_le hb]) 0 left_mem_uIcc).const_add 0
  have dg : HasDerivAt G _ t := (dr t ht').mul df.norm_sq
  change deriv G t + k ^ 2 * ‖F t‖ ^ 2 ≤ ‖h t‖ ^ 2
  rw [dg.deriv]
  have n := sq_nonneg ‖h t - R t • F t‖
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at n
  nlinarith

/- Delete an initial arc bounded by zeros. Its closing directions remain available
    on the deleted arc because no direction is prescribed there any more. -/
omit [FiniteDimensional ℝ V] in
private lemma cut {h : ℝ → V} (a : adm 0 h) {b : ℝ} (hb : b ∈ Icc 0 P)
    (hz : ev 0 h b = 0) :
    ∃ g : ℝ → V, Periodic g P ∧ MemLp g 2 μ ∧ (∫ t in (0 : ℝ)..P, g t) = 0 ∧
      loop (ev 0 g) ∧ en g = (∫ t in b..P, ‖h t‖ ^ 2) ∧
      en (ev 0 g) = (∫ t in b..P, ‖ev 0 h t‖ ^ 2) := by
  let S := Ioc b P
  let w := S.indicator h
  have mw : MemLp w 2 μ := a.2.1.indicator measurableSet_Ioc
  obtain ⟨g, pg, mg, eq⟩ := periodic_rep (mw.toLp w)
  have gw : g =ᵐ[μ] w := by
    apply mg.coeFn_toLp.symm.trans
    rw [eq]
    exact mw.coeFn_toLp
  have eg (t) (ht : t ∈ Icc 0 P) : ev 0 g t = S.indicator (ev 0 h) t := by
    have et : g =ᵐ[volume.restrict (Ioc 0 t)] w :=
      gw.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    rw [ev, zero_add, integral_of_le ht.1, MeasureTheory.integral_congr_ae et]
    unfold w S
    rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_eq_right hb.1,
      min_eq_left ht.2]
    by_cases bt : b < t
    · rw [indicator_of_mem (show t ∈ Ioc b P from ⟨bt, ht.2⟩), ev, zero_add, ← integral_of_le bt.le]
      have hbz : (∫ s in (0 : ℝ)..b, h s) = 0 := by simpa [ev] using hz
      have z := integral_add_adjacent_intervals (full_int a.1 a.2.1 0 b) (full_int a.1 a.2.1 b t)
      rwa [hbz, zero_add] at z
    · rw [indicator_of_notMem (show t ∉ Ioc b P from fun ht => bt ht.1),
        Ioc_eq_empty_of_le (not_lt.mp bt), setIntegral_empty]
  have e : ev 0 g =ᵐ[μ] S.indicator (ev 0 h) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    exact eg t (Ioc_subset_Icc_self ht)
  have energy (u v : ℝ → V) (huv : u =ᵐ[μ] S.indicator v) :
      en u = ∫ t in b..P, ‖v t‖ ^ 2 := by
    rw [en_eq, integral_of_le hb.2, ← show μ.restrict S = volume.restrict (Ioc b P) from
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hb.1 le_rfl),
      ← MeasureTheory.integral_indicator (show MeasurableSet S from measurableSet_Ioc)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [huv] with t ht
    by_cases hs : t ∈ S <;> simp [ht, hs]
  refine ⟨g, pg, mg, ?_, ?_, energy _ _ gw, energy _ _ e⟩
  · have z := eg P (right_mem_Icc.mpr pp.le)
    by_cases hs : P ∈ S <;> simpa [hs, ev, a.2.2.1] using z
  · obtain ⟨u, mu, bu, gu, zu⟩ := a.2.2.2.2
    refine ⟨u, mu, bu, ?_, zu⟩
    filter_upwards [e, gu] with t ht hg hn
    by_cases hs : t ∈ S
    · rw [indicator_of_mem hs] at ht
      rw [ht] at hn ⊢
      exact hg hn
    · exact (hn (ht.trans (indicator_of_notMem hs _))).elim

private lemma no_short {h : ℝ → V} (m : minimal 0 h) {b : ℝ}
    (hb : 0 ≤ b) (hs : b ≤ π) (hz : ev 0 h b = 0) :
    ∀ t ∈ Icc 0 b, ev 0 h t = 0 := by
  intro t ht
  by_contra hn
  have bp : b ≤ P := by unfold P; linarith [Real.pi_pos]
  have b0 : 0 < b := hb.lt_of_ne fun he => hn (by rw [show t = b by linarith [ht.1, ht.2]]; exact hz)
  obtain ⟨a, hp, hl, hm⟩ := m
  obtain ⟨k, hk, hk'⟩ := exists_between (show √(en h) < 1 by
    rw [Real.sqrt_lt' one_pos]; simpa)
  have kp : 0 < k := (Real.sqrt_nonneg _).trans_lt hk
  have hk2 : en h < k ^ 2 := (Real.sqrt_lt' kp).mp hk
  have hi := short_arc a.1 a.2.1 hb hs kp hk' hz
  have cf : Continuous (fun t => ‖ev 0 h t‖ ^ 2) := (ev_cont a.1 a.2.1 (0 : V)).norm.pow 2
  have pa : 0 < ∫ t in (0 : ℝ)..b, ‖ev 0 h t‖ ^ 2 := by
    have hh := integral_lt_integral_of_continuousOn_of_le_of_exists_lt b0
      (continuousOn_const (c := (0 : ℝ))) cf.continuousOn (fun _ _ => sq_nonneg _)
      ⟨t, ht, sq_pos_of_pos (norm_pos_iff.mpr hn)⟩
    simpa using hh
  have strict := (mul_lt_mul_of_pos_right hk2 pa).trans_le hi
  obtain ⟨g, pg, mg, zg, lg, eg, ef⟩ := cut a ⟨hb, bp⟩ hz
  have sumh : (∫ t in (0 : ℝ)..b, ‖h t‖ ^ 2) + en g = en h := by
    rw [eg, integral_add_adjacent_intervals (full_sq a.1 a.2.1 _ _) (full_sq a.1 a.2.1 _ _)]
    rfl
  have sumf : (∫ t in (0 : ℝ)..b, ‖ev 0 h t‖ ^ 2) + en (ev 0 g) = 1 := by
    rw [ef, integral_add_adjacent_intervals (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _)]
    exact a.2.2.2.1
  have drop : en g < en h * en (ev 0 g) := by nlinarith
  have pos : 0 < en (ev 0 g) := pos_of_mul_pos_right ((en_nonneg g).trans_lt drop) hp.le
  obtain ⟨q', h', a', e'⟩ := normalize pg mg zg lg pos
  exact (hm q' h' a').not_gt (e'.trans_lt ((div_lt_iff₀ pos).mpr drop))

omit [FiniteDimensional ℝ V] in
private lemma shift_integral {f : ℝ → V} (pf : Periodic f P) (d : ℝ) :
    (∫ t in (0 : ℝ)..P, f (d + t)) = ∫ t in (0 : ℝ)..P, f t := by
  rw [integral_comp_add_left, add_zero, pf.intervalIntegral_add_eq d 0, zero_add]

omit [FiniteDimensional ℝ V] in
private lemma ev_per {h : ℝ → V} {q : V} (a : adm q h) : Periodic (ev q h) P := by
  intro s
  rw [ev, ev, a.1.intervalIntegral_add_eq_add 0 s (full_int a.1 a.2.1),
    zero_add, a.2.2.1, add_zero]

private lemma loop_criterion {f : ℝ → V} (cf : Continuous f) :
    loop f ↔ ‖∫ t in (0 : ℝ)..P, sg (f t)‖ ≤ μ.real {s | f s ≠ 0}ᶜ := by
  let A := {s | f s ≠ 0}
  have ma : MeasurableSet A := (isOpen_ne_fun cf continuous_const).measurableSet
  have eq : (∫ t in (0 : ℝ)..P, sg (f t)) = ∫ t in A, sg (f t) ∂μ := by
    rw [integral_of_le pp.le, ← integral_add_compl ma (sg_int cf)]
    have hz : (∫ t in Aᶜ, sg (f t) ∂μ) = 0 := by
      apply MeasureTheory.integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := μ) ma.compl] with s hs
      have h : f s = 0 := not_not.mp hs
      simp [h, sg]
    rw [hz, add_zero]
  rw [eq]
  refine ⟨?_, complete_loop cf⟩
  rintro ⟨u, hu, bu, gu, zu⟩
  have iu : Integrable u μ := (integrable_const (1 : ℝ)).mono' hu bu
  have z : ∫ t, u t ∂μ = 0 := (integral_of_le pp.le).symm.trans zu
  have hu' : u =ᵐ[μ.restrict A] fun t => sg (f t) := (ae_restrict_iff' ma).mpr gu
  have h := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ Aᶜ)
    (ae_restrict_of_ae bu)
  rwa [setIntegral_compl ma iu, z, zero_sub, norm_neg, one_mul,
    MeasureTheory.integral_congr_ae hu'] at h

private lemma shift_loop {f : ℝ → V} (pf : Periodic f P) (cf : Continuous f)
    (hf : loop f) (d : ℝ) : loop (fun t => f (d + t)) := by
  classical
  let A := {s | f s ≠ 0}ᶜ
  let B := {s | f (d + s) ≠ 0}ᶜ
  have cd : Continuous (fun t => f (d + t)) := cf.comp (continuous_const.add continuous_id)
  have ma : MeasurableSet A := (isOpen_ne_fun cf continuous_const).measurableSet.compl
  have mb : MeasurableSet B := (isOpen_ne_fun cd continuous_const).measurableSet.compl
  let one : ℝ → ℝ := fun _ => 1
  have p : Periodic (A.indicator one) P := by
    intro s
    simp only [A, indicator, mem_compl_iff, mem_ofPred_eq, pf s, one]
  have e : μ.real B = μ.real A := by
    have r := shift_integral p d
    have i : (fun t => A.indicator one (d + t)) = B.indicator one := by
      ext t
      simp [A, B, indicator, one]
    rw [i, integral_of_le pp.le, integral_of_le pp.le,
      MeasureTheory.integral_indicator mb, MeasureTheory.integral_indicator ma] at r
    simpa only [one, setIntegral_const, smul_eq_mul, mul_one] using r
  apply (loop_criterion cd).mpr
  have h := (loop_criterion cf).mp hf
  have eq := shift_integral (pf.comp sg) d
  simp only [comp_apply] at eq
  rw [eq, e]
  exact h

omit [FiniteDimensional ℝ V] in
private lemma ev_shift {h : ℝ → V} {q : V} (a : adm q h) (d : ℝ) :
    ev (ev q h d) (fun t => h (d + t)) = fun t => ev q h (d + t) := by
  ext1 t
  simp only [ev, integral_comp_add_left, add_zero, add_assoc,
    integral_add_adjacent_intervals (full_int a.1 a.2.1 _ _) (full_int a.1 a.2.1 _ _)]

private lemma shift_min {h : ℝ → V} {q : V} (m : minimal q h) (d : ℝ) :
    minimal (ev q h d) (fun t => h (d + t)) := by
  obtain ⟨a, hp, hl, hm⟩ := m
  have eq : en (fun t => h (d + t)) = en h := shift_integral (a.1.comp (fun v => ‖v‖ ^ 2)) d
  have e := ev_shift a d
  refine ⟨⟨?_, ?_, (shift_integral a.1 d).trans a.2.2.1, ?_, ?_⟩, eq.symm ▸ hp, eq.symm ▸ hl,
    fun q' h' a' => eq.trans_le (hm q' h' a')⟩
  · intro t
    simp only [← add_assoc, a.1 (d + t)]
  · have hi : IntervalIntegrable (fun t => h (d + t)) volume 0 P := by
      simpa using (full_int a.1 a.2.1 d (P + d)).comp_add_left d
    have hs : IntervalIntegrable (fun t => ‖h (d + t)‖ ^ 2) volume 0 P := by
      simpa using (full_sq a.1 a.2.1 d (P + d)).comp_add_left d
    exact (memLp_two_iff_integrable_sq_norm hi.1.aestronglyMeasurable).mpr hs.1
  · rw [e]
    exact (shift_integral ((ev_per a).comp (fun v => ‖v‖ ^ 2)) d).trans a.2.2.2.1
  · rw [e]
    exact shift_loop (ev_per a) (ev_cont a.1 a.2.1 q) a.2.2.2.2 d

private lemma between_zeros {h : ℝ → V} {q : V} (m : minimal q h)
    {a b t : ℝ} (ha : ev q h a = 0) (hb : ev q h b = 0)
    (ht : t ∈ Icc a b) (hs : b - a ≤ π) : ev q h t = 0 := by
  have ms := shift_min m a
  have e := ev_shift m.1 a
  rw [ha] at ms e
  have hz := no_short ms (sub_nonneg.mpr (ht.1.trans ht.2)) hs
    (by simp only [e, add_sub_cancel, hb]) (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  simpa only [e, add_sub_cancel] using hz

private lemma place_zero {h : ℝ → V} (m : minimal 0 h) :
    ∃ (g : ℝ → V) (L : ℝ), minimal 0 g ∧ π < L ∧ L ≤ P ∧
      (∀ t ∈ Ioo 0 L, ev 0 g t ≠ 0) ∧ ∀ t ∈ Icc L P, ev 0 g t = 0 := by
  let F := ev 0 h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 0
  have z0 : F 0 = 0 := by simp [F, ev]
  have zP : F P = 0 := by simp [F, ev, m.1.2.2.1]
  have cp : π ≤ P := by unfold P; linarith [Real.pi_pos]
  have zc : IsClosed {s | F s = 0} := isClosed_eq cf continuous_const
  obtain ⟨a, ⟨ha, za⟩, la⟩ := (isCompact_Icc.inter_right zc).exists_isGreatest
    (show (Icc 0 π ∩ {s | F s = 0}).Nonempty from ⟨0, left_mem_Icc.mpr pi_pos.le, z0⟩)
  obtain ⟨b, ⟨hb, zb⟩, lb⟩ := (isCompact_Icc.inter_right zc).exists_isLeast
    (show (Icc π P ∩ {s | F s = 0}).Nonempty from ⟨P, right_mem_Icc.mpr cp, zP⟩)
  change F a = 0 at za
  change F b = 0 at zb
  have first (t : ℝ) (ht : t ∈ Icc 0 a) : F t = 0 :=
    between_zeros m z0 za ht (by linarith [ha.2])
  have last (t : ℝ) (ht : t ∈ Icc b P) : F t = 0 :=
    between_zeros m zb zP ht (by unfold P; linarith [hb.1])
  have mid (t : ℝ) (ht : t ∈ Ioo a b) : F t ≠ 0 := by
    intro zt
    rcases le_total t π with h | h
    · exact ht.1.not_ge (la ⟨⟨ha.1.trans ht.1.le, h⟩, zt⟩)
    · exact ht.2.not_ge (lb ⟨⟨h, ht.2.le.trans hb.2⟩, zt⟩)
  have ab : π < b - a := by
    by_contra! hs
    have hf : ∀ t ∈ Icc 0 P, F t = 0 := by
      intro t ht
      rcases le_total t a with h | h
      · exact first _ ⟨ht.1, h⟩
      rcases le_total t b with h' | h'
      · exact between_zeros m za zb ⟨h, h'⟩ hs
      · exact last _ ⟨h', ht.2⟩
    have he : (∫ t in (0 : ℝ)..P, ‖F t‖ ^ 2) = 0 := by
      apply intervalIntegral.integral_zero_ae
      apply ae_of_all
      intro t ht
      rw [uIoc_of_le pp.le] at ht
      simp [hf t (Ioc_subset_Icc_self ht)]
    exact zero_ne_one (he.symm.trans m.1.2.2.2.1)
  have ms := shift_min m a
  have es := ev_shift m.1 a
  change ev 0 h a = 0 at za
  rw [za] at ms es
  refine ⟨_, b - a, ms, ab, by linarith [ha.1, hb.2], ?_, ?_⟩
  · intro t ht
    rw [es]
    exact mid _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    simp only [es]
    rcases le_total (a + t) P with ho | ho
    · exact last _ ⟨by linarith [ht.1], ho⟩
    · rw [← sub_add_cancel (a + t) P, ev_per m.1 _]
      exact first _ ⟨by linarith, by linarith [ht.2]⟩

private lemma dichotomy {h : ℝ → V} {q : V} (m : minimal q h) :
    ∃ (r : V) (g : ℝ → V) (L : ℝ), minimal r g ∧ π < L ∧ L ≤ P ∧
      (∀ t ∈ Ioo 0 L, ev r g t ≠ 0) ∧
      ((L = P ∧ (∀ s, ev r g s ≠ 0) ∧ ∫ t in (0 : ℝ)..P, sg (ev r g t) = 0) ∨
       (ev r g 0 = 0 ∧ ∀ t ∈ Icc L P, ev r g t = 0)) := by
  by_cases hn : ∀ s, ev q h s ≠ 0
  · refine ⟨q, h, P, m, by unfold P; linarith [pi_pos], le_rfl, fun t _ => hn t,
      Or.inl ⟨rfl, hn, ?_⟩⟩
    obtain ⟨u, _, _, gu, zu⟩ := m.1.2.2.2.2
    rw [integral_of_le pp.le] at zu ⊢
    refine (MeasureTheory.integral_congr_ae ?_).trans zu
    filter_upwards [gu] with t ht
    exact (ht (hn t)).symm
  · push Not at hn
    obtain ⟨d, hd⟩ := hn
    have ms := shift_min m d
    rw [hd] at ms
    obtain ⟨g, L, mg, hl, hp, nz, z⟩ := place_zero ms
    exact ⟨0, g, L, mg, hl, hp, nz, Or.inr ⟨by simp [ev], z⟩⟩

private lemma loop_arc {f : ℝ → V} (cf : Continuous f) {L : ℝ} (hl : 0 < L) (hp : L ≤ P)
    (nz : ∀ t ∈ Ioo 0 L, f t ≠ 0) (z : ∀ t ∈ Icc L P, f t = 0) :
    loop f ↔ ‖∫ s in (0 : ℝ)..L, sg (f s)‖ ≤ P - L := by
  rw [loop_criterion cf]
  have im : IntervalIntegrable (fun t => sg (f t)) volume 0 P :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (sg_int cf)
  have il : IntervalIntegrable (fun t => sg (f t)) volume 0 L :=
    im.mono_set (by rw [uIcc_of_le pp.le, uIcc_of_le hl.le]; exact Icc_subset_Icc le_rfl hp)
  have ir : IntervalIntegrable (fun t => sg (f t)) volume L P :=
    im.mono_set (by rw [uIcc_of_le pp.le, uIcc_of_le hp]; exact Icc_subset_Icc hl.le le_rfl)
  have ez : (∫ t in L..P, sg (f t)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hp] at ht
    simp [sg, z t (Ioc_subset_Icc_self ht)]
  have er : μ.real {s | f s ≠ 0}ᶜ = P - L := by
    have ma : MeasurableSet {s | f s ≠ 0}ᶜ := (isOpen_ne_fun cf continuous_const).measurableSet.compl
    have es : {s | f s ≠ 0}ᶜ ∩ Ioc 0 P = Icc L P := by
      ext t
      constructor
      · rintro ⟨ht, ht'⟩
        exact ⟨le_of_not_gt fun h => ht (nz t ⟨ht'.1, h⟩), ht'.2⟩
      · exact fun ht => ⟨fun h => h (z t ht), hl.trans_le ht.1, ht.2⟩
    unfold μ
    rw [measureReal_restrict_apply ma, es, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hp)]
  rw [← integral_add_adjacent_intervals il ir, ez, add_zero, er]

omit [FiniteDimensional ℝ V] in
private lemma mass_until {h : ℝ → V} (a : adm 0 h) {L : ℝ}
    (z : ∀ t ∈ Icc L P, ev 0 h t = 0) {b : ℝ} (hb : b ∈ Icc L P) :
    (∫ t in (0 : ℝ)..b, ‖ev 0 h t‖ ^ 2) = 1 := by
  have cf : Continuous (fun t => ‖ev 0 h t‖ ^ 2) := (ev_cont a.1 a.2.1 0).norm.pow 2
  have he : (∫ t in b..P, ‖ev 0 h t‖ ^ 2) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hb.2] at ht
    simp [z t ⟨hb.1.trans ht.1.le, ht.2⟩]
  have r := integral_add_adjacent_intervals (cf.intervalIntegrable (μ := volume) 0 b) (cf.intervalIntegrable b P)
  rw [he, add_zero] at r
  exact r.trans a.2.2.2.1

omit [FiniteDimensional ℝ V] in
private lemma stretch_rep {h : ℝ → V} (a : adm 0 h) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℝ → V, Periodic g P ∧ MemLp g 2 μ ∧
      en g = c * (∫ t in (0 : ℝ)..(P / c), ‖h t‖ ^ 2) ∧
      ∀ t ∈ Icc 0 P, ev 0 g t = c • ev 0 h (t / c) := by
  let w := fun t => h (t / c)
  have iw : IntervalIntegrable w volume 0 P := by
    simpa only [w, zero_mul, zero_div, div_inv_eq_mul, div_mul_cancel₀ _ hc.ne', ← div_eq_inv_mul]
      using (full_int a.1 a.2.1 0 (P / c)).comp_mul_left (c := c⁻¹)
  have sw : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume 0 P := by
    simpa only [w, zero_mul, zero_div, div_inv_eq_mul, div_mul_cancel₀ _ hc.ne', ← div_eq_inv_mul]
      using (full_sq a.1 a.2.1 0 (P / c)).comp_mul_left (c := c⁻¹)
  have mw : MemLp w 2 μ :=
    (memLp_two_iff_integrable_sq_norm iw.1.aestronglyMeasurable).mpr sw.1
  obtain ⟨g, pg, mg, eq⟩ := periodic_rep (mw.toLp w)
  have gw : g =ᵐ[μ] w := by
    apply mg.coeFn_toLp.symm.trans
    rw [eq]
    exact mw.coeFn_toLp
  refine ⟨g, pg, mg, ?_, fun t ht => ?_⟩
  · have e : en g = en w := by rw [← L2_norm mg, eq, L2_norm]
    rw [e, en]
    have aux := integral_comp_div (a := (0 : ℝ)) (b := P) (fun t => ‖h t‖ ^ 2) hc.ne'
    rw [zero_div, smul_eq_mul] at aux
    exact aux
  · have et : g =ᵐ[volume.restrict (Ioc 0 t)] w :=
      gw.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    rw [ev, ev, zero_add, zero_add, integral_of_le ht.1, MeasureTheory.integral_congr_ae et,
      ← integral_of_le ht.1]
    unfold w
    rw [integral_comp_div _ hc.ne', zero_div]

/-- Any unused length could be removed, and the remaining arc expanded to a full period. -/
private lemma saturated {h : ℝ → V} (m : minimal 0 h) {L : ℝ}
    (hl : 0 < L) (hp : L ≤ P) (nz : ∀ t ∈ Ioo 0 L, ev 0 h t ≠ 0)
    (z : ∀ t ∈ Icc L P, ev 0 h t = 0) :
    ‖∫ s in (0 : ℝ)..L, sg (ev 0 h s)‖ = P - L := by
  obtain ⟨a, pos, _, hm⟩ := m
  have le := (loop_arc (ev_cont a.1 a.2.1 0) hl hp nz z).mp a.2.2.2.2
  apply le.antisymm
  by_contra! hs
  let M := ‖∫ s in (0 : ℝ)..L, sg (ev 0 h s)‖
  have mn : 0 ≤ M := norm_nonneg _
  change M < P - L at hs
  let c := P / (L + M)
  have gt : 1 < c := (one_lt_div (by linarith)).mpr (by linarith)
  have hc : 0 < c := zero_lt_one.trans gt
  have eq : c * (L + M) = P := div_mul_cancel₀ _ (by linarith)
  have ht : c * L ≤ P := by nlinarith
  have hb : P / c ∈ Icc L P :=
    ⟨(le_div_iff₀' hc).mpr ht, (div_le_self pp.le gt.le)⟩
  obtain ⟨g, pg, mg, eg, e⟩ := stretch_rep a hc
  have zg : (∫ t in (0 : ℝ)..P, g t) = 0 := by
    simpa only [ev, zero_add] using (e P (right_mem_Icc.mpr pp.le)).trans
      (by rw [z _ hb, smul_zero])
  have cf := ev_cont pg mg (0 : V)
  have ng (t) (ht0 : t ∈ Ioo 0 (c * L)) : ev 0 g t ≠ 0 := by
    rw [e t ⟨ht0.1.le, ht0.2.le.trans ht⟩]
    exact smul_ne_zero hc.ne' (nz _ ⟨div_pos ht0.1 hc, (div_lt_iff₀' hc).mpr ht0.2⟩)
  have z' (t) (ht0 : t ∈ Icc (c * L) P) : ev 0 g t = 0 := by
    rw [e t ⟨(mul_pos hc hl).le.trans ht0.1, ht0.2⟩, z _ ⟨(le_div_iff₀' hc).mpr ht0.1,
      (div_le_div_of_nonneg_right ht0.2 hc.le).trans hb.2⟩, smul_zero]
  have lg : loop (ev 0 g) := by
    apply (loop_arc cf (mul_pos hc hl) ht ng z').mpr
    have i : (∫ s in (0 : ℝ)..(c * L), sg (ev 0 g s)) =
        ∫ s in (0 : ℝ)..(c * L), sg (ev 0 h (s / c)) := by
      apply intervalIntegral.integral_congr
      intro t ht'
      rw [uIcc_of_le (mul_pos hc hl).le] at ht'
      simp only [e t ⟨ht'.1, ht'.2.trans ht⟩, sg_smul _ hc]
    rw [i, integral_comp_div (fun t => sg (ev 0 h t)) hc.ne', zero_div,
      mul_div_cancel_left₀ _ hc.ne', norm_smul, Real.norm_of_nonneg hc.le]
    change c * M ≤ P - c * L
    linarith
  have massg : en (ev 0 g) = c ^ 2 * c := by
    have j : en (ev 0 g) = c ^ 2 * en (fun t => ev 0 h (t / c)) := by
      rw [← en_smul]
      apply intervalIntegral.integral_congr
      intro t ht'
      rw [uIcc_of_le pp.le] at ht'
      simp only [e t ht']
    rw [j, en, integral_comp_div (fun t => ‖ev 0 h t‖ ^ 2) hc.ne', zero_div,
      mass_until a z hb, smul_eq_mul, mul_one]
  obtain ⟨q', h', a', he⟩ := normalize pg mg zg lg (by rw [massg]; positivity)
  have hi : (∫ t in (0 : ℝ)..(P / c), ‖h t‖ ^ 2) ≤ en h :=
    intervalIntegral.integral_mono_interval le_rfl (hl.le.trans hb.1) hb.2
      (ae_of_all _ fun _ => sq_nonneg _) (full_sq a.1 a.2.1 _ _)
  apply (hm q' h' a').not_gt
  rw [he, massg, eg, div_lt_iff₀ (by positivity)]
  have hsq : 1 < c ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hi hc.le).trans_lt
    (by nlinarith [mul_lt_mul_of_pos_right hsq (mul_pos pos hc)])

private def arcData (F : ℝ → V) (L : ℝ) :=
  π < L ∧ L ≤ P ∧ (∀ t ∈ Ioo 0 L, F t ≠ 0) ∧
    ((L = P ∧ (∀ t, F t ≠ 0) ∧ ∫ t in (0 : ℝ)..P, sg (F t) = 0) ∨
     (F 0 = 0 ∧ (∀ s ∈ Icc L P, F s = 0) ∧ ‖∫ t in (0 : ℝ)..L, sg (F t)‖ = P - L))

private lemma extremal {q : V} {h : ℝ → V} (m : minimal q h) :
    ∃ (r : V) (g : ℝ → V) (L : ℝ), minimal r g ∧ arcData (ev r g) L := by
  obtain ⟨r, g, L, mg, hl, hp, nz, ha | ⟨h0, z⟩⟩ := dichotomy m
  · exact ⟨r, g, L, mg, hl, hp, nz, Or.inl ha⟩
  · have hr : r = 0 := by simpa [ev] using h0
    subst r
    exact ⟨0, g, L, mg, hl, hp, nz, Or.inr
      ⟨h0, z, saturated mg (pi_pos.trans hl) hp nz z⟩⟩

omit [FiniteDimensional ℝ V] in
private lemma sg_unit {v : V} (h : v ≠ 0) : ‖sg v‖ = 1 := by
  rw [sg, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private lemma arc_not_const {F : ℝ → V} {L : ℝ} (a : arcData F L)
    (v : V) (hv : ∀ t ∈ Ioo 0 L, sg (F t) = v) : False := by
  have pl := pi_pos.trans a.1
  have he : ‖∫ t in (0 : ℝ)..L, sg (F t)‖ = P - L := by
    rcases a.2.2.2 with ⟨rfl, _, h⟩ | ⟨_, _, h⟩
    · rw [h, norm_zero, sub_self]
    · exact h
  have hm : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have hu : ‖v‖ = 1 := (congrArg norm (hv (L / 2) hm)).symm.trans (sg_unit (a.2.2.1 _ hm))
  have eq : (∫ t in (0 : ℝ)..L, sg (F t)) = ∫ _ in (0 : ℝ)..L, v := by
    apply integral_congr_uIoo
    rw [uIoo_of_le pl.le]
    exact fun t ht => hv t ht
  rw [eq, intervalIntegral.integral_const, sub_zero, norm_smul, hu, mul_one,
    Real.norm_of_nonneg pl.le] at he
  unfold P at he
  linarith [a.1]

private def force (u v : V) := ‖v‖⁻¹ • (u - inner ℝ (sg v) u • sg v)

private lemma arc_nondegenerate {F : ℝ → V} {L : ℝ} (a : arcData F L)
    (cf : Continuous F) {u : V} (hu : u ≠ 0) :
    ∃ t ∈ Ioo 0 L, force u (F t) ≠ 0 := by
  by_contra! h
  let f := fun t => inner ℝ (sg (F t)) u
  have eq (t) (ht : t ∈ Ioo 0 L) : u = f t • sg (F t) :=
    sub_eq_zero.mp ((smul_eq_zero.mp (h t ht)).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mpr (a.2.2.1 _ ht))))
  have abs_f (t) (ht : t ∈ Ioo 0 L) : |f t| = ‖u‖ := by
    have hh := congrArg norm (eq t ht)
    rw [norm_smul, sg_unit (a.2.2.1 _ ht), mul_one, Real.norm_eq_abs] at hh
    exact hh.symm
  have ct : ContinuousOn f (Ioo 0 L) :=
    ((cf.norm.continuousOn.inv₀ fun t ht => norm_ne_zero_iff.mpr (a.2.2.1 t ht)).smul
      cf.continuousOn).inner continuousOn_const
  have nf (t) (ht : t ∈ Ioo 0 L) : f t ≠ 0 :=
    abs_pos.mp ((norm_pos_iff.mpr hu).trans_eq (abs_f t ht).symm)
  have pl := pi_pos.trans a.1
  have hm : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  apply arc_not_const a (sg (F (L / 2)))
  intro t ht
  have e : f t = f (L / 2) := by
    rcases (abs_eq_abs.mp ((abs_f t ht).trans (abs_f _ hm).symm)) with e | e
    · exact e
    exfalso
    rcases lt_or_gt_of_ne (nf t ht) with hneg | hpos
    · obtain ⟨s, hs, hz⟩ := isPreconnected_Ioo.intermediate_value ht hm ct
        (show (0 : ℝ) ∈ Icc (f t) (f (L / 2)) from ⟨hneg.le, by linarith⟩)
      exact nf s hs hz
    · obtain ⟨s, hs, hz⟩ := isPreconnected_Ioo.intermediate_value hm ht ct
        (show (0 : ℝ) ∈ Icc (f (L / 2)) (f t) from ⟨by linarith, hpos.le⟩)
      exact nf s hs hz
  apply smul_right_injective V (nf t ht)
  change f t • sg (F t) = f t • sg (F (L / 2))
  rw [← eq t ht, e, ← eq _ hm]

omit [FiniteDimensional ℝ V] in
private lemma harmonic {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hn : s.Nonempty) {F G : ℝ → V} {w : ℝ} (hw : 0 < w)
    (d : ∀ t ∈ s, HasDerivAt F (G t) t ∧ HasDerivAt G (-(w ^ 2) • F t) t) :
    ∃ A B : V, ∀ t ∈ s, F t = cos (w * t) • A + sin (w * t) • B := by
  let X := fun t => cos (w * t) • F t - sin (w * t) • (w⁻¹ • G t)
  let Y := fun t => sin (w * t) • F t + cos (w * t) • (w⁻¹ • G t)
  have dz (t) (ht : t ∈ s) : HasDerivAt X 0 t ∧ HasDerivAt Y 0 t := by
    obtain ⟨df, dg⟩ := d t ht
    have dw : HasDerivAt (fun t => w * t) w t := by
      simpa using (hasDerivAt_id' t).const_mul w
    have de : HasDerivAt (fun t => w⁻¹ • G t) (-w • F t) t := by
      have h := dg.const_smul w⁻¹
      rw [smul_smul, show w⁻¹ * -(w ^ 2) = -w by field_simp] at h
      exact h
    constructor
    · have h := (dw.cos.smul df).sub (dw.sin.smul de)
      convert h using 1 <;> try rfl
      simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
      module
    · have h := (dw.sin.smul df).add (dw.cos.smul de)
      convert h using 1 <;> try rfl
      simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
      module
  obtain ⟨r, hr⟩ := hn
  refine ⟨X r, Y r, fun t ht => ?_⟩
  have tx := hs.is_const_of_deriv_eq_zero hc
    (fun u hu => (dz u hu).1.differentiableAt.differentiableWithinAt)
    (fun _ hu => (dz _ hu).1.deriv) hr ht
  have ty := hs.is_const_of_deriv_eq_zero hc
    (fun u hu => (dz u hu).2.differentiableAt.differentiableWithinAt)
    (fun _ hu => (dz _ hu).2.deriv) hr ht
  rw [tx, ty]
  unfold X Y
  calc
    F t = (sin (w * t) ^ 2 + cos (w * t) ^ 2) • F t := by
      rw [Real.sin_sq_add_cos_sq, one_smul]
    _ = _ := by module

private lemma no_free {F G : ℝ → V} {L w : ℝ} (a : arcData F L) (cf : Continuous F)
    (pf : Periodic F P) (hw : 0 < w) (hlt : w < 1)
    (d : ∀ t, (t ∈ Ioo 0 L ∨ ∀ s, F s ≠ 0) → HasDerivAt F (G t) t ∧
      HasDerivAt G (-(w ^ 2) • F t) t) : False := by
  rcases a.2.2.2 with ⟨_, hn, _⟩ | ⟨hz, _, _⟩
  · obtain ⟨A, B, eq⟩ := harmonic isOpen_univ isPreconnected_univ univ_nonempty hw
      (fun t _ => d t (Or.inr hn))
    have e0 : F 0 = A := by simpa using eq 0 (mem_univ _)
    have ep : F P = A := by simpa using (pf 0).trans e0
    have em : F (-P) = A := by simpa [e0] using (pf (-P)).symm
    have h : (2 * cos (w * P) - 2) • A = 0 := by
      have h1 := eq P (mem_univ _)
      have h2 := eq (-P) (mem_univ _)
      rw [ep] at h1
      rw [em, mul_neg, cos_neg, sin_neg] at h2
      calc
        _ = (cos (w * P) • A + sin (w * P) • B) +
            (cos (w * P) • A + -sin (w * P) • B) - (A + A) := by module
        _ = 0 := by rw [← h1, ← h2, sub_self]
    have ht : 0 < w * P := mul_pos hw pp
    have hi : w * P < P := by nlinarith [pp]
    have hn' : A ≠ 0 := e0 ▸ hn 0
    have c1 : cos (w * P) = 1 := by linarith [(smul_eq_zero.mp h).resolve_right hn']
    exact ht.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by change -P < w * P; linarith [pp]) hi).mp c1)
  · have pl := pi_pos.trans a.1
    obtain ⟨A, B, eq⟩ := harmonic isOpen_Ioo isPreconnected_Ioo (nonempty_Ioo.mpr pl) hw
      (fun t ht => d t (Or.inl ht))
    have e : EqOn F (fun t => cos (w * t) • A + sin (w * t) • B) (Ioo 0 L) :=
      fun t ht => eq t ht
    have e' := e.closure cf (by fun_prop)
    rw [closure_Ioo pl.ne] at e'
    have hA : A = 0 := by simpa [hz] using (e' (left_mem_Icc.mpr pl.le)).symm
    have eB (t) (ht : t ∈ Ioo 0 L) : F t = sin (w * t) • B := by
      simpa [hA] using eq t ht
    have t0 : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
    have bn : B ≠ 0 := by
      intro h
      exact a.2.2.1 _ t0 (by rw [eB _ t0, h, smul_zero])
    obtain ⟨t, ht, hf⟩ := arc_nondegenerate a cf bn
    apply hf
    have ne : sin (w * t) ≠ 0 := by
      intro h
      exact a.2.2.1 _ ht (by rw [eB _ ht, h, zero_smul])
    rw [force, eB t ht]
    have eqB : inner ℝ (sg (sin (w * t) • B)) B • sg (sin (w * t) • B) = B := by
      rw [sg, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs]
      have nb := norm_ne_zero_iff.mpr bn
      have ab := abs_ne_zero.mpr ne
      rw [show (|sin (w * t)| * ‖B‖)⁻¹ * (sin (w * t) * ‖B‖ ^ 2) *
          (|sin (w * t)| * ‖B‖)⁻¹ * sin (w * t) = 1 by
            field_simp
            nlinarith [sq_abs (sin (w * t))], one_smul]
    rw [eqB, sub_self, smul_zero]

/-- Integrated Euler equation for a triangular test function supported on [a,b]. -/
private def tentEq (F H : ℝ → V) (a x b : ℝ) :=
  (b - x) • (F x - F a) - (x - a) • (F b - F x) =
    -((b - x) • (∫ t in a..x, (t - a) • H t) + (x - a) • (∫ t in x..b, (b - t) • H t))

/- Differentiating the Green kernel recovers both classical derivatives.
    This step does not assume an a priori derivative of F. -/
private lemma green {F H : ℝ → V} {a b : ℝ} (ch : ContinuousOn H (Icc a b))
    (e : ∀ x ∈ Ioo a b, tentEq F H a x b) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt F (deriv F x) x ∧ HasDerivAt (deriv F) (H x) x := by
  let A := fun t => (t - a) • H t
  let B := fun t => (b - t) • H t
  let X := fun t => ∫ u in a..t, A u
  let Y := fun t => ∫ u in t..b, B u
  let D := fun t => (b - a)⁻¹ • (F b - F a + X t - Y t)
  let K := fun t => (b - a)⁻¹ •
    ((b - t) • F a + (t - a) • F b - ((b - t) • X t + (t - a) • Y t))
  have ca : ContinuousOn A (Icc a b) := (continuousOn_id.sub continuousOn_const).smul ch
  have cb : ContinuousOn B (Icc a b) := (continuousOn_const.sub continuousOn_id).smul ch
  have ab : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
  have dx (t) (ht : t ∈ Ioo a b) : HasDerivAt X (A t) t :=
    integral_hasDerivAt_right ((ca.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((ca.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
      (ca.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have dy (t) (ht : t ∈ Ioo a b) : HasDerivAt Y (-B t) t :=
    integral_hasDerivAt_left ((cb.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2.le)
      ((cb.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
      (cb.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have ef (t) (ht : t ∈ Ioo a b) : F t = K t := by
    have et : (b - t) • (F t - F a) - (t - a) • (F b - F t) =
        -((b - t) • X t + (t - a) • Y t) := e t ht
    apply smul_right_injective V ab.ne'
    change (b - a) • F t = (b - a) • K t
    rw [show (b - a) • K t =
        (b - t) • F a + (t - a) • F b - ((b - t) • X t + (t - a) • Y t) from
      smul_inv_smul₀ ab.ne' _, sub_eq_add_neg _ ((b - t) • X t + (t - a) • Y t), ← et]
    module
  have df (t) (ht : t ∈ Ioo a b) : HasDerivAt F (D t) t := by
    have l := (hasDerivAt_id' t).const_sub b
    have r := (hasDerivAt_id' t).sub_const a
    have dk := (((l.smul_const (F a)).add (r.smul_const (F b))).sub
      ((l.smul (dx t ht)).add (r.smul (dy t ht)))).const_smul (b - a)⁻¹
    have K' : HasDerivAt K (D t) t := by
      convert dk using 1 <;> try rfl
      unfold D A B
      module
    exact K'.congr_of_eventuallyEq (isOpen_Ioo.eventually_mem ht |>.mono fun _ h => ef _ h)
  refine ⟨(df x hx).differentiableAt.hasDerivAt, ?_⟩
  have dd : HasDerivAt D (H x) x := by
    have h := (((dx x hx).const_add (F b - F a)).sub (dy x hx)).const_smul (b - a)⁻¹
    convert h using 1 <;> try rfl
    change H x = (b - a)⁻¹ • ((x - a) • H x - -((b - x) • H x))
    rw [sub_neg_eq_add, ← add_smul, show x - a + (b - x) = b - a by ring,
      inv_smul_smul₀ ab.ne']
  exact dd.congr_of_eventuallyEq (isOpen_Ioo.eventually_mem hx |>.mono fun _ h => (df _ h).deriv)

private def rhs (c : ℝ) (u : V) (F : ℝ → V) (s : ℝ) :=
  -(c • F s) - force u (F s)


section Variation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private lemma tube {n : Set (E × ℝ)} (hn : IsOpen n)
    (hc : ∀ t ∈ Icc 0 P, ((0 : E), t) ∈ n) :
    ∃ r > (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : E) r, ∀ t ∈ Icc 0 P, (z, t) ∈ n := by
  obtain ⟨u, v, ou, _, zu, tv, sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : E))) (isCompact_Icc (a := 0) (b := P)) hn
      (by rintro ⟨z,t⟩ ⟨hz, ht⟩; change z = 0 at hz; subst z; exact hc t ht)
  obtain ⟨r, hr, hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ou.mem_nhds (zu (mem_singleton _)))
  exact ⟨r, hr, fun _ h _ h' => sub ⟨hu h, tv h'⟩⟩

private lemma strict_integral {f : E → ℝ → V} {d : E → ℝ → E →L[ℝ] V}
    (hi : ∀ z, Integrable (f z) μ) {r : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ Metric.closedBall 0 r, ∀ t ∈ Icc 0 P,
      HasFDerivAt (fun x => f x t) (d z t) z ∧
        ContinuousAt (fun p : E × ℝ => d p.1 p.2) (z, t)) :
    HasStrictFDerivAt (fun z => ∫ t in (0 : ℝ)..P, f z t)
      (∫ t in (0 : ℝ)..P, d 0 t) 0 := by
  let K := Metric.closedBall (0 : E) r
  have hK : K ∈ 𝓝 (0 : E) := Metric.closedBall_mem_nhds _ hr
  have h0 : (0 : E) ∈ K := mem_of_mem_nhds hK
  have cd : ContinuousOn (fun p : E × ℝ => d p.1 p.2) (K ×ˢ Icc 0 P) :=
    fun p hp => (hd p.1 hp.1 p.2 hp.2).2.continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) r).prod isCompact_Icc).exists_bound_of_continuousOn cd
  have md (z : E) (hz : z ∈ K) : AEStronglyMeasurable (d z) (volume.restrict (uIoc 0 P)) := by
    rw [uIoc_of_le pp.le]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    intro t ht
    exact ((hd z hz t (Ioc_subset_Icc_self ht)).2.comp
      (show ContinuousAt (fun u => (z, u)) t from (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have inc {t : ℝ} (ht : t ∈ uIoc 0 P) : t ∈ Icc 0 P := by
    rw [uIoc_of_le pp.le] at ht
    exact Ioc_subset_Icc_self ht
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (f' := fun z => ∫ t in (0 : ℝ)..P, d z t) ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with z hz
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => C) (s := K) (mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
      Metric.ball_subset_closedBall) ?_ ?_ (md z (Metric.ball_subset_closedBall hz)) ?_
      intervalIntegrable_const ?_
    · rw [uIoc_of_le pp.le]
      exact Eventually.of_forall fun x => (hi x).aestronglyMeasurable
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (hi z)
    · exact ae_of_all _ fun t ht x hx => hC (x,t) ⟨hx, inc ht⟩
    · exact ae_of_all _ fun t ht x hx => (hd x hx t (inc ht)).1
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C) (eventually_of_mem hK md) ?_ intervalIntegrable_const ?_
    · exact eventually_of_mem hK fun z hz => ae_of_all _ fun t ht => hC (z,t) ⟨hz, inc ht⟩
    · apply ae_of_all
      intro t ht
      have h : Tendsto (fun z : E => (z,t)) (𝓝 0) (𝓝 (0,t)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      exact (hd 0 h0 t (inc ht)).2.tendsto.comp h

omit [FiniteDimensional ℝ V] in
private lemma sg_smooth {v : V} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 sg v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

omit [FiniteDimensional ℝ V] in
private lemma sg_d {v : V} (hv : v ≠ 0) (u : V) :
    fderiv ℝ sg v u = force u v := by
  let p := fun t : ℝ => v + t • u
  have h0 : p 0 = v := by simp [p]
  have hp : HasDerivAt p u 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add v
  have hs : HasDerivAt (fun t => sg (p t)) (fderiv ℝ sg v u) 0 := by
    have hd := ((sg_smooth (show p 0 ≠ 0 by rwa [h0])).differentiableAt one_ne_zero).hasFDerivAt
    simpa only [comp_def, h0] using hd.comp_hasDerivAt 0 hp
  have nv := norm_ne_zero_iff.mpr hv
  have hn : HasDerivAt (fun t => ‖p t‖) (inner ℝ v u / ‖v‖) 0 := by
    have h := hp.norm_sq.sqrt (by rw [h0]; positivity)
    simp only [Real.sqrt_sq (norm_nonneg _), h0] at h
    convert h using 1
    field_simp
  have he := hs.unique ((hn.inv (by simpa only [h0] using nv)).smul hp)
  rw [he, Pi.inv_apply, h0, force, sg, real_inner_smul_left, smul_sub, smul_smul, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

private def delta (F : ℝ → V) (A : ℝ → E →L[ℝ] V) (z : E) (t : ℝ) :=
  (fderiv ℝ sg (F t + A t z)).comp (A t)

private lemma variation_sg {F : ℝ → V} {A : ℝ → E →L[ℝ] V}
    (cf : Continuous F) (ca : Continuous A) (supp : ∀ t ∈ Icc 0 P, F t = 0 → A =ᶠ[𝓝 t] 0) :
    HasStrictFDerivAt (fun z => ∫ t in (0 : ℝ)..P, sg (F t + A t z))
      (∫ t in (0 : ℝ)..P, delta F A 0 t) 0 := by
  let T := fun p : E × ℝ => F p.2 + A p.2 p.1
  have ct : Continuous T := (cf.comp continuous_snd).add
    ((ca.comp continuous_snd).clm_apply continuous_fst)
  let U := {p : E × ℝ | T p ≠ 0} ∪ (Prod.snd ⁻¹' interior {t | A t = 0})
  have ho : IsOpen U := (isOpen_ne_fun ct continuous_const).union
    (isOpen_interior.preimage continuous_snd)
  have h0 (t) (ht : t ∈ Icc 0 P) : ((0 : E), t) ∈ U := by
    by_cases h : F t = 0
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (supp t ht h))
    · exact Or.inl (show T (0,t) ≠ 0 by simpa [T])
  obtain ⟨r, hr, hu⟩ := tube ho h0
  refine strict_integral (d := delta F A)
    (fun z => sg_int (cf.add (ca.clm_apply continuous_const))) hr ?_
  intro z hz t ht
  rcases hu z hz t ht with h | h
  · have hs := sg_smooth (show F t + A t z ≠ 0 from h)
    let g : E → V := fun x => F t + A t x
    have hg : HasFDerivAt g (A t) z := (A t).hasFDerivAt.const_add (F t)
    have hs' : HasFDerivAt sg (fderiv ℝ sg (g z)) (g z) :=
      (hs.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hs'.comp z hg
    refine ⟨hcomp, ?_⟩
    change ContDiffAt ℝ 1 sg (T (z,t)) at hs
    exact ((hs.continuousAt_fderiv one_ne_zero).comp ct.continuousAt).clm_comp
      (ca.comp continuous_snd).continuousAt
  · have ha : ∀ᶠ x in 𝓝 t, A x = 0 := mem_interior_iff_mem_nhds.mp h
    constructor
    · simp only [delta, ha.self_of_nhds, zero_apply, add_zero,
        ContinuousLinearMap.comp_zero]
      exact hasFDerivAt_const _ _
    · apply (continuousAt_const (y := (0 : E →L[ℝ] V))).congr
      filter_upwards [continuous_snd.continuousAt.eventually ha] with p hp
      simp [delta, hp]
end Variation

section FirstVariation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ V] in
private lemma strict_energy {h : ℝ → V} (mh : MemLp h 2 μ) {B : ℝ → E →L[ℝ] V}
    (mb : ∀ z : E, MemLp (fun t => B t z) 2 μ) :
    ∃ J : E →L[ℝ] ℝ, HasStrictFDerivAt (fun z => en (fun t => h t + B t z)) J 0 ∧
      ∀ z, J z = 2 * ∫ t in (0 : ℝ)..P, inner ℝ (h t) (B t z) := by
  let M : E →ₗ[ℝ] Lp V 2 μ := {
    toFun := fun z => (mb z).toLp _
    map_add' := by
      intro z w
      apply Lp.ext
      filter_upwards [(mb (z + w)).coeFn_toLp,
        Lp.coeFn_add ((mb z).toLp _) ((mb w).toLp _),
        (mb z).coeFn_toLp, (mb w).coeFn_toLp] with t h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4, map_add]
    map_smul' := by
      intro c z
      apply Lp.ext
      filter_upwards [(mb (c • z)).coeFn_toLp, Lp.coeFn_smul c ((mb z).toLp _),
        (mb z).coeFn_toLp] with t h1 h2 h3
      rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul] }
  let T := M.toContinuousLinearMap
  let H := mh.toLp h
  have eq : (fun z => en (fun t => h t + B t z)) = fun z => ‖H + T z‖ ^ 2 := by
    ext1 z
    have m : MemLp (fun t => h t + B t z) 2 μ := mh.add (mb z)
    rw [← L2_norm m]
    have hh : m.toLp _ = H + T z := by
      apply Lp.ext
      filter_upwards [m.coeFn_toLp, Lp.coeFn_add H (T z), mh.coeFn_toLp, (mb z).coeFn_toLp]
        with t ht ht' hu hv
      rw [ht, ht', Pi.add_apply]
      exact (congrArg₂ (· + ·) hu hv).symm
    rw [hh]
  rw [eq]
  have hd := ((T.hasFDerivAt (x := 0)).const_add H).norm_sq
  have cd : ContDiffAt ℝ 1 (fun z => ‖H + T z‖ ^ 2) 0 :=
    (contDiffAt_const.add T.contDiff.contDiffAt).norm_sq ℝ
  have sd := cd.hasStrictFDerivAt one_ne_zero
  rw [hd.fderiv] at sd
  refine ⟨_, sd, fun z => ?_⟩
  simp only [map_zero, add_zero, two_smul, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← two_mul]
  rw [L2.inner_def, integral_of_le pp.le]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [mh.coeFn_toLp, (mb z).coeFn_toLp] with t hu hv
  exact congrArg₂ (inner ℝ) hu hv

private def allowed (F X Y : ℝ → V) :=
  Continuous X ∧ MemLp Y 2 μ ∧
    (∀ t ∈ Icc 0 P, X t = ev (X 0) Y t) ∧ X P = X 0 ∧
    ∀ t ∈ Icc 0 P, F t = 0 → X =ᶠ[𝓝 t] 0

private def meanDir (F : ℝ → V) := ∫ t in (0 : ℝ)..P, sg (F t)

private lemma min_test {q : V} {h X Y : ℝ → V} (m : minimal q h)
    (a : allowed (ev q h) X Y) (hm : ‖meanDir (ev q h + X)‖ ≤ ‖meanDir (ev q h)‖) :
    en h * en (ev q h + X) ≤ en (h + Y) := by
  have mh := m.1.2.1.add a.2.1
  obtain ⟨g, pg, mg, eq⟩ := periodic_rep (mh.toLp (h + Y))
  have ge : g =ᵐ[μ] h + Y := by
    apply mg.coeFn_toLp.symm.trans
    rw [eq]
    exact mh.coeFn_toLp
  let r := q + X 0
  have ef (t : ℝ) (ht : t ∈ Icc 0 P) : ev r g t = (ev q h + X) t := by
    have et : g =ᵐ[volume.restrict (Ioc 0 t)] h + Y :=
      ge.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    have iy : IntegrableOn Y (Ioc 0 P) := a.2.1.integrable (by norm_num)
    have it : IntervalIntegrable Y volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (iy.mono_set (Ioc_subset_Ioc le_rfl ht.2))
    rw [ev, integral_of_le ht.1, MeasureTheory.integral_congr_ae et, ← integral_of_le ht.1,
      Pi.add_apply, a.2.2.1 t ht, ev, ev]
    simp only [Pi.add_apply, intervalIntegral.integral_add (full_int m.1.1 m.1.2.1 _ _) it, r]
    abel
  have ze : (∫ t in (0 : ℝ)..P, g t) = 0 := by
    have z := ef P (right_mem_Icc.mpr pp.le)
    rw [ev, Pi.add_apply, a.2.2.2.1, ev, m.1.2.2.1, add_zero] at z
    exact add_left_cancel (show r + (∫ t in (0 : ℝ)..P, g t) = r + 0 by rw [add_zero]; exact z)
  have lg : loop (ev r g) := by
    have cf := ev_cont m.1.1 m.1.2.1 q
    have cg := ev_cont pg mg r
    apply (loop_criterion cg).mpr
    have ll := (loop_criterion cf).mp m.1.2.2.2.2
    have me : (∫ t in (0 : ℝ)..P, sg (ev r g t)) = meanDir (ev q h + X) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le pp.le]
      exact fun t ht => congrArg sg (ef t ht)
    rw [me]
    refine (hm.trans ll).trans ?_
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    have h' := Ioc_subset_Icc_self ht
    intro hz k
    have z : ev q h t = 0 := not_not.mp hz
    exact k (by rw [ef t h', Pi.add_apply, z, (a.2.2.2.2 t h' z).self_of_nhds]; simp)
  have ee : en g = en (h + Y) := by rw [← L2_norm mg, eq, L2_norm]
  have em : en (ev r g) = en (ev q h + X) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pp.le]
    intro t ht
    simp only [ef t ht]
  rw [← ee, ← em]
  rcases (en_nonneg (ev r g)).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact en_nonneg _
  obtain ⟨v, k, ak, ek⟩ := normalize pg mg ze lg hp
  exact (le_div_iff₀ hp).mp ((m.2.2.2 v k ak).trans_eq ek)

private lemma common_normal {ι : Type} (D : ι → V) (J : ι → ℝ)
    (h : ∀ s : Finset ι, ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧
      ∀ i ∈ s, inner ℝ u (D i) + c * J i = 0) :
    ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧ ∀ i, inner ℝ u (D i) + c * J i = 0 := by
  let T := fun i => {p : V × ℝ | inner ℝ p.1 (D i) + p.2 * J i = 0}
  have ht (i : ι) : IsClosed (T i) :=
    isClosed_eq ((continuous_fst.inner continuous_const).add
      (continuous_snd.mul continuous_const)) continuous_const
  have hh (s : Finset ι) :
      (Metric.sphere (0 : V × ℝ) 1 ∩ ⋂ i ∈ s, T i).Nonempty := by
    obtain ⟨u, c, hn, e⟩ := h s
    let r := ‖(u,c)‖⁻¹
    refine ⟨r • (u,c), ?_, mem_iInter₂.mpr fun i hi => ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, show ‖r‖ = r by
        exact Real.norm_of_nonneg (by unfold r; positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
    · change inner ℝ (r • u) (D i) + r * c * J i = 0
      rw [real_inner_smul_left]
      linear_combination r * e i hi
  obtain ⟨⟨u, c⟩, hnorm, he⟩ := (isCompact_sphere (0 : V × ℝ) 1).inter_iInter_nonempty T ht hh
  refine ⟨u, c, ?_, fun i => mem_iInter.mp he i⟩
  intro h0
  rw [h0] at hnorm
  simp at hnorm

private def rate (F X : ℝ → V) := ∫ t in (0 : ℝ)..P, fderiv ℝ sg (F t) (X t)

private def cost (F h X Y : ℝ → V) :=
  (∫ t in (0 : ℝ)..P, inner ℝ (h t) (Y t)) -
    en h * ∫ t in (0 : ℝ)..P, inner ℝ (F t) (X t)

private lemma families {q : V} {h : ℝ → V} (m : minimal q h)
    {A B : ℝ → E →L[ℝ] V} (ca : Continuous A)
    (hs : ∀ t ∈ Icc 0 P, ev q h t = 0 → A =ᶠ[𝓝 t] 0)
    (ha : ∀ z, allowed (ev q h) (fun t => A t z) (fun t => B t z)) :
    ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧ ∀ z, inner ℝ u (rate (ev q h) (fun t => A t z)) +
      c * cost (ev q h) h (fun t => A t z) (fun t => B t z) = 0 := by
  let F := ev q h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 q
  have cm (g : ℝ → V) (cg : Continuous g) : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq_norm cg.aestronglyMeasurable).mpr
      ((cg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  obtain ⟨J, dJ, eJ⟩ := strict_energy (B := B) m.1.2.1 (fun z => (ha z).2.1)
  obtain ⟨K, dK, eK⟩ := strict_energy (B := A) (cm F cf) (fun z => cm _ (ha z).1)
  let f := fun z => ∫ t in (0 : ℝ)..P, sg (F t + A t z)
  let j := fun z => en (fun t => h t + B t z) - en h * en (fun t => F t + A t z)
  have jm : IsLocalExtrOn j {z | f z = f 0} 0 := by
    left
    apply IsMinOn.localize
    intro z hz
    change j 0 ≤ j z
    have he : ‖meanDir (F + (fun t => A t z))‖ ≤ ‖meanDir F‖ := by
      change ‖f z‖ ≤ ‖meanDir F‖
      rw [show f z = f 0 from hz]
      simp [f, meanDir]
    have ej : en F = 1 := m.1.2.2.2.1
    have e0 : j 0 = 0 := by simp [j, ej]
    rw [e0]
    exact sub_nonneg.mpr (min_test m (ha z) he)
  obtain ⟨Λ, d, ne, rel⟩ := jm.exists_linear_map_of_hasStrictFDerivAt
    (variation_sg cf ca hs) (dJ.sub (dK.const_mul (en h)))
  obtain ⟨u, eu⟩ := (InnerProductSpace.toDual ℝ V).surjective Λ.toContinuousLinearMap
  have eΛ (x : V) : Λ x = inner ℝ u x := by
    exact (congrArg (fun l : StrongDual ℝ V => l x) eu).symm
  refine ⟨u, 2 * d, ?_, fun z => ?_⟩
  · intro h0
    have hu : u = 0 := congrArg Prod.fst h0
    have hd : 2 * d = 0 := congrArg Prod.snd h0
    have hΛ : Λ = 0 := by ext x; simp [eΛ, hu]
    exact ne (Prod.ext hΛ (by change d = 0; linarith))
  · have ci : ContinuousOn (delta F A 0) (Icc 0 P) := by
      intro t ht
      by_cases h0 : F t = 0
      · apply ContinuousAt.continuousWithinAt
        apply (continuousAt_const (y := (0 : E →L[ℝ] V))).congr
        filter_upwards [hs t ht h0] with s hs'
        simp [delta, hs']
      · unfold delta
        simp only [map_zero, add_zero]
        exact (((sg_smooth h0).continuousAt_fderiv one_ne_zero).comp cf.continuousAt).clm_comp
          ca.continuousAt |>.continuousWithinAt
    have rr := rel z
    rw [eΛ, ContinuousLinearMap.intervalIntegral_apply (ci.intervalIntegrable_of_Icc pp.le)] at rr
    simp only [delta, map_zero, add_zero, ContinuousLinearMap.comp_apply, sub_apply,
      smul_apply, smul_eq_mul, eJ, eK] at rr
    unfold cost rate
    unfold F at rr
    linarith

omit [FiniteDimensional ℝ V] in
private lemma sum_test {ι : Type} [Fintype ι] {F : ℝ → V} {X Y : ι → ℝ → V}
    (a : ∀ i, allowed F (X i) (Y i)) (z : ι → ℝ) :
    allowed F (fun t => ∑ i, z i • X i t) (fun t => ∑ i, z i • Y i t) := by
  have mi (i) : MemLp (fun t => z i • Y i t) 2 μ := (a i).2.1.const_smul _
  refine ⟨continuous_finsetSum _ fun i _ => continuous_const.smul (a i).1,
    memLp_finsetSum _ (fun i _ => mi i), ?_, ?_, ?_⟩
  · intro t ht
    have ii (i) : IntervalIntegrable (fun s => z i • Y i s) volume 0 t := by
      have ih : IntegrableOn (fun s => z i • Y i s) (Ioc 0 P) := (mi i).integrable (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (ih.mono_set (Ioc_subset_Ioc le_rfl ht.2))
    rw [ev, intervalIntegral.integral_finsetSum (fun i _ => ii i), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_smul, ← smul_add]
    exact congrArg (z i • ·) ((a i).2.2.1 _ ht)
  · exact Finset.sum_congr rfl fun i _ => congrArg (z i • ·) (a i).2.2.2.1
  · intro t ht hz
    filter_upwards [eventually_all.mpr (fun i => (a i).2.2.2.2 t ht hz)] with s hs
    simp [hs]

private lemma simultaneous {q : V} {h : ℝ → V} (m : minimal q h) :
    ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧ ∀ X Y, allowed (ev q h) X Y →
      inner ℝ u (rate (ev q h) X) + c * cost (ev q h) h X Y = 0 := by
  classical
  let F := ev q h
  let I := {p : (ℝ → V) × (ℝ → V) // allowed F p.1 p.2}
  let D : I → V := fun i => rate F i.val.1
  let J : I → ℝ := fun i => cost F h i.val.1 i.val.2
  suffices h' : ∃ (u : V) (c : ℝ), (u,c) ≠ 0 ∧ ∀ i, inner ℝ u (D i) + c * J i = 0 by
    obtain ⟨u,c,ne,rel⟩ := h'
    exact ⟨u,c,ne, fun X Y ha => rel ⟨(X,Y), ha⟩⟩
  apply common_normal
  intro s
  let X := fun i : s => i.val.val.1
  let Y := fun i : s => i.val.val.2
  have a (i : s) : allowed F (X i) (Y i) := i.val.property
  let L := fun i : s => (ContinuousLinearMap.proj (R := ℝ) i : (s → ℝ) →L[ℝ] ℝ)
  let S := fun (Z : s → ℝ → V) (t : ℝ) => ∑ i, (L i).smulRight (Z i t)
  have es (Z : s → ℝ → V) (z : s → ℝ) (t : ℝ) :
      S Z t z = ∑ i, z i • Z i t := by
    unfold S
    rw [sum_apply]
    rfl
  have ca : Continuous (S X) := by
    apply continuous_finsetSum
    intro i _
    have ci := (a i).1
    exact ((ContinuousLinearMap.smulRightL ℝ (s → ℝ) V) (L i)).continuous.comp ci
  have ha (t) (ht : t ∈ Icc 0 P) (hz : F t = 0) : S X =ᶠ[𝓝 t] 0 := by
    filter_upwards [eventually_all.mpr (fun i => (a i).2.2.2.2 t ht hz)] with r hr
    ext1 z
    simp [es, hr]
  obtain ⟨u,c,ne,rel⟩ := families (A := S X) (B := S Y) m ca ha
    (fun z => by simp only [es]; exact sum_test a z)
  refine ⟨u,c,ne, fun i hi => ?_⟩
  let j : s := ⟨i,hi⟩
  have e (Z : s → ℝ → V) : (fun t => S Z t (Pi.single j 1)) = Z j := by
    ext1 t
    rw [es, Finset.sum_eq_single j]
    · simp
    · intro k _ hne
      simp [hne]
    · simp
  have r := rel (Pi.single j 1)
  rw [e X, e Y] at r
  exact r

end FirstVariation

private def pulse (a b : ℝ) (v : V) := (Ioc a b).indicator (fun _ => v)
private def jump (a x b : ℝ) (v : V) :=
  pulse a x ((b - x) • v) - pulse x b ((x - a) • v)

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma pulse_mem (a b : ℝ) (v : V) : MemLp (pulse a b v) 2 μ :=
  (memLp_const v).indicator measurableSet_Ioc

private lemma pulse_int {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (v : V)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, pulse a b v s) = max (min t b - a) 0 • v := by
  unfold pulse
  rw [integral_of_le ht, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc,
    max_eq_right ha, setIntegral_const, Real.volume_real_Ioc]

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private lemma on_part {g : ℝ → V} (mg : MemLp g 2 μ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P) : IntervalIntegrable g volume a b := by
  have ig : IntegrableOn g (Ioc 0 P) := mg.integrable (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (ig.mono_set (Ioc_subset_Ioc ha hb))

private lemma hat_formula {a x b : ℝ} (ha : 0 ≤ a) (hx : a < x) (hb : x < b)
    (_bp : b ≤ P) (v : V) {t : ℝ} (ht : t ∈ Icc 0 P) :
    ev 0 (jump a x b v) t = (max (min t x - a) 0 * (b - x) -
      max (min t b - x) 0 * (x - a)) • v := by
  rw [ev, zero_add, jump]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (on_part (pulse_mem _ _ _) le_rfl ht.1 ht.2)
      (on_part (pulse_mem _ _ _) le_rfl ht.1 ht.2), pulse_int ha hx.le _ ht.1,
    pulse_int (ha.trans hx.le) hb.le _ ht.1, smul_smul, smul_smul, sub_smul]

private lemma hat {a x b : ℝ} (ha : 0 < a) (hx : a < x) (hb : x < b)
    (bp : b < P) {F : ℝ → V} (nz : ∀ t ∈ Icc a b, F t ≠ 0) (v : V) :
    ∃ X : ℝ → V, allowed F X (jump a x b v) ∧
      (∀ t ∈ Icc 0 a, X t = 0) ∧
      (∀ t ∈ Icc a x, X t = (b - x) • (t - a) • v) ∧
      (∀ t ∈ Icc x b, X t = (x - a) • (b - t) • v) ∧
      (∀ t ∈ Icc b P, X t = 0) := by
  let X := fun t : ℝ => (max (min t x - a) 0 * (b - x) -
    max (min t b - x) 0 * (x - a)) • v
  have hz (t) (ht : t ≤ a) : X t = 0 := by
    simp [X, min_eq_left (ht.trans hx.le), min_eq_left (ht.trans (hx.trans hb).le),
      max_eq_right (sub_nonpos.mpr ht), max_eq_right (sub_nonpos.mpr (ht.trans hx.le))]
  have he (t) (ht : b ≤ t) : X t = 0 := by
    simp only [X, min_eq_right (hb.le.trans ht), min_eq_right ht,
      max_eq_left (sub_nonneg.mpr hx.le), max_eq_left (sub_nonneg.mpr hb.le)]
    rw [mul_comm, sub_self, zero_smul]
  refine ⟨X, ⟨by unfold X; fun_prop, (pulse_mem _ _ _).sub (pulse_mem _ _ _),
    ?_, (he _ bp.le).trans (hz _ ha.le).symm, ?_⟩, fun _ h => hz _ h.2,
    ?_, ?_, fun _ h => he _ h.1⟩
  · intro t ht
    rw [hz _ ha.le, hat_formula ha.le hx hb bp.le _ ht]
  · intro t _ h
    rcases lt_or_ge t a with h' | h'
    · filter_upwards [gt_mem_nhds h'] with s hs
      exact hz s (le_of_lt hs)
    · have h'' : b < t := lt_of_not_ge fun hbt => nz t ⟨h', hbt⟩ h
      filter_upwards [lt_mem_nhds h''] with s hs
      exact he s (le_of_lt hs)
  · intro t ht
    simp only [X, min_eq_left ht.2, min_eq_left (ht.2.trans hb.le),
      max_eq_left (sub_nonneg.mpr ht.1), max_eq_right (sub_nonpos.mpr ht.2)]
    module
  · intro t ht
    simp only [X, min_eq_right ht.1, min_eq_left ht.2, max_eq_left (sub_nonneg.mpr hx.le),
      max_eq_left (sub_nonneg.mpr ht.1)]
    module

private lemma pulse_pair {q : V} {h : ℝ → V} (a : adm q h) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ P) (w : V) :
    (∫ r in (0 : ℝ)..P, inner ℝ (h r) (pulse s t w r)) =
      inner ℝ w (ev q h t - ev q h s) := by
  have eq : (fun r => inner ℝ (h r) (pulse s t w r)) =
      (Ioc s t).indicator (fun r => inner ℝ w (h r)) := by
    ext1 r
    by_cases hr : r ∈ Ioc s t <;> simp [pulse, hr, real_inner_comm (h r)]
  rw [eq, integral_of_le pp.le, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc,
    max_eq_right hs, min_eq_right ht, ← integral_of_le hst]
  have e : ev q h t - ev q h s = ∫ r in s..t, h r := by
    rw [ev, ev, ← integral_add_adjacent_intervals (full_int a.1 a.2.1 0 s)
      (full_int a.1 a.2.1 s t)]
    abel
  rw [e]
  exact (innerSL ℝ w).intervalIntegral_comp_comm (full_int a.1 a.2.1 _ _)

private lemma jump_pair {q : V} {h : ℝ → V} (a : adm q h)
    {l x b : ℝ} (hl : 0 ≤ l) (hx : l < x) (hb : x < b) (bp : b ≤ P) (v : V) :
    (∫ r in (0 : ℝ)..P, inner ℝ (h r) (jump l x b v r)) =
      inner ℝ v ((b - x) • (ev q h x - ev q h l) - (x - l) • (ev q h b - ev q h x)) := by
  have ip (s t : ℝ) (w : V) :
      IntervalIntegrable (fun r => inner ℝ (h r) (pulse s t w r)) volume 0 P := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le]
    have eq : (fun r => inner ℝ (h r) (pulse s t w r)) =
        (Ioc s t).indicator (fun r => inner ℝ (h r) w) := by
      ext1 r
      by_cases hr : r ∈ Ioc s t <;> simp [pulse, hr]
    rw [eq]
    exact ((a.2.1.integrable (by norm_num)).inner_const w).indicator measurableSet_Ioc
  simp only [jump, Pi.sub_apply, inner_sub_right]
  rw [intervalIntegral.integral_sub (ip _ _ _) (ip _ _ _),
    pulse_pair a hl hx.le (hb.le.trans bp), pulse_pair a (hl.trans hx.le) hb.le bp,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]

private def source (F : ℝ → V) (u : V) (c k : ℝ) (t : ℝ) :=
  force u (F t) - (c * k) • F t

omit [FiniteDimensional ℝ V] in
private lemma source_cont {F : ℝ → V} {S : Set ℝ} (cf : Continuous F)
    (nz : ∀ t ∈ S, F t ≠ 0) (u : V) (c k : ℝ) : ContinuousOn (source F u c k) S := by
  have ci : ContinuousOn (fun t => ‖F t‖⁻¹) S :=
    cf.norm.continuousOn.inv₀ fun s hs => norm_ne_zero_iff.mpr (nz s hs)
  have cs := ci.smul cf.continuousOn
  exact (ci.smul (continuousOn_const.sub ((cs.inner continuousOn_const).smul cs))).sub
    (continuousOn_const.smul cf.continuousOn)

omit [FiniteDimensional ℝ V] in
private lemma force_adj (u v w : V) : inner ℝ u (force w v) = inner ℝ (force u v) w := by
  simp only [force, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (sg v) u]
  ring

private lemma source_pair {F h X Y : ℝ → V} (cf : Continuous F) (a : allowed F X Y)
    (u : V) (c : ℝ) :
    (∫ t in (0 : ℝ)..P, inner ℝ (source F u c (en h) t) (X t)) =
      inner ℝ u (rate F X) - c * en h * (∫ t in (0 : ℝ)..P, inner ℝ (F t) (X t)) ∧
    IntervalIntegrable (fun t => inner ℝ (source F u c (en h) t) (X t)) volume 0 P := by
  let D := fun t => fderiv ℝ sg (F t) (X t)
  have ci : ContinuousOn D (Icc 0 P) := by
    intro t ht
    by_cases hn : F t = 0
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : V))).congr
      filter_upwards [a.2.2.2.2 t ht hn] with s hs
      simp [D, hs]
    · exact (((sg_smooth hn).continuousAt_fderiv one_ne_zero).comp cf.continuousAt).clm_apply
        a.1.continuousAt |>.continuousWithinAt
  have eq : EqOn (fun t => inner ℝ (source F u c (en h) t) (X t))
      (fun t => inner ℝ u (D t) - c * en h * inner ℝ (F t) (X t)) (Icc 0 P) := by
    intro t ht'
    dsimp only
    rw [source, inner_sub_left, real_inner_smul_left]
    by_cases ht : F t = 0
    · unfold D
      rw [(a.2.2.2.2 t ht' ht).self_of_nhds]
      simp
    · rw [show D t = force (X t) (F t) from sg_d ht _, force_adj]
  have i1 : IntervalIntegrable (fun t => inner ℝ u (D t)) volume 0 P :=
    (continuousOn_const.inner ci).intervalIntegrable_of_Icc pp.le
  have i2 : IntervalIntegrable (fun t => c * en h * inner ℝ (F t) (X t)) volume 0 P :=
    (continuous_const.mul (cf.inner a.1)).intervalIntegrable _ _
  refine ⟨?_, (i1.sub i2).congr_uIoo ?_⟩
  swap
  · rw [uIoo_of_le pp.le]
    exact eq.symm.mono Ioo_subset_Icc_self
  have e' := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := P)
    (show EqOn _ _ (uIcc 0 P) from (uIcc_of_le pp.le).symm ▸ eq)
  rw [e']
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
  exact congrArg (· - _) ((innerSL ℝ u).intervalIntegral_comp_comm (ci.intervalIntegrable_of_Icc pp.le))

private lemma hat_pair {l x b : ℝ} (hl : 0 < l) (hx : l < x) (hb : x < b)
    (bp : b < P) {H X : ℝ → V} (ch : ContinuousOn H (Icc l b))
    (hi : IntervalIntegrable (fun t => inner ℝ (H t) (X t)) volume 0 P) {v : V}
    (z1 : ∀ t ∈ Icc 0 l, X t = 0)
    (left : ∀ t ∈ Icc l x, X t = (b - x) • (t - l) • v)
    (right : ∀ t ∈ Icc x b, X t = (x - l) • (b - t) • v)
    (z2 : ∀ t ∈ Icc b P, X t = 0) :
    (∫ t in (0 : ℝ)..P, inner ℝ (H t) (X t)) =
      inner ℝ v ((b - x) • (∫ t in l..x, (t - l) • H t) +
        (x - l) • (∫ t in x..b, (b - t) • H t)) := by
  let f := fun t => inner ℝ (H t) (X t)
  have part {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ P) :
      IntervalIntegrable f volume r s := hi.mono_set
        (by rw [uIcc_of_le hrs, uIcc_of_le pp.le]; exact Icc_subset_Icc hr hs)
  have z {r s : ℝ} (hrs : r ≤ s) (hz : ∀ t ∈ Icc r s, X t = 0) : (∫ t in r..s, f t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hrs] at ht
    simp [f, hz t (Ioc_subset_Icc_self ht)]
  have side {r s c : ℝ} {w : ℝ → ℝ} (cw : Continuous w) (hrs : r ≤ s)
      (sub : Icc r s ⊆ Icc l b) (eq : ∀ t ∈ Icc r s, X t = c • w t • v) :
      (∫ t in r..s, f t) = inner ℝ v (c • ∫ t in r..s, w t • H t) := by
    have it : IntervalIntegrable (fun t => w t • H t) volume r s :=
      (cw.continuousOn.smul (ch.mono sub)).intervalIntegrable_of_Icc hrs
    rw [real_inner_smul_right, ← innerSL_apply_apply,
      ← (innerSL ℝ v).intervalIntegral_comp_comm it, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hrs]
    intro t ht
    simp only [f, eq t ht, real_inner_smul_right, innerSL_apply_apply, real_inner_comm v]
  have xb := hx.trans hb
  have xp := hb.trans bp
  have lp := hx.trans xp
  have xp' := hl.trans hx
  change (∫ t in (0 : ℝ)..P, f t) = _
  rw [← integral_add_adjacent_intervals (part le_rfl hl.le lp.le) (part hl.le lp.le le_rfl),
    ← integral_add_adjacent_intervals (part hl.le hx.le xp.le) (part xp'.le xp.le le_rfl),
    ← integral_add_adjacent_intervals (part xp'.le hb.le bp.le)
      (part (hl.trans xb).le bp.le le_rfl), z hl.le z1, z bp.le z2, zero_add, add_zero,
    side (continuous_id.sub continuous_const) hx.le (Icc_subset_Icc le_rfl hb.le) left,
    side (continuous_const.sub continuous_id) hb.le (Icc_subset_Icc hx.le le_rfl) right,
    inner_add_right]
  rfl

private lemma weak_tent {q : V} {h : ℝ → V} (a : adm q h) {u : V} {c : ℝ}
    (rel : ∀ X Y, allowed (ev q h) X Y →
      inner ℝ u (rate (ev q h) X) + c * cost (ev q h) h X Y = 0)
    {l b : ℝ} (hl : 0 < l) (bp : b < P) (nz : ∀ t ∈ Icc l b, ev q h t ≠ 0)
    (x : ℝ) (hx : x ∈ Ioo l b) :
    tentEq (fun t => c • ev q h t) (source (ev q h) u c (en h)) l x b := by
  apply ext_inner_left ℝ
  intro v
  obtain ⟨X, ax, z1, left, right, z2⟩ := hat hl hx.1 hx.2 bp nz v
  have cf := ev_cont a.1 a.2.1 q
  have ch := source_cont cf nz u c (en h)
  obtain ⟨eq, hi⟩ := source_pair (h := h) cf ax u c
  have f := hat_pair hl hx.1 hx.2 bp ch hi z1 left right z2
  have r := rel X _ ax
  rw [cost, jump_pair a hl.le hx.1 hx.2 bp.le] at r
  simp only [inner_sub_right, real_inner_smul_right] at r
  rw [f] at eq
  rw [inner_neg_right]
  simp only [inner_sub_right, real_inner_smul_right]
  linarith

private lemma inside_scaled {q u : V} {h : ℝ → V} (a : adm q h) {c : ℝ}
    (rel : ∀ X Y, allowed (ev q h) X Y →
      inner ℝ u (rate (ev q h) X) + c * cost (ev q h) h X Y = 0)
    {L : ℝ} (hp : L ≤ P) (nz : ∀ t ∈ Ioo 0 L, ev q h t ≠ 0) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    HasDerivAt (fun t => c • ev q h t) (deriv (fun t => c • ev q h t) x) x ∧
    HasDerivAt (deriv (fun t => c • ev q h t)) (source (ev q h) u c (en h) x) x := by
  obtain ⟨l, hl, hlx⟩ := exists_between hx.1
  obtain ⟨b, hxb, hb⟩ := exists_between hx.2
  have nn (t) (ht : t ∈ Icc l b) := nz t ⟨hl.trans_le ht.1, ht.2.trans_lt hb⟩
  exact green (source_cont (ev_cont a.1 a.2.1 q) nn u c (en h))
    (weak_tent a rel hl (hb.trans_le hp) nn) ⟨hlx, hxb⟩

private def critical (q : V) (h : ℝ → V) (u : V) :=
  ∀ X Y, allowed (ev q h) X Y → cost (ev q h) h X Y = inner ℝ u (rate (ev q h) X)

private lemma regular_multiplier {q : V} {h : ℝ → V} (m : minimal q h)
    {L : ℝ} (a : arcData (ev q h) L) : ∃ u, critical q h u := by
  obtain ⟨u,c,ne,rel⟩ := simultaneous m
  have cn : c ≠ 0 := by
    intro hc
    subst c
    have un : u ≠ 0 := fun hu => ne (by simp [hu])
    obtain ⟨t, ht, hne⟩ := arc_nondegenerate a (ev_cont m.1.1 m.1.2.1 _) un
    have dd := (inside_scaled m.1 rel a.2.1 a.2.2.1 t ht).2
    simp only [zero_smul, deriv_const', source, zero_mul, sub_zero] at dd
    exact hne (dd.unique (hasDerivAt_const _ _))
  refine ⟨(-c⁻¹) • u, fun X Y ha => ?_⟩
  rw [real_inner_smul_left]
  have r := rel X Y ha
  field_simp
  linarith

private def classicalAt (F : ℝ → V) (k : ℝ) (u : V) (t : ℝ) :=
  HasDerivAt F (deriv F t) t ∧ HasDerivAt (deriv F) (rhs k u F t) t

private lemma inside {q u : V} {h : ℝ → V} (a : adm q h) (cr : critical q h u)
    {L : ℝ} (hp : L ≤ P) (nz : ∀ t ∈ Ioo 0 L, ev q h t ≠ 0) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    classicalAt (ev q h) (en h) u x := by
  have rel (X Y) (ha : allowed (ev q h) X Y) :
      inner ℝ (-u) (rate (ev q h) X) + 1 * cost (ev q h) h X Y = 0 := by
    rw [inner_neg_left, cr X Y ha, one_mul, neg_add_cancel]
  have e : source (ev q h) (-u) 1 (en h) x = rhs (en h) u (ev q h) x := by
    simp only [source, rhs, force, inner_neg_right, one_mul, neg_smul, smul_sub, smul_neg]
    module
  simpa only [classicalAt, one_smul, e] using inside_scaled a rel hp nz x hx

omit [FiniteDimensional ℝ V] in
private lemma rhs_cont {F : ℝ → V} (cf : Continuous F) (n : ∀ t, F t ≠ 0)
    (k : ℝ) (u : V) : Continuous (rhs k u F) := by
  have ci := cf.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (n t))
  have cs := ci.smul cf
  exact (continuous_const.smul cf).neg.sub
    (ci.smul (continuous_const.sub ((cs.inner continuous_const).smul cs)))

omit [FiniteDimensional ℝ V] in
private lemma unshift_d {f : ℝ → V} {d t : ℝ} {v : V}
    (a : HasDerivAt (fun x => f (d + x)) v (t - d)) : HasDerivAt f v t := by
  simpa only [Function.comp_def, add_sub_cancel, one_smul] using
    a.scomp t ((hasDerivAt_id' t).sub_const d)

omit [FiniteDimensional ℝ V] in
private lemma unshift_ode {F : ℝ → V} {k d t : ℝ} {u : V}
    (a : classicalAt (fun x => F (d + x)) k u (t - d)) : classicalAt F k u t := by
  have e : deriv (fun x => F (d + x)) = fun x => deriv F (d + x) :=
    funext (deriv_comp_const_add _ _)
  unfold classicalAt rhs at a
  rw [e] at a
  simp only [add_sub_cancel] at a
  exact ⟨unshift_d a.1, unshift_d a.2⟩

private lemma local_regular {q : V} {h : ℝ → V} (m : minimal q h)
    (n : ∀ s, ev q h s ≠ 0) (t : ℝ) :
    ∃ u, ∀ᶠ x in 𝓝 t, classicalAt (ev q h) (en h) u x := by
  let d := t - π
  let g := fun x => h (d + x)
  let r := ev q h d
  have ms : minimal r g := shift_min m d
  have e : ev r g = fun x => ev q h (d + x) := ev_shift m.1 d
  have nn (s) : ev r g s ≠ 0 := by rw [e]; exact n _
  have arc : arcData (ev r g) P := by
    refine ⟨by unfold P; linarith [Real.pi_pos], le_rfl, fun s _ => nn s, Or.inl ⟨rfl, nn, ?_⟩⟩
    obtain ⟨u, _, _, gu, zu⟩ := ms.1.2.2.2.2
    rw [integral_of_le pp.le] at zu ⊢
    refine (MeasureTheory.integral_congr_ae ?_).trans zu
    filter_upwards [gu] with s hs
    exact (hs (nn s)).symm
  obtain ⟨u, cu⟩ := regular_multiplier ms arc
  refine ⟨u, ?_⟩
  have ho : t - d ∈ Ioo 0 P := by
    unfold d P
    constructor <;> linarith [pi_pos]
  have ht : Tendsto (fun x => x - d) (𝓝 t) (𝓝 (t - d)) :=
    (continuous_id.sub continuous_const).continuousAt
  filter_upwards [ht.eventually (isOpen_Ioo.eventually_mem ho)] with x hx
  have hr := inside ms.1 cu le_rfl arc.2.2.1 (x - d) hx
  have ee : en g = en h := shift_integral (m.1.1.comp (fun v => ‖v‖ ^ 2)) d
  rw [ee, e] at hr
  exact unshift_ode hr

private lemma global_regular {q u : V} {h : ℝ → V} (m : minimal q h)
    (n : ∀ s, ev q h s ≠ 0) (cr : critical q h u) :
    ∀ t, classicalAt (ev q h) (en h) u t := by
  let F := ev q h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 q
  have d1 : Differentiable ℝ F := by
    intro t
    obtain ⟨v, hv⟩ := local_regular m n t
    exact hv.self_of_nhds.1.differentiableAt
  have d2 : Differentiable ℝ (deriv F) := by
    intro t
    obtain ⟨v, hv⟩ := local_regular m n t
    exact hv.self_of_nhds.2.differentiableAt
  have c2 : Continuous (deriv (deriv F)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨v, hv⟩ := local_regular m n t
    apply (rhs_cont cf n (en h) v).continuousAt.congr
    exact hv.mono fun _ hx => hx.2.deriv.symm
  have eq : EqOn (deriv (deriv F)) (rhs (en h) u F) (Ioo 0 P) :=
    fun x hx => (inside m.1 cr le_rfl (fun s _ => n s) x hx).2.deriv
  have ee := eq.closure c2 (rhs_cont cf n (en h) u)
  rw [closure_Ioo pp.ne] at ee
  have pf : Periodic F P := ev_per m.1
  have pe := per_deriv (per_deriv pf d1) d2
  intro t
  refine ⟨(d1 t).hasDerivAt, ?_⟩
  suffices e : deriv (deriv F) t = rhs (en h) u F t by
    rw [← show deriv (deriv (ev q h)) t = rhs (en h) u (ev q h) t from e]
    exact (d2 t).hasDerivAt
  have per : Periodic (fun s => (F s, deriv (deriv F) s)) P :=
    fun s => Prod.ext (pf s) (pe s)
  obtain ⟨x, hx, he⟩ := per.exists_mem_Ico₀ pp t
  have e1 : F t = F x := congrArg Prod.fst he
  have e2 : deriv (deriv F) t = deriv (deriv F) x := congrArg Prod.snd he
  rw [e2, ee (Ico_subset_Icc_self hx)]
  simp only [rhs, e1]

omit [FiniteDimensional ℝ V] in
private lemma allowed_smul {F X Y : ℝ → V} (a : allowed F X Y) (c : ℝ) :
    allowed F (c • X) (c • Y) := by
  refine ⟨continuous_const.smul a.1, a.2.1.const_smul c, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Pi.smul_apply, ev, intervalIntegral.integral_smul]
    rw [a.2.2.1 t ht, ev, smul_add]
  · simp only [Pi.smul_apply, a.2.2.2.1]
  · intro t ht hz
    filter_upwards [a.2.2.2.2 t ht hz] with s hs
    simp [hs]

omit [FiniteDimensional ℝ V] in
private lemma allowed_add {F X Y X' Y' : ℝ → V} (a : allowed F X Y) (b : allowed F X' Y') :
    allowed F (X + X') (Y + Y') := by
  refine ⟨a.1.add b.1, a.2.1.add b.2.1, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Pi.add_apply, ev]
    rw [intervalIntegral.integral_add (on_part a.2.1 le_rfl ht.1 ht.2)
      (on_part b.2.1 le_rfl ht.1 ht.2), a.2.2.1 t ht, b.2.2.1 t ht, ev, ev]
    abel
  · simp only [Pi.add_apply, a.2.2.2.1, b.2.2.2.1]
  · intro t ht hz
    filter_upwards [a.2.2.2.2 t ht hz, b.2.2.2.2 t ht hz] with s hs hs'
    simp [hs, hs']

omit [FiniteDimensional ℝ V] in
private lemma rate_int {F X Y : ℝ → V} (cf : Continuous F) (a : allowed F X Y) :
    IntervalIntegrable (fun t => fderiv ℝ sg (F t) (X t)) volume 0 P := by
  apply ContinuousOn.intervalIntegrable_of_Icc pp.le
  intro t ht
  by_cases hn : F t = 0
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : V))).congr
    filter_upwards [a.2.2.2.2 t ht hn] with s hs
    simp [hs]
  · exact (((sg_smooth hn).continuousAt_fderiv one_ne_zero).comp cf.continuousAt).clm_apply
      a.1.continuousAt |>.continuousWithinAt

private lemma rate_onto {q : V} {h : ℝ → V} {L : ℝ} (m : minimal q h)
    (a : arcData (ev q h) L) (v : V) : ∃ X Y, allowed (ev q h) X Y ∧ rate (ev q h) X = v := by
  let F := ev q h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 q
  let S : Submodule ℝ V := {
    carrier := {w | ∃ X Y, allowed F X Y ∧ rate F X = w}
    zero_mem' := by
      refine ⟨0, 0, ⟨continuous_zero, MemLp.zero, ?_, rfl, fun _ _ _ => .rfl⟩, ?_⟩
      · intro t _
        simp [ev]
      · simp [rate]
    add_mem' := by
      rintro _ _ ⟨X,Y,a,rfl⟩ ⟨Z,W,b,rfl⟩
      refine ⟨_, _, allowed_add a b, ?_⟩
      simp only [rate, Pi.add_apply, map_add]
      exact intervalIntegral.integral_add (rate_int cf a) (rate_int cf b)
    smul_mem' := by
      rintro c _ ⟨X,Y,a,rfl⟩
      refine ⟨_, _, allowed_smul a c, ?_⟩
      simp only [rate, Pi.smul_apply, map_smul, intervalIntegral.integral_smul] }
  suffices S = ⊤ from show v ∈ S by rw [this]; exact Submodule.mem_top
  by_contra hs
  have hn : Sᗮ ≠ ⊥ := fun h => hs (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨u, hu, un⟩ : ∃ u ∈ Sᗮ, u ≠ (0 : V) := by
    by_contra! hz
    exact hn ((Submodule.eq_bot_iff _).mpr hz)
  have rel (X Y) (ha : allowed F X Y) :
      inner ℝ u (rate F X) + 0 * cost F h X Y = 0 := by
    rw [zero_mul, add_zero, real_inner_comm]
    exact (Submodule.mem_orthogonal S u).mp hu _ ⟨X, Y, ha, rfl⟩
  obtain ⟨t,ht,hne⟩ := arc_nondegenerate a cf un
  have dd := (inside_scaled m.1 rel a.2.1 a.2.2.1 t ht).2
  simp only [zero_smul, deriv_const', source, zero_mul, sub_zero] at dd
  exact hne (dd.unique (hasDerivAt_const _ _))

private lemma rate_deriv {F X Y : ℝ → V} (cf : Continuous F) (a : allowed F X Y) :
    HasDerivAt (fun s : ℝ => meanDir (F + s • X)) (rate F X) 0 := by
  let A := fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (X t)
  have ca : Continuous A := ((ContinuousLinearMap.smulRightL ℝ ℝ V) 1).continuous.comp a.1
  have hs (t) (ht : t ∈ Icc 0 P) (hz : F t = 0) : A =ᶠ[𝓝 t] 0 := by
    filter_upwards [a.2.2.2.2 t ht hz] with u hu
    simp [A, hu]
  have sd := (variation_sg cf ca hs).hasFDerivAt.hasDerivAt
  have ci : ContinuousOn (delta F A 0) (Icc 0 P) := by
    intro t ht
    by_cases h0 : F t = 0
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℝ →L[ℝ] V))).congr
      filter_upwards [hs t ht h0] with s hs'
      simp [delta, hs']
    · unfold delta
      simp only [map_zero, add_zero]
      exact (((sg_smooth h0).continuousAt_fderiv one_ne_zero).comp cf.continuousAt).clm_comp
        ca.continuousAt |>.continuousWithinAt
  rw [ContinuousLinearMap.intervalIntegral_apply (ci.intervalIntegrable_of_Icc pp.le)] at sd
  simpa only [A, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, delta,
    ContinuousLinearMap.comp_apply, zero_smul, add_zero, one_smul, meanDir, rate,
    Pi.add_apply, Pi.smul_apply] using sd

omit [FiniteDimensional ℝ V] in
private lemma energy_deriv {h Y : ℝ → V} (mh : MemLp h 2 μ) (my : MemLp Y 2 μ) :
    HasDerivAt (fun t : ℝ => en (h + t • Y)) (2 * ∫ x in (0 : ℝ)..P, inner ℝ (h x) (Y x)) 0 := by
  let A := fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (Y t)
  obtain ⟨j,d,e⟩ := strict_energy (B := A) mh (fun z => my.const_smul z)
  have hd := d.hasFDerivAt.hasDerivAt
  rw [e] at hd
  change HasDerivAt (fun t : ℝ => en (fun s => h s + t • Y s)) _ _
  simpa only [A, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    one_smul] using hd

private lemma decrease {f : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt f D 0) (hn : D < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < f 0 := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
    self_mem_nhdsWithin] with t ht h
  change 0 < t at h
  change t⁻¹ * (f (0 + t) - f 0) < 0 at ht
  rw [zero_add] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (inv_nonneg.mpr h.le))

private lemma rate_sign {q u : V} {h : ℝ → V} (m : minimal q h)
    (cr : critical q h u) {L : ℝ} (a : arcData (ev q h) L) (v : V)
    (neg : inner ℝ (meanDir (ev q h)) v < 0) : 0 ≤ inner ℝ u v := by
  obtain ⟨X, Y, ax, ex⟩ := rate_onto m a v
  subst v
  by_contra! hneg
  rw [← cr X Y ax] at hneg
  let F := ev q h
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 q
  have mf : MemLp F 2 μ := (memLp_two_iff_integrable_sq_norm
    cf.aestronglyMeasurable).mpr ((cf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have mx : MemLp X 2 μ := (memLp_two_iff_integrable_sq_norm
    ax.1.aestronglyMeasurable).mpr ((ax.1.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have dm := (rate_deriv cf ax).norm_sq
  have dj := (energy_deriv m.1.2.1 ax.2.1).sub ((energy_deriv mf mx).const_mul (en h))
  have h1 := decrease dm (by simpa only [zero_smul, add_zero] using
    (mul_neg_of_pos_of_neg (show (0:ℝ) < 2 by norm_num) neg))
  have h2 := decrease dj (by unfold cost at hneg; unfold F; linarith)
  obtain ⟨t, ht, hj⟩ := (h1.and h2).exists
  simp only [zero_smul, add_zero, Pi.sub_apply, show en F = 1 from m.1.2.2.2.1,
    mul_one, sub_self] at ht hj
  have le : ‖meanDir (F + t • X)‖ ≤ ‖meanDir F‖ := by
    nlinarith [norm_nonneg (meanDir F)]
  exact (min_test m (allowed_smul ax t) le).not_gt (sub_neg.mp hj)

omit [FiniteDimensional ℝ V] in
private lemma unsign (v : V) : ‖v‖ • sg v = v := by
  by_cases h : v = 0
  · simp [h]
  · rw [sg, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

omit [FiniteDimensional ℝ V] in
private lemma opposed {M u : V} (un : u ≠ 0)
    (h : ∀ v : V, inner ℝ M v < 0 → 0 ≤ inner ℝ u v) :
    M = (-‖M‖) • sg u := by
  by_cases mn : M = 0
  · simp [mn]
  have neg (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hn : sg x + sg y ≠ 0) :
      inner ℝ x (-(sg x + sg y)) < 0 := by
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
    rw [norm_add_sq_real, sg_unit hx, sg_unit hy] at hp
    have hn' : inner ℝ (sg x) (-(sg x + sg y)) < 0 := by
      rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, sg_unit hx]
      linarith
    have hh := mul_neg_of_pos_of_neg (norm_pos_iff.mpr hx) hn'
    rwa [← real_inner_smul_left, unsign] at hh
  have z : sg M + sg u = 0 := by
    by_contra hn
    have h' := h _ (neg M u mn un hn)
    rw [add_comm] at hn h'
    exact h'.not_gt (neg u M un mn hn)
  rw [neg_smul, ← smul_neg, ← (show sg M = -sg u by exact eq_neg_of_add_eq_zero_left z), unsign]

private lemma close_direction {q u : V} {h : ℝ → V} (m : minimal q h)
    (cr : critical q h u) (un : u ≠ 0) {L : ℝ} (a : arcData (ev q h) L)
    (z : ∀ t ∈ Icc L P, ev q h t = 0) :
    (∫ t in (0 : ℝ)..L, sg (ev q h t)) = (-(P - L)) • sg u := by
  have hl := (pi_pos.trans a.1).le
  have hp := a.2.1
  have cf := ev_cont m.1.1 m.1.2.1 q
  have im : IntervalIntegrable (fun t => sg (ev q h t)) volume 0 P :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (sg_int cf)
  have il := im.mono_set (c := 0) (d := L)
    (by rw [uIcc_of_le pp.le, uIcc_of_le hl]; exact Icc_subset_Icc le_rfl hp)
  have ir := im.mono_set (c := L) (d := P)
    (by rw [uIcc_of_le pp.le, uIcc_of_le hp]; exact Icc_subset_Icc hl le_rfl)
  have ez : (∫ t in L..P, sg (ev q h t)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hp] at ht
    simp [sg, z t (Ioc_subset_Icc_self ht)]
  have h := opposed un (rate_sign m cr a)
  unfold meanDir at h
  rw [← integral_add_adjacent_intervals il ir, ez, add_zero] at h
  rcases a.2.2.2 with ⟨_, hn, _⟩ | ⟨_, _, he⟩
  · exact (hn L (z _ (left_mem_Icc.mpr hp))).elim
  · rwa [he] at h

/-- Scalar uniqueness on an open interval, in either time direction. -/
private lemma homogeneous {f g k : ℝ → ℝ} {L : ℝ} (ck : ContinuousOn k (Ioo 0 L))
    (df : ∀ t ∈ Ioo 0 L, HasDerivAt f (g t) t ∧ HasDerivAt g (k t * f t) t)
    {a : ℝ} (ha : a ∈ Ioo 0 L) (h0 : f a = 0) (h1 : g a = 0) :
    ∀ b ∈ Ioo 0 L, f b = 0 ∧ g b = 0 := by
  intro b hb
  let p := fun t : ℝ => a + (b - a) * t
  have dp (t) : HasDerivAt p (b - a) t := by
    simpa [p] using (((hasDerivAt_id' t).const_mul (b - a)).const_add a)
  have hp (t) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ Ioo 0 L := by
    unfold p
    rcases le_total a b with he | he
    · constructor <;> nlinarith [ht.1,ht.2,ha.1,ha.2,hb.1,hb.2]
    · constructor <;> nlinarith [ht.1,ht.2,ha.1,ha.2,hb.1,hb.2]
  have c : ContinuousOn (fun t => k (p t)) (Icc 0 1) :=
    ck.comp (fun t _ => (dp t).continuousAt.continuousWithinAt) (fun t ht => hp t ht)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  let W := fun t => (f (p t), g (p t))
  let D := fun t => (b - a) • (g (p t), k (p t) * f (p t))
  have dW (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt W (D t) t := by
    obtain ⟨h, h'⟩ := df _ (hp t ht)
    exact (h.prodMk h').scomp t (dp t)
  have bd (t) (ht : t ∈ Ico (0 : ℝ) 1) : ‖D t‖ ≤ ‖b - a‖ * max 1 C * ‖W t‖ := by
    unfold D
    rw [mul_assoc, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact (show ‖g (p t)‖ ≤ ‖W t‖ from norm_snd_le (W t)).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · rw [norm_mul]
      exact mul_le_mul ((hC t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))
        (norm_fst_le (W t)) (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have z := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (dW t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dW t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [W, p, h0, h1]) bd 1 (right_mem_Icc.mpr zero_le_one)
  simpa [W, p, Prod.mk_eq_zero] using z

/- Reflect one arc, leaving the rest of the curve alone. -/
private def twist (R : V ≃ₗᵢ[ℝ] V) (a b : ℝ) (h : ℝ → V) :=
  fun t => h t + (Ioc a b).indicator (fun s => R (h s) - h s) t

omit [FiniteDimensional ℝ V] in
private lemma twist_eq (R : V ≃ₗᵢ[ℝ] V) (a b : ℝ) (h : ℝ → V) {t : ℝ}
    (ht : t ∈ Ioc a b) : twist R a b h t = R (h t) := by
  simp [twist, ht]

omit [FiniteDimensional ℝ V] in
private lemma twist_out (R : V ≃ₗᵢ[ℝ] V) (a b : ℝ) (h : ℝ → V) {t : ℝ}
    (ht : t ∉ Ioc a b) : twist R a b h t = h t := by
  simp [twist, ht]

omit [FiniteDimensional ℝ V] in
private lemma twist_norm (R : V ≃ₗᵢ[ℝ] V) (a b : ℝ) (h : ℝ → V) (t : ℝ) :
    ‖twist R a b h t‖ = ‖h t‖ := by
  by_cases ht : t ∈ Ioc a b
  · rw [twist_eq _ _ _ _ ht, R.norm_map]
  · rw [twist_out _ _ _ _ ht]

private lemma twist_int (R : V ≃ₗᵢ[ℝ] V) {a b t : ℝ} (ha : 0 ≤ a)
    (_hab : a ≤ b) (hb : b ≤ P) {h : ℝ → V} (ih : Integrable h μ)
    (ht : t ∈ Icc 0 P) :
    (∫ s in (0 : ℝ)..t, twist R a b h s) =
    (∫ s in (0 : ℝ)..t, h s) + (R (∫ s in a..max (min t b) a, h s) -
      ∫ s in a..max (min t b) a, h s) := by
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun s => T (h s) - h s
  have fi : Integrable f μ := (T.integrable_comp ih).sub ih
  have sub : Ioc 0 t ⊆ Ioc 0 P := Ioc_subset_Ioc le_rfl ht.2
  rw [integral_of_le ht.1, integral_of_le ht.1]
  change (∫ s in Ioc 0 t, h s + (Ioc a b).indicator f s) = _
  rw [MeasureTheory.integral_add ((show IntegrableOn h (Ioc 0 P) volume from ih).mono_set sub)
    ((show IntegrableOn ((Ioc a b).indicator f) (Ioc 0 P) volume from fi.indicator (measurableSet_Ioc (a := a) (b := b))).mono_set sub),
    setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_eq_right ha]
  rcases le_total (min t b) a with he | he
  · rw [Ioc_eq_empty_of_le he, setIntegral_empty, max_eq_right he,
      integral_same, map_zero, sub_zero]
  · have hi : IntegrableOn h (Ioc a (min t b)) :=
      (show IntegrableOn h (Ioc 0 P) volume from ih).mono_set
        (Ioc_subset_Ioc ha ((min_le_right t b).trans hb))
    rw [max_eq_left he, integral_of_le he]
    unfold f
    rw [MeasureTheory.integral_sub (T.integrable_comp hi) hi, T.integral_comp_comm hi]
    rfl

private lemma twist_ev {q : V} {h : ℝ → V} (m : adm q h) (R : V ≃ₗᵢ[ℝ] V)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ P)
    (ra : R (ev q h a) = ev q h a) (rb : R (ev q h b) = ev q h b) :
    ∃ g : ℝ → V, Periodic g P ∧ MemLp g 2 μ ∧ en g = en h ∧
      ∀ t ∈ Icc 0 P, ev q g t = twist R a b (ev q h) t := by
  let w := twist R a b h
  have mw : MemLp w 2 μ := by
    have ih := m.2.1.integrable (by norm_num)
    have iw : Integrable w μ := ih.add
      (((R.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp ih).sub ih).indicator
      measurableSet_Ioc)
    apply (memLp_two_iff_integrable_sq_norm iw.aestronglyMeasurable).mpr
    simp only [w, twist_norm]
    exact int_sq m.2.1
  obtain ⟨g, pg, mg, eq⟩ := periodic_rep (mw.toLp w)
  have gw : g =ᵐ[μ] w := by
    apply mg.coeFn_toLp.symm.trans
    rw [eq]
    exact mw.coeFn_toLp
  refine ⟨g, pg, mg, ?_, fun t ht => ?_⟩
  · rw [← L2_norm mg, eq, L2_norm]
    simp only [en, w, twist_norm]
  · have et : g =ᵐ[volume.restrict (Ioc 0 t)] w :=
      gw.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl))
    let d := max (min t b) a
    have e : (∫ r in a..d, h r) = ev q h d - ev q h a := by
      rw [ev, ev, ← integral_add_adjacent_intervals (full_int m.1 m.2.1 0 a)
        (full_int m.1 m.2.1 a d)]
      abel
    have he : ev q g t = ev q h t + (R (ev q h d) - ev q h d) := by
      rw [ev, integral_of_le ht.1, MeasureTheory.integral_congr_ae et, ← integral_of_le ht.1]
      unfold w
      rw [twist_int R ha hab.le hb (m.2.1.integrable (by norm_num)) ht]
      unfold d at e ⊢
      rw [e, map_sub, ra]
      unfold ev
      abel
    rw [he]
    by_cases h1 : t ∈ Ioc a b
    · rw [twist_eq _ _ _ _ h1, show d = t by unfold d; rw [min_eq_left h1.2, max_eq_left h1.1.le]]
      abel
    · rw [twist_out _ _ _ _ h1]
      rcases le_or_gt t a with tl | tl
      · rw [show d = a from max_eq_right ((min_le_left t b).trans tl), ra, sub_self, add_zero]
      · have tb : b ≤ t := le_of_not_ge fun h => h1 ⟨tl,h⟩
        rw [show d = b by unfold d; rw [min_eq_right tb, max_eq_left hab.le], rb, sub_self, add_zero]

private lemma twist_min {q : V} {h : ℝ → V} (m : minimal q h) (R : V ≃ₗᵢ[ℝ] V)
    {L a b : ℝ} (arc : arcData (ev q h) L) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ P)
    (ra : R (ev q h a) = ev q h a) (rb : R (ev q h b) = ev q h b)
    (rc : R (∫ t in a..b, sg (ev q h t)) = ∫ t in a..b, sg (ev q h t)) :
    ∃ g : ℝ → V, minimal q g ∧ arcData (ev q g) L ∧
      ∀ t ∈ Icc 0 P, ev q g t = twist R a b (ev q h) t := by
  obtain ⟨g, pg, mg, eg, ef⟩ := twist_ev m.1 R ha hab hb ra rb
  have cf := ev_cont m.1.1 m.1.2.1 q
  have cg := ev_cont pg mg q
  have enm (t) (ht : t ∈ Icc 0 P) : ‖ev q g t‖ = ‖ev q h t‖ := by
    rw [ef _ ht, twist_norm]
  have ez (t) (ht : t ∈ Icc 0 P) : ev q g t = 0 ↔ ev q h t = 0 := by
    rw [← norm_eq_zero, enm _ ht, norm_eq_zero]
  have eq : meanDir (ev q g) = meanDir (ev q h) := by
    have e : meanDir (ev q g) = ∫ t in (0 : ℝ)..P, twist R a b (fun s => sg (ev q h s)) t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le pp.le]
      intro t ht
      simp only [ef _ ht]
      by_cases h : t ∈ Ioc a b
      · rw [twist_eq _ _ _ _ h, twist_eq _ _ _ _ h, sg, sg, R.norm_map, map_smul]
      · rw [twist_out _ _ _ _ h, twist_out _ _ _ _ h]
    rw [e, twist_int R ha hab.le hb (sg_int cf) (right_mem_Icc.mpr pp.le),
      min_eq_right hb, max_eq_left hab.le, rc, sub_self, add_zero]
    rfl
  have zg : (∫ t in (0 : ℝ)..P, g t) = 0 := by
    have z := ef P (right_mem_Icc.mpr pp.le)
    have f : twist R a b (ev q h) P = ev q h P := by
      by_cases hh : P ∈ Ioc a b
      · rw [twist_eq _ _ _ _ hh]
        rwa [le_antisymm hb hh.2] at rb
      · exact twist_out _ _ _ _ hh
    rw [f, ev, ev, m.1.2.2.1] at z
    exact add_left_cancel z
  have lg : loop (ev q g) := by
    apply (loop_criterion cg).mpr
    change ‖meanDir (ev q g)‖ ≤ _
    rw [eq]
    refine ((loop_criterion cf).mp m.1.2.2.2.2).trans ?_
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := P))]
      with t ht
    exact fun h k => k ((ez _ (Ioc_subset_Icc_self ht)).mpr (not_not.mp h))
  have massg : en (ev q g) = 1 := by
    refine Eq.trans ?_ m.1.2.2.2.1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pp.le]
    exact fun t ht => congrArg (· ^ 2) (enm t ht)
  have ma : minimal q g := by
    refine ⟨⟨pg,mg,zg,massg,lg⟩, ?_, ?_, ?_⟩ <;> rw [eg]
    · exact m.2.1
    · exact m.2.2.1
    · exact m.2.2.2
  have nz (t) (ht : t ∈ Ioo 0 L) : ev q g t ≠ 0 :=
    mt (ez _ ⟨ht.1.le, ht.2.le.trans arc.2.1⟩).mp (arc.2.2.1 _ ht)
  refine ⟨g,ma,⟨arc.1,arc.2.1,nz,?_⟩,ef⟩
  rcases arc.2.2.2 with ⟨rfl,n,mean⟩ | ⟨h0,z,_⟩
  · refine Or.inl ⟨rfl, fun t => ?_, eq.trans mean⟩
    obtain ⟨s,hs,e⟩ := (ev_per ma.1).exists_mem_Ico₀ pp t
    rw [e]
    exact mt (ez _ (Ico_subset_Icc_self hs)).mp (n s)
  · have z' (t) (ht : t ∈ Icc L P) :=
      (ez t ⟨(pi_pos.trans arc.1).le.trans ht.1, ht.2⟩).mpr (z t ht)
    have hq : q = 0 := by simpa [ev] using h0
    subst q
    exact Or.inr ⟨by simp [ev], z', saturated ma (pi_pos.trans arc.1) arc.2.1 nz z'⟩

omit [FiniteDimensional ℝ V] in
private lemma jets {F G : ℝ → V} {l r : ℝ} (hlr : l < r) {s : ℝ} (hs : s ∈ Icc l r)
    (df : ∀ x ∈ Icc l r, HasDerivAt F (deriv F x) x)
    (dg : ∀ x ∈ Icc l r, HasDerivAt G (deriv G x) x)
    {f g : V} (ddf : HasDerivAt (deriv F) f s) (ddg : HasDerivAt (deriv G) g s)
    (T : V →L[ℝ] V) (e : ∀ t ∈ Icc l r, G t = T (F t)) :
    deriv G s = T (deriv F s) ∧ g = T f := by
  have d (x) (hx : x ∈ Icc l r) : deriv G x = T (deriv F x) := by
    have d1 : HasDerivWithinAt G (T (deriv F x)) (Icc l r) x :=
      (T.hasFDerivAt.comp_hasDerivAt x (df x hx)).hasDerivWithinAt.congr e (e x hx)
    have hd := uniqueDiffOn_Icc hlr x hx
    exact ((dg x hx).hasDerivWithinAt.derivWithin hd).symm.trans (d1.derivWithin hd)
  have d2 : HasDerivWithinAt (deriv G) (T f) (Icc l r) s :=
    (T.hasFDerivAt.comp_hasDerivAt s ddf).hasDerivWithinAt.congr d (d s hs)
  have hd := uniqueDiffOn_Icc hlr s hs
  exact ⟨d s hs, (ddg.hasDerivWithinAt.derivWithin hd).symm.trans (d2.derivWithin hd)⟩

omit [FiniteDimensional ℝ V] in
private lemma matching {F G : ℝ → V} {a b s L k k' : ℝ} {u u' : V} (R : V ≃ₗᵢ[ℝ] V)
    (df : ∀ x ∈ Ioo 0 L, classicalAt F k u x)
    (dg : ∀ x ∈ Ioo 0 L, classicalAt G k' u' x)
    (hl : L ≤ P) (hs : s ∈ Ioo 0 L) (hab : a < b) (he : s = a ∨ s = b)
    (ra : R (F a) = F a) (rb : R (F b) = F b)
    (e : ∀ t ∈ Icc 0 P, G t = twist R a b F t) :
    R (deriv F s) = deriv F s ∧ R (rhs k u F s) = rhs k u F s := by
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  have side (l r : ℝ) (h1 : 0 < l) (h2 : r < L) (h3 : l < r) (h4 : s ∈ Icc l r)
      (A : V →L[ℝ] V) (h5 : ∀ t ∈ Icc l r, twist R a b F t = A (F t)) :
      deriv G s = A (deriv F s) ∧ rhs k' u' G s = A (rhs k u F s) := by
    have sub : Icc l r ⊆ Ioo 0 L := fun _ h => ⟨h1.trans_le h.1, h.2.trans_lt h2⟩
    exact jets h3 h4 (fun t ht => (df t (sub ht)).1) (fun t ht => (dg t (sub ht)).1)
      (df s hs).2 (dg s hs).2 A (fun t ht =>
        (e t ⟨(sub ht).1.le, (sub ht).2.le.trans hl⟩).trans (h5 t ht))
  have mid (t) (ht : t ∈ Icc a b) : twist R a b F t = T (F t) := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [twist_out _ _ _ _ (show a ∉ Ioc a b by simp)]
      exact ra.symm
    · exact twist_eq _ _ _ _ ⟨h,ht.2⟩
  have out (t) (ht : t ≤ a ∨ b ≤ t) : twist R a b F t = (ContinuousLinearMap.id ℝ V) (F t) := by
    by_cases h : t ∈ Ioc a b
    · have ht' := le_antisymm h.2 (ht.resolve_left h.1.not_ge)
      rw [twist_eq _ _ _ _ h, ht']
      exact rb
    · exact twist_out _ _ _ _ h
  have pair : (deriv G s = T (deriv F s) ∧ rhs k' u' G s = T (rhs k u F s)) ∧
      (deriv G s = deriv F s ∧ rhs k' u' G s = rhs k u F s) := by
    rcases he with h | h
    · obtain ⟨l,h1,h2⟩ := exists_between hs.1
      obtain ⟨r,h3,h4⟩ := exists_between (lt_min hs.2 (h.symm ▸ hab : s < b))
      exact ⟨side s r hs.1 (lt_min_iff.mp h4).1 h3 (left_mem_Icc.mpr h3.le) T
        (fun t ht => mid t ⟨by linarith [ht.1], ht.2.trans (lt_min_iff.mp h4).2.le⟩),
        side l s h1 hs.2 h2 (right_mem_Icc.mpr h2.le) (ContinuousLinearMap.id ℝ V)
          (fun t ht => out t (Or.inl (by linarith [ht.2])))⟩
    · obtain ⟨r,h1,h2⟩ := exists_between hs.2
      obtain ⟨l,h3,h4⟩ := exists_between (max_lt hs.1 (h.symm ▸ hab : a < s))
      exact ⟨side l s (max_lt_iff.mp h3).1 hs.2 h4 (right_mem_Icc.mpr h4.le) T
        (fun t ht => mid t ⟨(max_lt_iff.mp h3).2.le.trans ht.1, by linarith [ht.2]⟩),
        side s r hs.1 h2 h1 (left_mem_Icc.mpr h1.le) (ContinuousLinearMap.id ℝ V)
          (fun t ht => out t (Or.inr (by linarith [ht.1])))⟩
  exact ⟨pair.1.1.symm.trans pair.2.1, pair.1.2.symm.trans pair.2.2⟩

omit [FiniteDimensional ℝ V] in
private lemma normal_propagate {F : ℝ → V} {u n : V} {L s k : ℝ}
    (cf : Continuous F) (nz : ∀ t ∈ Ioo 0 L, F t ≠ 0)
    (d : ∀ t ∈ Ioo 0 L, classicalAt F k u t) (hs : s ∈ Ioo 0 L)
    (h0 : inner ℝ n (F s) = 0) (h1 : inner ℝ n (deriv F s) = 0)
    (h2 : inner ℝ n (rhs k u F s) = 0) :
    inner ℝ n u = 0 ∧ ∀ t ∈ Ioo 0 L, inner ℝ n (F t) = 0 ∧ inner ℝ n (deriv F t) = 0 := by
  have nu : inner ℝ n u = 0 := by
    have hv := norm_ne_zero_iff.mpr (nz s hs)
    simp only [rhs, force, sg, inner_sub_right, inner_neg_right, real_inner_smul_right, h0,
      mul_zero, neg_zero, sub_zero, zero_sub, neg_eq_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hv)
  let C := fun t => -k + ‖F t‖⁻¹ * inner ℝ (sg (F t)) u * ‖F t‖⁻¹
  have ci : ContinuousOn (fun t => ‖F t‖⁻¹) (Ioo 0 L) :=
    cf.norm.continuousOn.inv₀ fun s h => norm_ne_zero_iff.mpr (nz s h)
  have cc : ContinuousOn C (Ioo 0 L) :=
    continuousOn_const.add ((ci.mul ((ci.smul cf.continuousOn).inner continuousOn_const)).mul ci)
  refine ⟨nu, homogeneous (f := fun t => inner ℝ n (F t)) (g := fun t => inner ℝ n (deriv F t))
    cc ?_ hs h0 h1⟩
  intro t ht
  have df := (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t (d t ht).1
  have dg := (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t (d t ht).2
  refine ⟨df, dg.congr_deriv ?_⟩
  simp only [innerSL_apply_apply, rhs, force, sg, inner_sub_right, inner_neg_right,
    real_inner_smul_right, nu, C]
  ring

private lemma rigid {q u n : V} {h : ℝ → V} (m : minimal q h) {L : ℝ}
    (arc : arcData (ev q h) L) (cu : critical q h u) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ P)
    (hs : s ∈ Ioo 0 L) (he : s = a ∨ s = b)
    (za : inner ℝ n (ev q h a) = 0) (zb : inner ℝ n (ev q h b) = 0)
    (zc : inner ℝ n (∫ t in a..b, sg (ev q h t)) = 0) :
    inner ℝ n u = 0 ∧ ∀ t ∈ Ioo 0 L,
      inner ℝ n (ev q h t) = 0 ∧ inner ℝ n (deriv (ev q h) t) = 0 := by
  let K := (Submodule.span ℝ {n})ᗮ
  let R := K.reflection
  have fixes (w : V) : R w = w ↔ inner ℝ n w = 0 :=
    (Submodule.reflection_eq_self_iff (K := K) w).trans
      Submodule.mem_orthogonal_singleton_iff_inner_right
  have ra := (fixes _).mpr za
  have rb := (fixes _).mpr zb
  obtain ⟨g,mg,ag,e⟩ := twist_min m R arc ha hab hb ra rb ((fixes _).mpr zc)
  obtain ⟨v,cv⟩ := regular_multiplier mg ag
  have df := inside m.1 cu arc.2.1 arc.2.2.1
  have dg := inside mg.1 cv ag.2.1 ag.2.2.1
  obtain ⟨r1,r2⟩ := matching R df dg arc.2.1 hs hab he ra rb e
  have z0 : inner ℝ n (ev q h s) = 0 := by rcases he with rfl | rfl <;> assumption
  exact normal_propagate (ev_cont m.1.1 m.1.2.1 q) arc.2.2.1 df hs z0
    ((fixes _).mp r1) ((fixes _).mp r2)

/-- An integral proof of the double-tangent step, usable for any three projections.
    The scalar triple product of both tangents and the joining chord is symmetric
    in the two endpoints. Its average in one variable is a fixed linear form
    applied to the other tangent, so it vanishes for some distinct endpoints. -/
private def areaVec (e f g X Y : V) :=
  (inner ℝ f X * inner ℝ g Y - inner ℝ g X * inner ℝ f Y) • e +
  (inner ℝ g X * inner ℝ e Y - inner ℝ e X * inner ℝ g Y) • f +
  (inner ℝ e X * inner ℝ f Y - inner ℝ f X * inner ℝ e Y) • g

private lemma zero_inside {f : ℝ → ℝ} (cf : Continuous f) {a b : ℝ} (h : a < b)
    (hz : (∫ t in a..b, f t) = 0) : ∃ t ∈ Ioo a b, f t = 0 := by
  by_contra! hn
  have hp : ∃ t ∈ Ioo a b, f t ≤ 0 := by
    by_contra! hh
    exact hz.not_gt (intervalIntegral_pos_of_pos_on (cf.intervalIntegrable _ _) hh h)
  have hm : ∃ t ∈ Ioo a b, 0 ≤ f t := by
    by_contra! hh
    have hi := intervalIntegral_pos_of_pos_on (cf.neg.intervalIntegrable _ _)
      (fun t ht => neg_pos.mpr (hh t ht)) h
    change 0 < ∫ t in a..b, -f t at hi
    rw [intervalIntegral.integral_neg, hz] at hi
    linarith
  obtain ⟨s, hs, h1⟩ := hp
  obtain ⟨t, ht, h2⟩ := hm
  obtain ⟨x, hx, he⟩ := isPreconnected_Ioo.intermediate_value hs ht cf.continuousOn
    (show (0 : ℝ) ∈ Icc (f s) (f t) from ⟨h1,h2⟩)
  exact hn _ hx he

private lemma double_contact {T : ℝ → V} (ct : Continuous T) (pt : Periodic T P)
    (zt : (∫ t in (0 : ℝ)..P, T t) = 0) (e f g : V) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P ∧ (0 < a ∨ b < P) ∧
      inner ℝ (T a) (areaVec e f g (T b) (∫ t in (0 : ℝ)..b, T t)) +
      inner ℝ (T b) (areaVec e f g (T a) (∫ t in (0 : ℝ)..a, T t)) = 0 := by
  let Z := fun t => ∫ x in (0 : ℝ)..t, T x
  have cz : Continuous Z := continuous_primitive (fun a b => ct.intervalIntegrable a b) 0
  have pz : Periodic Z P := by
    intro t
    unfold Z
    rw [pt.intervalIntegral_add_eq_add 0 t (fun a b => ct.intervalIntegrable a b),
      zero_add, zt, add_zero]
  let K := fun t => areaVec e f g (T t) (Z t)
  have ck : Continuous K := by unfold K areaVec; fun_prop
  have pk : Periodic K P := fun t => by simp only [K, pt t, pz t]
  let B := ∫ t in (0 : ℝ)..P, K t
  have pair (v : V) {X : ℝ → V} (cx : Continuous X) :
      (∫ t in (0 : ℝ)..P, inner ℝ v (X t)) = inner ℝ v (∫ t in (0 : ℝ)..P, X t) :=
    (innerSL ℝ v).intervalIntegral_comp_comm (cx.intervalIntegrable _ _)
  have eq : (∫ t in (0 : ℝ)..P, inner ℝ B (T t)) = 0 := by
    rw [pair B ct, zt, inner_zero_right]
  obtain ⟨a,ha,za⟩ := zero_inside (continuous_const.inner ct) pp eq
  let D := fun t => inner ℝ (T a) (K t) + inner ℝ (K a) (T t)
  have cd : Continuous D := (continuous_const.inner ck).add (continuous_const.inner ct)
  have pd : Periodic D P := fun t => by simp only [D, pt t, pk t]
  have dz : (∫ t in a..a + P, D t) = 0 := by
    rw [pd.intervalIntegral_add_eq a 0, zero_add]
    unfold D
    rw [intervalIntegral.integral_add ((continuous_const.inner ck).intervalIntegrable _ _)
      ((continuous_const.inner ct).intervalIntegrable _ _), pair _ ck, pair _ ct, zt,
      inner_zero_right, add_zero, real_inner_comm]
    exact za
  obtain ⟨b,hb,zb⟩ := zero_inside cd (lt_add_of_pos_right a pp) dz
  by_cases hbp : b ≤ P
  · refine ⟨a, b, ha.1.le, hb.1, hbp, Or.inl ha.1, ?_⟩
    change inner ℝ (T a) (K b) + inner ℝ (T b) (K a) = 0
    rw [real_inner_comm (K a)]
    exact zb
  · have z : D (b - P) = 0 := by rw [← pd (b - P), sub_add_cancel, zb]
    refine ⟨b - P, a, by linarith, by linarith [hb.2], ha.2.le, Or.inr ha.2, ?_⟩
    change inner ℝ (T (b - P)) (K a) + inner ℝ (T a) (K (b - P)) = 0
    rw [add_comm, real_inner_comm (K a)]
    exact z

omit [FiniteDimensional ℝ V] in
private lemma det_normal (e f g X Y U W : V)
    (h : inner ℝ X (areaVec e f g Y W) + inner ℝ Y (areaVec e f g X U) = 0) :
    ∃ p q r : ℝ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) ∧
      inner ℝ (p • e + q • f + r • g) X = 0 ∧
      inner ℝ (p • e + q • f + r • g) Y = 0 ∧
      inner ℝ (p • e + q • f + r • g) (W - U) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![inner ℝ e X, inner ℝ f X, inner ℝ g X;
       inner ℝ e Y, inner ℝ f Y, inner ℝ g Y;
       inner ℝ e (W - U), inner ℝ f (W - U), inner ℝ g (W - U)]
  have hd : M.det = 0 := by
    simp only [areaVec, inner_add_right, real_inner_smul_right,
      real_inner_comm e X, real_inner_comm f X, real_inner_comm g X,
      real_inner_comm e Y, real_inner_comm f Y, real_inner_comm g Y] at h
    rw [Matrix.det_fin_three]
    simp [M, inner_sub_right]
    linear_combination h
  obtain ⟨v, nv, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M] at e0 e1 e2
  refine ⟨v 0,v 1,v 2,?_,?_,?_,?_⟩
  · by_contra! he
    apply nv
    funext i
    fin_cases i <;> simp [he.1, he.2.1, he.2.2]
  · simp only [inner_add_left, real_inner_smul_left]
    linarith
  · simp only [inner_add_left, real_inner_smul_left]
    linarith
  · simp only [inner_add_left, real_inner_smul_left]
    linarith

private lemma chord {q u : V} {h : ℝ → V} (m : minimal q h) {L : ℝ}
    (arc : arcData (ev q h) L) (cu : critical q h u) (e f g : V) :
    ∃ p r s : ℝ, (p ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) ∧
      inner ℝ (p • e + r • f + s • g) u = 0 ∧
      ∀ t ∈ Ioo 0 L, inner ℝ (p • e + r • f + s • g) (ev q h t) = 0 ∧
        inner ℝ (p • e + r • f + s • g) (deriv (ev q h) t) = 0 := by
  let F := ev q h
  let T := fun t => sg (F t)
  let Z := fun b => ∫ t in (0 : ℝ)..b, T t
  have cf : Continuous F := ev_cont m.1.1 m.1.2.1 _
  have contact : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P ∧
      (∃ t ∈ Ioo 0 L, t = a ∨ t = b) ∧
      inner ℝ (T a) (areaVec e f g (T b) (Z b)) +
      inner ℝ (T b) (areaVec e f g (T a) (Z a)) = 0 := by
    rcases arc.2.2.2 with ⟨rfl,n,mean⟩ | ⟨h0,_⟩
    · have ct : Continuous T :=
        (cf.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (n t))).smul cf
      have pt : Periodic T P := (ev_per m.1).comp sg
      obtain ⟨a,b,ha,hab,hb,he,hh⟩ := double_contact ct pt mean e f g
      refine ⟨a,b,ha,hab,hb,?_,hh⟩
      rcases he with he | he
      · exact ⟨a,⟨he,hab.trans_le hb⟩,Or.inl rfl⟩
      · exact ⟨b,⟨ha.trans_lt hab,he⟩,Or.inr rfl⟩
    · obtain ⟨t,ht,ht'⟩ := exists_between (pi_pos.trans arc.1)
      refine ⟨0,t,le_rfl,ht,ht'.le.trans arc.2.1,⟨t,⟨ht,ht'⟩,Or.inr rfl⟩,?_⟩
      have ez : T 0 = 0 := by simp [T, F, h0, sg]
      simp [ez, areaVec]
  obtain ⟨a,b,ha,hab,hb,⟨t,ht,he⟩,hh⟩ := contact
  obtain ⟨p,r,s,nn,h1,h2,h3⟩ := det_normal _ _ _ _ _ _ _ hh
  let w := p • e + r • f + s • g
  have fix (x : ℝ) (hz : inner ℝ w (T x) = 0) : inner ℝ w (F x) = 0 := by
    have hi := congrArg (fun v => inner ℝ w v) (unsign (F x))
    change inner ℝ w (‖F x‖ • T x) = inner ℝ w (F x) at hi
    rw [← hi, real_inner_smul_right, hz, mul_zero]
  have it : IntervalIntegrable T volume 0 P :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pp.le).mpr (sg_int cf)
  have ie : (∫ s in a..b, T s) = Z b - Z a := by
    have ia := it.mono_set (c := 0) (d := a) (by
      rw [uIcc_of_le ha, uIcc_of_le pp.le]; exact Icc_subset_Icc le_rfl (hab.le.trans hb))
    have ib := it.mono_set (c := a) (d := b) (by
      rw [uIcc_of_le hab.le, uIcc_of_le pp.le]; exact Icc_subset_Icc ha hb)
    unfold Z
    rw [← integral_add_adjacent_intervals ia ib]
    abel
  refine ⟨p,r,s,nn,rigid m arc cu ha hab hb ht he (fix _ h1) (fix _ h2) ?_⟩
  exact (congrArg (inner ℝ w) ie).trans h3

private lemma nonzero_multiplier {q u : V} {h : ℝ → V} {L : ℝ}
    (m : minimal q h) (arc : arcData (ev q h) L) (cu : critical q h u) :
    u ≠ 0 := by
  intro h0
  subst u
  have hp := m.2.1
  have hl := m.2.2.1
  have free (t : ℝ) (d : classicalAt (ev q h) (en h) 0 t) :
      HasDerivAt (ev q h) (deriv (ev q h) t) t ∧
      HasDerivAt (deriv (ev q h)) (-(√(en h) ^ 2) • ev q h t) t :=
    ⟨d.1, by simpa [rhs, force, sq_sqrt hp.le] using d.2⟩
  have cf := ev_cont m.1.1 m.1.2.1 q
  have sd : √(en h) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hl)
  rcases arc.2.2.2 with ⟨_,n,_⟩ | ⟨z0,z,_⟩
  · exact no_free (G := deriv (ev q h)) arc cf (ev_per m.1) (sqrt_pos.mpr hp) sd
      (fun t _ => free t (global_regular m n cu t))
  · exact no_free (G := deriv (ev q h)) arc cf (ev_per m.1) (sqrt_pos.mpr hp) sd
      (fun t ht => free t (inside m.1 cu arc.2.1 arc.2.2.1 t
        (ht.resolve_right (fun n => n 0 z0))))

omit [FiniteDimensional ℝ V] in
private lemma unit_hyperplane (e : V) (he : ‖e‖ = 1) {w : V} (hw : w ≠ 0)
    (h : force e w ≠ 0) : w - inner ℝ e w • e ≠ 0 := by
  intro hz
  let c := inner ℝ e w
  have eq : w = c • e := sub_eq_zero.mp hz
  have cn : c ≠ 0 := by
    intro hn
    exact hw (by rw [eq, hn, zero_smul])
  have hn : ‖w‖ ^ 2 = c ^ 2 := by rw [eq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hc : inner ℝ w e = c := real_inner_comm e w
  have e' : inner ℝ (sg w) e • sg w = e := by
    rw [sg, real_inner_smul_left, hc, smul_smul]
    calc
      _ = (‖w‖⁻¹ * c * ‖w‖⁻¹ * c) • e := by
        conv_rhs => rw [mul_smul, ← eq]
      _ = e := by
        rw [show ‖w‖⁻¹ * c * ‖w‖⁻¹ * c = 1 by
          have hne := norm_ne_zero_iff.mpr hw
          field_simp
          nlinarith, one_smul]
  exact h (by rw [force, e', sub_self, smul_zero])

private lemma plane {q u : V} {h : ℝ → V} {L : ℝ} (m : minimal q h)
    (arc : arcData (ev q h) L) (cu : critical q h u) (un : u ≠ 0) :
    ∃ f : V, ‖f‖ = 1 ∧ inner ℝ (sg u) f = 0 ∧
      ∀ t ∈ Ioo 0 L, ∀ w ∈ ({ev q h t, deriv (ev q h) t} : Set V),
        w = inner ℝ (sg u) w • sg u + inner ℝ f w • f := by
  let F := ev q h
  let e := sg u
  have he : ‖e‖ = 1 := sg_unit un
  have ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  obtain ⟨x,hx,hn⟩ := arc_nondegenerate arc (ev_cont m.1.1 m.1.2.1 _) ne
  let y := F x - inner ℝ e (F x) • e
  have ny : y ≠ 0 := unit_hyperplane e he (arc.2.2.1 _ hx) hn
  let f := sg y
  have hf : ‖f‖ = 1 := sg_unit ny
  have ee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have ff : inner ℝ f f = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have ef : inner ℝ e f = 0 := by
    have ey : inner ℝ e y = 0 := by
      unfold y
      rw [inner_sub_right, real_inner_smul_right, ee, mul_one, sub_self]
    rw [show f = ‖y‖⁻¹ • y from rfl, real_inner_smul_right, ey, mul_zero]
  have fe : inner ℝ f e = 0 := (real_inner_comm e f).trans ef
  refine ⟨f,hf,ef,fun t ht w hw => ?_⟩
  let z := w - (inner ℝ e w • e + inner ℝ f w • f)
  suffices z = 0 from sub_eq_zero.mp this
  have ze : inner ℝ z e = 0 := by
    simp only [z, inner_sub_left, inner_add_left, real_inner_smul_left, ee, fe]
    rw [real_inner_comm e w]
    ring
  have zf : inner ℝ z f = 0 := by
    simp only [z, inner_sub_left, inner_add_left, real_inner_smul_left, ff, ef]
    rw [real_inner_comm f w]
    ring
  obtain ⟨p,r,s,nt,hu,all⟩ := chord m arc cu e f z
  let N := p • e + r • f + s • z
  have hNe : inner ℝ N e = 0 := by
    rw [show e = ‖u‖⁻¹ • u from rfl, real_inner_smul_right, show inner ℝ N u = 0 from hu, mul_zero]
  have hNf : inner ℝ N f = 0 := by
    have ny' : inner ℝ N y = 0 := by
      unfold y
      rw [inner_sub_right, real_inner_smul_right, hNe, mul_zero, sub_zero]
      exact (all x hx).1
    rw [show f = ‖y‖⁻¹ • y from rfl, real_inner_smul_right, ny', mul_zero]
  have hNz : inner ℝ N z = 0 := by
    have hw' : inner ℝ N w = 0 := by
      rcases (show w = F t ∨ w = deriv F t from hw) with rfl | rfl
      · exact (all t ht).1
      · exact (all t ht).2
    unfold z
    rw [inner_sub_right, hw', inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hNe, hNf]
    ring
  have ep : p = 0 := by
    simpa only [N, inner_add_left, real_inner_smul_left, ee, fe, ze, mul_one, mul_zero,
      add_zero] using hNe
  have er : r = 0 := by
    simpa only [N, inner_add_left, real_inner_smul_left, ef, ff, zf, mul_one, mul_zero,
      zero_add, add_zero] using hNf
  have sn := (nt.resolve_left (not_not.mpr ep)).resolve_left (not_not.mpr er)
  simp only [N,ep,er,zero_smul,zero_add,real_inner_smul_left] at hNz
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hNz).resolve_left sn)

end OvalDirect

open OvalDirect

theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R2.H2 := by
  intro m hm V p2 mu eval energy sign admissible fc γ cg pg ug φ cf pf hlt
  obtain ⟨q, h, hmin⟩ := direct_method (initial cg pg ug cf pf hlt)
  obtain ⟨r, g, L, mg, arc⟩ := extremal hmin
  obtain ⟨u, cu⟩ := regular_multiplier mg arc
  have un := nonzero_multiplier mg arc cu
  obtain ⟨v,hv,huv,pl⟩ := plane mg arc cu un
  have diff (s) (ds : classicalAt (ev r g) (en g) u s) :
      HasDerivAt (deriv (ev r g))
        (-(en g • ev r g s) - OvalDirect.force (‖u‖ • sg u) (ev r g s)) s := by
    rw [unsign]
    exact ds.2
  refine ⟨r,g,deriv (ev r g),sg u,v,‖u‖,L, mg.1, mg.2.1, mg.2.2.1, mg.2.2.2,
    sg_unit un,hv,huv,norm_pos_iff.mpr un,arc.1,arc.2.1,?_,?_⟩
  · intro s hs
    have ds := inside mg.1 cu arc.2.1 arc.2.2.1 s hs
    exact ⟨arc.2.2.1 _ hs,ds.1,diff s ds,pl s hs _ (Or.inl rfl),pl s hs _ (Or.inr rfl)⟩
  · rcases arc.2.2.2 with ⟨hL,n,mean⟩ | ⟨z0,z,_⟩
    · have d := global_regular mg n cu
      exact Or.inl ⟨hL,n,per_deriv (ev_per mg.1) (fun t => (d t).1.differentiableAt),
        fun s => ⟨(d s).1,diff s (d s)⟩,mean⟩
    · exact Or.inr ⟨z0,z,close_direction mg cu un arc z⟩
