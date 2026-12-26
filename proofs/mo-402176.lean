import OMAStatements.S_mo_402176
import Mathlib

open Filter Topology MeasureTheory OMA.S_mo_402176
open scoped ContDiff

namespace Aux402176

/-! ### Smooth division -/

lemma param_smooth (n : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : (ℝ × ℝ) × ℝ → E), ContDiff ℝ ∞ f →
    ContDiff ℝ n (fun p => ∫ t in (0 : ℝ)..1, f (p, t)) := by
  induction n with
  | zero =>
    intro E _ _ _ f hf
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p t => f (p, t)) (by exact hf.continuous) 0 1
  | succ n ih =>
    intro E _ _ _ f hf
    have hfd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
        (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) := by
      have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hf).2
      exact h1.clm_comp contDiff_const
    have hd : ∀ q, HasFDerivAt f (fderiv ℝ f q) q := fun q =>
      ((hf.differentiable (by simp)) q).hasFDerivAt
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun p => ∫ t in (0 : ℝ)..1,
      (fderiv ℝ f (p, t)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ), ih _ hfd, fun p => ?_⟩
    obtain ⟨C, hC⟩ := ((isCompact_closedBall p 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ).exists_bound_of_continuousOn hfd.continuous.continuousOn
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun p t => f (p, t))
      (F' := fun p t => (fderiv ℝ f (p, t)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ))
      (bound := fun _ => C) (Metric.closedBall_mem_nhds p one_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun q =>
        (hf.continuous.comp (Continuous.prodMk_right q)).aestronglyMeasurable
    · exact (hf.continuous.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
    · exact (hfd.continuous.comp (Continuous.prodMk_right p)).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht x hx => hC (x, t) ⟨hx, ?_⟩
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t _ x _ => ?_
      have h2 : HasFDerivAt (fun x : ℝ × ℝ => (x, t)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) x :=
        hasFDerivAt_prodMk_left x t
      exact (hd (x, t)).comp x h2

lemma hadamard2 (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ x y, φ (x, y) = φ (x, 0) + y * ψ (x, y) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.1 hφ).2
  let f : (ℝ × ℝ) × ℝ → ℝ := fun q => fderiv ℝ φ (q.1.1, q.2 * q.1.2) (0, 1)
  have hf : ContDiff ℝ ∞ f := by
    have h3 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2 * q.1.2)) := by fun_prop
    exact (h1.comp h3).clm_apply contDiff_const
  refine ⟨fun p => ∫ t in (0 : ℝ)..1, f (p, t),
    contDiff_infty.2 fun n => param_smooth n f hf, fun x y => ?_⟩
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x, t * y)) (y * f ((x, y), t)) t := by
    intro t
    have h4 : HasDerivAt (fun t : ℝ => (x, t * y)) ((0 : ℝ), y) t := by
      have := (hasDerivAt_id t).mul_const y
      simpa using (hasDerivAt_const t x).prodMk this
    have h5 := ((hφ.differentiable (by simp)) (x, t * y)).hasFDerivAt.comp_hasDerivAt t h4
    have h6 : ((0 : ℝ), y) = y • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [h6, map_smul, smul_eq_mul] at h5
    exact h5
  have hint : IntervalIntegrable (fun t => y * f ((x, y), t)) volume 0 1 :=
    (continuous_const.mul (hf.continuous.comp (Continuous.prodMk_right _))).intervalIntegrable _ _
  have h7 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hint
  rw [intervalIntegral.integral_const_mul] at h7
  simp only [one_mul, zero_mul] at h7
  change φ (x, y) = φ (x, 0) + y * ∫ t in (0 : ℝ)..1, f ((x, y), t)
  linarith

lemma hadamard1 (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ x, g x = g 0 + x * k x := by
  obtain ⟨ψ, h1, h2⟩ := hadamard2 (fun p => g p.2) (hg.comp contDiff_snd)
  refine ⟨fun x => ψ (0, x), h1.comp (contDiff_const.prodMk contDiff_id), fun x => h2 0 x⟩

lemma expand (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (N : ℕ) :
    ∃ (c : ℕ → ℝ → ℝ) (R : ℝ × ℝ → ℝ), (∀ b, ContDiff ℝ ∞ (c b)) ∧ ContDiff ℝ ∞ R ∧
      ∀ x y, φ (x, y) = ∑ b ∈ Finset.range N, c b x * y ^ b + y ^ N * R (x, y) := by
  induction N with
  | zero => exact ⟨fun _ _ => 0, φ, fun _ => contDiff_const, hφ, fun x y => by simp⟩
  | succ N ih =>
    obtain ⟨c, R, hc, hR, h⟩ := ih
    obtain ⟨ψ, h1, h2⟩ := hadamard2 R hR
    refine ⟨fun b x => if b = N then R (x, 0) else c b x, ψ, fun b => ?_, h1, fun x y => ?_⟩
    · by_cases hb : b = N
      · simp only [hb, if_true]
        exact hR.comp (contDiff_id.prodMk contDiff_const)
      · simp only [hb, if_false]
        exact hc b
    · rw [Finset.sum_range_succ, h x y, h2 x y]
      have : ∑ b ∈ Finset.range N, (if b = N then R (x, 0) else c b x) * y ^ b =
          ∑ b ∈ Finset.range N, c b x * y ^ b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [if_neg (Finset.mem_range.1 hb).ne]
      rw [this]
      simp only [if_true]
      ring

/-! ### Calculus of poles -/

lemma pole_congr {k : ℕ} {F G : ℝ → ℝ} (h : ∀ x, x ≠ 0 → F x = G x) (hG : PoleLE k G) :
    PoleLE k F := by
  obtain ⟨g, h1, h2⟩ := hG
  exact ⟨g, h1, fun x hx => (h x hx).trans (h2 x hx)⟩

lemma pole_mul {k : ℕ} {F a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hF : PoleLE k F) :
    PoleLE k (fun x => a x * F x) := by
  obtain ⟨g, h1, h2⟩ := hF
  exact ⟨fun x => a x * g x, ha.mul h1, fun x hx => by simp only [h2 x hx]; ring⟩

lemma pole_add {k : ℕ} {F G : ℝ → ℝ} (hF : PoleLE k F) (hG : PoleLE k G) :
    PoleLE k (fun x => F x + G x) := by
  obtain ⟨g, h1, h2⟩ := hF
  obtain ⟨g', h1', h2'⟩ := hG
  exact ⟨fun x => g x + g' x, h1.add h1', fun x hx => by simp only [h2 x hx, h2' x hx]; ring⟩

lemma pole_zero {k : ℕ} : PoleLE k (fun _ => 0) :=
  ⟨fun _ => 0, contDiff_const, fun x _ => by simp⟩

lemma pole_sum {ι : Type} (s : Finset ι) {k : ℕ} {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, PoleLE k (F i)) :
    PoleLE k (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pole_zero
  | insert i s hi ih =>
    refine pole_congr (fun x _ => Finset.sum_insert hi) (pole_add (h i (by simp)) (ih ?_))
    exact fun j hj => h j (by simp [hj])

lemma pole_mono {k l : ℕ} (hkl : k ≤ l) {F : ℝ → ℝ} (hF : PoleLE k F) : PoleLE l F := by
  obtain ⟨g, h1, h2⟩ := hF
  refine ⟨fun x => x ^ (l - k) * g x, (contDiff_id.pow _).mul h1, fun x hx => ?_⟩
  rw [h2 x hx, div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx)]
  have : x ^ l = x ^ (l - k) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hkl]
  rw [this]; simp only [id]; ring

lemma pole_cont {k : ℕ} {F : ℝ → ℝ} (hF : PoleLE k F) : ContinuousOn F {0}ᶜ := by
  obtain ⟨g, h1, h2⟩ := hF
  refine ContinuousOn.congr (f := fun x => g x / x ^ k) ?_ (fun x hx => h2 x hx)
  exact h1.continuous.continuousOn.div (continuous_pow k).continuousOn
    fun x hx => pow_ne_zero _ hx

lemma pole_div {k n : ℕ} {F : ℝ → ℝ} (hF : PoleLE k (fun x => x ^ n * F x)) :
    PoleLE (n + k) F := by
  obtain ⟨g, h1, h2⟩ := hF
  refine ⟨g, h1, fun x hx => ?_⟩
  have := h2 x hx
  have hn := pow_ne_zero n hx
  have hk := pow_ne_zero k hx
  rw [pow_add]
  field_simp at this ⊢
  linarith

/-! ### Integrals outside a neighbourhood of zero -/

lemma int_away {f : ℝ → ℝ} (hf : ContinuousOn f {0}ᶜ) {R : ℝ} (hR : ∀ x, R ≤ |x| → f x = 0)
    {ε : ℝ} (hε : 0 < ε) {s : Set ℝ} (hs : ∀ x ∈ s, ε ≤ |x|) : IntegrableOn f s := by
  have h1 : IntegrableOn f (Set.Icc (-R) (-ε) ∪ Set.Icc ε R) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.union isCompact_Icc) (hf.mono ?_)
    rintro x (hx | hx) h0 <;> rw [Set.mem_singleton_iff] at h0 <;> subst h0
    · linarith [hx.2]
    · linarith [hx.1]
  have h2 : IntegrableOn f {x | R ≤ |x|} := by
    refine (integrableOn_zero (ε' := ℝ)).congr_fun (fun x hx => (hR x hx).symm) ?_
    exact measurableSet_le measurable_const measurable_abs
  refine (h1.union h2).mono_set fun x hx => ?_
  by_cases hxR : R ≤ |x|
  · exact Or.inr hxR
  · push Not at hxR
    have h3 := hs x hx
    left
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at h3 hxR
      exact Or.inr ⟨h3, hxR.le⟩
    · rw [abs_of_nonpos h] at h3 hxR
      exact Or.inl ⟨by linarith, by linarith⟩

lemma meas_tube (ε : ℝ) : MeasurableSet {x : ℝ | ε < |x|} :=
  measurableSet_lt measurable_const measurable_abs

lemma conv_one {T : ℝ → ℝ} (hT : PoleLE 1 T) {R : ℝ} (hR : ∀ x, R ≤ |x| → T x = 0) :
    ∃ L : ℝ, Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε < |x|}, T x) (𝓝[>] 0) (𝓝 L) := by
  have hTc := pole_cont hT
  obtain ⟨g, hg, hTg⟩ := hT
  obtain ⟨k, hk, hk'⟩ := hadamard1 (fun x => g x - g (-x)) (hg.sub (hg.comp contDiff_neg))
  have hk2 : ∀ x, 0 < x → T x + T (-x) = k x := by
    intro x hx
    have := hk' x
    simp only [neg_zero, sub_self, zero_add] at this
    rw [hTg x hx.ne', hTg (-x) (by simpa using hx.ne'), pow_one, pow_one]
    field_simp
    linarith
  set R' := max R 1 with hR'
  have hcont : Continuous fun ε : ℝ => ∫ x in R'..ε, k x :=
    intervalIntegral.continuous_primitive (fun a b => hk.continuous.intervalIntegrable a b) R'
  refine ⟨-∫ x in R'..0, k x, ?_⟩
  have h1 : Tendsto (fun ε : ℝ => -∫ x in R'..ε, k x) (𝓝[>] 0) (𝓝 (-∫ x in R'..0, k x)) :=
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).neg
  refine h1.congr' ?_
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [hev] with ε hε
  have hset : {x : ℝ | ε < |x|} = Set.Ioi ε ∪ Set.Iio (-ε) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hi1 : IntegrableOn T (Set.Ioi ε) := int_away hTc hR hε.1 fun x hx =>
    (le_of_lt hx).trans (le_abs_self x)
  have hi2 : IntegrableOn T (Set.Iio (-ε)) := int_away hTc hR hε.1 fun x hx => by
    have : x < -ε := hx
    exact le_trans (by linarith) (neg_le_abs x)
  have hneg : ContinuousOn (fun x => T (-x)) {0}ᶜ :=
    hTc.comp continuous_neg.continuousOn fun x hx => by simpa using hx
  have hi3 : IntegrableOn (fun x => T (-x)) (Set.Ioi ε) :=
    int_away hneg (R := R) (fun x hx => hR _ (by rwa [abs_neg])) hε.1 fun x hx =>
      (le_of_lt hx).trans (le_abs_self x)
  have hdis : Disjoint (Set.Ioi ε) (Set.Iio (-ε)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    have h1' : ε < x := h1
    have h2' : x < -ε := h2
    linarith [hε.1]
  rw [hset, setIntegral_union hdis measurableSet_Iio hi1 hi2, ← integral_Iic_eq_integral_Iio,
    ← integral_comp_neg_Ioi, ← integral_add hi1 hi3, ← intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le (hε.2.le.trans (le_max_right _ _))]
  have hsp : Set.Ioi ε = Set.Ioc ε R' ∪ Set.Ioi R' :=
    (Set.Ioc_union_Ioi_eq_Ioi (hε.2.le.trans (le_max_right _ _))).symm
  have hz : ∀ x ∈ Set.Ioi R', T x + T (-x) = 0 := by
    intro x hx
    have hx' : R' < x := hx
    have hRx : R ≤ |x| := ((le_max_left _ _).trans hx'.le).trans (le_abs_self x)
    rw [hR x hRx, hR (-x) (by rwa [abs_neg]), add_zero]
  have hi4 : IntegrableOn (fun x => T x + T (-x)) (Set.Ioi ε) := hi1.add hi3
  rw [hsp, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi4.mono_set (by rw [hsp]; exact Set.subset_union_left))
    (hi4.mono_set (by rw [hsp]; exact Set.subset_union_right)),
    setIntegral_congr_fun measurableSet_Ioi hz, integral_zero, add_zero]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  exact (hk2 x (hε.1.trans hx.1)).symm

/-- A lower bound for the integral over a dyadic shell. -/
lemma shell {f : ℝ → ℝ} {c a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s) (hsub : Set.Ioc a (2 * a) ⊆ s) (h0 : ∀ x ∈ s, 0 ≤ f x)
    (hc : ∀ x ∈ Set.Ioc a (2 * a), c ≤ f x) : c * a ≤ ∫ x in s, f x := by
  have h1 : ∫ x in Set.Ioc a (2 * a), f x ≤ ∫ x in s, f x :=
    setIntegral_mono_set hf ((ae_restrict_iff' hs).2 (Eventually.of_forall h0))
      hsub.eventuallyLE
  have h2 : ∫ _ in Set.Ioc a (2 * a), c ≤ ∫ x in Set.Ioc a (2 * a), f x :=
    setIntegral_mono_on (by simp) (hf.mono_set hsub) measurableSet_Ioc hc
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at h2
  nlinarith

lemma near {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 ≠ 0) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x, |x| ≤ δ → g 0 ^ 2 / 2 ≤ g 0 * g x := by
  have h1 : Tendsto (fun x => g 0 * g x) (𝓝 0) (𝓝 (g 0 * g 0)) :=
    ((continuous_const.mul hg).tendsto 0)
  have h2 : g 0 ^ 2 / 2 < g 0 * g 0 := by nlinarith [sq_pos_of_ne_zero h0]
  have h3 := h1.eventually (lt_mem_nhds h2)
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun x hx => (h4 ?_).le⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  have := hx.trans (min_le_left _ _)
  linarith

/-- If all moments converge, the pole is simple. -/
lemma simple_of_conv {χ : ℝ → ℝ} (hχ : Continuous χ) (h1 : ∀ x, |x| ≤ 1 → χ x = 1)
    (h2 : ∀ x, 2 ≤ |x| → χ x = 0) (k : ℕ) : ∀ S : ℝ → ℝ, PoleLE k S →
    (∀ r : ℕ, ∃ L : ℝ, Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε < |x|}, χ x * x ^ r * S x)
      (𝓝[>] 0) (𝓝 L)) → PoleLE 1 S := by
  induction k with
  | zero => exact fun S h _ => pole_mono zero_le_one h
  | succ K ih =>
    intro S hS hconv
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK; simpa using hS
    have hSc := pole_cont hS
    obtain ⟨g, hg, hSg⟩ := hS
    by_cases h0 : g 0 = 0
    · obtain ⟨g1, h3, h4⟩ := hadamard1 g hg
      refine ih S ⟨g1, h3, fun x hx => ?_⟩ hconv
      rw [hSg x hx, h4 x, h0, zero_add, pow_succ]
      field_simp
    exfalso
    obtain ⟨r, q, hq, hrq⟩ : ∃ r q : ℕ, 1 ≤ q ∧ K + 1 = r + 2 * q := by
      rcases Nat.even_or_odd' (K + 1) with ⟨q, hq | hq⟩
      · exact ⟨0, q, by omega, by omega⟩
      · exact ⟨1, q, by omega, by omega⟩
    obtain ⟨L, hL⟩ := hconv r
    obtain ⟨δ, hδ, hδ1, hnear⟩ := near hg.continuous h0
    set f : ℝ → ℝ := fun x => χ x * x ^ r * S x with hf
    have hfc : ContinuousOn f {0}ᶜ :=
      (hχ.mul (continuous_pow r)).continuousOn.mul hSc
    have hfz : ∀ x, 2 ≤ |x| → f x = 0 := fun x hx => by simp [hf, h2 x hx]
    have hL2 : Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | 2 * ε < |x|}, f x) (𝓝[>] 0) (𝓝 L) := by
      refine hL.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 (2 * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : (0 : ℝ) < ε := hε
        simpa using this
    have hd := (hL.sub hL2).const_mul (g 0)
    rw [sub_self, mul_zero] at hd
    have hc : 0 < g 0 ^ 2 / 8 := by positivity
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (δ / 2) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨ε, h5, hε⟩ := ((hd.eventually (gt_mem_nhds hc)).and hev).exists
    refine absurd h5 (not_lt.2 ?_)
    have hsplit : {x : ℝ | ε < |x|} = {x : ℝ | ε < |x| ∧ |x| ≤ 2 * ε} ∪ {x : ℝ | 2 * ε < |x|} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union]
      constructor
      · intro h
        rcases le_or_gt |x| (2 * ε) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h'
      · rintro (h | h)
        · exact h.1
        · linarith [hε.1]
    have hms : MeasurableSet {x : ℝ | ε < |x| ∧ |x| ≤ 2 * ε} :=
      (meas_tube ε).inter (measurableSet_le measurable_abs measurable_const)
    have hi1 : IntegrableOn f {x : ℝ | ε < |x| ∧ |x| ≤ 2 * ε} :=
      int_away hfc hfz hε.1 fun x hx => hx.1.le
    have hi2 : IntegrableOn f {x : ℝ | 2 * ε < |x|} :=
      int_away hfc hfz (ε := 2 * ε) (by linarith [hε.1]) fun x hx => le_of_lt hx
    have hdis : Disjoint {x : ℝ | ε < |x| ∧ |x| ≤ 2 * ε} {x : ℝ | 2 * ε < |x|} := by
      rw [Set.disjoint_left]
      intro x h h'
      have h'' : 2 * ε < |x| := h'
      linarith [h.2]
    have heq : g 0 * ((∫ x in {x : ℝ | ε < |x|}, f x) - ∫ x in {x : ℝ | 2 * ε < |x|}, f x) =
        ∫ x in {x : ℝ | ε < |x| ∧ |x| ≤ 2 * ε}, g 0 * f x := by
      rw [hsplit, setIntegral_union hdis (meas_tube _) hi1 hi2, integral_const_mul]
      ring
    have hval : ∀ x, ε < |x| → |x| ≤ 2 * ε → g 0 * f x = g 0 * g x / x ^ (2 * q) := by
      intro x hx hx'
      have hx0 : x ≠ 0 := by rintro rfl; rw [abs_zero] at hx; linarith [hε.1]
      have : χ x = 1 := h1 x (by linarith [hε.2])
      simp only [hf, this, hSg x hx0, hrq, pow_add]
      have := pow_ne_zero r hx0
      field_simp
    have hlow : ∀ x, ε < |x| → |x| ≤ 2 * ε → g 0 ^ 2 / 8 / ε ≤ g 0 * f x := by
      intro x hx hx'
      rw [hval x hx hx']
      have hp : 0 < x ^ (2 * q) := by
        rw [pow_mul]
        have : 0 < x ^ 2 := by rw [← sq_abs]; exact pow_pos (hε.1.trans hx) 2
        positivity
      have hp2 : x ^ (2 * q) ≤ (2 * ε) ^ 2 := by
        have e1 : x ^ (2 * q) = |x| ^ (2 * q) := by rw [pow_mul, pow_mul, sq_abs]
        rw [e1]
        calc |x| ^ (2 * q) ≤ |x| ^ 2 :=
              pow_le_pow_of_le_one (abs_nonneg x) (by linarith [hε.2]) (by omega)
          _ ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx' 2
      have hn := hnear x (by linarith [hε.2])
      rw [div_div, div_le_div_iff₀ (by have := hε.1; positivity) hp]
      have hε1 : ε ≤ 1 := by linarith [hε.2]
      have hg0 : 0 ≤ g 0 ^ 2 := sq_nonneg _
      calc g 0 ^ 2 * x ^ (2 * q) ≤ g 0 ^ 2 * (2 * ε) ^ 2 := by gcongr
        _ = (g 0 ^ 2 / 2) * (8 * ε) * ε := by ring
        _ ≤ (g 0 ^ 2 / 2) * (8 * ε) * 1 := by have := hε.1; gcongr
        _ ≤ g 0 * g x * (8 * ε) := by have := hε.1; rw [mul_one]; gcongr
    have hfin := shell (f := fun x => g 0 * f x) (c := g 0 ^ 2 / 8 / ε) hε.1 hms
      (hi1.const_mul _) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · rw [heq]
      calc g 0 ^ 2 / 8 = g 0 ^ 2 / 8 / ε * ε := by have := hε.1.ne'; field_simp
        _ ≤ _ := hfin
    · have : 0 < x := hε.1.trans hx.1
      exact ⟨by rw [abs_of_pos this]; exact hx.1, by rw [abs_of_pos this]; exact hx.2⟩
    · refine le_trans ?_ (hlow x hx.1 hx.2)
      have := hε.1; positivity
    · have : 0 < x := hε.1.trans hx.1
      exact hlow x (by rw [abs_of_pos this]; exact hx.1) (by rw [abs_of_pos this]; exact hx.2)

/-! ### Reduction to finitely many powers -/

/-- The ring of smooth functions. -/
def smoothRing : Subring (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := fun {f g} (h1 : ContDiff ℝ ∞ f) (h2 : ContDiff ℝ ∞ g) => h1.mul h2
  one_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)))
  add_mem' := fun {f g} (h1 : ContDiff ℝ ∞ f) (h2 : ContDiff ℝ ∞ g) => h1.add h2
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)))
  neg_mem' := fun {f} (h1 : ContDiff ℝ ∞ f) => h1.neg

/-- Evaluation at a point. -/
def evAt (x : ℝ) : smoothRing →+* ℝ := (Pi.evalRingHom (fun _ : ℝ => ℝ) x).comp smoothRing.subtype

lemma powers {m : ℕ} {h F : Fin m → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (H : ∀ j : Fin m, PoleLE 1 (fun x => ∑ i, h i x ^ (j : ℕ) * F i x)) (b : ℕ) :
    PoleLE 1 (fun x => ∑ i, h i x ^ b * F i x) := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simpa using pole_zero
  let H' : Fin m → smoothRing := fun i => ⟨h i, hh i⟩
  let P : Polynomial smoothRing := ∏ l, (Polynomial.X - Polynomial.C (H' l))
  have hP : P.Monic := Polynomial.monic_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = m := by
    have := Polynomial.natDegree_prod_of_monic Finset.univ
      (fun l => Polynomial.X - Polynomial.C (H' l)) fun l _ => Polynomial.monic_X_sub_C _
    rw [show P = _ from rfl, this]
    simp
  have hP1 : P ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hdeg
    omega
  set B := (Polynomial.X ^ b : Polynomial smoothRing) %ₘ P with hB
  have hBd : B.natDegree < m := hdeg ▸ Polynomial.natDegree_modByMonic_lt _ hP hP1
  have hev : ∀ i x, h i x ^ b = ∑ j ∈ Finset.range m, (B.coeff j).1 x * h i x ^ j := by
    intro i x
    have h1 := congrArg (Polynomial.eval₂ (evAt x) (h i x))
      (Polynomial.modByMonic_add_div (Polynomial.X ^ b : Polynomial smoothRing) P)
    have h2 : Polynomial.eval₂ (evAt x) (h i x) P = 0 := by
      rw [show P = _ from rfl, Polynomial.eval₂_finsetProd]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_self _
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, h2, zero_mul, add_zero,
      Polynomial.eval₂_X_pow, ← hB, Polynomial.eval₂_eq_sum_range' _ hBd] at h1
    exact h1.symm
  refine pole_congr (G := fun x => ∑ j ∈ Finset.range m,
    (B.coeff j).1 x * ∑ i, h i x ^ j * F i x) (fun x _ => ?_) (pole_sum _ fun j hj => ?_)
  · simp_rw [hev, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · exact pole_mul (B.coeff j).2 (H ⟨j, Finset.mem_range.1 hj⟩)

lemma supp_bound {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, ∀ x y, R ≤ |x| → φ (x, y) = 0 := by
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  refine ⟨R + 1, fun x y hx => ?_⟩
  by_contra h
  have h1 := hR (subset_tsupport φ h)
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have h2 := norm_fst_le (x, y)
  rw [Real.norm_eq_abs] at h2
  simp only at h2
  linarith

/-- A test function which is one on a large box. -/
lemma bump (M : ℝ) : ∃ (χ : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧
    HasCompactSupport ψ ∧ (∀ x, |x| ≤ 1 → χ x = 1) ∧ (∀ x, 2 ≤ |x| → χ x = 0) ∧
    (∀ x y, |y| ≤ M → ψ (x, y) = χ x) ∧ (∀ x y, 2 ≤ |x| → ψ (x, y) = 0) := by
  let c : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let d : ContDiffBump (0 : ℝ) := ⟨|M| + 1, |M| + 2, by positivity, by linarith⟩
  refine ⟨c, fun p => c p.1 * d p.2, c.contDiff,
    (c.contDiff.comp contDiff_fst).mul (d.contDiff.comp contDiff_snd), ?_, fun x hx => ?_,
    fun x hx => ?_, fun x y hy => ?_, fun x y hx => ?_⟩
  · refine HasCompactSupport.intro (c.hasCompactSupport.isCompact.prod
      d.hasCompactSupport.isCompact) fun p hp => ?_
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  · exact c.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, c] using hx)
  · exact c.zero_of_le_dist (by simpa [c] using hx)
  · have : d y = 1 := d.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, d]
      linarith [le_abs_self M])
    simp [this]
  · have : c x = 0 := c.zero_of_le_dist (by simpa [c] using hx)
    simp [this]

lemma sum_int {m : ℕ} {h F : Fin m → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hF : ∀ i, ∃ a, PoleLE a (F i)) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∑ i, ∫ x in {x : ℝ | ε < |x|}, φ (x, h i x) * F i x =
      ∫ x in {x : ℝ | ε < |x|}, ∑ i, φ (x, h i x) * F i x := by
  obtain ⟨R, hR⟩ := supp_bound hc
  rw [integral_finset_sum]
  intro i _
  obtain ⟨a, ha⟩ := hF i
  refine int_away (R := R) (ContinuousOn.mul ?_ (pole_cont ha)) (fun x hx => ?_) hε
    fun x hx => le_of_lt hx
  · exact (hφ.continuous.comp (continuous_id.prodMk (hh i).continuous)).continuousOn
  · simp only [Pi.mul_apply, hR x _ hx, zero_mul]

lemma branch_iff (m : ℕ) (h F : Fin m → ℝ → ℝ) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (h0 : ∀ i, h i 0 = 0) (hF : ∀ i, ∃ a, PoleLE a (F i)) :
    BranchValid h F ↔ ∀ j : Fin m, PoleLE 1 (fun x => ∑ i, h i x ^ (j : ℕ) * F i x) := by
  classical
  choose a ha using hF
  constructor
  · intro H j
    have hM : ∃ M : ℝ, ∀ i, ∀ x, |x| ≤ 2 → |h i x| ≤ M := by
      have : ∀ i, ∃ M : ℝ, ∀ x, |x| ≤ 2 → |h i x| ≤ M := by
        intro i
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
          (hh i).continuous.continuousOn
        exact ⟨M, fun x hx => hM x (abs_le.1 hx)⟩
      choose M hM using this
      refine ⟨∑ i, |M i|, fun i x hx => (hM i x hx).trans ((le_abs_self _).trans ?_)⟩
      exact Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    obtain ⟨M, hM⟩ := hM
    obtain ⟨χ, ψ, hχ, hψ, hψc, hχ1, hχ2, hψχ, hψz⟩ := bump M
    set S : ℝ → ℝ := fun x => ∑ i, h i x ^ (j : ℕ) * F i x with hS
    have hSp : PoleLE (∑ i, a i) S := pole_sum _ fun i _ =>
      pole_mul ((hh i).pow _) (pole_mono (Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ i)) (ha i))
    refine simple_of_conv hχ.continuous hχ1 hχ2 _ S hSp fun r => ?_
    have hφ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p * (p.1 ^ r * p.2 ^ (j : ℕ))) :=
      hψ.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _))
    have hφc : HasCompactSupport (fun p : ℝ × ℝ => ψ p * (p.1 ^ r * p.2 ^ (j : ℕ))) :=
      hψc.mul_right
    obtain ⟨L, hL⟩ := H _ hφ hφc
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [sum_int hh (fun i => ⟨a i, ha i⟩) hφ hφc hε]
    refine setIntegral_congr_fun (meas_tube ε) fun x _ => ?_
    simp only [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : |x| ≤ 2
    · rw [hψχ x _ (hM i x hx)]; ring
    · push Not at hx
      rw [hψz x _ hx.le, hχ2 x hx.le]; ring
  · intro H φ hφ hφc
    obtain ⟨c, R, hc, hR, hex⟩ := expand φ hφ (∑ i, a i)
    choose k hk hk' using fun i => hadamard1 (h i) (hh i)
    have hT : PoleLE 1 (fun x => ∑ i, φ (x, h i x) * F i x) := by
      refine pole_congr (G := fun x => (∑ b ∈ Finset.range (∑ i, a i),
        c b x * ∑ i, h i x ^ b * F i x) +
        ∑ i, h i x ^ (∑ i, a i) * R (x, h i x) * F i x) (fun x _ => ?_) (pole_add
          (pole_sum _ fun b _ => pole_mul (hc b) (powers hh H b)) (pole_sum _ fun i _ => ?_))
      · simp_rw [hex, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
      · obtain ⟨g, hg, hg'⟩ := ha i
        have hle : a i ≤ ∑ i, a i :=
          Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
        refine pole_mono zero_le_one ⟨fun x => x ^ (∑ i, a i - a i) * k i x ^ (∑ i, a i) *
          R (x, h i x) * g x, ?_, fun x hx => ?_⟩
        · exact (((contDiff_id.pow _).mul ((hk i).pow _)).mul
            (hR.comp (contDiff_id.prodMk (hh i)))).mul hg
        · have e1 : h i x = x * k i x := by rw [hk' i x, h0 i, zero_add]
          have e2 : x ^ (∑ i, a i) = x ^ (∑ i, a i - a i) * x ^ a i := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          have e3 : h i x ^ (∑ i, a i) = x ^ (∑ i, a i - a i) * x ^ a i * k i x ^ (∑ i, a i) := by
            rw [e1, mul_pow, e2]
          simp only [e3, hg' x hx, pow_zero, div_one]
          have := pow_ne_zero (a i) hx
          field_simp
    obtain ⟨R', hR'⟩ := supp_bound hφc
    obtain ⟨L, hL⟩ := conv_one hT (R := R') fun x hx =>
      Finset.sum_eq_zero fun i _ => by rw [hR' x _ hx, zero_mul]
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (sum_int hh (fun i => ⟨a i, ha i⟩) hφ hφc hε).symm

/-! ### The osculating cross -/

lemma tube_eq {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (h : ε ^ 2 = δ ^ 2 + (δ ^ n) ^ 2) :
    {x : ℝ | ε ^ 2 < x ^ 2 + (x ^ n) ^ 2} = {x : ℝ | δ < |x|} := by
  ext x
  simp only [Set.mem_setOf_eq]
  have e1 : x ^ 2 + (x ^ n) ^ 2 = |x| ^ 2 + (|x| ^ n) ^ 2 := by
    rw [sq_abs, ← abs_pow, sq_abs]
  rw [h, e1]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have h1 : |x| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hle 2
    have h2 : (|x| ^ n) ^ 2 ≤ (δ ^ n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg x) hle n) 2
    linarith
  · intro hlt
    have h1 : δ ^ 2 < |x| ^ 2 := pow_lt_pow_left₀ hlt hδ.le two_ne_zero
    have h2 : (δ ^ n) ^ 2 ≤ (|x| ^ n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hδ.le hlt.le n) 2
    linarith

lemma cross_iff_branch {n : ℕ} (hn : 1 ≤ n) (F G : ℝ → ℝ) :
    CrossValid n F G ↔ BranchValid ![fun x => x ^ n, fun x => -x ^ n] ![F, G] := by
  constructor
  · intro H φ hφ hφc
    obtain ⟨L, hL⟩ := H φ hφ hφc
    refine ⟨L, ?_⟩
    have hc : Continuous fun δ : ℝ => Real.sqrt (δ ^ 2 + (δ ^ n) ^ 2) := by fun_prop
    have hlim : Tendsto (fun δ : ℝ => Real.sqrt (δ ^ 2 + (δ ^ n) ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hc.tendsto 0
        rw [zero_pow (by omega : n ≠ 0)] at this
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        have : (0 : ℝ) < δ := hδ
        exact Real.sqrt_pos.2 (by positivity)
    refine (hL.comp hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    have he := tube_eq (n := n) hδ' (Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + (δ ^ n) ^ 2))
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_sq, he]
  · intro H φ hφ hφc
    obtain ⟨L, hL⟩ := H φ hφ hφc
    refine ⟨L, ?_⟩
    have hex : ∀ ε : ℝ, ∃ δ : ℝ, 0 < ε → 0 < δ ∧ δ ≤ ε ∧ ε ^ 2 = δ ^ 2 + (δ ^ n) ^ 2 := by
      intro ε
      by_cases hε : 0 < ε
      · have hc : ContinuousOn (fun δ : ℝ => δ ^ 2 + (δ ^ n) ^ 2) (Set.Icc 0 ε) := by fun_prop
        have h1 := intermediate_value_Icc hε.le hc
        have h2 : ε ^ 2 ∈ Set.Icc ((0 : ℝ) ^ 2 + ((0 : ℝ) ^ n) ^ 2) (ε ^ 2 + (ε ^ n) ^ 2) := by
          rw [zero_pow (by omega : n ≠ 0)]
          constructor
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
            positivity
          · have : 0 ≤ (ε ^ n) ^ 2 := by positivity
            linarith
        obtain ⟨δ, hδ, h3⟩ := h1 h2
        refine ⟨δ, fun _ => ⟨lt_of_le_of_ne hδ.1 ?_, hδ.2, h3.symm⟩⟩
        rintro rfl
        simp only [zero_pow (by omega : n ≠ 0)] at h3
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
        have : 0 < ε ^ 2 := by positivity
        linarith
      · exact ⟨0, fun h => absurd h hε⟩
    choose d hd using hex
    have hlim : Tendsto d (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with ε hε using (hd ε hε).1.le
        · filter_upwards [self_mem_nhdsWithin] with ε hε using (hd ε hε).2.1
      · filter_upwards [self_mem_nhdsWithin] with ε hε using (hd ε hε).1
    refine (hL.comp hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have he := tube_eq (n := n) (hd ε hε).1 (hd ε hε).2.2
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_sq, he]

lemma cross_iff {n : ℕ} (hn : 1 ≤ n) (F G : ℝ → ℝ) (hF : ∃ a, PoleLE a F) (hG : ∃ b, PoleLE b G) :
    CrossValid n F G ↔
      PoleLE (n + 1) F ∧ PoleLE (n + 1) G ∧ PoleLE 1 (fun x => F x + G x) := by
  have hpow : ContDiff ℝ ∞ (fun x : ℝ => x ^ n) := contDiff_id.pow n
  rw [cross_iff_branch hn, branch_iff 2 _ _ (Fin.forall_fin_two.2 ⟨hpow, hpow.neg⟩)
    (Fin.forall_fin_two.2 ⟨by simp; omega, by simp; omega⟩) (Fin.forall_fin_two.2 ⟨hF, hG⟩),
    Fin.forall_fin_two]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨pole_div ?_, pole_div ?_, h1⟩
    · refine pole_congr (fun x _ => ?_) (pole_mul (contDiff_const (c := (1 / 2 : ℝ)))
        (pole_add h2 (pole_mul hpow h1)))
      ring
    · refine pole_congr (fun x _ => ?_) (pole_mul (contDiff_const (c := (-1 / 2 : ℝ)))
        (pole_add h2 (pole_mul (a := fun x => -x ^ n) hpow.neg h1)))
      ring
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, ?_⟩
    have key : ∀ {K : ℝ → ℝ}, PoleLE (n + 1) K → PoleLE 1 (fun x => x ^ n * K x) := by
      rintro K ⟨g, hg, hg'⟩
      refine ⟨g, hg, fun x hx => ?_⟩
      have := pow_ne_zero n hx
      simp only [hg' x hx, pow_succ, pow_zero, one_mul]
      field_simp
    refine pole_congr (fun x _ => ?_) (pole_add (key h1)
      (pole_mul (contDiff_const (c := (-1 : ℝ))) (key h2)))
    ring

lemma sharp {n : ℕ} : ¬ PoleLE n (fun x => 1 / x ^ (n + 1)) := by
  rintro ⟨g, hg, h⟩
  have h1 : ∀ x, x ≠ 0 → x * g x = 1 := by
    intro x hx
    have h2 := h x hx
    have h3 := pow_ne_zero n hx
    simp only [pow_succ] at h2
    field_simp at h2
    linarith
  have hc : Tendsto (fun x => x * g x) (𝓝[≠] 0) (𝓝 (0 * g 0)) :=
    ((continuous_id.mul hg.continuous).tendsto 0).mono_left nhdsWithin_le_nhds
  have hc' : Tendsto (fun x => x * g x) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (h1 x hx).symm
  have := tendsto_nhds_unique hc hc'
  simp at this

/-! ### The restrictive variant -/

lemma strong_of_smooth {n : ℕ} {F G : ℝ → ℝ} (hF : PoleLE 0 F) (hG : PoleLE 0 G) :
    CrossStronglyValid n F G := by
  intro φ hφ hφc
  have key : ∀ (c : ℝ → ℝ) (K : ℝ → ℝ), Continuous c → PoleLE 0 K → ∀ U : ℕ → Set (ℝ × ℝ),
      (∀ k, IsOpen (U k)) → Antitone U → ⋂ k, U k = {0} →
      Tendsto (fun k => ∫ x in {x : ℝ | (x, c x) ∉ U k}, φ (x, c x) * K x) atTop
        (𝓝 (∫ x, φ (x, c x) * K x)) := by
    intro c K hc hK U hU hanti hint
    obtain ⟨g, hg, hg'⟩ := hK
    obtain ⟨R, hR⟩ := supp_bound hφc
    have hae : (fun x => φ (x, c x) * g x) =ᵐ[volume] fun x => φ (x, c x) * K x := by
      have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with x hx
      rw [hg' x hx, pow_zero, div_one]
    have hcont : Continuous fun x => φ (x, c x) * g x :=
      (hφ.continuous.comp (continuous_id.prodMk hc)).mul hg.continuous
    have hcs : HasCompactSupport fun x => φ (x, c x) * g x :=
      HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx => by
        have : R ≤ |x| := by
          by_contra h
          push Not at h
          exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
        rw [hR x _ this, zero_mul]
    have hi : Integrable fun x => φ (x, c x) * K x :=
      (hcont.integrable_of_hasCompactSupport hcs).congr hae
    have hms : ∀ k, MeasurableSet {x : ℝ | (x, c x) ∉ U k} := fun k =>
      ((hU k).preimage (continuous_id.prodMk hc)).measurableSet.compl
    refine Tendsto.congr (fun k => integral_indicator (hms k)) ?_
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ (x, c x) * K x‖)
      (fun k => hi.aestronglyMeasurable.indicator (hms k)) hi.norm
      (fun k => Eventually.of_forall fun x => norm_indicator_le_norm_self _ x) ?_
    have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with x hx
    have h1 : (x, c x) ∉ ⋂ k, U k := by
      rw [hint, Set.mem_singleton_iff, Prod.ext_iff]
      exact fun h => hx h.1
    rw [Set.mem_iInter, not_forall] at h1
    obtain ⟨k0, hk0⟩ := h1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k0] with k hk
    have h2 : x ∈ {x : ℝ | (x, c x) ∉ U k} := fun h => hk0 (hanti hk h)
    exact (Set.indicator_of_mem h2 (fun x => φ (x, c x) * K x)).symm
  refine ⟨_, fun U hU _ hanti hint => (key _ F (continuous_pow n) hF U hU hanti hint).add
    (key _ G (continuous_pow n).neg hG U hU hanti hint)⟩

lemma strong_swap {n : ℕ} {F G : ℝ → ℝ} (H : CrossStronglyValid n F G) :
    CrossStronglyValid n G F := by
  intro φ hφ hφc
  let s : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have hs : ∀ x y, s (x, y) = (x, -y) := fun _ _ => rfl
  obtain ⟨L, hL⟩ := H (fun p => φ (p.1, -p.2)) (hφ.comp (contDiff_fst.prodMk contDiff_snd.neg))
    (hφc.comp_homeomorph s)
  refine ⟨L, fun U hU hb hanti hint => ?_⟩
  have := hL (fun k => (fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' U k)
    (fun k => (hU k).preimage (by fun_prop)) (fun k => ?_) (fun i j hij => Set.preimage_mono (hanti hij)) ?_
  · refine this.congr fun k => ?_
    simp only [Set.mem_preimage, neg_neg]
    exact add_comm _ _
  · obtain ⟨R, hR⟩ := (hb k).subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R)).subset fun p hp => ?_
    have h1 := hR hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at h1 ⊢
    simpa using h1
  · rw [← Set.preimage_iInter, hint]
    ext p
    simp [Prod.ext_iff]

/-- The shrinking boxes. -/
def box (k : ℕ) : Set (ℝ × ℝ) := {p | |p.1| < 3 * (1 / 4) ^ (k + 1) ∧ |p.2| < 3 * (1 / 4) ^ (k + 1)}

/-- An arc of the first branch inside the box. -/
def arc (n k : ℕ) : Set (ℝ × ℝ) :=
  (fun x : ℝ => (x, x ^ n)) '' Set.Icc ((1 / 4) ^ (k + 1)) (2 * (1 / 4) ^ (k + 1))

lemma box_open (k : ℕ) : IsOpen (box k) :=
  (isOpen_lt (f := fun p : ℝ × ℝ => |p.1|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun p : ℝ × ℝ => |p.2|) (by fun_prop) continuous_const)

lemma box_anti : Antitone box := by
  intro i j hij p hp
  have : (3 : ℝ) * (1 / 4) ^ (j + 1) ≤ 3 * (1 / 4) ^ (i + 1) := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by omega : i + 1 ≤ j + 1)
    linarith
  exact ⟨hp.1.trans_le this, hp.2.trans_le this⟩

lemma box_bdd (k : ℕ) : Bornology.IsBounded (box k) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 3 * (1 / 4) ^ (k + 1))).subset
    fun p hp => ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le hp.1.le hp.2.le

lemma small_zero {x : ℝ} (h : ∀ k : ℕ, |x| < 3 * (1 / 4) ^ (k + 1)) : x = 0 := by
  have h1 : Tendsto (fun k : ℕ => (3 : ℝ) * (1 / 4) ^ (k + 1)) atTop (𝓝 (3 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul 3
  have h2 := ge_of_tendsto' h1 fun k => (h k).le
  rw [mul_zero] at h2
  exact abs_nonpos_iff.1 h2

lemma box_inter : ⋂ k, box k = {0} := by
  ext p
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro h
    exact Prod.ext (small_zero fun k => (h k).1) (small_zero fun k => (h k).2)
  · rintro rfl k
    have : (0 : ℝ) < 3 * (1 / 4) ^ (k + 1) := by positivity
    exact ⟨by simpa using this, by simpa using this⟩

lemma strong_step {n : ℕ} (hn : 1 ≤ n) {F G : ℝ → ℝ} (H : CrossStronglyValid n F G) (b : ℕ)
    (hG : PoleLE b G) (k : ℕ) (hF : PoleLE (k + 1) F) : PoleLE k F := by
  have hFc := pole_cont hF
  obtain ⟨g, hg, hFg⟩ := hF
  by_cases h0 : g 0 = 0
  · obtain ⟨g1, h3, h4⟩ := hadamard1 g hg
    refine ⟨g1, h3, fun x hx => ?_⟩
    rw [hFg x hx, h4 x, h0, zero_add, pow_succ]
    field_simp
  exfalso
  obtain ⟨χ, ψ, hχ, hψ, hψc, hχ1, hχ2, hψχ, hψz⟩ := bump 1
  obtain ⟨L, hL⟩ := H ψ hψ hψc
  obtain ⟨δ, hδ, hδ1, hnear⟩ := near hg.continuous h0
  have hq : ∀ j : ℕ, (0 : ℝ) < (1 / 4) ^ (j + 1) := fun j => by positivity
  have hq1 : ∀ j : ℕ, (1 / 4 : ℝ) ^ (j + 1) ≤ 1 / 4 := fun j => by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by omega : 1 ≤ j + 1)
    simpa using this
  have hA := hL box box_open box_bdd box_anti box_inter
  have hB := hL (fun j => box j \ arc n j) (fun j => (box_open j).sdiff
      ((isCompact_Icc.image (by fun_prop)).isClosed)) (fun j => (box_bdd j).subset Set.diff_subset)
    (antitone_nat_of_succ_le fun j p hp => ⟨box_anti (Nat.le_succ j) hp.1, by
      rintro ⟨x, hx, rfl⟩
      have h1 := hp.1.1
      simp only at h1
      have h2 : (1 / 4 : ℝ) ^ (j + 1 + 1) = (1 / 4) ^ (j + 1) * (1 / 4) := pow_succ _ _
      rw [h2] at h1
      have h3 := le_abs_self x
      have h4 := hx.1
      have h5 := hq j
      linarith⟩) (by
      refine Set.Subset.antisymm (fun p hp => ?_) ?_
      · rw [← box_inter]
        exact Set.mem_iInter.2 fun j => (Set.mem_iInter.1 hp j).1
      · rintro p rfl
        refine Set.mem_iInter.2 fun j => ⟨?_, ?_⟩
        · have : (0 : ℝ × ℝ) ∈ ⋂ k, box k := by rw [box_inter]; rfl
          exact Set.mem_iInter.1 this j
        · rintro ⟨x, hx, h⟩
          have h1 : x = 0 := congrArg Prod.fst h
          have h2 := hx.1
          have h5 := hq j
          linarith)
  have hd := (hB.sub hA).const_mul (g 0)
  rw [sub_self, mul_zero] at hd
  have hc : 0 < g 0 ^ 2 / 2 ^ (k + 3) := by have := sq_pos_of_ne_zero h0; positivity
  have hsmall : Tendsto (fun j : ℕ => 2 * (1 / 4 : ℝ) ^ (j + 1)) atTop (𝓝 (2 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul 2
  rw [mul_zero] at hsmall
  obtain ⟨j, h5, h6⟩ := ((hd.eventually (gt_mem_nhds hc)).and
    (hsmall.eventually (gt_mem_nhds hδ))).exists
  refine absurd h5 (not_lt.2 ?_)
  set a : ℝ := (1 / 4) ^ (j + 1) with ha
  have ha0 : 0 < a := hq j
  have ha1 : a ≤ 1 / 4 := hq1 j
  have hxn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ n ≤ x := fun x h1 h2 => by
    simpa using pow_le_pow_of_le_one h1 h2 hn
  -- the traces
  have ht2 : {x : ℝ | (x, -x ^ n) ∉ box j \ arc n j} = {x : ℝ | (x, -x ^ n) ∉ box j} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_diff, not_and, not_not]
    constructor
    · intro h hb
      obtain ⟨y, hy, h1⟩ := h hb
      have h2 : y = x := congrArg Prod.fst h1
      have h3 : y ^ n = -x ^ n := congrArg Prod.snd h1
      subst h2
      have : 0 < y ^ n := pow_pos (ha0.trans_le hy.1) n
      linarith
    · exact fun h hb => absurd hb h
  have ht1 : {x : ℝ | (x, x ^ n) ∉ box j \ arc n j} =
      {x : ℝ | (x, x ^ n) ∉ box j} ∪ Set.Icc a (2 * a) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_diff, not_and, not_not, Set.mem_union]
    constructor
    · intro h
      by_cases hb : (x, x ^ n) ∈ box j
      · obtain ⟨y, hy, h1⟩ := h hb
        have h2 : y = x := congrArg Prod.fst h1
        exact Or.inr (h2 ▸ hy)
      · exact Or.inl hb
    · rintro (h | h) hb
      · exact absurd hb h
      · exact ⟨x, h, rfl⟩
  have hdis : Disjoint {x : ℝ | (x, x ^ n) ∉ box j} (Set.Icc a (2 * a)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    refine h1 ⟨?_, ?_⟩
    · simp only
      rw [abs_of_pos (ha0.trans_le h2.1)]
      linarith [h2.2]
    · simp only
      have h3 : 0 < x := ha0.trans_le h2.1
      rw [abs_of_pos (pow_pos h3 n)]
      have := hxn x h3.le (by linarith [h2.2])
      linarith [h2.2]
  have hfc : ContinuousOn (fun x => ψ (x, x ^ n) * F x) {0}ᶜ :=
    (hψ.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, x ^ n))).continuousOn.mul hFc
  have hfz : ∀ x, 2 ≤ |x| → ψ (x, x ^ n) * F x = 0 := fun x hx => by rw [hψz x _ hx, zero_mul]
  have hi1 : IntegrableOn (fun x => ψ (x, x ^ n) * F x) {x : ℝ | (x, x ^ n) ∉ box j} := by
    refine int_away hfc hfz ha0 fun x hx => ?_
    by_contra hlt
    push Not at hlt
    refine hx ⟨?_, ?_⟩
    · simp only; linarith
    · simp only
      have := hxn |x| (abs_nonneg x) (by linarith)
      rw [abs_pow]; linarith
  have hi2 : IntegrableOn (fun x => ψ (x, x ^ n) * F x) (Set.Icc a (2 * a)) :=
    int_away hfc hfz ha0 fun x hx => hx.1.trans (le_abs_self x)
  have hval : ∀ x ∈ Set.Icc a (2 * a), g 0 ^ 2 / 2 / (2 * a) ^ (k + 1) ≤
      g 0 * (ψ (x, x ^ n) * F x) := by
    intro x hx
    have hx0 : 0 < x := ha0.trans_le hx.1
    have hx1 : x ≤ 1 := by linarith [hx.2]
    have e1 : ψ (x, x ^ n) = 1 := by
      rw [hψχ x _ (by rw [abs_of_pos (pow_pos hx0 n)]; exact pow_le_one₀ hx0.le hx1),
        hχ1 x (by rw [abs_of_pos hx0]; exact hx1)]
    have h3 := hnear x (by rw [abs_of_pos hx0]; linarith [hx.2])
    rw [e1, one_mul, hFg x hx0.ne', ← mul_div_assoc]
    have h4 : x ^ (k + 1) ≤ (2 * a) ^ (k + 1) := pow_le_pow_left₀ hx0.le hx.2 _
    have h5 : 0 < x ^ (k + 1) := by positivity
    exact div_le_div₀ (le_trans (by positivity) h3) h3 h5 h4
  have hfin := shell (f := fun x => g 0 * (ψ (x, x ^ n) * F x))
    (c := g 0 ^ 2 / 2 / (2 * a) ^ (k + 1)) ha0 measurableSet_Icc (hi2.const_mul _)
    Set.Ioc_subset_Icc_self (fun x hx => le_trans (by positivity) (hval x hx))
    (fun x hx => hval x (Set.Ioc_subset_Icc_self hx))
  rw [ht1, ht2, setIntegral_union hdis measurableSet_Icc hi1 hi2]
  rw [integral_const_mul] at hfin
  have hge : g 0 ^ 2 / 2 ^ (k + 3) ≤ g 0 ^ 2 / 2 / (2 * a) ^ (k + 1) * a := by
    have h7 : (2 * a) ^ (k + 1) = 2 ^ (k + 1) * (a ^ k * a) := by rw [mul_pow, pow_succ a]
    have h8 : a ^ k ≤ 1 := pow_le_one₀ ha0.le (by linarith)
    have h9 : 0 < a ^ k := by positivity
    have h10 : g 0 ^ 2 / 2 / (2 * a) ^ (k + 1) * a = g 0 ^ 2 / (2 ^ (k + 2) * a ^ k) := by
      rw [h7, pow_succ 2 (k + 1)]
      field_simp
    rw [h10]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    calc (2 : ℝ) ^ (k + 2) * a ^ k ≤ 2 ^ (k + 2) * 1 := by gcongr
      _ ≤ 2 ^ (k + 3) := by
        rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine hge.trans (hfin.trans (le_of_eq ?_))
  ring

lemma strong_left {n : ℕ} (hn : 1 ≤ n) {F G : ℝ → ℝ} (H : CrossStronglyValid n F G) (b : ℕ)
    (hG : PoleLE b G) (k : ℕ) : PoleLE k F → PoleLE 0 F := by
  induction k with
  | zero => exact id
  | succ k ih => exact fun h => ih (strong_step hn H b hG k h)

end Aux402176

theorem OMA.solution : type_of% @OMA.S_mo_402176.main := by
  refine ⟨Aux402176.branch_iff, fun n F G hn hF hG => Aux402176.cross_iff hn F G hF hG,
    fun n hn => ⟨?_, Aux402176.sharp⟩, fun n F G hn hF hG => ⟨fun H => ?_, fun H => ?_⟩⟩
  · have h1 : PoleLE (n + 1) (fun x : ℝ => 1 / x ^ (n + 1)) :=
      ⟨fun _ => 1, contDiff_const, fun _ _ => rfl⟩
    have h2 : PoleLE (n + 1) (fun x : ℝ => -(1 / x ^ (n + 1))) :=
      ⟨fun _ => -1, contDiff_const, fun x _ => by ring⟩
    refine (Aux402176.cross_iff hn _ _ ⟨_, h1⟩ ⟨_, h2⟩).2 ⟨h1, h2, ?_⟩
    exact Aux402176.pole_congr (fun x _ => by ring) Aux402176.pole_zero
  · obtain ⟨a, ha⟩ := hF
    obtain ⟨b, hb⟩ := hG
    exact ⟨Aux402176.strong_left hn H b hb a ha,
      Aux402176.strong_left hn (Aux402176.strong_swap H) a ha b hb⟩
  · exact Aux402176.strong_of_smooth H.1 H.2
