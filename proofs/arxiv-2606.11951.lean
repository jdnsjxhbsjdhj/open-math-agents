import OMAStatements.S_arxiv_2606_11951

namespace OMA.P_arxiv_2606_11951

open OMA.S_arxiv_2606_11951 MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff Topology

/-! ### Functions with bounded derivatives of all orders -/

section bounded
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Bdd (f : E → ℝ) : Prop := ∀ m : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ m f y‖ ≤ C

lemma const_bd (c : ℝ) (m : ℕ) (x : E) : ‖iteratedFDeriv ℝ m (fun _ : E => c) x‖ ≤ |c| := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne h.ne']
    simp

lemma bdd_step {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b : ℝ} (ha : ∀ x, x ≤ a → g x = 0) (hb : ∀ x, b ≤ x → g x = 1) : Bdd g := by
  intro m
  have hc : Continuous (iteratedFDeriv ℝ m g) := hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, fun x => ?_⟩
  rcases lt_or_ge x a with h | h
  · have e : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact ha y (le_of_lt hy)
    rw [(e.iteratedFDeriv ℝ m).eq_of_nhds]
    refine (const_bd 0 m x).trans ?_
    rw [abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  · rcases lt_or_ge b x with h' | h'
    · have e : g =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h'] with y hy
        exact hb y (le_of_lt hy)
      rw [(e.iteratedFDeriv ℝ m).eq_of_nhds]
      refine (const_bd 1 m x).trans ?_
      rw [abs_one]
      exact le_max_right _ _
    · exact (hC x ⟨h, h'⟩).trans (le_max_left _ _)

lemma Bdd.mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (bf : Bdd f) (bg : Bdd g) : Bdd fun y => f y * g y := by
  intro m
  choose A hA using bf
  choose B hB using bg
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i), fun y => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf hg y (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i _ => ?_)
  have hA0 : 0 ≤ A i := (norm_nonneg _).trans (hA i y)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i y) (Nat.cast_nonneg _)) (hB _ y) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hA0)

lemma Bdd.shift {f : E → ℝ} (bf : Bdd f) (a : E) : Bdd fun y => f (y + a) := by
  intro m
  obtain ⟨C, hC⟩ := bf m
  exact ⟨C, fun y => by rw [iteratedFDeriv_comp_add_right]; exact hC _⟩

lemma bdd_proj {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (bg : Bdd g) (i : Fin n) : Bdd fun y : Fin n → ℝ => g (y i) := by
  intro m
  obtain ⟨C, hC⟩ := bg m
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine ⟨C * ∏ _j : Fin m, ‖L‖, fun y => ?_⟩
  have h1 := L.iteratedFDeriv_comp_right hg y (i := m) (by exact_mod_cast le_top)
  have h2 : (fun y : Fin n → ℝ => g (y i)) = g ∘ L := rfl
  rw [h2, h1]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

lemma bdd_prod {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (bg : Bdd g) (s : Finset (Fin n)) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∏ i ∈ s, g (y i)) ∧ Bdd fun y : Fin n → ℝ => ∏ i ∈ s, g (y i) := by
  classical
  have hp : ∀ i, ContDiff ℝ ∞ fun y : Fin n → ℝ => g (y i) := fun i => hg.comp (contDiff_apply ℝ ℝ i)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨contDiff_const, fun m => ⟨|1|, fun y => const_bd 1 m y⟩⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ⟨(hp i).mul ih.1, Bdd.mul (hp i) ih.1 (bdd_proj hg bg i) ih.2⟩

end bounded

/-- The mean of f along a shift grows at most linearly if the means of the derivatives are bounded. -/
lemma shift_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (h1 : ∀ y, |f y| ≤ 1) (bf : Bdd f) {Y : Ω → Fin n → ℝ} (hY : Measurable Y) (H : Fin n → ℝ) {K : ℝ}
    (hK : ∀ s : ℝ, |∫ o, fderiv ℝ f (Y o + s • H) H ∂P| ≤ K) {s : ℝ} (hs : 0 ≤ s) :
    ∫ o, f (Y o + s • H) ∂P - ∫ o, f (Y o) ∂P ≤ K * s := by
  obtain ⟨C, hC⟩ := bf 1
  have hC' : ∀ y, ‖fderiv ℝ f y‖ ≤ C := fun y => by
    have h2 := hC y
    rwa [← zero_add 1, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h2
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have mY : ∀ s : ℝ, Measurable fun o => Y o + s • H := fun s => hY.add_const _
  have hG : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ∫ o, f (Y o + s • H) ∂P) (∫ o, fderiv ℝ f (Y o + s • H) H ∂P) s := by
    intro s
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (F := fun s o => f (Y o + s • H))
      (F' := fun s o => fderiv ℝ f (Y o + s • H) H) (bound := fun _ => C * ‖H‖) (x₀ := s) univ_mem
      (Eventually.of_forall fun r => (hf.continuous.measurable.comp (mY r)).aestronglyMeasurable) ?_ ?_ ?_ (integrable_const _) ?_).2
    · refine Integrable.of_bound (hf.continuous.measurable.comp (mY s)).aestronglyMeasurable 1 (Eventually.of_forall fun o => ?_)
      exact h1 _
    · have : Continuous fun y => fderiv ℝ f y H := hcd.clm_apply continuous_const
      exact (this.measurable.comp (mY s)).aestronglyMeasurable
    · exact Eventually.of_forall fun o r _ => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC' _) (norm_nonneg _))
    · refine Eventually.of_forall fun o r _ => ?_
      have h2 : HasDerivAt (fun r : ℝ => Y o + r • H) H r := by
        simpa using ((hasDerivAt_id r).smul_const H).const_add (Y o)
      exact (hd _).hasFDerivAt.comp_hasDerivAt r h2
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (fun r _ => (hG r).hasDerivWithinAt) (fun r _ => hK r) s
    ⟨hs, le_rfl⟩
  simp only [zero_smul, add_zero, sub_zero] at h3
  exact (le_abs_self _).trans h3

/-! ### Averages over small intervals -/

lemma bump {c r : ℝ} (hr : 0 < r) (h0 : 0 < c - r) (h1 : c + r < 1) : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
    tsupport k ⊆ Ioo 0 1 ∧ (∀ x, 0 ≤ k x) ∧ (∀ x, k x ≠ 0 → |x - c| < r) ∧ ∫ t : unitInterval, k t = 1 := by
  let φ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  have hs : ∀ x, φ.normed volume x ≠ 0 → |x - c| < r := fun x hx => by
    have h2 : x ∈ Function.support (φ.normed volume) := hx
    rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq] at h2
    exact h2
  refine ⟨φ.normed volume, φ.contDiff_normed, φ.hasCompactSupport_normed, ?_, φ.nonneg_normed, hs, ?_⟩
  · rw [φ.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have h2 := abs_le.1 hx
    have h3 : φ.rOut = r := rfl
    rw [h3] at h2
    exact ⟨by linarith, by linarith⟩
  · have h2 := integral_subtype (s := Icc (0 : ℝ) 1) measurableSet_Icc (φ.normed volume)
    have h3 : ∫ x in Icc (0 : ℝ) 1, φ.normed volume x = ∫ x, φ.normed volume x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      by_contra hne
      have h4 := abs_lt.1 (hs x hne)
      exact hx ⟨by linarith, by linarith⟩
    rw [h3, φ.integral_normed] at h2
    exact h2

lemma int_unit {g : unitInterval → ℝ} (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma avg_le {k : ℝ → ℝ} (hk : Continuous k) (k0 : ∀ x, 0 ≤ k x) (k1 : ∫ t : unitInterval, k t = 1) {z : unitInterval → ℝ} (hz : Continuous z)
    {c : ℝ} (h : ∀ t : unitInterval, k t ≠ 0 → z t ≤ c) : ∫ t : unitInterval, k t * z t ≤ c := by
  have hk' : Continuous fun t : unitInterval => k t := hk.comp continuous_subtype_val
  calc ∫ t : unitInterval, k t * z t ≤ ∫ t : unitInterval, k t * c := by
        refine integral_mono (int_unit (hk'.mul hz)) (int_unit (hk'.mul continuous_const)) fun t => ?_
        by_cases ht : k t = 0
        · simp [ht]
        · exact mul_le_mul_of_nonneg_left (h t ht) (k0 _)
    _ = c := by rw [integral_mul_const, k1, one_mul]

lemma avg_ge {k : ℝ → ℝ} (hk : Continuous k) (k0 : ∀ x, 0 ≤ k x) (k1 : ∫ t : unitInterval, k t = 1) {z : unitInterval → ℝ} (hz : Continuous z)
    {c : ℝ} (h : ∀ t : unitInterval, k t ≠ 0 → c ≤ z t) : c ≤ ∫ t : unitInterval, k t * z t := by
  have h1 := avg_le hk k0 k1 hz.neg (c := -c) fun t ht => neg_le_neg (h t ht)
  have h2 : ∫ t : unitInterval, k t * -z t = -∫ t : unitInterval, k t * z t := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp)
  have h3 : ∫ t : unitInterval, k t * -z t ≤ -c := h1
  linarith

lemma avg_meas {Ω : Type} [MeasurableSpace Ω] {X : unitInterval → Ω → ℝ} (hm : ∀ t, Measurable (X t)) (hc : ∀ o, Continuous fun t => X t o)
    {k : ℝ → ℝ} (hk : Continuous k) : Measurable fun o => ∫ t : unitInterval, k t * X t o := by
  have h1 : Measurable (Function.uncurry X) := measurable_uncurry_of_continuous_of_measurable hc hm
  have h2 : Measurable (Function.uncurry fun (o : Ω) (t : unitInterval) => k t * X t o) :=
    (hk.measurable.comp (measurable_subtype_coe.comp measurable_snd)).mul (h1.comp measurable_swap)
  exact (StronglyMeasurable.integral_prod_right h2.stronglyMeasurable).measurable

/-! ### A nonnegative process with zeros -/

/-- If a nonnegative continuous process has a zero near t0 with positive probability, then its law is not of bounded variation in a
direction h which is positive at t0. -/
lemma unbounded {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X : unitInterval → Ω → ℝ}
    (hm : ∀ t, Measurable (X t)) (hc : ∀ o, Continuous fun t => X t o) (hX : ∀ t o, 0 ≤ X t o) {h : unitInterval → ℝ} (hh : Continuous h)
    {t₀ : unitInterval} (h0 : 0 < (t₀ : ℝ)) (h1 : (t₀ : ℝ) < 1) (hpos : 0 < h t₀)
    (hA : ∀ r : ℝ, 0 < r → 0 < P {o | ∃ t : unitInterval, |(t : ℝ) - t₀| < r ∧ X t o = 0}) (K : ℝ)
    (hK : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ → ℝ), IsTest f k → (∀ y, |f y| ≤ 1) →
      |∫ o, dirDeriv f k h (fun t => X t o) ∂P| ≤ K) : False := by
  -- h is at least c0 near t0
  set c₀ := h t₀ / 2 with hc0
  have hc0p : 0 < c₀ := by positivity
  obtain ⟨r₁, hr1, hr1'⟩ := Metric.eventually_nhds_iff.1 (hh.continuousAt.eventually_const_lt (show c₀ < h t₀ by linarith))
  set r := min r₁ (min t₀ (1 - t₀)) with hr
  have hrp : 0 < r := lt_min hr1 (lt_min h0 (by linarith))
  have r_1 : r ≤ r₁ := min_le_left _ _
  have r_2 : r ≤ t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have r_3 : r ≤ 1 - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hhr : ∀ t : unitInterval, |(t : ℝ) - t₀| < r → c₀ ≤ h t := fun t ht =>
    (hr1' (by rw [Subtype.dist_eq, Real.dist_eq]; exact ht.trans_le r_1)).le
  -- a countable family of averages
  let J : Type := {p : ℚ × ℚ // 0 < (p.2 : ℝ) ∧ |(p.1 : ℝ) - t₀| + p.2 < r}
  haveI : Nonempty J := by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (t₀ : ℝ) - r / 2 < t₀ by linarith)
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show (0 : ℝ) < r / 2 by linarith)
    refine ⟨⟨(q, p), p1, ?_⟩⟩
    have : |(q : ℝ) - t₀| < r / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    simp only
    linarith
  have hb : ∀ p : J, ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ tsupport k ⊆ Ioo 0 1 ∧ (∀ x, 0 ≤ k x) ∧
      (∀ x, k x ≠ 0 → |x - (p.1.1 : ℝ)| < p.1.2) ∧ ∫ t : unitInterval, k t = 1 := fun p => by
    obtain ⟨p1, p2⟩ := p.2
    have h2 := abs_nonneg ((p.1.1 : ℝ) - t₀)
    have h3 := neg_abs_le ((p.1.1 : ℝ) - t₀)
    have h4 := le_abs_self ((p.1.1 : ℝ) - t₀)
    exact bump p1 (by linarith) (by linarith)
  choose κ a1 a2 a3 a4 a5 a6 using hb
  obtain ⟨e, he⟩ := exists_surjective_nat J
  -- the event
  set A : Set Ω := {o | ∃ t : unitInterval, |(t : ℝ) - t₀| < r ∧ X t o = 0} with hAd
  obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (hA r hrp)
  have hc3 : 0 < c := by
    rcases hc2 with ⟨h2, -⟩
    exact ENNReal.ofReal_pos.1 h2
  have hK0 : 0 ≤ K := by
    have := hK 0 (fun _ => 0) (fun i => i.elim0) ⟨contDiff_const, fun m => ⟨|0|, fun y => const_bd 0 m y⟩, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩ (by simp)
    exact (abs_nonneg _).trans this
  set ε := c₀ * c / (4 * (K + 1)) with hε
  have hεp : 0 < ε := by positivity
  let U : ℕ → Set Ω := fun i => {o | ∫ t : unitInterval, κ (e i) t * X t o ≤ ε}
  have hUm : ∀ i, MeasurableSet (U i) := fun i => measurableSet_le (avg_meas hm hc (a1 _).continuous) measurable_const
  have hAU : A ⊆ ⋃ n, ⋃ i ∈ Finset.range n, U i := by
    rintro o ⟨τ, hτ, hτ0⟩
    have hev : ∀ᶠ t in 𝓝 τ, X t o < ε := (hc o).continuousAt.eventually_lt_const (by show X τ o < ε; rw [hτ0]; exact hεp)
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 hev
    set d' := min d (r - |(τ : ℝ) - t₀|) with hdd
    have hdp : 0 < d' := lt_min hd (by linarith)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (τ : ℝ) - d' / 2 < τ by linarith)
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show (0 : ℝ) < d' / 2 by linarith)
    have g1 : |(q : ℝ) - τ| < d' / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have g2 : d' ≤ d := min_le_left _ _
    have g3 : d' ≤ r - |(τ : ℝ) - t₀| := min_le_right _ _
    have g4 : |(q : ℝ) - t₀| ≤ |(q : ℝ) - τ| + |(τ : ℝ) - t₀| := abs_sub_le _ _ _
    obtain ⟨i, hi⟩ := he ⟨(q, p), p1, by simp only; linarith⟩
    refine mem_iUnion.2 ⟨i + 1, mem_iUnion₂.2 ⟨i, Finset.self_mem_range_succ i, ?_⟩⟩
    refine avg_le (a1 _).continuous (a4 _) (a6 _) (hc o) fun t ht => ?_
    have g5 := a5 _ _ ht
    rw [hi] at g5
    simp only at g5
    refine (hd' ?_).le
    rw [Subtype.dist_eq, Real.dist_eq]
    have g6 : |(t : ℝ) - τ| ≤ |(t : ℝ) - q| + |(q : ℝ) - τ| := abs_sub_le _ _ _
    linarith
  -- finitely many averages are enough
  have hmono : Monotone fun n => ⋃ i ∈ Finset.range n, U i := fun a b hab =>
    biUnion_subset_biUnion_left fun i hi => Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hab)
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt (hc2.2.trans_le (measure_mono hAU))).exists
  set W : Set Ω := ⋃ i ∈ Finset.range n, U i with hW
  have hWm : MeasurableSet W := Finset.measurableSet_biUnion _ fun i _ => hUm i
  have hWc : c ≤ P.real W := by
    have h2 : ENNReal.ofReal c < P W := hn
    exact ((ENNReal.ofReal_lt_iff_lt_toReal hc3.le (measure_ne_top P W)).1 h2).le
  -- the test function
  let g : ℝ → ℝ := fun x => Real.smoothTransition (x / ε - 1)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const)
  have g_0 : ∀ x, x ≤ ε → g x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by
    have : x / ε ≤ 1 := (div_le_one hεp).2 hx
    linarith)
  have g_1 : ∀ x, 2 * ε ≤ x → g x = 1 := fun x hx => Real.smoothTransition.one_of_one_le (by
    have : 2 ≤ x / ε := (le_div_iff₀ hεp).2 hx
    linarith)
  have gn : ∀ x, 0 ≤ g x := fun x => Real.smoothTransition.nonneg _
  have gl : ∀ x, g x ≤ 1 := fun x => Real.smoothTransition.le_one _
  let f : (Fin n → ℝ) → ℝ := fun y => ∏ i, g (y i)
  obtain ⟨hf, bf⟩ : ContDiff ℝ ∞ f ∧ Bdd f := bdd_prod hg (bdd_step hg g_0 g_1) Finset.univ
  have f0 : ∀ y, 0 ≤ f y := fun y => Finset.prod_nonneg fun i _ => gn _
  have f1 : ∀ y, f y ≤ 1 := fun y => Finset.prod_le_one (fun i _ => gn _) fun i _ => gl _
  have fa : ∀ y, |f y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [f0 y], f1 y⟩
  let k : Fin n → ℝ → ℝ := fun i => κ (e i)
  let Y : Ω → Fin n → ℝ := fun o => coords k fun t => X t o
  let H : Fin n → ℝ := coords k h
  have hY : Measurable Y := measurable_pi_lambda _ fun i => avg_meas hm hc (a1 _).continuous
  have hY0 : ∀ o i, 0 ≤ Y o i := fun o i => avg_ge (a1 _).continuous (a4 _) (a6 _) (hc o) fun t _ => hX t o
  have hH : ∀ i, c₀ ≤ H i := fun i => avg_ge (a1 _).continuous (a4 _) (a6 _) hh fun t ht => by
    have g5 := a5 _ _ ht
    have g6 := (e i).2.2
    have g7 : |(t : ℝ) - t₀| ≤ |(t : ℝ) - ((e i).1.1 : ℝ)| + |((e i).1.1 : ℝ) - t₀| := abs_sub_le _ _ _
    exact hhr t (by linarith)
  have hder : ∀ s : ℝ, |∫ o, fderiv ℝ f (Y o + s • H) H ∂P| ≤ K := fun s => by
    have h2 := hK n (fun y => f (y + s • H)) k ⟨hf.comp (contDiff_id.add contDiff_const), bf.shift _, fun i => a1 _, fun i => a2 _, fun i => a3 _⟩
      fun y => fa _
    simp only [dirDeriv, fderiv_comp_add_right] at h2
    exact h2
  have key := shift_le P hf fa bf hY H hder (s := 2 * ε / c₀) (by positivity)
  -- after the shift the test function is 1
  have e1 : ∫ o, f (Y o + (2 * ε / c₀) • H) ∂P = 1 := by
    have h2 : ∀ o, f (Y o + (2 * ε / c₀) • H) = 1 := fun o => Finset.prod_eq_one fun i _ => g_1 _ (by
      have h3 : 2 * ε / c₀ * c₀ ≤ 2 * ε / c₀ * H i := mul_le_mul_of_nonneg_left (hH i) (by positivity)
      rw [div_mul_cancel₀ _ hc0p.ne'] at h3
      have h4 := hY0 o i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith)
    simp [h2]
  -- before the shift it vanishes on W
  have e2 : ∫ o, f (Y o) ∂P ≤ 1 - c := by
    have h2 : ∀ o, f (Y o) ≤ Wᶜ.indicator (fun _ => (1 : ℝ)) o := fun o => by
      by_cases ho : o ∈ W
      · obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 ho
        have h3 : f (Y o) = 0 := Finset.prod_eq_zero (Finset.mem_univ (⟨i, Finset.mem_range.1 hi⟩ : Fin n)) (g_0 _ hi')
        rw [h3]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [indicator_of_mem (mem_compl ho)]
        exact f1 _
    calc ∫ o, f (Y o) ∂P ≤ ∫ o, Wᶜ.indicator (fun _ => (1 : ℝ)) o ∂P := by
          refine integral_mono ?_ ((integrable_const _).indicator hWm.compl) h2
          exact Integrable.of_bound (hf.continuous.measurable.comp hY).aestronglyMeasurable 1 (Eventually.of_forall fun o => fa _)
      _ = P.real Wᶜ := by rw [integral_indicator hWm.compl, setIntegral_const, smul_eq_mul, mul_one]
      _ = 1 - P.real W := probReal_compl_eq_one_sub hWm
      _ ≤ 1 - c := by linarith
  rw [e1] at key
  have h5 : K * (2 * ε / c₀) = K / (K + 1) * (c / 2) := by
    rw [hε]
    have : K + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h6 : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [h5] at key
  nlinarith

/-! ### The Brownian bridge has zeros near each point -/

lemma gauss_pos {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : HasGaussianLaw W P)
    (hv : 0 < Var[W; P]) {S : Set ℝ} (hS : MeasurableSet S) (hvol : volume S ≠ 0) : P (W ⁻¹' S) ≠ 0 := by
  rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable hS, hW.map_eq_gaussianReal]
  intro h0
  exact hvol (gaussianReal_absolutelyContinuous' _ (Real.toNNReal_pos.2 hv).ne' h0)

lemma bridge_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : unitInterval → Ω → ℝ}
    (hb : IsBrownianBridge P b) {t₀ : unitInterval} (h0 : 0 < (t₀ : ℝ)) (h1 : (t₀ : ℝ) < 1) {r : ℝ} (hr : 0 < r) :
    0 < P {o | ∃ t : unitInterval, |(t : ℝ) - t₀| < r ∧ |b t o| = 0} := by
  set d := min r (min t₀ (1 - t₀)) / 2 with hd
  have hm : 0 < min r (min (t₀ : ℝ) (1 - t₀)) := lt_min hr (lt_min h0 (by linarith))
  have hd0 : 0 < d := by positivity
  have d1 : 2 * d ≤ r := by rw [hd]; linarith [min_le_left r (min (t₀ : ℝ) (1 - t₀))]
  have d2 : 2 * d ≤ t₀ := by
    rw [hd]; linarith [(min_le_right r (min (t₀ : ℝ) (1 - t₀))).trans (min_le_left _ _)]
  have d3 : 2 * d ≤ 1 - t₀ := by
    rw [hd]; linarith [(min_le_right r (min (t₀ : ℝ) (1 - t₀))).trans (min_le_right _ _)]
  let s : unitInterval := ⟨t₀ - d, by linarith, by linarith⟩
  let t : unitInterval := ⟨t₀ + d, by linarith, by linarith⟩
  have hs : (s : ℝ) = t₀ - d := rfl
  have ht : (t : ℝ) = t₀ + d := rfl
  have hs0 : 0 < (s : ℝ) := by rw [hs]; linarith
  have hst : (s : ℝ) < t := by rw [hs, ht]; linarith
  have ht1 : (t : ℝ) < 1 := by rw [ht]; linarith
  have ht0 : 0 < (t : ℝ) := hs0.trans hst
  have hst' : s ≤ t := Subtype.coe_le_coe.1 hst.le
  -- covariances
  have gs := hb.gaussian.hasGaussianLaw_eval s
  have gt := hb.gaussian.hasGaussianLaw_eval t
  have ms := gs.memLp_two
  have mt := gt.memLp_two
  have cc : ∀ x y : unitInterval, x ≤ y → cov[b x, b y; P] = (x : ℝ) * (1 - y) := fun x y hxy => by
    rw [covariance_eq_sub (hb.gaussian.hasGaussianLaw_eval x).memLp_two (hb.gaussian.hasGaussianLaw_eval y).memLp_two, hb.mean, hb.mean,
      mul_zero, sub_zero]
    exact hb.cov x y hxy
  set l : ℝ := s / t with hl
  have hl0 : 0 < l := div_pos hs0 ht0
  have hlt : l * t = s := div_mul_cancel₀ _ ht0.ne'
  let W : Ω → ℝ := fun o => b s o - l * b t o
  have gpair : HasGaussianLaw (fun o => (W o, b t o)) P := by
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ - l • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (hb.gaussian.hasGaussianLaw_prodMk (s := s) (t := t)).map_fun L
  have gW : HasGaussianLaw W P := gpair.fst
  have mlt : MemLp (fun o => l * b t o) 2 P := mt.const_mul l
  have cWt : cov[W, b t; P] = 0 := by
    rw [covariance_fun_sub_left ms mlt mt, covariance_const_mul_left, cc s t hst', cc t t le_rfl]
    linear_combination -(1 - (t : ℝ)) * hlt
  have cWs : cov[W, b s; P] = (s : ℝ) * (1 - s) - l * (s * (1 - t)) := by
    rw [covariance_fun_sub_left ms mlt ms, covariance_const_mul_left, cc s s le_rfl, covariance_comm (b t) (b s), cc s t hst']
  have vW : 0 < Var[W; P] := by
    have h2 : Var[W; P] = (s : ℝ) * (1 - s) - l * (s * (1 - t)) := by
      rw [← covariance_self gW.aemeasurable]
      have h3 : cov[W, W; P] = cov[b s, W; P] - l * cov[b t, W; P] := by
        rw [← covariance_const_mul_left]
        exact covariance_fun_sub_left ms mlt gW.memLp_two
      rw [h3, covariance_comm (b s) W, covariance_comm (b t) W, cWt, cWs]
      ring
    rw [h2]
    have h4 : (s : ℝ) * (1 - s) - l * (s * (1 - t)) = s * (1 - l) := by
      linear_combination (s : ℝ) * hlt
    rw [h4]
    exact mul_pos hs0 (by rw [hl, sub_pos, div_lt_one ht0]; exact hst)
  have vt : 0 < Var[b t; P] := by
    rw [← covariance_self gt.aemeasurable, cc t t le_rfl]
    exact mul_pos ht0 (by linarith)
  have hind : IndepFun W (b t) P := gpair.indepFun_of_covariance_eq_zero cWt
  have p1 := gauss_pos gW vW (S := Iio (-l)) measurableSet_Iio (by rw [Real.volume_Iio]; exact ENNReal.top_ne_zero)
  have p2 := gauss_pos gt vt (S := Ioo 0 1) measurableSet_Ioo (by rw [Real.volume_Ioo]; simp)
  have p3 := hind.measure_inter_preimage_eq_mul _ _ (measurableSet_Iio (a := -l)) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 ?_) (measure_mono (s := W ⁻¹' Iio (-l) ∩ b t ⁻¹' Ioo 0 1) ?_)
  · rw [p3]
    exact mul_ne_zero p1 p2
  · rintro o ⟨w1, w2⟩
    have w1' : b s o - l * b t o < -l := w1
    have w3 : b s o < 0 := by nlinarith [w2.1, w2.2]
    have hφ : Continuous fun x : ℝ => b (projIcc 0 1 zero_le_one x) o := (hb.continuous o).comp continuous_projIcc
    have es : projIcc (0 : ℝ) 1 zero_le_one s = s := projIcc_val zero_le_one s
    have et : projIcc (0 : ℝ) 1 zero_le_one t = t := projIcc_val zero_le_one t
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hst.le hφ.continuousOn (show (0 : ℝ) ∈ _ by
      simp only [es, et]
      exact ⟨w3.le, w2.1.le⟩)
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hs0.le.trans hx.1, hx.2.trans ht1.le⟩
    simp only at hx0
    rw [projIcc_of_mem zero_le_one hx1] at hx0
    refine ⟨⟨x, hx1⟩, ?_, by rw [hx0, abs_zero]⟩
    have hx2 := hx.1
    have hx3 := hx.2
    rw [hs] at hx2
    rw [ht] at hx3
    show |x - t₀| < r
    exact abs_lt.2 ⟨by linarith, by linarith⟩

lemma coords_neg {n : ℕ} (k : Fin n → ℝ → ℝ) (h : unitInterval → ℝ) : coords k (fun t => -h t) = -coords k h := by
  funext i
  simp only [coords, Pi.neg_apply, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp)

/-- No bound for the modulus of the Brownian bridge. -/
lemma no_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : unitInterval → Ω → ℝ}
    (hb : IsBrownianBridge P b) {h : unitInterval → ℝ} (hh : Continuous h) (ht : ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ h t ≠ 0)
    (K : ℝ) (hK : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ → ℝ), IsTest f k → (∀ y, |f y| ≤ 1) →
      |∫ o, dirDeriv f k h (fun t => |b t o|) ∂P| ≤ K) : False := by
  obtain ⟨t₀, h0, h1, hne⟩ := ht
  have hm : ∀ t, Measurable fun o => |b t o| := fun t => continuous_abs.measurable.comp (hb.measurable t)
  have hc : ∀ o, Continuous fun t => |b t o| := fun o => (hb.continuous o).abs
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine unbounded P (X := fun t o => |b t o|) hm hc (fun _ _ => abs_nonneg _) (h := fun t => -h t) hh.neg h0 h1 (by linarith)
      (fun r hr => bridge_zero hb h0 h1 hr) K fun n f k hfk hf1 => ?_
    have h2 := hK n f k hfk hf1
    simp only [dirDeriv, coords_neg, map_neg, integral_neg, abs_neg] at h2 ⊢
    exact h2
  · exact unbounded P (X := fun t o => |b t o|) hm hc (fun _ _ => abs_nonneg _) hh h0 h1 hpos (fun r hr => bridge_zero hb h0 h1 hr) K hK

end OMA.P_arxiv_2606_11951

open OMA.S_arxiv_2606_11951 OMA.P_arxiv_2606_11951 MeasureTheory ProbabilityTheory Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_11951.main := by
  intro Ω _ P _ b hb h hh ht
  refine ⟨fun K => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact no_bound hb hh ht K fun n f k hfk hf1 => hcon n f k hfk hf1
  · intro _ _ V _ _ _ N _ l D hD hcon
    refine no_bound hb hh ht (∫ o, |D o| ∂P + ‖l‖ * (1 * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)‖ * N.variation.real Set.univ))
      fun n f k hfk hf1 => ?_
    rw [hcon n f k hfk]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hD.abs (Eventually.of_forall fun o => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf1 _)
    · refine (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => hf1 _)
