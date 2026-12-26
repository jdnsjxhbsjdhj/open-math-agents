import OMAReductions.R_mo_500979_R1
import Mathlib

-- Credit: @longvvy

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal symmDiff

private abbrev RealSample := ℝ≥0 → ℝ
private abbrev Triple := Fin 3 → RealSample

private noncomputable def dilate (f : Triple) : Triple :=
  fun i t ↦ 2 * f i (t / 4)

private lemma dilate_iterate (n : ℕ) (f : Triple) (i : Fin 3) (t : ℝ≥0) :
    dilate^[n] f i t = 2 ^ n * f i (t / 4 ^ n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change 2 * dilate^[n] f i (t / 4) = _
    rw [ih, div_div, pow_succ', pow_succ', mul_assoc]

private lemma coordinateLaw {ν : Measure RealSample}
    (hν : IsProjectiveLimit ν BrownianReal.projectiveFamily) :
    IsPreBrownianReal (fun t (f : RealSample) ↦ f t) ν where
  hasLaw I := ⟨(measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _).aemeasurable, hν I⟩

-- Group the independent pairs by past and future instead of by coordinate.
private lemma tripleIndep {ν : Measure RealSample} [IsProbabilityMeasure ν]
    {X Y : RealSample → RealSample} (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y ν) :
    IndepFun (fun (f : Triple) i ↦ X (f i)) (fun (f : Triple) i ↦ Y (f i))
      (Measure.pi (fun _ : Fin 3 ↦ ν)) := by
  let P := fun _ : Fin 3 ↦ ν.map X
  let Q := fun _ : Fin 3 ↦ ν.map Y
  have hp : MeasurePreserving (fun f ↦ (X f, Y f)) ν ((ν.map X).prod (ν.map Y)) :=
    ⟨hX.prodMk hY, h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable⟩
  have hpair := (measurePreserving_arrowProdEquivProdArrow RealSample RealSample (Fin 3) P Q).comp
    (measurePreserving_pi (fun _ : Fin 3 ↦ ν) (fun i ↦ (P i).prod (Q i))
      (f := fun _ f ↦ (X f, Y f)) fun _ ↦ hp)
  have hx := measurePreserving_pi (fun _ : Fin 3 ↦ ν) P (f := fun _ ↦ X)
    (fun _ ↦ ⟨hX, rfl⟩)
  have hy := measurePreserving_pi (fun _ : Fin 3 ↦ ν) Q (f := fun _ ↦ Y)
    (fun _ ↦ ⟨hY, rfl⟩)
  rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
    hx.map_eq, hy.map_eq]
  exact hpair.map_eq

private noncomputable def future (a : ℝ≥0) (f : RealSample) : RealSample :=
  fun t ↦ f (a + (t - a)) - f a

private noncomputable def past (a : ℝ≥0) (f : RealSample) : RealSample :=
  fun t ↦ f (min t a)

private lemma splitIndep {ν : Measure RealSample} (hν : IsProjectiveLimit ν BrownianReal.projectiveFamily)
    (a : ℝ≥0) :
    IndepFun (fun (f : Triple) i ↦ future a (f i)) (fun (f : Triple) i ↦ past a (f i))
      (Measure.pi (fun _ : Fin 3 ↦ ν)) := by
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine tripleIndep (by unfold future; fun_prop) (by unfold past; fun_prop) ?_
  exact ((coordinateLaw hν).indepFun_shift a).comp
    (φ := fun (g : RealSample) t ↦ g (t - a))
    (ψ := fun (g : Iic a → ℝ) (t : ℝ≥0) ↦ g ⟨min t a, mem_Iic.mpr (min_le_right t a)⟩)
    (by fun_prop) (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)

-- An event in this ring only sees increments inside a bounded interval away from zero.
private def agrees (a b : ℝ≥0) (f g : Triple) : Prop :=
  ∀ i u v, u ∈ Icc a b → v ∈ Icc a b → f i u - f i v = g i u - g i v

private def bands : Set (Set Triple) :=
  {A | MeasurableSet A ∧ ∃ a b : ℝ≥0, 0 < a ∧
    ∀ f g, agrees a b f g → (f ∈ A ↔ g ∈ A)}

private lemma band_combine {A B : Set Triple} (hA : A ∈ bands) (hB : B ∈ bands)
    {C : Set Triple} (hC : MeasurableSet C)
    (hop : ∀ f g, (f ∈ A ↔ g ∈ A) → (f ∈ B ↔ g ∈ B) → (f ∈ C ↔ g ∈ C)) :
    C ∈ bands := by
  obtain ⟨_, a, b, ha, hf⟩ := hA
  obtain ⟨_, c, d, hc, hg⟩ := hB
  refine ⟨hC, min a c, max b d, lt_min ha hc, fun f g h ↦ hop f g (hf f g ?_) (hg f g ?_)⟩
  · have sub := Icc_subset_Icc (min_le_left a c) (le_max_left b d)
    exact fun i u v hu hv ↦ h i u v (sub hu) (sub hv)
  · have sub := Icc_subset_Icc (min_le_right a c) (le_max_right b d)
    exact fun i u v hu hv ↦ h i u v (sub hu) (sub hv)

private lemma band_ring : IsSetRing bands where
  empty_mem := ⟨MeasurableSet.empty, 1, 1, one_pos, fun _ _ _ ↦ Iff.rfl⟩
  union_mem _ _ hA hB := band_combine hA hB (hA.1.union hB.1)
    (fun _ _ h k ↦ or_congr h k)
  sdiff_mem _ _ hA hB := band_combine hA hB (hA.1.diff hB.1)
    (fun _ _ h k ↦ and_congr h (not_congr k))

private lemma band_separation {ν : Measure RealSample}
    (hν : IsProjectiveLimit ν BrownianReal.projectiveFamily)
    {A : Set Triple} (hA : A ∈ bands) :
    let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
    ∃ n : ℕ, μ (A ∩ dilate^[n] ⁻¹' A) = μ A * μ (dilate^[n] ⁻¹' A) := by
  intro μ
  obtain ⟨hm, a, b, ha, h⟩ := hA
  have hg := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ≥0) < 4 by norm_num)
  obtain ⟨n, hn⟩ := (hg.eventually (eventually_ge_atTop (b / a))).exists
  have hb : b ≤ a * 4 ^ n := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hn
  let X : Triple → Triple := fun f i ↦ future a (f i)
  let Y : Triple → Triple := fun f i ↦ past a (f i)
  have hx : X ⁻¹' A = A := by
    ext f
    refine h (X f) f ?_
    intro i u v hu hv
    simp only [X, future, add_tsub_cancel_of_le hu.1, add_tsub_cancel_of_le hv.1]
    ring
  have hy : Y ⁻¹' (dilate^[n] ⁻¹' A) = dilate^[n] ⁻¹' A := by
    ext f
    refine h (dilate^[n] (Y f)) (dilate^[n] f) ?_
    intro i u v hu hv
    have small (t : ℝ≥0) (ht : t ≤ b) : t / 4 ^ n ≤ a :=
      (div_le_iff₀ (by positivity)).mpr (ht.trans hb)
    simp only [dilate_iterate, Y, past, min_eq_left (small u hu.2), min_eq_left (small v hv.2)]
  have md : Measurable dilate := by unfold dilate; fun_prop
  have H : IndepFun X Y μ := splitIndep hν a
  refine ⟨n, ?_⟩
  simpa only [hx, hy] using H.measure_inter_preimage_eq_mul A (dilate^[n] ⁻¹' A)
    hm (hm.preimage (md.iterate n))

-- Scaling gives convergence in probability, without continuity of canonical paths.
private lemma small_values {μ : Measure Triple} [IsProbabilityMeasure μ]
    (hS : MeasurePreserving dilate μ μ) (i : Fin 3) :
    ∃ u : ℕ → ℝ≥0, (∀ n, 0 < u n) ∧
      ∀ᵐ f ∂μ, Tendsto (fun n ↦ f i (u n)) atTop (𝓝 0) := by
  let V (n : ℕ) (f : Triple) := f i 1 / 2 ^ n
  have hV : TendstoInMeasure μ V atTop (fun _ ↦ (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (show Measurable (V n) by unfold V; fun_prop).aestronglyMeasurable)
      (Eventually.of_forall fun f ↦ ?_)
    exact (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).const_div_atTop _
  have hW : TendstoInMeasure μ (fun (n : ℕ) (f : Triple) ↦ f i (1 / 4 ^ n))
      atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist] at hV ⊢
    intro ε hε
    refine (hV ε hε).congr fun n ↦ ?_
    have hm : MeasurableSet {f | ε ≤ dist (V n f) 0} :=
      measurableSet_le measurable_const
        ((show Measurable (V n) by unfold V; fun_prop).dist measurable_const)
    rw [← (hS.iterate n).measure_preimage hm.nullMeasurableSet]
    congr 1
    ext f
    simp only [mem_preimage, mem_ofPred_eq, V, dilate_iterate,
      mul_div_cancel_left₀ _ (show (2 : ℝ) ^ n ≠ 0 by positivity)]
  obtain ⟨k, _, hk⟩ := hW.exists_seq_tendsto_ae
  exact ⟨fun n ↦ 1 / 4 ^ k n, fun _ ↦ by positivity, hk⟩

private lemma measurable_increment (i : Fin 3) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) :
    Measurable[MeasurableSpace.generateFrom bands] (fun f : Triple ↦ f i u - f i v) := by
  intro s hs
  refine MeasurableSpace.measurableSet_generateFrom ?_
  refine ⟨hs.preimage (by fun_prop), min u v, max u v, lt_min hu hv, ?_⟩
  intro f g h
  have e := h i u v ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [mem_preimage, e]

private lemma measurable_reconstruction {Ω : Type} [MeasurableSpace Ω] (F : Ω → Triple)
    (h : ∀ i u v, 0 < u → 0 < v → Measurable (fun x ↦ F x i u - F x i v))
    (u : Fin 3 → ℕ → ℝ≥0) (hu : ∀ i n, 0 < u i n) :
    Measurable (fun x i (t : ℝ≥0) ↦ if t = 0 then (0 : ℝ) else
      limsup (fun n ↦ F x i t - F x i (u i n)) atTop) := by
  refine measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun t ↦ ?_
  by_cases ht : t = 0
  · simp only [if_pos ht]
    exact measurable_const
  · simp only [if_neg ht]
    exact Measurable.limsup fun n ↦ h i t (u i n) (pos_of_ne_zero ht) (hu i n)

private lemma recover_paths {μ : Measure Triple} [IsProbabilityMeasure μ]
    (hS : MeasurePreserving dilate μ μ) (h0 : ∀ᵐ f ∂μ, ∀ i, f i 0 = 0) :
    ∃ R : Triple → Triple, Measurable[MeasurableSpace.generateFrom bands] R ∧ R =ᵐ[μ] id := by
  choose u hu hlim using small_values hS
  let R : Triple → Triple := fun f i t ↦
    if t = 0 then 0 else limsup (fun n ↦ f i t - f i (u i n)) atTop
  refine ⟨R, @measurable_reconstruction Triple (MeasurableSpace.generateFrom bands)
    id (fun i _ _ hu hv ↦ measurable_increment i hu hv) u hu, ?_⟩
  · filter_upwards [h0, ae_all_iff.mpr hlim] with f hf hl
    funext i t
    change (if t = 0 then 0 else limsup (fun n ↦ f i t - f i (u i n)) atTop) = f i t
    split
    · subst t
      exact (hf i).symm
    · have ht : Tendsto (fun n ↦ f i t - f i (u i n)) atTop (𝓝 (f i t)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := f i t)).sub (hl i)
      exact ht.limsup_eq

private lemma approx_band {μ : Measure Triple} [IsProbabilityMeasure μ]
    (hS : MeasurePreserving dilate μ μ) (h0 : ∀ᵐ f ∂μ, ∀ i, f i 0 = 0)
    {s : Set Triple} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ bands, μ.real (A ∆ s) < ε := by
  obtain ⟨R, hm, he⟩ := recover_paths hS h0
  have hle : MeasurableSpace.generateFrom bands ≤ (inferInstance : MeasurableSpace Triple) :=
    MeasurableSpace.generateFrom_le fun _ h ↦ h.1
  have hu : univ ∈ bands := ⟨MeasurableSet.univ, 1, 1, one_pos, fun _ _ _ ↦ Iff.rfl⟩
  obtain ⟨A, hA, hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := MeasurableSpace.generateFrom bands) (μ := μ.trim hle) band_ring
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr hu, by simp⟩
    rfl (hm hs) (ENNReal.ofReal_pos.mpr hε)
  have hRs : R ⁻¹' s =ᵐ[μ] s := by
    filter_upwards [he] with f hf
    exact congrArg (fun g ↦ g ∈ s) hf
  have hl : μ (A ∆ s) < ENNReal.ofReal ε := by
    rw [← measure_congr ((ae_eq_refl A).symmDiff hRs)]
    exact (le_trim hle).trans_lt hd
  refine ⟨A, hA, ?_⟩
  simpa only [ENNReal.toReal_ofReal hε.le, measureReal_def] using
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hl

private lemma gap_bound {μ : Measure Triple} [IsProbabilityMeasure μ]
    {A B s : Set Triple} (he : μ.real (B ∆ s) = μ.real (A ∆ s))
    (hi : μ.real (A ∩ B) = μ.real A * μ.real A) :
    μ.real s * (1 - μ.real s) ≤ 4 * μ.real (A ∆ s) := by
  have hsub : s \ (A ∩ B) ⊆ (A ∆ s) ∪ (B ∆ s) := by
    intro f hf
    by_cases ha : f ∈ A
    · exact Or.inr (Or.inr ⟨hf.1, fun hb ↦ hf.2 ⟨ha, hb⟩⟩)
    · exact Or.inl (Or.inr ⟨hf.1, ha⟩)
  have hl : μ.real s - μ.real (A ∩ B) ≤ μ.real (A ∆ s) + μ.real (B ∆ s) :=
    (le_measureReal_sdiff (by finiteness)).trans
      ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  have hu : μ.real A - μ.real s ≤ μ.real (A ∆ s) :=
    (le_measureReal_sdiff (by finiteness)).trans (measureReal_mono subset_union_left)
  have hsq : (μ.real A - μ.real s) * (μ.real A + μ.real s) ≤ μ.real (A ∆ s) * (1 + 1) :=
    mul_le_mul hu (add_le_add measureReal_le_one measureReal_le_one)
      (add_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
  rw [he, hi] at hl
  linarith only [hl, hsq]

theorem OMA.solution : OMA.R_mo_500979_R1.H3 := by
  intro ν hν μ S hS s hs hinv
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have h0 : ∀ᵐ f ∂μ, ∀ i, f i 0 = 0 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    exact (measurePreserving_eval (fun _ : Fin 3 ↦ ν) i).quasiMeasurePreserving.ae
      (coordinateLaw hν).eval_zero_ae_eq_zero
  have hinv' : dilate ⁻¹' s =ᵐ[μ] s := by
    filter_upwards [hinv] with f hf using propext hf
  have mp : MeasurePreserving dilate μ μ := hS
  by_cases hz : μ s = 0
  · exact Or.inl hz
  right
  by_contra ho
  have hp : 0 < μ.real s := ENNReal.toReal_pos hz (measure_ne_top _ _)
  have hq : μ.real s < 1 :=
    lt_of_le_of_ne measureReal_le_one (fun h ↦ ho ((ENNReal.toReal_eq_one_iff _).mp h))
  have hgap := mul_pos hp (sub_pos.mpr hq)
  obtain ⟨A, hA, hd⟩ := approx_band mp h0 hs (div_pos hgap (show (0 : ℝ) < 4 by norm_num))
  obtain ⟨n, hn⟩ := band_separation hν hA
  have he : μ.real ((dilate^[n] ⁻¹' A) ∆ s) = μ.real (A ∆ s) := by
    have hsn := mp.quasiMeasurePreserving.preimage_iterate_ae_eq n hinv'
    rw [← measureReal_congr ((ae_eq_refl (dilate^[n] ⁻¹' A)).symmDiff hsn),
      ← preimage_symmDiff]
    exact (mp.iterate n).measureReal_preimage (hA.1.symmDiff hs).nullMeasurableSet
  have hi : μ.real (A ∩ dilate^[n] ⁻¹' A) = μ.real A * μ.real A := by
    change μ (A ∩ dilate^[n] ⁻¹' A) = μ A * μ (dilate^[n] ⁻¹' A) at hn
    rw [(mp.iterate n).measure_preimage hA.1.nullMeasurableSet] at hn
    exact (congrArg ENNReal.toReal hn).trans ENNReal.toReal_mul
  linarith only [hd, gap_bound he hi]
