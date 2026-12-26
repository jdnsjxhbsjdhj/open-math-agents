import OMAReductions.R_mo_500979_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Brownian scaling and the zero-one law are from the verified sibling proofs.

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace OMA.P_mo_500979_R1_H4_R1_H2

private abbrev Paths := Fin 3 → ℝ≥0 → ℝ

private noncomputable def scale (f : Paths) : Paths := fun i t ↦ 2 * f i (t / 4)

private noncomputable def jointLaw (ν : Measure (ℝ≥0 → ℝ)) : Measure Paths :=
  Measure.pi (fun _ : Fin 3 ↦ ν)

private def BrownianMarginal (ν : Measure (ℝ≥0 → ℝ)) : Prop :=
  IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily


end OMA.P_mo_500979_R1_H4_R1_H2

namespace OMA.P_mo_500979_R1_H4_R1_H2

private theorem canonicalPreBrownian
    {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν) :
    IsPreBrownianReal (fun t (f : ℝ≥0 → ℝ) ↦ f t) ν where
  hasLaw I := ⟨(measurable_pi_lambda _ fun t ↦ measurable_pi_apply t.1).aemeasurable, hν I⟩

end OMA.P_mo_500979_R1_H4_R1_H2


namespace OMA.P_mo_500979_R1_H4_R1_H2

private theorem brownianScalePreserving
    {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν) :
    MeasurePreserving scale (jointLaw ν) (jointLaw ν) := by
  let : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  let S (f : ℝ≥0 → ℝ) (t : ℝ≥0) := 2 * f (t / 4)
  have hS : Measurable S :=
    measurable_pi_lambda _ fun t ↦ measurable_const.mul (measurable_pi_apply _)
  have hscalar : IsPreBrownianReal (fun t (f : ℝ≥0 → ℝ) ↦ S f t) ν := by
    have hsqrt : Real.sqrt (↑(1 / 4 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have h := (canonicalPreBrownian hν).smul (c := 1 / 4) (by norm_num)
    simpa [S, hsqrt, show Real.sqrt 4 = 2 by norm_num, div_eq_mul_inv, mul_comm (4⁻¹ : ℝ≥0)] using h
  have hlim : BrownianMarginal (ν.map S) := by
    intro I
    rw [Measure.map_map (g := I.restrict) (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _) hS]
    exact (hscalar.hasLaw I).map_eq
  exact measurePreserving_pi _ _ fun _ : Fin 3 ↦
    ⟨hS, IsProjectiveLimit.unique hlim hν⟩


private theorem independentProducts
    {ι A X Y : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure A} [IsProbabilityMeasure μ]
    {u : A → X} {v : A → Y} (hu : Measurable u) (hv : Measurable v)
    (hind : IndepFun u v μ) :
    IndepFun (fun (f : ι → A) i ↦ u (f i)) (fun (f : ι → A) i ↦ v (f i))
      (Measure.pi (fun _ : ι ↦ μ)) := by
  let U (f : ι → A) (i : ι) := u (f i)
  let V (f : ι → A) (i : ι) := v (f i)
  have hU : Measurable U := measurable_pi_iff.mpr fun i ↦ hu.comp (measurable_pi_apply i)
  have hV : Measurable V := measurable_pi_iff.mpr fun i ↦ hv.comp (measurable_pi_apply i)
  change IndepFun U V _
  rw [IndepFun_iff_Indep]
  refine IndepSets.indep hU.comap_le hV.comap_le
    (isPiSystem_pi.comap U) (isPiSystem_pi.comap V) ?_ ?_ ?_
  · rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]
    rfl
  · rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]
    rfl
  · rintro _ _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hUs : U ⁻¹' univ.pi s = univ.pi (fun i ↦ u ⁻¹' s i) := by ext; simp [U]
    have hVt : V ⁻¹' univ.pi t = univ.pi (fun i ↦ v ⁻¹' t i) := by ext; simp [V]
    simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
    rw [hUs, hVt, ← pi_inter_distrib, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      hind.measure_inter_preimage_eq_mul _ _ (hs i (mem_univ i)) (ht i (mem_univ i))

private theorem rawMarkov {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν) (a : ℝ≥0) :
    IndepFun (fun (f : Paths) i t ↦ f i (a + t) - f i a)
      (fun (f : Paths) i (t : Iic a) ↦ f i t) (jointLaw ν) := by
  let : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  exact independentProducts (u := fun (f : ℝ≥0 → ℝ) t ↦ f (a + t) - f a)
    (v := fun (f : ℝ≥0 → ℝ) (t : Iic a) ↦ f t)
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    ((canonicalPreBrownian hν).indepFun_shift a)

end OMA.P_mo_500979_R1_H4_R1_H2


namespace OMA.P_mo_500979_R1_H4_R1_H2

open scoped ENNReal symmDiff

private def pastPath (a : ℝ≥0) (f : Paths) (i : Fin 3) (t : Iic a) : ℝ :=
  f i t.1

private def pastSigma (a : ℝ≥0) : MeasurableSpace Paths :=
  MeasurableSpace.comap (pastPath a) inferInstance

private theorem pastPath_measurable (a : ℝ≥0) : Measurable (pastPath a) :=
  measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t.1).comp (measurable_pi_apply i)

private theorem pastSigma_le (a : ℝ≥0) : pastSigma a ≤ (inferInstance : MeasurableSpace Paths) :=
  (pastPath_measurable a).comap_le

private theorem pastSigma_mono : Monotone pastSigma := by
  intro a b hab
  let restrict (p : Fin 3 → Iic b → ℝ) (i : Fin 3) (t : Iic a) :=
    p i ⟨t, mem_Iic.mpr (t.2.trans hab)⟩
  have hm : Measurable restrict := measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply i)
  change MeasurableSpace.comap (restrict ∘ pastPath b) _ ≤ pastSigma b
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

private theorem pastSigma_generate : (⨆ n : ℕ, pastSigma (n : ℝ≥0)) = (inferInstance : MeasurableSpace Paths) := by
  apply le_antisymm (iSup_le fun _ ↦ pastSigma_le _) 
  change (⨆ i : Fin 3, MeasurableSpace.comap (Function.eval i)
    (⨆ t : ℝ≥0, MeasurableSpace.comap (Function.eval t) (borel ℝ))) ≤ _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun i ↦ iSup_le fun t ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hp : @Measurable Paths (Fin 3 → Iic (n : ℝ≥0) → ℝ) (pastSigma n)
      inferInstance (pastPath n) := measurable_iff_comap_le.mpr le_rfl
  have ht : @Measurable Paths ℝ (pastSigma n) (borel ℝ) (fun f ↦ f i t) :=
    (measurable_pi_apply (⟨t, mem_Iic.mpr hn⟩ : Iic (n : ℝ≥0))).comp
      ((measurable_pi_apply i).comp hp)
  exact ht.comap_le.trans (le_iSup (fun n : ℕ ↦ pastSigma (n : ℝ≥0)) n)

private theorem approxIncreasing {A : Type*} [mA : MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {m : ℕ → MeasurableSpace A}
    (hmono : Monotone m) (hgen : (⨆ n, m n) = mA)
    {s : Set A} (hs : MeasurableSet s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n t, MeasurableSet[m n] t ∧ μ (t ∆ s) < ε := by
  let C : Set (Set A) := {t | ∃ n, MeasurableSet[m n] t}
  have hc : IsSetRing C := by
    constructor
    · exact ⟨0, @MeasurableSet.empty _ (m 0)⟩
    · rintro _ _ ⟨j, hj⟩ ⟨k, hk⟩
      exact ⟨max j k, (hmono (le_max_left _ _) _ hj).union (hmono (le_max_right _ _) _ hk)⟩
    · rintro _ _ ⟨j, hj⟩ ⟨k, hk⟩
      exact ⟨max j k, (hmono (le_max_left _ _) _ hj).diff (hmono (le_max_right _ _) _ hk)⟩
  have hcover : ∃ D : Set (Set A), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, by simp, ?_, by simp⟩
    rw [singleton_subset_iff]
    exact ⟨0, @MeasurableSet.univ _ (m 0)⟩
  obtain ⟨t, ⟨n, ht⟩, hdist⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hc hcover
    (hgen.symm.trans (MeasurableSpace.measurableSpace_iSup_eq m)) hs hε
  exact ⟨n, t, ht, hdist⟩

private theorem scaleIteration (k : ℕ) (f : Paths) (i : Fin 3) (t : ℝ≥0) :
    scale^[k] f i t = (2 : ℝ) ^ k * f i (t * (4⁻¹ : ℝ≥0) ^ k) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', scale, ih, pow_succ', pow_succ', div_eq_mul_inv]
    simp only [mul_assoc]

private theorem scalePast {a b : ℝ≥0} {k : ℕ} (hle : b * (4⁻¹ : ℝ≥0) ^ k ≤ a)
    {t : Set Paths} (ht : MeasurableSet[pastSigma b] t) :
    MeasurableSet[pastSigma a] (scale^[k] ⁻¹' t) := by
  obtain ⟨u, hu, rfl⟩ := ht
  let factored (g : Fin 3 → Iic a → ℝ) (i : Fin 3) (t : Iic b) :=
    (2 : ℝ) ^ k * g i ⟨t.1 * (4⁻¹ : ℝ≥0) ^ k,
      mem_Iic.mpr ((mul_le_mul_left (mem_Iic.mp t.2) _).trans hle)⟩
  have hm : Measurable factored := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply i))
  refine ⟨factored ⁻¹' u, hm hu, ?_⟩
  ext f
  have hf : factored (pastPath a f) = pastPath b (scale^[k] f) := by
    funext i z
    exact (scaleIteration k f i z).symm
  change factored (pastPath a f) ∈ u ↔ pastPath b (scale^[k] f) ∈ u
  rw [hf]

private theorem invariantApproxPast {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    (hpres : MeasurePreserving scale (jointLaw ν) (jointLaw ν))
    {s : Set Paths} (hs : MeasurableSet s) (hinv : scale ⁻¹' s = s)
    {a : ℝ≥0} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t, MeasurableSet[pastSigma a] t ∧ jointLaw ν (t ∆ s) < ε := by
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have : IsProbabilityMeasure (jointLaw ν) := by unfold jointLaw; infer_instance
  let m (n : ℕ) := pastSigma (n : ℝ≥0)
  have hm : Monotone m := fun _ _ h ↦ pastSigma_mono (by exact_mod_cast h)
  obtain ⟨n, t, ht, hdist⟩ := approxIncreasing (μ := jointLaw ν) hm pastSigma_generate hs hε
  have hlim : Tendsto (fun k : ℕ ↦ (n : ℝ≥0) * (4⁻¹ : ℝ≥0) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4⁻¹ : ℝ≥0))
      (by positivity) (by norm_num)).const_mul (n : ℝ≥0)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
  refine ⟨scale^[k] ⁻¹' t, scalePast hk.le ht, ?_⟩
  have hinv' : scale^[k] ⁻¹' s = s := by
    exact Function.IsFixedPt.preimage_iterate hinv k
  rw [← hinv', ← preimage_symmDiff, hpres.iterate k |>.measure_preimage
    (((pastSigma_le _) _ ht).symmDiff hs).nullMeasurableSet]
  exact hdist

end OMA.P_mo_500979_R1_H4_R1_H2


namespace OMA.P_mo_500979_R1_H4_R1_H2

open scoped ENNReal symmDiff

private noncomputable def shiftPath (a : ℝ≥0) (f : Paths) (i : Fin 3) (t : ℝ≥0) : ℝ :=
  f i (a + t) - f i a

private theorem shiftPathPreserving {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    (a : ℝ≥0) : MeasurePreserving (shiftPath a) (jointLaw ν) (jointLaw ν) := by
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  let S (f : ℝ≥0 → ℝ) (t : ℝ≥0) := f (a + t) - f a
  have hm : Measurable S := measurable_pi_iff.mpr fun t ↦ by
    exact (measurable_pi_apply (a + t)).sub (measurable_pi_apply a)
  have hlim : BrownianMarginal (ν.map S) := by
    intro I
    rw [Measure.map_map (g := I.restrict) (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _) hm]
    exact (((canonicalPreBrownian hν).shift a).hasLaw I).map_eq
  exact measurePreserving_pi _ _ fun _ : Fin 3 ↦ ⟨hm, IsProjectiveLimit.unique hlim hν⟩

private theorem gaussianTailLe (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 v {x | a ≤ |x|} ≤ ENNReal.ofReal ((v : ℝ) / a ^ 2) := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [integral_id_gaussianReal, sub_zero] at hvar
  have hb := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 v)
    (f := fun x : ℝ ↦ x ^ 2) (ae_of_all _ fun x ↦ sq_nonneg x)
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq (a ^ 2)
  rw [hvar] at hb
  have heq : {x : ℝ | a ^ 2 ≤ x ^ 2} = {x | a ≤ |x|} := by
    ext x
    simp only [mem_ofPred_eq, ← sq_abs x, sq_le_sq₀ ha.le (abs_nonneg _)]
  rw [heq] at hb
  have hreal : (gaussianReal 0 v).real {x | a ≤ |x|} ≤ (v : ℝ) / a ^ 2 := 
    (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by rwa [mul_comm])
  have hc := ENNReal.ofReal_le_ofReal hreal
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hc

private noncomputable def cutoff (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n

private theorem incrementTendsZero {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    (i : Fin 3) (t : ℝ≥0) :
    ∀ᵐ f ∂jointLaw ν, Tendsto (fun n ↦ f i (t + cutoff n) - f i t) atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have hbound (q : ℚ) (hq : 0 < q) (n : ℕ) :
      jointLaw ν {f | (q : ℝ) ≤ |f i (t + cutoff n) - f i t|}
        ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ n / (q : ℝ) ^ 2) := by
    have hN := ((canonicalPreBrownian hν).shift t).hasLaw_eval (cutoff n)
    have hEval : HasLaw (fun f : Paths ↦ f i) ν (jointLaw ν) :=
      (measurePreserving_eval (μ := fun _ : Fin 3 ↦ ν) i).hasLaw
    have hl := hN.comp hEval
    change HasLaw (fun f : Paths ↦ f i (t + cutoff n) - f i t)
      (gaussianReal 0 (cutoff n)) (jointLaw ν) at hl
    have hm : MeasurableSet {x : ℝ | (q : ℝ) ≤ |x|} :=
      measurableSet_le measurable_const measurable_id.abs
    rw [hl.measure_eq hm]
    simpa [cutoff] using gaussianTailLe (cutoff n) (a := (q : ℝ)) (by exact_mod_cast hq)
  have hall : ∀ᵐ f ∂jointLaw ν, ∀ q : ℚ, 0 < q →
      ∀ᶠ n in atTop, |f i (t + cutoff n) - f i t| < (q : ℝ) := by
    refine ae_all_iff.mpr fun q ↦ ?_
    by_cases hq : 0 < q
    · have hsum : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n / (q : ℝ) ^ 2) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).div_const _
      have hfin := (lt_of_le_of_lt (ENNReal.tsum_le_tsum (hbound q hq))
        hsum.tsum_ofReal_lt_top).ne
      exact (ae_eventually_notMem hfin).mono fun f hf _ ↦ hf.mono fun n hn ↦ lt_of_not_ge hn
    · exact ae_of_all _ fun _ h ↦ (hq h).elim
  filter_upwards [hall] with f hf
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
  have hq' : 0 < q := by exact_mod_cast hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf q hq')
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).trans hqε⟩

private theorem shiftEvalTends {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    (i : Fin 3) (t : ℝ≥0) :
    ∀ᵐ f ∂jointLaw ν, Tendsto (fun n ↦ shiftPath (cutoff n) f i t) atTop (𝓝 (f i t)) := by
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have hzero : ∀ᵐ f ∂jointLaw ν, f i 0 = 0 :=
    (measurePreserving_eval (μ := fun _ : Fin 3 ↦ ν) i).quasiMeasurePreserving.ae
      ((canonicalPreBrownian hν).eval_zero_ae_eq_zero)
  filter_upwards [incrementTendsZero hν i t, incrementTendsZero hν i 0, hzero] with f ht h0 hf
  have h1 := ht.add_const (f i t)
  have h2 := h1.sub h0
  simpa [shiftPath, add_comm (cutoff _) t, hf] using h2

end OMA.P_mo_500979_R1_H4_R1_H2


namespace OMA.P_mo_500979_R1_H4_R1_H2

open scoped ENNReal symmDiff

private def lowerEvent (i : Fin 3) (t : ℝ≥0) (r : ℝ) : Set Paths :=
  {f | f i t < r}

private theorem measurableLowerEvent (i : Fin 3) (t : ℝ≥0) (r : ℝ) :
    MeasurableSet (lowerEvent i t r) :=
  measurableSet_lt ((measurable_pi_apply t).comp (measurable_pi_apply i)) measurable_const

private theorem lowerEventGenerate :
    (inferInstance : MeasurableSpace Paths) =
      MeasurableSpace.generateFrom {s | ∃ i t r, s = lowerEvent i t r} := by
  let C := {s | ∃ i t r, s = lowerEvent i t r}
  apply le_antisymm
  · change (⨆ i : Fin 3, MeasurableSpace.comap (Function.eval i)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (Function.eval t) (borel ℝ))) ≤ _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun i ↦ iSup_le fun t ↦ ?_
    rw [borel_eq_generateFrom_Iio, MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨i, t, r, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i, t, r, rfl⟩
    exact measurableLowerEvent i t r

private theorem lowerEventShift {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    (i : Fin 3) (t : ℝ≥0) (r : ℝ) :
    Tendsto (fun n ↦ jointLaw ν ((shiftPath (cutoff n) ⁻¹' lowerEvent i t r) ∆ lowerEvent i t r))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have : IsProbabilityMeasure (jointLaw ν) := by unfold jointLaw; infer_instance
  have hEval : HasLaw (fun f : Paths ↦ f i) ν (jointLaw ν) :=
    (measurePreserving_eval (μ := fun _ : Fin 3 ↦ ν) i).hasLaw
  have hl := ((canonicalPreBrownian hν).hasLaw_eval t).comp hEval
  have hmeas := measurableLowerEvent i t r
  rw [← measure_empty (μ := jointLaw ν)]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty
    (fun n ↦ ((shiftPathPreserving hν _).measurable hmeas).symmDiff hmeas) ?_
  have hsame : ∀ᵐ f ∂jointLaw ν, ∀ᶠ n : ℕ in atTop,
      shiftPath (cutoff n) f i t < r ↔ f i t < r := by
    by_cases h0 : t = 0
    · subst t
      filter_upwards [(measurePreserving_eval (μ := fun _ : Fin 3 ↦ ν) i).quasiMeasurePreserving.ae
        ((canonicalPreBrownian hν).eval_zero_ae_eq_zero)] with f hf
      exact Eventually.of_forall (fun n ↦ by simp [shiftPath, hf])
    · have : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal h0
      have hr : ∀ᵐ f ∂jointLaw ν, f i t ≠ r := by
        rw [ae_iff]
        have hz := hl.measure_eq (p := fun x ↦ x = r) (measurableSet_singleton r)
        rw [show {x : ℝ | x = r} = {r} from rfl, measure_singleton] at hz
        simpa only [not_not, Function.comp_def] using hz
      filter_upwards [shiftEvalTends hν i t, hr] with f hf hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hf.eventually (gt_mem_nhds h)).mono fun n hn ↦ iff_of_true hn h
      · exact (hf.eventually (lt_mem_nhds h)).mono fun n hn ↦
          iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge h.le)
  filter_upwards [hsame] with f hf
  filter_upwards [hf] with n hn
  simp [Set.mem_symmDiff, lowerEvent, hn]

private theorem shiftsContinuousInMeasure {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    {s : Set Paths} (hs : MeasurableSet s) :
    Tendsto (fun n ↦ jointLaw ν ((shiftPath (cutoff n) ⁻¹' s) ∆ s)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have : IsProbabilityMeasure (jointLaw ν) := by unfold jointLaw; infer_instance
  let μ := jointLaw ν
  let T (n : ℕ) := shiftPath (cutoff n)
  let D (s : Set Paths) (n : ℕ) : ℝ≥0∞ := μ ((T n ⁻¹' s) ∆ s)
  let C : Set (Set Paths) := {s | MeasurableSet s ∧ Tendsto (D s) atTop (𝓝 0)}
  have huniv : univ ∈ C := ⟨MeasurableSet.univ, by simp [D]⟩
  have hempty : ∅ ∈ C := ⟨MeasurableSet.empty, by simp [D]⟩
  have hr : IsSetRing C := by
    refine ⟨hempty, ?_, ?_⟩
    · rintro s t ⟨hs, hsf⟩ ⟨ht, htf⟩
      have hbound (n : ℕ) : D (s ∪ t) n ≤ D s n + D t n := by
        unfold D
        rw [preimage_union]
        exact (measure_mono union_symmDiff_union_subset).trans (measure_union_le _ _)
      exact ⟨hs.union ht, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hsf.add htf) (fun _ ↦ zero_le) hbound⟩
    · rintro s t ⟨hs, hsf⟩ ⟨ht, htf⟩
      have hbound (n : ℕ) : D (s \ t) n ≤ D s n + D t n := by
        unfold D
        rw [preimage_sdiff]
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro x
        simp only [mem_symmDiff, Set.mem_sdiff, mem_union]
        tauto
      exact ⟨hs.diff ht, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hsf.add htf) (fun _ ↦ zero_le) hbound⟩
  have hgen : (inferInstance : MeasurableSpace Paths) = MeasurableSpace.generateFrom C := by
    apply le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h ↦ h.1)
    rw [lowerEventGenerate]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨i, t, r, rfl⟩
    exact ⟨measurableLowerEvent i t r, lowerEventShift hν i t r⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hc : ∃ D : Set (Set Paths), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 := by
    exact ⟨{univ}, by simp, singleton_subset_iff.mpr huniv, by simp⟩
  have hpos : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨t, ⟨hm, ht⟩, hdist⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ) hr hc hgen hs hpos
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp ht) _ hpos] with n hn
  have hpre : μ ((T n ⁻¹' s) ∆ (T n ⁻¹' t)) < ε / 3 := by
    rwa [← preimage_symmDiff, (shiftPathPreserving hν (cutoff n)).measure_preimage
      (hs.symmDiff hm).nullMeasurableSet, symmDiff_comm]
  calc
    μ ((T n ⁻¹' s) ∆ s)
        ≤ μ ((T n ⁻¹' s) ∆ (T n ⁻¹' t)) + D t n + μ (t ∆ s) := by
      calc
        _ ≤ μ ((T n ⁻¹' s) ∆ (T n ⁻¹' t)) + μ ((T n ⁻¹' t) ∆ s) :=
          measure_symmDiff_le _ _ _
        _ ≤ μ ((T n ⁻¹' s) ∆ (T n ⁻¹' t)) + (D t n + μ (t ∆ s)) :=
          add_le_add le_rfl (measure_symmDiff_le (T n ⁻¹' t) t s)
        _ = _ := (add_assoc _ _ _).symm
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by simp

end OMA.P_mo_500979_R1_H4_R1_H2


namespace OMA.P_mo_500979_R1_H4_R1_H2

open scoped ENNReal symmDiff

private theorem independentPastShift {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    {a : ℝ≥0} {t u : Set Paths} (ht : MeasurableSet[pastSigma a] t) (hu : MeasurableSet u) :
    jointLaw ν (t ∩ (shiftPath a ⁻¹' u)) =
      jointLaw ν t * jointLaw ν (shiftPath a ⁻¹' u) := by
  obtain ⟨v, hv, rfl⟩ := ht
  exact (rawMarkov hν a).symm.measure_inter_preimage_eq_mul _ _ hv hu

private theorem exactScalingZeroOne {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    (hpres : MeasurePreserving scale (jointLaw ν) (jointLaw ν))
    {s : Set Paths} (hs : MeasurableSet s) (hinv : scale ⁻¹' s = s) :
    jointLaw ν s = 0 ∨ jointLaw ν s = 1 := by
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have : IsProbabilityMeasure (jointLaw ν) := by unfold jointLaw; infer_instance
  let μ := jointLaw ν
  let p := μ.real s
  have hp : p * (1 - p) = 0 := by
    by_contra hn
    let ε : ℝ := |p * (1 - p)| / 4
    have hε : 0 < ε := div_pos (abs_pos.mpr hn) (by norm_num)
    have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.mp (shiftsContinuousInMeasure hν hs)) _
      hε').exists
    let a := cutoff n
    let u := shiftPath a ⁻¹' s
    have ha : 0 < a := by unfold a cutoff; positivity
    obtain ⟨t, ht, hdist⟩ := invariantApproxPast hν hpres hs hinv ha hε'
    have htm : MeasurableSet t := pastSigma_le _ _ ht
    have hum : MeasurableSet u := (shiftPathPreserving hν a).measurable hs
    have hdist_t : μ.real (t ∆ s) < ε := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hdist
      simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using this
    have hdist_u : μ.real (u ∆ s) ≤ ε := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
      simpa [u, a, μ, Measure.real, ENNReal.toReal_ofReal hε.le] using this
    have htu : μ.real (t ∩ u) = μ.real t * p := by
      have h := independentPastShift hν ht hs
      simpa [Measure.real, u, μ, p, ENNReal.toReal_mul,
        (shiftPathPreserving hν a).measure_preimage hs.nullMeasurableSet] using congrArg ENNReal.toReal h
    have hsub : s ∆ (t ∩ u) ⊆ (t ∆ s) ∪ (u ∆ s) := by
      intro x
      simp only [mem_symmDiff, mem_inter_iff, mem_union]
      tauto
    have hsum : μ.real (s ∆ (t ∩ u)) ≤ μ.real (t ∆ s) + μ.real (u ∆ s) :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hf := (abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) hs.nullMeasurableSet (htm.inter hum).nullMeasurableSet).trans hsum
    have hg := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) htm.nullMeasurableSet hs.nullMeasurableSet
    have hg' : |(μ.real t - p) * p| ≤ μ.real (t ∆ s) := by
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      calc
        _ ≤ μ.real (t ∆ s) * p := by gcongr
        _ ≤ _ := mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    have he : |p * (1 - p)| ≤ μ.real (t ∆ s) + μ.real (u ∆ s) + μ.real (t ∆ s) := by
      have heq : p * (1 - p) = (p - μ.real (t ∩ u)) + (μ.real t - p) * p := by
        rw [htu]
        ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add hf hg')
    linarith [show 4 * ε = |p * (1 - p)| by unfold ε; ring]
  rcases mul_eq_zero.mp hp with hz | ho
  · left
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top μ s)
  · right
    have hone : p = 1 := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) ENNReal.one_ne_top).mp (by simpa [p, Measure.real] using hone)

end OMA.P_mo_500979_R1_H4_R1_H2

namespace OMA.P_mo_500979_R1_H4_R1_H2

private theorem hitsPositiveEvent {ν : Measure (ℝ≥0 → ℝ)}
    (hν : BrownianMarginal ν) (A : Set Paths) (hA : MeasurableSet A)
    (hpos : jointLaw ν A ≠ 0) :
    ∀ᵐ f ∂jointLaw ν, ∃ n : ℕ, (scale^[n]) f ∈ A := by
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have : IsProbabilityMeasure (jointLaw ν) := by unfold jointLaw; infer_instance
  let B := ⋃ n : ℕ, (scale^[n]) ⁻¹' A
  have hp := brownianScalePreserving hν
  have hm : MeasurableSet B := MeasurableSet.iUnion fun n ↦ (hp.iterate n).measurable hA
  have hsub : scale ⁻¹' B ⊆ B := by
    intro f hf
    change scale f ∈ B at hf
    obtain ⟨n, hn⟩ := mem_iUnion.mp hf
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    change (scale^[n + 1]) f ∈ A
    rw [Function.iterate_succ_apply]
    exact hn
  have heq : scale ⁻¹' B =ᵐ[jointLaw ν] B := by
    apply ae_eq_of_subset_of_measure_ge hsub _ (hp.measurable hm).nullMeasurableSet
      (measure_ne_top _ _)
    exact (hp.measure_preimage hm.nullMeasurableSet).ge
  obtain ⟨C, hC, hCB, hfix⟩ :=
    hp.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae hm.nullMeasurableSet heq
  have hAB : A ⊆ B := fun f hf ↦ mem_iUnion.mpr ⟨0, hf⟩
  have hB : jointLaw ν B = 1 := by
    rw [← measure_congr hCB]
    refine (exactScalingZeroOne hν hp hC hfix).resolve_left ?_
    intro hc
    exact hpos (le_antisymm ((measure_mono hAB).trans (by rw [← measure_congr hCB, hc])) bot_le)
  filter_upwards [(mem_ae_iff_prob_eq_one hm).mpr hB] with f hf
  exact mem_iUnion.mp hf

end OMA.P_mo_500979_R1_H4_R1_H2

open OMA.P_mo_500979_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_mo_500979_R1_H4_R1.H2 :=
  fun ν hν A hA hpos ↦ hitsPositiveEvent hν A hA hpos
