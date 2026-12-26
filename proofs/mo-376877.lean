import OMAStatements.S_mo_376877

open OMA.S_mo_376877
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory

instance (t : ℝ≥0) : IsProbabilityMeasure (wn t) := by
  unfold wn
  infer_instance

lemma wn_lln (t : ℝ≥0) : ∀ᵐ x ∂(wn t),
    Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (x i) ^ 2) / (n : ℝ)) Filter.atTop (nhds (t : ℝ)) := by
  have hmap : ∀ i, (wn t).map (fun x => x i) = gaussianReal 0 t := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 t) i).map_eq
  have hsq : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 t) :=
    (memLp_id_gaussianReal (μ := 0) (v := t) 2).integrable_sq
  have hval : ∫ y, y ^ 2 ∂(gaussianReal 0 t) = t := by
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 t) (X := fun y : ℝ => y)
      aemeasurable_id integral_id_gaussianReal
    rw [← h]
    exact variance_id_gaussianReal
  have hint : Integrable (fun x : ℕ → ℝ => (x 0) ^ 2) (wn t) := by
    have h := hsq
    rw [← hmap 0] at h
    exact h.comp_measurable (measurable_pi_apply 0)
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => (x i) ^ 2) (wn t) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 t) (X := fun _ y => y ^ 2)
      (fun _ => measurable_id.pow_const 2)
  have hid : ∀ i, IdentDistrib (fun x : ℕ → ℝ => (x i) ^ 2) (fun x => (x 0) ^ 2) (wn t) (wn t) := by
    intro i
    have h : IdentDistrib (fun x : ℕ → ℝ => x i) (fun x => x 0) (wn t) (wn t) :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        by rw [hmap, hmap]⟩
    exact h.comp (measurable_id.pow_const 2)
  have h := strong_law_ae_real (fun (i : ℕ) (x : ℕ → ℝ) => (x i) ^ 2) hint
    (fun i j hij => hind.indepFun hij) hid
  have e : ∫ x, (x 0) ^ 2 ∂(wn t) = t := by
    rw [← hval, ← hmap 0, integral_map]
    · exact (measurable_pi_apply 0).aemeasurable
    · exact (measurable_id.pow_const 2).aestronglyMeasurable
  rw [e] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_376877.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, fun t => inferInstance, ?_⟩
  · intro G _ _ _ α β _ _ V hV
    have hV' : Measurable (fun p : G × G => V (p.1 + p.2)) := hV.comp measurable_add
    constructor
    · ext s hs
      rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
        withDensity_apply _ hs]
      have : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set G) := by
        ext p
        simp
      rw [this, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hV'.aemeasurable]
    · ext s hs
      rw [Measure.map_apply measurable_add hs, withDensity_apply _ (measurable_add hs),
        withDensity_apply _ hs, Measure.conv, setLIntegral_map hs hV measurable_add]
  · intro s t
    rw [gaussianReal_conv_gaussianReal, add_zero]
  · intro t ht
    exact (gaussianReal_absolutelyContinuous 0 (by norm_num : (2 : ℝ≥0) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' 0 ht)
  · intro h
    have hconv : gaussianReal 0 1 ∗ gaussianReal 0 1 = gaussianReal 0 2 := by
      rw [gaussianReal_conv_gaussianReal, add_zero, one_add_one_eq_two]
    have h1 := Measure.rnDeriv_self (gaussianReal 0 2)
    rw [Filter.EventuallyEq] at h1
    rw [← hconv, Measure.conv] at h1
    have h2 := ae_of_ae_map measurable_add.aemeasurable h1
    have h3 := Measure.ae_ae_of_ae_prod h2
    rw [← Measure.conv, hconv] at h3
    have h4 : (gaussianReal 0 2).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1] 1 := by
      filter_upwards [h, h3] with T hT hT3
      rw [hT, lintegral_congr_ae hT3]
      simp
    have hac : gaussianReal 0 2 ≪ gaussianReal 0 1 :=
      (gaussianReal_absolutelyContinuous 0 (by norm_num : (2 : ℝ≥0) ≠ 0)).trans
        (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
    have h5 := Measure.withDensity_rnDeriv_eq _ _ hac
    rw [withDensity_congr_ae h4, withDensity_one] at h5
    have h6 := (gaussianReal_ext_iff.mp h5).2
    norm_num at h6
  · intro s t hst ν hs ht
    have h1 := hs.ae_le (wn_lln s)
    have h2 := ht.ae_le (wn_lln t)
    have h3 : ∀ᵐ _ ∂ν, False := by
      filter_upwards [h1, h2] with x hx hy
      exact hst (NNReal.coe_injective (tendsto_nhds_unique hx hy))
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h3
    exact h3
