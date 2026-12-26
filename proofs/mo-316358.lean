import OMAStatements.S_mo_316358

open MeasureTheory Real FourierTransform

namespace OMA.S_mo_316358

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem dec_symm (K : Submodule ℝ E) (p : K × Kᗮ) :
    K.orthogonalDecomposition.symm (WithLp.toLp 2 p) = (p.1 : E) + (p.2 : E) := by
  have := DFunLike.congr_fun K.coe_orthogonalDecomposition_symm (WithLp.toLp 2 p)
  refine this.trans ?_
  simp

theorem mp_sum (K : Submodule ℝ E) :
    MeasurePreserving (fun p : K × Kᗮ => (p.1 : E) + (p.2 : E)) := by
  have h1 := (K.orthogonalDecomposition.symm).measurePreserving
  have h2 := h1.comp (WithLp.volume_preserving_toLp K Kᗮ)
  convert h2 using 1
  funext p
  exact (dec_symm K p).symm

theorem me_sum (K : Submodule ℝ E) :
    MeasurableEmbedding (fun p : K × Kᗮ => (p.1 : E) + (p.2 : E)) := by
  have h1 : MeasurableEmbedding (K.orthogonalDecomposition.symm : WithLp 2 (K × Kᗮ) → E) :=
    (K.orthogonalDecomposition.symm).toHomeomorph.measurableEmbedding
  have h2 := h1.comp (MeasurableEquiv.toLp 2 (K × Kᗮ)).measurableEmbedding
  convert h2 using 1
  funext p
  exact (dec_symm K p).symm

theorem slice (f : E → ℂ) (hf : Integrable f) (K : Submodule ℝ E) (ξ : K) :
    fibreFourier K (fibreInt f K) ξ = 𝓕 f (ξ : E) := by
  rw [Real.fourier_eq' f (ξ : E)]
  have hint : Integrable fun v : E =>
      Complex.exp (((-2 * π * inner ℝ v (ξ : E) : ℝ) : ℂ) * Complex.I) • f v := by
    have hcont : Continuous fun v : E =>
        Complex.exp (((-2 * π * inner ℝ v (ξ : E) : ℝ) : ℂ) * Complex.I) := by fun_prop
    refine hf.mono (hcont.aestronglyMeasurable.smul hf.1) (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have e := (mp_sum K).integral_comp (me_sum K) (fun v : E =>
      Complex.exp (((-2 * π * inner ℝ v (ξ : E) : ℝ) : ℂ) * Complex.I) • f v)
  have hint2 := ((mp_sum K).integrable_comp_emb (me_sum K)).2 hint
  rw [Measure.volume_eq_prod] at hint2 e
  rw [← e]
  refine Eq.trans ?_ (integral_prod _ hint2).symm
  unfold fibreFourier fibreInt
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hy : inner ℝ (y : E) (ξ : E) = 0 := by
    rw [real_inner_comm]; exact y.2 _ ξ.2
  have hxy : inner ℝ ((x : E) + (y : E)) (ξ : E) = inner ℝ (x : E) (ξ : E) := by
    rw [inner_add_left, hy, add_zero]
  change _ = Complex.exp (((-2 * π * inner ℝ ((x : E) + (y : E)) (ξ : E) : ℝ) : ℂ) * Complex.I)
    • f ((x : E) + (y : E))
  have he : -((2 * π * inner ℝ (x : E) (ξ : E) : ℝ) : ℂ)
      = ((-2 * π * inner ℝ (x : E) (ξ : E) : ℝ) : ℂ) := by push_cast; ring
  rw [hxy, smul_eq_mul, ← he]

theorem line_int (g : E → ℂ) (u : E) (hu : ‖u‖ = 1) :
    ∫ z : (ℝ ∙ u), g (z : E) = ∫ t : ℝ, g (t • u) := by
  have h := (LinearIsometryEquiv.toSpanUnitSingleton u hu).measurePreserving
  rw [← h.integral_comp
    (LinearIsometryEquiv.toSpanUnitSingleton u hu).toHomeomorph.measurableEmbedding]
  rfl

theorem perp_int (g : E → ℂ) (u : E) (hu : ‖u‖ = 1) :
    ∫ z : (tangent u)ᗮ, g (z : E) = ∫ t : ℝ, g (t • u) := by
  rw [← line_int g u hu]
  have h : (tangent u)ᗮ = (ℝ ∙ u) := Submodule.orthogonal_orthogonal _
  exact congrArg (fun K : Submodule ℝ E => ∫ z : K, g (z : E)) h

theorem xray_eq (f : E → ℂ) (u : E) (hu : ‖u‖ = 1) : xray f u = fibreInt f (tangent u) := by
  funext y
  exact (perp_int (fun z => f ((y : E) + z)) u hu).symm

theorem zero_of_fourier (f : E → ℂ) (hf : Integrable f) (hc : Continuous f)
    (h : ∀ ξ, 𝓕 f ξ = 0) : f = 0 := by
  have h0 : 𝓕 f = 0 := funext h
  have h1 := hc.fourierInv_fourier_eq hf (by rw [h0]; exact integrable_zero _ _ _)
  rw [← h1, h0]
  funext x
  simp [Real.fourierInv_eq]

theorem exists_unit_perp (h2 : 2 ≤ Module.finrank ℝ E) (ξ : E) :
    ∃ u : E, ‖u‖ = 1 ∧ ξ ∈ tangent u := by
  have h1 : (ℝ ∙ ξ)ᗮ ≠ ⊥ := by
    intro h
    have h3 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
    rw [h, finrank_bot] at h3
    have h4 : Module.finrank ℝ (ℝ ∙ ξ) ≤ 1 :=
      (finrank_span_le_card ({ξ} : Set E)).trans (by simp)
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv ⊢
    rw [inner_smul_left, real_inner_comm, hv, mul_zero]

theorem exists_unit_mem [Nontrivial E] (ξ : E) : ∃ u : E, ‖u‖ = 1 ∧ ξ ∈ (ℝ ∙ u) := by
  by_cases h : ξ = 0
  · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
    exact ⟨u, hu, by rw [h]; exact Submodule.zero_mem _⟩
  · refine ⟨‖ξ‖⁻¹ • ξ, ?_, Submodule.mem_span_singleton.2 ⟨‖ξ‖, ?_⟩⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem moebius (h2 : 2 ≤ Module.finrank ℝ E) (s : Metric.sphere (0 : E) 1 → E)
    (hs : Continuous s) (hm : ∀ u : Metric.sphere (0 : E) 1, s u ∈ (ℝ ∙ (u : E)))
    (he : ∀ u : Metric.sphere (0 : E) 1, s (-u) = s u) :
    ∃ u, s u = 0 := by
  have hr : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast h2
  have hconn : ConnectedSpace (Metric.sphere (0 : E) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hr 0 zero_le_one)
  let g : Metric.sphere (0 : E) 1 → ℝ := fun u => inner ℝ (u : E) (s u)
  have hg : Continuous g := continuous_subtype_val.inner hs
  have hodd : ∀ u, g (-u) = -g u := by
    intro u; simp only [g, he]; rw [show ((-u : Metric.sphere (0 : E) 1) : E) = -(u : E) from rfl,
      inner_neg_left]
  obtain ⟨u0⟩ := hconn.toNonempty
  have hz : ∃ u, g u = 0 := by
    rcases le_total 0 (g u0) with h | h
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨-u0, by rw [hodd]; linarith⟩ ⟨u0, h⟩
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨u0, h⟩ ⟨-u0, by rw [hodd]; linarith⟩
  obtain ⟨u, hu⟩ := hz
  refine ⟨u, ?_⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hm u)
  have hn : ‖(u : E)‖ = 1 := by simpa using u.2
  have h3 : g u = t := by
    change inner ℝ (u : E) (s u) = t
    rw [← ht, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
  rw [← ht, show t = 0 from h3.symm.trans hu, zero_smul]

end OMA.S_mo_316358

open OMA.S_mo_316358 in
theorem OMA.solution : type_of% @OMA.S_mo_316358.main := by
  intro E _ _ _ _ _
  refine ⟨slice, ?_, ?_, ?_, moebius⟩
  · intro f hf u hu ξ
    rw [xray_eq f u hu]
    exact slice f hf _ ξ
  · intro h2 f hf hc h
    refine zero_of_fourier f hf hc fun ξ => ?_
    obtain ⟨u, hu, hξ⟩ := exists_unit_perp h2 ξ
    have h3 := slice f hf (tangent u) ⟨ξ, hξ⟩
    rw [← xray_eq f u hu, funext (h u hu)] at h3
    rw [← h3]
    simp [fibreFourier]
  · intro h1 f hf hc h
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) h1
    refine zero_of_fourier f hf hc fun ξ => ?_
    obtain ⟨u, hu, hξ⟩ := exists_unit_mem ξ
    have h3 := slice f hf (ℝ ∙ u) ⟨ξ, hξ⟩
    rw [funext (h u hu)] at h3
    rw [← h3]
    simp [fibreFourier]
