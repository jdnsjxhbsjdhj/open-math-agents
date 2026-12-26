import OMAStatements.S_arxiv_2206_08246
import Mathlib

open MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_08246.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ E G hE T hT u v hu hv hG
    have hI : Set.uIcc (0:ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT.le
    have hd : ∀ t ∈ Set.uIcc (0:ℝ) T, HasDerivAt (fun s => E (u s)) ⟪G (u t), v t⟫ t := by
      intro t ht
      rw [hI] at ht
      have := (hE (u t)).comp_hasDerivAt t (hu t ht)
      simpa [Function.comp_def] using this
    have c1 : ContinuousOn (fun t => ⟪G (u t), v t⟫) (Set.uIcc 0 T) := by
      rw [hI]; exact hG.inner hv
    have c2 : ContinuousOn (fun t => ‖v t‖^2) (Set.uIcc 0 T) := by
      rw [hI]; exact hv.norm.pow 2
    have c3 : ContinuousOn (fun t => ‖G (u t)‖^2) (Set.uIcc 0 T) := by
      rw [hI]; exact hG.norm.pow 2
    have cf : ContinuousOn (fun t => ‖v t + G (u t)‖^2) (Set.Icc 0 T) :=
      (hv.add hG).norm.pow 2
    have ftc := integral_eq_sub_of_hasDerivAt hd c1.intervalIntegrable
    have hsum : (∫ t in (0:ℝ)..T, ‖v t + G (u t)‖^2) =
        (∫ t in (0:ℝ)..T, ‖v t‖^2) + 2 * (∫ t in (0:ℝ)..T, ⟪G (u t), v t⟫)
          + (∫ t in (0:ℝ)..T, ‖G (u t)‖^2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add,
        ← intervalIntegral.integral_add]
      · apply intervalIntegral.integral_congr
        intro t _
        simp only
        rw [norm_add_sq_real, real_inner_comm]
      · exact (c2.intervalIntegrable).add ((c1.intervalIntegrable).const_mul 2)
      · exact c3.intervalIntegrable
      · exact c2.intervalIntegrable
      · exact (c1.intervalIntegrable).const_mul 2
    have key : OMA.S_arxiv_2206_08246.deGiorgiDissipation E G u v T - E (u 0)
        = (1/2) * ∫ t in (0:ℝ)..T, ‖v t + G (u t)‖^2 := by
      unfold OMA.S_arxiv_2206_08246.deGiorgiDissipation
      rw [hsum, ftc]; ring
    have nn : 0 ≤ ∫ t in (0:ℝ)..T, ‖v t + G (u t)‖^2 :=
      intervalIntegral.integral_nonneg hT.le (fun _ _ => by positivity)
    refine ⟨by linarith, ?_, ?_⟩
    · intro h t ht
      have h0 : (∫ t in (0:ℝ)..T, ‖v t + G (u t)‖^2) = 0 := by linarith
      rw [← add_eq_zero_iff_eq_neg]
      by_contra hne
      have : 0 < ∫ t in (0:ℝ)..T, ‖v t + G (u t)‖^2 :=
        intervalIntegral.integral_pos hT cf (fun _ _ => by positivity)
          ⟨t, ht, by have := norm_pos_iff.2 hne; positivity⟩
      linarith
    · intro h
      have h0 : (∫ t in (0:ℝ)..T, ‖v t + G (u t)‖^2) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
        · simp
        · intro t ht
          rw [hI] at ht
          simp [h t ht]
      rw [h0] at key
      linarith
  · intro H _ _ E G hE τ hτ x₀ x₁ hmin
    have hD : HasFDerivAt (fun x => E x + (1 / (2 * τ)) * ‖x - x₀‖ ^ 2)
        (innerSL ℝ (G x₁) + (1 / (2 * τ)) • (2 • (innerSL ℝ (x₁ - x₀)).comp (ContinuousLinearMap.id ℝ H))) x₁ :=
      (hE x₁).add ((((hasFDerivAt_id x₁).sub_const x₀).norm_sq).const_mul _)
    have hz := IsLocalMin.hasFDerivAt_eq_zero (Filter.Eventually.of_forall hmin) hD
    have hg : G x₁ + (1/τ) • (x₁ - x₀) = 0 := by
      apply ext_inner_right ℝ
      intro y
      have := congrArg (fun L : H →L[ℝ] ℝ => L y) hz
      simp at this
      rw [inner_zero_left, inner_add_left, real_inner_smul_left]
      rw [← this]
      field_simp
      rw [inner_sub_left]
    have h1 : (1 / τ) • (x₁ - x₀) = -G x₁ := eq_neg_of_add_eq_zero_right hg
    refine ⟨h1, fun hc => ?_⟩
    have h2 : x₁ - x₀ = -(τ • G x₁) := by
      have := congrArg (fun z => τ • z) h1
      simpa [smul_smul, hτ.ne'] using this
    have hline : HasDerivAt (fun s : ℝ => E (x₁ + s • (x₀ - x₁))) ⟪G x₁, x₀ - x₁⟫ 0 := by
      have hl : HasDerivAt (fun s : ℝ => x₁ + s • (x₀ - x₁)) (x₀ - x₁) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (x₀ - x₁)).const_add x₁
      have he : HasFDerivAt E (innerSL ℝ (G x₁)) (x₁ + (0:ℝ) • (x₀ - x₁)) := by
        simpa using hE x₁
      simpa [Function.comp_def] using he.comp_hasDerivAt (0:ℝ) hl
    have hcl : ConvexOn ℝ Set.univ (fun s : ℝ => E (x₁ + s • (x₀ - x₁))) := by
      have := hc.comp_affineMap (AffineMap.lineMap x₁ x₀ : ℝ →ᵃ[ℝ] H)
      simpa [Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using this
    have hs := hcl.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos hline
    have h3 : x₀ - x₁ = τ • G x₁ := by
      rw [← neg_sub, h2, neg_neg]
    simp [slope_def_field] at hs
    rw [h3, real_inner_smul_right, real_inner_self_eq_norm_sq] at hs
    have h4 : ‖x₁ - x₀‖^2 = τ^2 * ‖G x₁‖^2 := by
      rw [h2, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h5 : (1 / (2 * τ)) * (τ^2 * ‖G x₁‖^2) = (τ/2) * ‖G x₁‖^2 := by
      field_simp
    rw [h4, h5]
    linarith
  · intro a b θ hab h' κ hs hκ
    set s := fun t => OMA.S_arxiv_2206_08246.capillarySlope (h' t) with hsdef
    have hI : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
    have ibp : ∀ (φ φ' : ℝ → ℝ), (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x) →
        ContinuousOn φ' (Set.Icc a b) →
        (∫ x in a..b, s x * φ' x) = s b * φ b - s a * φ a + ∫ x in a..b, κ x * φ x := by
      intro φ φ' hφ hφ'
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun x => -κ x) (v := φ)]
      · simp only [neg_mul, intervalIntegral.integral_neg]; ring
      · rw [hI]; exact hs
      · rw [hI]; exact hφ
      · exact (hI ▸ hκ.neg : ContinuousOn (fun x => -κ x) (Set.uIcc a b)).intervalIntegrable
      · exact (hI ▸ hφ' : ContinuousOn φ' (Set.uIcc a b)).intervalIntegrable
    change (∀ (φ φ' : ℝ → ℝ),
        (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x) →
        ContinuousOn φ' (Set.Icc a b) →
        (∫ x in a..b, s x * φ' x) - Real.cos θ * (φ a + φ b) =
          ∫ x in a..b, κ x * φ x) ↔ (-s a = Real.cos θ ∧ s b = Real.cos θ)
    constructor
    · intro h
      have hne : b - a ≠ 0 := by linarith
      constructor
      · have d : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => b - x) (-1) x :=
          fun x _ => by simpa using (hasDerivAt_id x).const_sub b
        have h1 := h _ _ d continuousOn_const
        rw [ibp _ _ d continuousOn_const] at h1
        apply mul_right_cancel₀ hne
        simp at h1
        linarith
      · have d : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => x - a) 1 x :=
          fun x _ => by simpa using (hasDerivAt_id x).sub_const a
        have h1 := h _ _ d continuousOn_const
        rw [ibp _ _ d continuousOn_const] at h1
        apply mul_right_cancel₀ hne
        simp at h1
        linarith
    · rintro ⟨h1, h2⟩ φ φ' hφ hφ'
      rw [ibp φ φ' hφ hφ', h2, ← h1]
      ring
