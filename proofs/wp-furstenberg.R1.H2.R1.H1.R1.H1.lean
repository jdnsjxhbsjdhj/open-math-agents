import OMAReductions.R_wp_furstenberg_R1_H2_R1_H1_R1

/-!
# Proof of `OMA.R_wp_furstenberg_R1_H2_R1_H1_R1.H1` (Lyons 1988 Fourier-Decay Rigidity)

Proves unconditionally that no singular `(×2, ×3)`-invariant probability measure `μ` on
`Circle1 = AddCircle (1 : ℝ)` can have Fourier-Stieltjes coefficients decaying to `0` along
either `2 ^ k * n` or `3 ^ k * n` for every nonzero integer frequency `n ≠ 0`.

Proof outline:
1. Invariance under `mulBy m` gives `∫ fourier (m ^ k * n) dμ = ∫ fourier n dμ`, so decay forces
   `∫ fourier n dμ = 0` for `n ≠ 0`; Haar measure has the same coefficients (half-period shift).
2. Integration is a continuous linear functional on `C(Circle1, ℂ)` (via `L¹`), and the span of the
   characters is dense (`span_fourier_closure_eq_top`), so all continuous integrals agree.
3. Hence `μ = volume`, contradicting `μ ⟂ₘ volume` for a probability measure.
-/

theorem OMA.solution : OMA.R_wp_furstenberg_R1_H2_R1_H1_R1.H1 := by
  open MeasureTheory OMA.S_wp_furstenberg in
  intro μ _ h₂ h₃ _ _ hs hd
  have : IsProbabilityMeasure (@volume Circle1 _) := ⟨by simp⟩
  have inv (m : ℕ) (hm : MeasurePreserving (mulBy m) μ μ) (n : ℤ) (k : ℕ) :
      ∫ x, fourier (m ^ k * n) x ∂μ = ∫ x, fourier n x ∂μ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← ih]
      conv_rhs => rw [← hm.map_eq, integral_map hm.aemeasurable (by fun_prop)]
      simp [mulBy, mul_zsmul']
  have K n : ∫ x, fourier n x ∂μ = ∫ x : Circle1, fourier n x := by
    by_cases hn : n = 0
    · simp [hn]
    rw [integral_eq_zero_of_add_right_eq_neg (μ := volume) (fourier_add_half_inv_index hn one_pos)]
    rcases hd n hn with h | h <;> exact tendsto_const_nhds_iff.1 (h.congr (inv _ ‹_› n))
  have e (ν : Measure Circle1) [IsFiniteMeasure ν] (f : C(Circle1, ℂ)) :
      (L1.integralCLM' ℂ ∘L ContinuousMap.toLp 1 ν ℂ) f = ∫ x, f x ∂ν :=
    (L1.integral_eq' ℂ _).symm.trans <| (L1.integral_eq_integral _).trans <|
      integral_congr_ae <| ContinuousMap.coeFn_toLp ν f
  have h (f : C(Circle1, ℂ)) : ∫ x, f x ∂μ = ∫ x, f x := by
    rw [← e, ← e]
    exact ContinuousLinearMap.eqOn_closure_span (Set.forall_mem_range.2 fun n => by rw [e, e, K])
      (Submodule.dense_iff_topologicalClosure_eq_top.2 span_fourier_closure_eq_top f)
  have E : μ = volume := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
    simpa [integral_complex_ofReal] using h ⟨_, Complex.continuous_ofReal.comp f.continuous⟩
  simp [← E, NeZero.ne μ] at hs
