import OMAStatements.S_mo_425839
import Mathlib

open MeasureTheory Filter Topology

namespace OMA_Helpers

noncomputable def G (C c : ℝ) (M : ℕ) (R τ : ℝ) : ℝ :=
  (Set.Icc (-(R / c)) (R / c)).indicator (fun _ => C * (1 + R / c + R) ^ M) τ + C * (1 + τ ^ 2)⁻¹

lemma G_int (C c : ℝ) (M : ℕ) (R : ℝ) : Integrable (G C c M R) := by
  unfold G
  refine Integrable.add ?_ (integrable_inv_one_add_sq.const_mul C)
  rw [integrable_indicator_iff measurableSet_Icc]
  exact continuousOn_const.integrableOn_Icc

lemma G_integral (C c : ℝ) (M : ℕ) (R : ℝ) (hR : 0 ≤ R) (hc : 0 < c) :
    ∫ τ, G C c M R τ = 2 * (R / c) * (C * (1 + R / c + R) ^ M) + C * ∫ τ : ℝ, (1 + τ ^ 2)⁻¹ := by
  unfold G
  have h0 : 0 ≤ R / c := by positivity
  rw [integral_add, integral_indicator measurableSet_Icc, setIntegral_const, integral_const_mul]
  · rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact continuousOn_const.integrableOn_Icc
  · exact integrable_inv_one_add_sq.const_mul C

lemma F_le {E X : Type} [NormedAddCommGroup E] [NormedAddCommGroup X]
    (F : ℝ × E → X) (C c : ℝ) (M : ℕ) (hC : 0 ≤ C) (hc : 0 < c)
    (h1 : ∀ τ ξ, ‖F (τ, ξ)‖ ≤ C * (1 + |τ| + ‖ξ‖) ^ M)
    (h2 : ∀ τ ξ, ‖ξ‖ ≤ c * |τ| → ‖F (τ, ξ)‖ ≤ C * ((1 + |τ|) ^ 2)⁻¹)
    (R : ℝ) (ξ : E) (hξ : ‖ξ‖ ≤ R) (τ : ℝ) : ‖F (τ, ξ)‖ ≤ G C c M R τ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hξ
  have h0 : 0 ≤ R / c := by positivity
  unfold G
  by_cases h : |τ| ≤ R / c
  · rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 h))]
    have h3 : C * (1 + |τ| + ‖ξ‖) ^ M ≤ C * (1 + R / c + R) ^ M := by gcongr
    have h4 : 0 ≤ C * (1 + τ ^ 2)⁻¹ := by positivity
    linarith [h1 τ ξ]
  · rw [Set.indicator_of_notMem (fun h' => h (abs_le.2 (Set.mem_Icc.1 h'))), zero_add]
    push Not at h
    have h5 : R < c * |τ| := by rwa [div_lt_iff₀' hc] at h
    refine (h2 τ ξ (by linarith)).trans ?_
    have h6 : 1 + τ ^ 2 ≤ (1 + |τ|) ^ 2 := by nlinarith [abs_nonneg τ, sq_abs τ]
    gcongr

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_425839.main := by
  intro E X _ _ _ _ _ F C c M hF hC hc h1 h2
  have key := F_le F C c M hC hc h1 h2
  have hm : ∀ ξ, Continuous (fun τ : ℝ => F (τ, ξ)) := fun ξ => by fun_prop
  refine ⟨fun ξ => (G_int C c M ‖ξ‖).mono' (hm ξ).aestronglyMeasurable
      (Eventually.of_forall (key _ ξ le_rfl)), ?_, ?_, ?_⟩
  · refine ⟨2 * (1 / c) * (C * (1 + 1 / c) ^ M) + C * ∫ τ : ℝ, (1 + τ ^ 2)⁻¹, fun ξ => ?_⟩
    refine (norm_integral_le_of_norm_le (G_int C c M ‖ξ‖)
      (Eventually.of_forall (key _ ξ le_rfl))).trans ?_
    rw [G_integral C c M _ (norm_nonneg _) hc]
    have hJ : 0 ≤ ∫ τ : ℝ, (1 + τ ^ 2)⁻¹ := integral_nonneg fun τ => by positivity
    generalize (∫ τ : ℝ, (1 + τ ^ 2)⁻¹) = J at hJ
    have hr := norm_nonneg ξ
    generalize ‖ξ‖ = r at hr
    have hi : 0 < 1 / c := by positivity
    have e : r / c = 1 / c * r := by ring
    rw [e]
    generalize 1 / c = d at hi
    have a1 : 1 + d * r + r ≤ (1 + d) * (1 + r) := by nlinarith
    have a2 : d * r ≤ d * (1 + r) := by nlinarith
    have a3 : (1 : ℝ) ≤ (1 + r) ^ (M + 1) := one_le_pow₀ (by linarith)
    have a4 : 2 * (d * r) * (C * (1 + d * r + r) ^ M)
        ≤ 2 * (d * (1 + r)) * (C * ((1 + d) * (1 + r)) ^ M) := by gcongr
    have a5 : 2 * (d * (1 + r)) * (C * ((1 + d) * (1 + r)) ^ M)
        = 2 * d * (C * (1 + d) ^ M) * (1 + r) ^ (M + 1) := by
      rw [mul_pow, pow_succ]; ring
    have a6 : C * J ≤ C * J * (1 + r) ^ (M + 1) := le_mul_of_one_le_right (by positivity) a3
    rw [add_mul]
    linarith
  · rw [continuous_iff_continuousAt]
    intro ξ₀
    refine continuousAt_of_dominated (bound := G C c M (‖ξ₀‖ + 1))
      (Eventually.of_forall fun ξ => (hm ξ).aestronglyMeasurable) ?_ (G_int _ _ _ _)
      (Eventually.of_forall fun τ => by fun_prop)
    have : ∀ᶠ ξ in 𝓝 ξ₀, ‖ξ‖ < ‖ξ₀‖ + 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [this] with ξ hξ
    exact Eventually.of_forall (key _ ξ hξ.le)
  · intro χ hχ hb h0 ξ
    refine tendsto_integral_filter_of_dominated_convergence (G C c M ‖ξ‖)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => Eventually.of_forall fun τ => ?_)
      (G_int _ _ _ _) (Eventually.of_forall fun τ => ?_)
    · have := hm ξ
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (key _ ξ le_rfl τ)
    · have h : Continuous (fun ε : ℝ => χ (ε * τ) • F (τ, ξ)) := by fun_prop
      have h' := h.tendsto 0
      simpa [h0] using h'
