import OMAStatements.S_mo_483629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483629.main := by
  have pos : ∀ ξ : ℝ, 0 < 1 + ξ ^ 2 := fun ξ => by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ s t
    unfold OMA.S_mo_483629.besselSym
    refine ⟨Real.rpow_pos_of_pos (pos ξ) _, ?_, by simp, ?_⟩
    · rw [← Real.rpow_add (pos ξ)]
      congr 1
      ring
    · rw [← Real.rpow_neg (pos ξ).le]
      congr 1
      ring
  · intro ξ
    unfold OMA.S_mo_483629.besselSym
    rw [← Real.sqrt_eq_rpow]
    have h := abs_nonneg ξ
    have h2 := sq_abs ξ
    constructor
    · apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (|ξ| - 1)]
    · rw [Real.sqrt_le_left (by positivity)]
      nlinarith
  · intro ξ
    unfold OMA.S_mo_483629.besselSym
    norm_num
    ring
  · intro a b c f g hab hf hg h0
    have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
    have h1 : IntervalIntegrable (fun x => f x * g x) MeasureTheory.volume a b :=
      ContinuousOn.intervalIntegrable (by rw [hu]; exact hf.mul hg)
    have h2 : IntervalIntegrable (fun x => f x * c) MeasureTheory.volume a b :=
      ContinuousOn.intervalIntegrable (by rw [hu]; exact hf.mul continuousOn_const)
    simp only [mul_add]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const, h0]
    simp
  · intro a b M g hab hg hM gbar
    have hba : 0 < b - a := sub_pos.mpr hab
    have key : ∀ (h : ℝ → ℝ) (C : ℝ), (∀ x ∈ Set.Icc a b, |h x| ≤ C) →
        |(b - a)⁻¹ * ∫ x in a..b, h x| ≤ C := by
      intro h C hC
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := h)
        (C := C) (fun x hx => by
          rw [Set.uIoc_of_le hab.le] at hx
          exact hC x ⟨hx.1.le, hx.2⟩)
      rw [Real.norm_eq_abs, abs_of_pos hba] at h1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hba), inv_mul_le_iff₀ hba]
      linarith
    have hgb : |gbar| ≤ M := key g M hM
    refine (le_abs_self _).trans (key (fun x => |g x - gbar|) (2 * M) ?_)
    intro x hx
    rw [abs_abs]
    have h3 := abs_sub (g x) gbar
    have h4 := hM x hx
    linarith
  · intro θ h0 h1
    refine ⟨(one_lt_inv₀ (by linarith)).mpr (by linarith), ?_⟩
    rintro rfl
    norm_num
