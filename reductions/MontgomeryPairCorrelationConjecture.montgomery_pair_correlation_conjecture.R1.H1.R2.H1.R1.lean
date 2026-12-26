import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2

-- Credit: @erubboli

/-!
For w(u) = u²(1-u)², replace w(u)uⁿ by w(u)²uⁿ/(w(u)+δ). The quotient
uⁿ/(w(u)+δ) is continuous, so the parent reduction's polynomial approximation
applies to the squared weight. On [0,1] the pointwise loss is between 0 and δ.
Thus even a coarse bound on total pair mass controls the error uniformly in T.
-/

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2_H1_R1

open Filter Set MontgomeryPairCorrelationConjecture
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2

/-- After extension by zero these tests have three continuous derivatives at both ends. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ n : ℕ,
    Tendsto (fun T : ℝ ↦
      let Z := (finite_ordinate_support T).toFinset
      (∑ y ∈ Z, ∑ x ∈ Z,
        (zetaCriticalZeroMultiplicity y : ℝ) * (zetaCriticalZeroMultiplicity x : ℝ) *
          (Icc (0 : ℝ) 1).indicator (fun u ↦ (u ^ 2 * (1 - u) ^ 2) ^ 2 * u ^ n)
            ((x - y) * Real.log T / (2 * Real.pi))) / ((T / (2 * Real.pi)) * Real.log T))
      atTop (nhds (∫ u in (0 : ℝ)..1, (u ^ 2 * (1 - u) ^ 2) ^ 2 * u ^ n * guePairKernel u))

/-- A coarse upper bound suffices, even including diagonal pairs. -/
def H2 : Prop :=
  RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    (zetaPairCorrelationCount T 0 1 : ℝ) / ((T / (2 * Real.pi)) * Real.log T) ≤ C

/-- Approximate w by w²/(w+δ) rather than dividing by w at its zeros. -/
lemma regularize {w v δ : ℝ} (hw : 0 ≤ w) (hv : v ∈ Icc (0 : ℝ) 1) (hd : 0 < δ) :
    w ^ 2 * (v / (w + δ)) ≤ w * v ∧ w * v ≤ w ^ 2 * (v / (w + δ)) + δ := by
  rw [← mul_div_assoc]
  have hp := add_pos_of_nonneg_of_pos hw hd
  constructor
  · rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg (mul_nonneg hw hv.1) hd.le]
  · rw [← sub_le_iff_le_add, le_div_iff₀ hp]
    nlinarith [mul_nonneg (mul_nonneg hw hd.le) (sub_nonneg.mpr hv.2)]

theorem main : H1 → H2 → OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2.H1 := by
  intro h₁ h₂ hRH n
  obtain ⟨C, hC, hbound⟩ := h₂ hRH
  obtain ⟨L, hL⟩ := pair_functional
  have mono (T : ℝ) (hT : 1 < T) (f g : ℝ → ℝ)
      (h : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) : L T f ≤ L T g := by
    rw [hL, hL]
    refine div_le_div_of_nonneg_right ?_ (normalizer_pos hT).le
    refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [indicator_apply, indicator_apply]
    split
    · exact h _ ‹_›
    · exact le_rfl
  let w (x : ℝ) := x ^ 2 * (1 - x) ^ 2
  have hw : Continuous w := by unfold w; fun_prop
  have hw0 (x : ℝ) : 0 ≤ w x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  let F (x : ℝ) := w x * x ^ n
  let J (f : ℝ → ℝ) := ∫ x in (0 : ℝ)..1, f x * guePairKernel x
  suffices Tendsto (fun T ↦ L T F) atTop (nhds (J F)) by
    simp only [hL] at this
    exact this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hd, hsmall⟩ := exists_pos_mul_lt (half_pos hε) (C + 1)
  let g (x : ℝ) := x ^ n / (w x + δ)
  have hg : Continuous g := (continuous_id.pow n).div (hw.add continuous_const)
    fun x ↦ (add_pos_of_nonneg_of_pos (hw0 x) hd).ne'
  let P (x : ℝ) := w x ^ 2 * g x
  have ht : Tendsto (fun T ↦ L T P) atTop (nhds (J P)) := by
    refine continuous_tests L mono (fun x ↦ w x ^ 2) (hw.pow 2) (fun x ↦ sq_nonneg _) ?_ g hg
    intro k
    simp only [hL]
    exact h₁ hRH k
  have err (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : P x ≤ F x ∧ F x ≤ P x + δ :=
    regularize (hw0 x) ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩ hd
  have hi : IntervalIntegrable (fun x ↦ F x * guePairKernel x) MeasureTheory.volume 0 1 :=
    ((hw.mul (continuous_id.pow n)).mul guePairKernel_continuous).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x ↦ P x * guePairKernel x) MeasureTheory.volume 0 1 :=
    (((hw.pow 2).mul hg).mul guePairKernel_continuous).intervalIntegrable _ _
  have hlo : J P ≤ J F := intervalIntegral.integral_mono_on zero_le_one hj hi fun x hx ↦
    mul_le_mul_of_nonneg_right (err x hx).1 (guePairKernel_even_and_mem_Icc x).2.1
  have hhi : J F - J P ≤ δ := by
    unfold J
    rw [← intervalIntegral.integral_sub hi hj]
    have h := intervalIntegral.integral_mono_on zero_le_one (hi.sub hj)
      (intervalIntegrable_const (c := δ)) (fun x hx ↦ by
        rw [← sub_mul]
        exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (err x hx).2)
          (guePairKernel_even_and_mem_Icc x).2.1).trans
          (mul_le_of_le_one_right hd.le (guePairKernel_even_and_mem_Icc x).2.2))
    simpa using h
  filter_upwards [eventually_gt_atTop (1 : ℝ), hbound,
    (Metric.tendsto_nhds.mp ht) (ε / 2) (half_pos hε)] with T hT hb hp
  let one := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hm : L T one ≤ C := by
    rw [hL]
    rw [pair_sum hT le_rfl le_rfl] at hb
    exact hb
  have hlow := mono T hT P F fun x hx ↦ (err x hx).1
  have hupp : L T F ≤ L T (P + δ • one) := by
    refine mono T hT _ _ fun x hx ↦ ?_
    simpa [one, hx] using (err x hx).2
  rw [map_add, map_smul, smul_eq_mul] at hupp
  change dist (L T F) (J F) < ε
  rw [Real.dist_eq, abs_lt] at hp ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hm hd.le]

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2_H1_R1
