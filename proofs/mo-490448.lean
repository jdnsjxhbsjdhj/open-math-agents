import OMAStatements.S_mo_490448

namespace OMA.S_mo_490448.Sol5

open Real MeasureTheory intervalIntegral

lemma ae_congr_aux {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) (hf : ∀ r, r ∈ Set.Ioo 0 R → f r ≠ 0)
    (g h : ℝ → ℝ) (hgh : ∀ r, f r ≠ 0 → g r = h r) :
    ∫ r in (0:ℝ)..R, g r = ∫ r in (0:ℝ)..R, h r := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume R] with x hx hmem
  rw [Set.uIoc_of_le hR.le] at hmem
  exact hgh x (hf x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩)

lemma key4 (f f1 f2 : ℝ → ℝ) (n R : ℝ) (hR : 0 < R) (hn : n ≠ 0)
    (hf1 : ∀ r, HasDerivAt f1 (f2 r) r) (hc : Continuous f2)
    (hne : ∀ r, r ∈ Set.Ioo 0 R → f r ≠ 0) :
    euler4 f f1 f2 n R = 1 / (2 * n) * ((3 * f1 0 - f1 0 ^ 3) - (3 * f1 R - f1 R ^ 3)) := by
  unfold euler4
  rw [ae_congr_aux hR f hne _ (fun r => -(3 / (2 * n)) * (f2 r * (1 - f1 r ^ 2))) ?_]
  · have hcont1 : Continuous f1 := continuous_iff_continuousAt.2 fun r => (hf1 r).continuousAt
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => f1 r - f1 r ^ 3 / 3)]
    · ring
    · intro x _
      have := (hf1 x).fun_sub (((hf1 x).fun_pow 3).div_const 3)
      convert this using 1
      norm_num
      ring
    · exact (hc.mul (continuous_const.sub (hcont1.pow 2))).intervalIntegrable _ _
  · intro r hr
    have hp : π ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring

lemma key2 (f f1 f2 : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (hf1 : ∀ r, HasDerivAt f1 (f2 r) r) (hc : Continuous f2)
    (hne : ∀ r, r ∈ Set.Ioo 0 R → f r ≠ 0) :
    euler2 f f2 R = f1 0 - f1 R := by
  unfold euler2
  rw [ae_congr_aux hR f hne _ (fun r => (-(2 * π)) * f2 r) ?_]
  · rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf1 x) (hc.intervalIntegrable _ _)]
    have hp : π ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  · intro r hr
    field_simp

lemma sin_ne {R : ℝ} (hR : R ≤ π) : ∀ r, r ∈ Set.Ioo 0 R → sin r ≠ 0 := by
  intro r hr
  exact (Real.sin_pos_of_pos_of_lt_pi hr.1 (lt_of_lt_of_le hr.2 hR)).ne'

end OMA.S_mo_490448.Sol5

open OMA.S_mo_490448.Sol5 Real

theorem OMA.solution : type_of% @OMA.S_mo_490448.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f f1 f2 n R hR hn hf hf1 hc hne
    have h4 := key4 f f1 f2 n R hR hn hf1 hc hne
    have h2 := key2 f f1 f2 R hR hf1 hc hne
    refine ⟨h4, ?_, h2, ?_⟩
    · intro a b
      rw [h4, a, b]
      field_simp
      ring
    · intro a b
      rw [h2, a, b]
      ring
  · intro n R
    unfold OMA.S_mo_490448.euler4
    simp
  · intro n hn
    rw [key4 sin cos (fun r => -sin r) n (π / 2) (by positivity) hn
      (fun r => Real.hasDerivAt_cos r) (by fun_prop) (sin_ne (by linarith [Real.pi_pos]))]
    simp
    field_simp
    ring
  · rw [key4 sin cos (fun r => -sin r) 1 π Real.pi_pos one_ne_zero
      (fun r => Real.hasDerivAt_cos r) (by fun_prop) (sin_ne le_rfl)]
    simp
    norm_num
  · intro n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have h0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have h1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hn'
    refine ⟨h1.ne, fun z hz => ?_⟩
    rw [hz] at h0 h1
    have a : (0 : ℤ) < z := by exact_mod_cast h0
    have b : z < 1 := by exact_mod_cast h1
    omega
