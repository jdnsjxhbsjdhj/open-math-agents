import OMAStatements.S_mo_431308
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.P_mo_431308

open OMA.S_mo_431308

private noncomputable def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def pulseInterval (n : ℕ) : Set ℝ := Ico 0 (width n)

private theorem measurable_pulseInterval (n : ℕ) : MeasurableSet (pulseInterval n) :=
  measurableSet_Ico

private noncomputable def pulse (n : ℕ) : ℝ → ℂ :=
  (pulseInterval n).indicator (fun _ => (((n : ℝ) + 1 : ℝ) : ℂ))

private theorem width_pos (n : ℕ) : 0 < width n := by
  unfold width
  positivity

private theorem pulseInterval_subset (n : ℕ) : pulseInterval n ⊆ Ico (0 : ℝ) 1 := by
  apply Ico_subset_Ico_right
  unfold width
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem pulse_integrable (n : ℕ) : IntegrableOn (pulse n) (Ico (0 : ℝ) 1) := by
  have hc : IntegrableOn (fun _ : ℝ => (((n : ℝ) + 1 : ℝ) : ℂ))
      (pulseInterval n) := by
    refine integrableOn_const ?_ (by finiteness)
    unfold pulseInterval
    simp [Real.volume_Ico]
  exact (hc.integrable_indicator (measurable_pulseInterval n)).integrableOn

private theorem width_mul (n : ℕ) : width n * ((n : ℝ) + 1) = 1 := by
  unfold width
  field_simp

private theorem integral_pulse (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, pulse n t) = 1 := by
  rw [pulse, setIntegral_indicator (measurable_pulseInterval n),
    inter_eq_right.mpr (pulseInterval_subset n), setIntegral_const, pulseInterval,
    Real.volume_real_Ico_of_le (width_pos n).le, sub_zero, Complex.real_smul, ← Complex.ofReal_mul,
    width_mul, Complex.ofReal_one]

private theorem integral_norm_pulse (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, ‖pulse n t‖) = 1 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  simp only [pulse, norm_indicator_eq_indicator_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hn]
  rw [setIntegral_indicator (measurable_pulseInterval n), inter_eq_right.mpr (pulseInterval_subset n),
    setIntegral_const, pulseInterval, Real.volume_real_Ico_of_le (width_pos n).le, sub_zero,
    smul_eq_mul, width_mul]

private theorem tail_pulse (n : ℕ) (δ : ℝ) (hδ : width n ≤ δ) : tail pulse n δ = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have ht₀ : 0 ≤ t := ht.1.1
  have hδt : δ < t := by simpa [abs_of_nonneg ht₀] using ht.2.1
  have htout : t ∉ pulseInterval n := fun ht' => (not_lt_of_ge (hδ.trans hδt.le)) ht'.2
  simp [pulse, indicator_of_notMem htout]

private theorem tendsto_tail (δ : ℕ → ℝ) (hδ : ∀ᶠ n in atTop, width n ≤ δ n) :
    Tendsto (fun n => tail pulse n (δ n)) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (hδ.mono fun n hn => (tail_pulse n (δ n) hn).symm)

private theorem summability : IsSummabilityKernel pulse := by
  refine ⟨pulse_integrable, integral_pulse, ⟨1, fun n => (integral_norm_pulse n).le⟩, ?_⟩
  intro δ hδ
  have hwidth : Tendsto width atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_tail (fun _ => δ) ((hwidth.eventually_lt_const hδ.1).mono fun _ h => h.le)

private theorem width_le_cutoff (n : ℕ) (hn : 1 ≤ n) :
    width n ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (1 / 2 : ℝ) ≤ n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn' (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
  exact hpow.trans (by linarith)

end OMA.P_mo_431308

open OMA.S_mo_431308 OMA.P_mo_431308

theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨pulse, 1 / 2, summability, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro δ hδ
  apply tendsto_tail
  filter_upwards [eventually_ge_atTop 1, hδ] with n hn hnδ
  exact (width_le_cutoff n hn).trans hnδ.1.le
