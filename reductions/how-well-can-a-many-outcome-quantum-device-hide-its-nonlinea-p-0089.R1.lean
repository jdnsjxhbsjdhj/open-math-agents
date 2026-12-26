import OMAStatements.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089
import Mathlib

/-!
Reduction of `how-well-can-a-many-outcome-quantum-device-hide-its-nonlinea-p-0089`
by proving strict positivity and monotonicity of `Real.log n` for `n ≥ 2`, then
combining the asymptotic logarithmic bound with the known `√(n / 2)` finite-size
bound to obtain a uniform constant `K` valid for all `n ≥ 2`:
* `H1`: asymptotic upper bound `hidingConstant n ≤ K₁ * log n` for all `n ≥ N`;
* `H2`: finite-size bound `hidingConstant n ≤ √(n / 2)` for all `n ≥ 2`.
-/

namespace OMA.R_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089_R1

open OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089

private lemma log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

private lemma log_two_le_log_nat {n : ℕ} (hn : 2 ≤ n) : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

/-- Asymptotic logarithmic upper bound `C(n) ≤ K₁ log n` for all sufficiently large `n`. -/
def H1 : Prop :=
  ∃ K₁ : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → hidingConstant n ≤ K₁ * Real.log (n : ℝ)

/-- Finite-size bound `C(n) ≤ √(n / 2)` for all `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → hidingConstant n ≤ Real.sqrt ((n : ℝ) / 2)

theorem main :
    H1 → H2 →
      type_of% @OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089.main := by
  rintro ⟨K₁, N, h1⟩ h2
  let K₂ : ℝ := Real.sqrt ((N : ℝ) / 2) / Real.log (2 : ℝ)
  refine ⟨max K₁ K₂, fun n hn => ?_⟩
  have hlog_ge : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := log_two_le_log_nat hn
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le log_two_pos hlog_ge
  by_cases hN : N ≤ n
  · calc hidingConstant n ≤ K₁ * Real.log (n : ℝ) := h1 n hN
      _ ≤ max K₁ K₂ * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hlog_pos.le
  · have hlt : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show n ≤ N by omega)
    have hsq : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt ((N : ℝ) / 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hK2_nonneg : 0 ≤ K₂ := div_nonneg (Real.sqrt_nonneg _) log_two_pos.le
    calc hidingConstant n ≤ Real.sqrt ((n : ℝ) / 2) := h2 n hn
      _ ≤ Real.sqrt ((N : ℝ) / 2) := hsq
      _ = K₂ * Real.log (2 : ℝ) := by
        dsimp only [K₂]; exact (div_mul_cancel₀ _ log_two_pos.ne').symm
      _ ≤ K₂ * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_ge hK2_nonneg
      _ ≤ max K₁ K₂ * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hlog_pos.le

end OMA.R_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089_R1
