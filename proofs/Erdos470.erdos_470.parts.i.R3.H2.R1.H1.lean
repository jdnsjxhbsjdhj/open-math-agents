import OMAReductions.R_Erdos470_erdos_470_parts_i_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R1.H1 := by
  intro k m hm_odd hnp hineq
  have hn_pos : 0 < 2 ^ k * m := by
    rcases hm_odd with ⟨t, rfl⟩
    positivity
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm_odd).pow_left k
  have hsig : ArithmeticFunction.sigma 1 (2 ^ k * m) =
      (2 ^ (k + 1) - 1) * ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have h2s := OMA.R_Erdos470_erdos_470_parts_i_R3.sum_divisors_two_pow k
    rw [← ArithmeticFunction.sigma_one_apply] at h2s
    have : ArithmeticFunction.sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by omega
    rw [this]
  have h4_nat : 4 * (2 ^ k * m) ≤ ArithmeticFunction.sigma 1 (2 ^ k * m) := by
    rw [hsig]
    have : 4 * (2 ^ k * m) = 2 ^ (k + 2) * m := by ring
    omega
  refine ⟨⟨Nat.abundant_iff_sum_divisors.mpr (by rw [← ArithmeticFunction.sigma_one_apply]; omega), hnp⟩, ?_⟩
  unfold Erdos470.AbundancyIndex
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos), ← ArithmeticFunction.sigma_one_apply]
  exact_mod_cast h4_nat
