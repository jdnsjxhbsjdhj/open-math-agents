import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1_H3

private lemma weight_le_h (x h k : ℕ) (hk : k ∈ Finset.Ioc x (x + 2 * h)) :
    min (k - x - 1) (x + 2 * h + 1 - k) ≤ h := by
  have hkb := Finset.mem_Ioc.mp hk
  omega

end OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H3 := by
  intro x h
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro k hk
  have hle : ((min (k - x - 1) (x + 2 * h + 1 - k) : ℕ) : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast
      OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1_H3.weight_le_h
        x h k hk
  exact mul_le_mul_of_nonneg_right hle ArithmeticFunction.vonMangoldt_nonneg
