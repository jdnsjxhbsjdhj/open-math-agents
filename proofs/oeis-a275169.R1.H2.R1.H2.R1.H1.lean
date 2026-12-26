import OMAReductions.R_oeis_a275169_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a275169_R1_H2_R1_H2_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ x ∈ [9, 17, 53], x ^ 3 ≤ n ∧ ∀ q ∈ (n - x ^ 3).primeFactorsList, q % 8 < 4).imp
    fun x ⟨_, h, l⟩ => ⟨h, fun p _ _ => ⟨0, by simpa using List.count_eq_zero.2 (mt (l p) (by omega))⟩⟩
  interval_cases n <;> simp [-Nat.mem_primeFactorsList']
