import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1_H2_R2

-- Credit: @ihor-sokoliuk
/-! The odd Bonferroni remainder by Pascal's alternating sum identity. -/

open Finset

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R2.H1 := by
  intro U X m
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  have hsingle (n : ℕ) :
      (∑ j ∈ range (2 * m + 2), (-1 : ℝ) ^ j * (n.choose j : ℝ)) +
        ((n - 1).choose (2 * m + 1) : ℝ) = if n = 0 then 1 else 0 := by
    cases n with
    | zero =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 - 1 < 2 * m + 1)]
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
        simp
    | succ n =>
      have h := congrArg (fun z : ℤ => (z : ℝ))
        (Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2 * m + 1))
      push_cast at h
      rw [show 2 * m + 2 = 2 * m + 1 + 1 by omega, h]
      simp [pow_add, pow_mul]
  simp_rw [hsingle]
  rw [sum_boole]
