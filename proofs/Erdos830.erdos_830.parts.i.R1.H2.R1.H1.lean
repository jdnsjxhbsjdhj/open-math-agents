import OMAReductions.R_Erdos830_erdos_830_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R1_H2_R1.H1 := by
  intro m p _ hp hcop
  have hprime : (∑ d ∈ p.divisors, d) = p + 1 := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm]
  rw [add_comm (m * p), ← Nat.sum_divisors_eq_sum_properDivisors_add_self,
    hcop.sum_divisors_mul, hprime]
