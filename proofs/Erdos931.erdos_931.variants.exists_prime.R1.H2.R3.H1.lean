import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R3

open Finset

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R3.H1 := by
  intro n k p hp
  have hpos : 0 < ∏ i ∈ Icc 1 k, (n + i) := by
    apply prod_pos
    intro i hi
    exact Nat.add_pos_right n (mem_Icc.mp hi).1
  rw [Nat.mem_primeFactors, and_iff_right hp, and_iff_left hpos.ne']
  exact (Nat.prime_iff.mp hp).dvd_finsetProd_iff _
