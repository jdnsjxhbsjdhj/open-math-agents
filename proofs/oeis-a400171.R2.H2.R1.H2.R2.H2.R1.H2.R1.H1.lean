import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro k _ hmax _ hsq hcard _
  have h : 2 ^ 9 ≤ k := calc
    2 ^ 9 ≤ 2 ^ k.primeFactors.card := Nat.pow_le_pow_right (by decide) hcard
    _ = ∏ _p ∈ k.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ k.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ = k := Nat.prod_primeFactors_of_squarefree hsq
  omega
