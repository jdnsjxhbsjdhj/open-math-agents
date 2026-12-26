import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k _ hmax _ _ hsq hcard _ hodd
  have h : 3 ^ 6 ≤ k := calc
    3 ^ 6 ≤ 3 ^ k.primeFactors.card := Nat.pow_le_pow_right (by decide) hcard
    _ = ∏ _p ∈ k.primeFactors, 3 := by rw [prod_const]
    _ ≤ ∏ p ∈ k.primeFactors, p := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
      have hne : p ≠ 2 := fun he => hodd (he ▸ hd)
      exact lt_of_le_of_ne hprime.two_le hne.symm
    _ = k := Nat.prod_primeFactors_of_squarefree hsq
  omega
