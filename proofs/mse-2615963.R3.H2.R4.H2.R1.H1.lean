import OMAReductions.R_mse_2615963_R3_H2_R4_H2_R1

open Finset

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R4_H2_R1.H1 := by
  intro n hn hmax _ _ hodd hcard _ _
  -- Removing 3 leaves at least four distinct prime divisors, each at least 5.
  let s := n.primeFactors.erase 3
  have hs : 4 ≤ s.card := by
    exact le_trans (show 4 ≤ n.primeFactors.card - 1 by omega) pred_card_le_card_erase
  have hprod : ∏ p ∈ s, p ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (erase_subset 3 n.primeFactors)).trans (Nat.prod_primeFactors_dvd n)
  have hmin : 5 ^ 4 ≤ n := by
    calc
      5 ^ 4 ≤ 5 ^ s.card := Nat.pow_le_pow_right (by decide) hs
      _ = ∏ _p ∈ s, 5 := by rw [prod_const]
      _ ≤ ∏ p ∈ s, p := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
        obtain ⟨hne, hmem⟩ := mem_erase.mp hp
        obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
        have ho := hodd.of_dvd_nat hd
        have := hpp.two_le
        rw [Nat.odd_iff] at ho
        omega
      _ ≤ n := Nat.le_of_dvd (by omega) hprod
  omega
