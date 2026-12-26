import OMAReductions.R_oeis_a078615_R2_H2_R1

-- Step oeis-a078615.R2.H2.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_oeis_a078615_R2_H2_R1.H1 := by
  intro n hle hcard _
  exfalso
  have hn0 : 0 < n := by
    by_contra h0
    have hn : n = 0 := by omega
    subst hn
    simp at hcard
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  let S := (n.primeFactors.erase 2).erase 3
  have hge5 : ∀ p ∈ S, 5 ≤ p := by
    intro p hp
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hpf : p ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hpr : p.Prime := (Nat.mem_primeFactors.mp hpf).1
    have hp4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
    have := hpr.two_le
    omega
  have hS_prod : 5 ^ S.card ≤ ∏ p ∈ S, p := by
    calc 5 ^ S.card = ∏ _ ∈ S, 5 := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' hge5
  by_cases h2 : 2 ∈ n.primeFactors
  · have h2eq : ∏ p ∈ n.primeFactors, p = 2 * ∏ p ∈ n.primeFactors.erase 2, p :=
      (Finset.mul_prod_erase n.primeFactors id h2).symm
    have hc2 : 4 ≤ (n.primeFactors.erase 2).card := by
      rw [Finset.card_erase_of_mem h2]; omega
    by_cases h3 : 3 ∈ n.primeFactors.erase 2
    · have h3eq : ∏ p ∈ n.primeFactors.erase 2, p = 3 * ∏ p ∈ S, p :=
        (Finset.mul_prod_erase (n.primeFactors.erase 2) id h3).symm
      have hc3 : 3 ≤ S.card := by
        change 3 ≤ ((n.primeFactors.erase 2).erase 3).card
        rw [Finset.card_erase_of_mem h3]; omega
      have h53 : 5 ^ 3 ≤ 5 ^ S.card := Nat.pow_le_pow_right (by omega) hc3
      omega
    · have hSeq : S = n.primeFactors.erase 2 := Finset.erase_eq_of_notMem h3
      have hc3 : 4 ≤ S.card := by rw [hSeq]; exact hc2
      have h54 : 5 ^ 4 ≤ 5 ^ S.card := Nat.pow_le_pow_right (by omega) hc3
      rw [← hSeq] at h2eq
      omega
  · have h2eq : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem h2
    by_cases h3 : 3 ∈ n.primeFactors.erase 2
    · have h3eq : ∏ p ∈ n.primeFactors.erase 2, p = 3 * ∏ p ∈ S, p :=
        (Finset.mul_prod_erase (n.primeFactors.erase 2) id h3).symm
      have hc3 : 4 ≤ S.card := by
        change 4 ≤ ((n.primeFactors.erase 2).erase 3).card
        rw [Finset.card_erase_of_mem h3, h2eq]; omega
      have h54 : 5 ^ 4 ≤ 5 ^ S.card := Nat.pow_le_pow_right (by omega) hc3
      rw [h2eq] at h3eq
      omega
    · have hSeq : S = n.primeFactors := by
        change (n.primeFactors.erase 2).erase 3 = n.primeFactors
        rw [Finset.erase_eq_of_notMem h3, h2eq]
      have hc3 : 5 ≤ S.card := by rw [hSeq]; exact hcard
      have h55 : 5 ^ 5 ≤ 5 ^ S.card := Nat.pow_le_pow_right (by omega) hc3
      rw [← hSeq] at hprod_le
      omega
