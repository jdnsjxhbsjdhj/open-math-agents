import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R5_H3_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R5.H3.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R5_H3_R1.H1 := by
  intro n hle _ _ hodd hcard
  exfalso
  have hn0 : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  let S := n.primeFactors.erase 3
  have hge5 : ∀ p ∈ S, 5 ≤ p := by
    intro p hp
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hpf : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hpr : p.Prime := (Nat.mem_primeFactors.mp hpf).1
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hd : 2 ∣ n := (Nat.mem_primeFactors.mp hpf).2.1
      rcases hodd with ⟨k, rfl⟩
      omega
    have hp4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
    have := hpr.two_le
    omega
  have hS_prod : 5 ^ S.card ≤ ∏ p ∈ S, p := by
    calc 5 ^ S.card = ∏ _ ∈ S, 5 := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' hge5
  by_cases h3 : 3 ∈ n.primeFactors
  · have h3eq : ∏ p ∈ n.primeFactors, p = 3 * ∏ p ∈ S, p :=
      (Finset.mul_prod_erase n.primeFactors id h3).symm
    have hc3 : 3 ≤ S.card := by
      change 3 ≤ (n.primeFactors.erase 3).card
      rw [Finset.card_erase_of_mem h3]; omega
    have h53 : 5 ^ 3 ≤ 5 ^ S.card := Nat.pow_le_pow_right (by omega) hc3
    omega
  · have hSeq : S = n.primeFactors := Finset.erase_eq_of_notMem h3
    have hc4 : 4 ≤ S.card := by rw [hSeq]; exact hcard
    have h54 : 5 ^ 4 ≤ 5 ^ S.card := Nat.pow_le_pow_right (by omega) hc4
    rw [← hSeq] at hprod_le
    omega
