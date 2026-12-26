import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H4_R1

-- Step OeisA215926.conjecture_1.R1.H1.R1.H2.R3.H4.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H4_R1.H1 := by
  intro b hle hodd hb1 hcard
  exfalso
  have hge3 : ∀ p ∈ b.primeFactors, 3 ≤ p := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have h2 : p ≠ 2 := by
      rintro rfl
      rcases hodd with ⟨k, rfl⟩
      omega
    have := hp.1.two_le
    omega
  have hprod_ge : 3 ^ 8 ≤ ∏ p ∈ b.primeFactors, p := by
    calc 3 ^ 8 ≤ 3 ^ b.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard
      _ = ∏ _ ∈ b.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ b.primeFactors, p := Finset.prod_le_prod' hge3
  have hprod_le : ∏ p ∈ b.primeFactors, p ≤ b :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd b)
  omega
-- recheck after GitHub tree infra fault
