import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R2_H2_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R2.H2.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R2_H2_R1.H1 := by
  intro n hle _ _ hodd _ _ hcard
  exfalso
  have hn0 : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have hge3 : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have h2 : p ≠ 2 := by rintro rfl; rcases hodd with ⟨k, rfl⟩; omega
    have := hp.1.two_le
    omega
  have h9 : 9 ≤ n.primeFactors.card := by omega
  have hprod_ge : 3 ^ 9 ≤ ∏ p ∈ n.primeFactors, p := by
    calc 3 ^ 9 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) h9
      _ = ∏ _ ∈ n.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod' hge3
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  omega
