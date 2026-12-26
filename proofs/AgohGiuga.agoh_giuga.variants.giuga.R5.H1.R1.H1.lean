import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R5_H1_R1

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R5_H1_R1.H1 := by
  intro n hn _ _ _ hcard hdiv _ hex
  obtain ⟨k, Λ, -, -, -, -, -, -, -, -, h5, h100, -, -⟩ := hex
  have hcases : n = 5 ∨ n = 105 ∨ n = 205 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [Nat.Prime.primeFactors (by norm_num)] at hcard
    simp at hcard
  · have h3 : (3 : ℕ) ∈ (105 : ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; norm_num
    have := hdiv 3 h3
    norm_num at this
  · have h41 : (41 : ℕ) ∈ (205 : ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; norm_num
    have := hdiv 41 h41
    norm_num at this
