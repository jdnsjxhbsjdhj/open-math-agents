import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
-- Four overlapping intervals suffice, even without the parity restriction.
theorem OMA.solution : OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  have cover : ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n - p ≤ 47 := by
    by_cases h₁ : n < 647
    · exact ⟨601, by norm_num, by omega, by omega⟩
    by_cases h₂ : n < 691
    · exact ⟨647, by norm_num, by omega, by omega⟩
    by_cases h₃ : n < 739
    · exact ⟨691, by norm_num, by omega, by omega⟩
    exact ⟨739, by norm_num, by omega, by omega⟩
  obtain ⟨p, hp, hpn, hd⟩ := cover
  exact ⟨p, hp, hpn, (Nat.pow_le_pow_left hd 2).trans_lt (by omega)⟩
