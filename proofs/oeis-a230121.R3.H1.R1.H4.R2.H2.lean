import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2

-- Credit: @jacobtop-tcg

/-!
If `a > 2b` or `c > 2d`, that factor is already in the sector `r > 2s`.
Otherwise both factors lie near the boundary, and the Eisenstein product
`(a + bρ)(c + dρ̄)` has coordinates `(ac + ad + bd, bc - ad)` (or the
symmetric pair), which lie in the sector.
-/

theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H2 := by
  intro a b c d hb hba hd hdc hne
  by_cases h1 : 2 * b < a
  · exact ⟨a, b, hb, h1, dvd_mul_right _ _⟩
  by_cases h2 : 2 * d < c
  · exact ⟨c, d, hd, h2, dvd_mul_left _ _⟩
  push_neg at h1 h2
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨a * c + a * d + b * d, e + 1, Nat.succ_pos _, ?_, ?_⟩
    · have f1 : b * c ≤ a * c := Nat.mul_le_mul_right c hba
      have f2 : b * c ≤ b * (2 * d) := Nat.mul_le_mul_left b h2
      have f3 : b * (2 * d) = 2 * (b * d) := by ring
      have f4 : b * d ≤ a * d := Nat.mul_le_mul_right d hba
      have f5 : 0 < a * d := Nat.mul_pos (lt_of_lt_of_le hb hba) hd
      omega
    · apply dvd_of_eq
      have hY : ((e : ℤ) + 1) = (b : ℤ) * c - (a : ℤ) * d := by
        have := congrArg (fun n : ℕ => (n : ℤ)) he
        push_cast at this
        linarith
      zify
      rw [hY]
      ring
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨c * a + c * b + d * b, e + 1, Nat.succ_pos _, ?_, ?_⟩
    · have f1 : d * a ≤ c * a := Nat.mul_le_mul_right a hdc
      have f2 : d * a ≤ d * (2 * b) := Nat.mul_le_mul_left d h1
      have f3 : d * (2 * b) = 2 * (d * b) := by ring
      have f4 : d * b ≤ c * b := Nat.mul_le_mul_right b hdc
      have f5 : 0 < c * b := Nat.mul_pos (lt_of_lt_of_le hd hdc) hb
      have f6 : a * d = d * a := Nat.mul_comm a d
      have f7 : b * c = c * b := Nat.mul_comm b c
      omega
    · apply dvd_of_eq
      have hY : ((e : ℤ) + 1) = (a : ℤ) * d - (b : ℤ) * c := by
        have := congrArg (fun n : ℕ => (n : ℤ)) he
        push_cast at this
        linarith
      zify
      rw [hY]
      ring
