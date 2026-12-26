import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H2_R1

-- Credit: @TurtlesMaster1

-- For each d in range, an explicit Pell solution has y not divisible by d.
theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro d hd hsq hnp h8 _ _ _ hall _
  exfalso
  have key : ∀ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = 1 → ¬ (d : ℤ) ∣ y → False := by
    intro x y h hn
    have hdvd := hall (Pell.Solution₁.mk x y h)
    rw [Pell.Solution₁.y_mk] at hdvd
    exact hn hdvd
  obtain ⟨k, rfl⟩ : ∃ k, d = 8 * k + 7 := ⟨d / 8, by omega⟩
  have hk : k ≤ 36 := by omega
  interval_cases k
  · exact absurd (by norm_num) hnp  -- 7 is prime
  · exact key 4 1 (by norm_num) (by norm_num)  -- d = 15
  · exact absurd (by norm_num) hnp  -- 23 is prime
  · exact absurd (by norm_num) hnp  -- 31 is prime
  · exact key 25 4 (by norm_num) (by norm_num)  -- d = 39
  · exact absurd (by norm_num) hnp  -- 47 is prime
  · exact key 89 12 (by norm_num) (by norm_num)  -- d = 55
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 63 is not squarefree
  · exact absurd (by norm_num) hnp  -- 71 is prime
  · exact absurd (by norm_num) hnp  -- 79 is prime
  · exact key 28 3 (by norm_num) (by norm_num)  -- d = 87
  · exact key 39 4 (by norm_num) (by norm_num)  -- d = 95
  · exact absurd (by norm_num) hnp  -- 103 is prime
  · exact key 295 28 (by norm_num) (by norm_num)  -- d = 111
  · exact key 120 11 (by norm_num) (by norm_num)  -- d = 119
  · exact absurd (by norm_num) hnp  -- 127 is prime
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 135 is not squarefree
  · exact key 12 1 (by norm_num) (by norm_num)  -- d = 143
  · exact absurd (by norm_num) hnp  -- 151 is prime
  · exact key 1324 105 (by norm_num) (by norm_num)  -- d = 159
  · exact absurd (by norm_num) hnp  -- 167 is prime
  · have h9 := hsq 5 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 175 is not squarefree
  · exact key 487 36 (by norm_num) (by norm_num)  -- d = 183
  · exact absurd (by norm_num) hnp  -- 191 is prime
  · exact absurd (by norm_num) hnp  -- 199 is prime
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 207 is not squarefree
  · exact key 44 3 (by norm_num) (by norm_num)  -- d = 215
  · exact absurd (by norm_num) hnp  -- 223 is prime
  · exact key 76 5 (by norm_num) (by norm_num)  -- d = 231
  · exact absurd (by norm_num) hnp  -- 239 is prime
  · exact key 85292 5427 (by norm_num) (by norm_num)  -- d = 247
  · exact key 16 1 (by norm_num) (by norm_num)  -- d = 255
  · exact absurd (by norm_num) hnp  -- 263 is prime
  · exact absurd (by norm_num) hnp  -- 271 is prime
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 279 is not squarefree
  · exact key 288 17 (by norm_num) (by norm_num)  -- d = 287
  · exact key 2024999 117900 (by norm_num) (by norm_num)  -- d = 295
