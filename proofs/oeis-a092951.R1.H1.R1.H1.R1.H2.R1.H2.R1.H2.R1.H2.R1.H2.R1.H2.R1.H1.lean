import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi he _
  have h : ∀ i : ℕ, i ≤ 74 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 802 + 2 * i ∧
      k % 2 = 1 ∧ Nat.Prime (2 * (802 + 2 * i) + k ^ 2) := by
    intro i hi
    interval_cases i
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨9, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨5, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨9, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨5, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨9, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨15, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨5, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨15, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨7, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨5, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨5, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨39, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨15, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨57, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨5, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨15, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨93, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨9, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨13, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨9, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨7, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨25, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨9, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨7, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨7, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨9, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨5, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨7, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨15, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨5, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨15, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨7, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by decide, by norm_num⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ 74 ∧ n = 802 + 2 * i := ⟨(n-802)/2, by omega, by omega⟩
  exact h i hi
