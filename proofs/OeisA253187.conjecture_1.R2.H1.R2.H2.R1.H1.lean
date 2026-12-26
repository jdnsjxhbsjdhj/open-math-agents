import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2_H2_R1

/-
Proof of OeisA253187.conjecture_1.R2.H1.R2.H2.R1.H1:
Every squarefree d <= 300 with d % 24 = 7 and d not in {7, 31, 103}
lies in {55, 79, 127, 151, 199, 223, 247, 271, 295} (since 175 = 5^2 * 7 is not squarefree),
and each has an explicit representation 2 * a^2 + 2 * b^2 + 3 * c^2 = d.
-/

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H2_R1.H1 := by
  intro d hle hsf hmod hnot _
  have hcases : d = 7 ∨ d = 31 ∨ d = 55 ∨ d = 79 ∨ d = 103 ∨ d = 127 ∨
      d = 151 ∨ d = 175 ∨ d = 199 ∨ d = 223 ∨ d = 247 ∨ d = 271 ∨ d = 295 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp) hnot
  · exact absurd (by simp) hnot
  · exact ⟨1, 5, 1, by norm_num⟩
  · exact ⟨1, 1, 5, by norm_num⟩
  · exact absurd (by simp) hnot
  · exact ⟨1, 5, 5, by norm_num⟩
  · exact ⟨1, 1, 7, by norm_num⟩
  · have h5 := Nat.isUnit_iff.mp (hsf 5 ⟨7, by norm_num⟩)
    omega
  · exact ⟨1, 5, 7, by norm_num⟩
  · exact ⟨5, 7, 5, by norm_num⟩
  · exact ⟨1, 1, 9, by norm_num⟩
  · exact ⟨1, 11, 3, by norm_num⟩
  · exact ⟨1, 5, 9, by norm_num⟩
