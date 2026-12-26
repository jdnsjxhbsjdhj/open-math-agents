import OMAReductions.R_oeis_a287116_R1_H2_R1_H2_R1_H1_R1

/-!
Prove `OMA.R_oeis_a287116_R1_H2_R1_H2_R1_H1_R1.H1` vacuously:
for `n ≤ 300` with `n % 32 = 9`, each value is either a square (`9, 169`)
or violates the `h1` or `h2` divisibility exclusion for an explicit witness.
-/

theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hle hmod hnsq h1 h2
  have hk : n / 32 ≤ 9 := by omega
  have hn : n = 32 * (n / 32) + 9 := by omega
  rw [hn] at hnsq h1 h2
  generalize n / 32 = k at hk hnsq h1 h2
  interval_cases k
  · exact absurd ⟨3, by norm_num⟩ hnsq
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨14, by norm_num⟩)
  · exact absurd ⟨2, by norm_num⟩ (h1 2 15 (by norm_num) (by norm_num) ⟨5, by norm_num⟩)
  · exact absurd ⟨4, by norm_num⟩ (h2 3 1 47 (by norm_num) (by norm_num) (by norm_num) ⟨3, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨46, by norm_num⟩)
  · exact absurd ⟨13, by norm_num⟩ hnsq
  · exact absurd ⟨1, by norm_num⟩ (h1 2 7 (by norm_num) (by norm_num) ⟨29, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨78, by norm_num⟩)
  · exact absurd ⟨2, by norm_num⟩ (h1 1 7 (by norm_num) (by norm_num) ⟨38, by norm_num⟩)
  · exact absurd ⟨3, by norm_num⟩ (h1 2 23 (by norm_num) (by norm_num) ⟨13, by norm_num⟩)
