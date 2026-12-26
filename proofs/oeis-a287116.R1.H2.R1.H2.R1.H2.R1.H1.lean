import OMAReductions.R_oeis_a287116_R1_H2_R1_H2_R1_H2_R1

/-!
Prove `OMA.R_oeis_a287116_R1_H2_R1_H2_R1_H2_R1.H1` vacuously:
for `n ≤ 300` with `n % 32 = 25`, each value is either a square (`25, 121`)
or violates the `h1` or `h2` divisibility exclusion for an explicit witness.
-/

theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hle hmod hnsq h1 h2
  have hk : n / 32 ≤ 8 := by omega
  have hn : n = 32 * (n / 32) + 25 := by omega
  rw [hn] at hnsq h1 h2
  generalize n / 32 = k at hk hnsq h1 h2
  interval_cases k
  · exact absurd ⟨5, by norm_num⟩ hnsq
  · exact absurd ⟨2, by norm_num⟩ (h2 1 3 23 (by norm_num) (by norm_num) (by norm_num) ⟨3, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨30, by norm_num⟩)
  · exact absurd ⟨11, by norm_num⟩ hnsq
  · exact absurd ⟨2, by norm_num⟩ (h1 1 7 (by norm_num) (by norm_num) ⟨22, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨62, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 3 11 (by norm_num) (by norm_num) ⟨20, by norm_num⟩)
  · exact absurd ⟨3, by norm_num⟩ (h2 1 1 11 (by norm_num) (by norm_num) (by norm_num) ⟨23, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨94, by norm_num⟩)
