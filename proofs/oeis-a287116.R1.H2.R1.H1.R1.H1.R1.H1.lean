import OMAReductions.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1

/-!
Prove `OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1.H1` vacuously:
for `n ≤ 300` with `n % 32 = 1`, each value is either a square (`1, 225, 289`)
or violates the `h1` divisibility exclusion for an explicit `(a, q)` witness.
-/

theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hle hmod hnsq _ h1 _
  have hk : n / 32 ≤ 9 := by omega
  have hn : n = 32 * (n / 32) + 1 := by omega
  rw [hn] at hnsq h1
  generalize n / 32 = k at hk hnsq h1
  interval_cases k
  · exact absurd ⟨1, by norm_num⟩ hnsq
  · exact absurd ⟨1, by norm_num⟩ (h1 2 7 (by norm_num) (by norm_num) ⟨5, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨22, by norm_num⟩)
  · exact absurd ⟨2, by norm_num⟩ (h1 1 7 (by norm_num) (by norm_num) ⟨14, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 3 11 (by norm_num) (by norm_num) ⟨12, by norm_num⟩)
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨54, by norm_num⟩)
  · exact absurd ⟨5, by norm_num⟩ (h1 2 39 (by norm_num) (by norm_num) ⟨5, by norm_num⟩)
  · exact absurd ⟨15, by norm_num⟩ hnsq
  · exact absurd ⟨1, by norm_num⟩ (h1 1 3 (by norm_num) (by norm_num) ⟨86, by norm_num⟩)
  · exact absurd ⟨17, by norm_num⟩ hnsq
