import OMAReductions.R_oeis_a350400_R1_H3_R1

/-!
# Proof of `oeis-a350400.R1.H3.R1.H1`

For `k ≤ 300`, `b k` is the cardinality of a filtered subset of `Finset.range (k + 1)`,
so `b k ≤ k + 1 ≤ 301`, contradicting `1000 < b k`.
-/

open OMA.S_oeis_a350400 in
theorem OMA.solution : OMA.R_oeis_a350400_R1_H3_R1.H1 := by
  intro k _ hk hgt
  have hle : b k ≤ k + 1 := by
    unfold b
    exact le_trans (Finset.card_filter_le _ _) (Finset.card_range (k + 1)).le
  omega
