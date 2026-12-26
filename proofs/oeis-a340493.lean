import OMAStatements.S_oeis_a340493

-- Credit: @bigdegenenergy (original proof)
-- Credit: @StarrySky123123 (shortening)
-- Source: https://oeis.org/A340493
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/242920

open OMA.S_oeis_a340493 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a340493.main := by
  intro n hn
  have hp : partitionCount (n-1) ≤ partitionCount n := by
    unfold partitionCount
    rw [← Fintype.card_congr (Nat.Partition.partitionWithPartEquiv (by decide : 1≤1) hn)]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  have hc : columnCount (n-1) ≤ columnCount n :=
    sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))
  have sub : table (n-1) ⊆ table n := product_subset_product (range_mono hp) (range_mono hc)
  unfold sectionCells
  rw [card_sdiff_of_subset sub]
  simp [OMA.S_oeis_a340493.sequence,cumulative, table]
