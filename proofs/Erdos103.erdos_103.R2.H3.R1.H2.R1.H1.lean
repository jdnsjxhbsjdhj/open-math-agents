import OMAReductions.R_Erdos103_erdos_103_R2_H3_R1_H2_R1

open Erdos103 EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2_H3_R1_H2_R1.H1 := by
  intro n C hc x hx z hz bounds
  have sep : ∀ y ∈ C.erase x, 1 ≤ edist z y := by
    intro y hy
    rw [edist_dist, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (bounds y hy).1
  have valid : insert z (C.erase x) ∈ separatedSets n := by
    refine ⟨?_, ?_⟩
    · rw [card_insert_of_notMem hz, card_erase_add_one hx, hc.1.1]
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haErase <;> rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · exact sep b hb
      · rw [edist_comm]
        exact sep a haErase
      · exact hc.1.2 (mem_of_mem_erase haErase) (mem_of_mem_erase hb) hab
  have upper : Metric.diam (↑(insert z (C.erase x)) : Set ℝ²) ≤ Metric.diam (C : Set ℝ²) := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haErase <;> rcases mem_insert.mp hb with rfl | hb
    · rw [dist_self]
      exact Metric.diam_nonneg
    · exact (bounds b hb).2
    · rw [dist_comm]
      exact (bounds a haErase).2
    · exact Metric.dist_le_diam_of_mem C.finite_toSet.isBounded
        (mem_of_mem_erase haErase) (mem_of_mem_erase hb)
  refine ⟨⟨valid, ?_⟩, le_antisymm upper (hc.2 valid)⟩
  intro B hB
  exact upper.trans (hc.2 hB)
