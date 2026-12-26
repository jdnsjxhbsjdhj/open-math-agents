import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H1

Sum cardinalities of the pairwise disjoint subsets `W0, W1, W2, W3 ⊆ S`.

Credit: @DPS0340
-/


open EuclideanGeometry
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3.H1 := by
  intro η hη S W0 W1 W2 W3 hS hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hW0c hW1c hW2c hW3c
  have hsum : W0.card + W1.card + W2.card + W3.card ≤ S.card := by
    simpa only [Finset.card_union_of_disjoint h01,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩)] using
      Finset.card_le_card
        (Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3)
  have hsumR : (W0.card : ℝ) + W1.card + W2.card + W3.card ≤ S.card := by
    exact_mod_cast hsum
  have hSpos : (0 : ℝ) < S.card := by
    exact_mod_cast (show 0 < S.card by omega)
  exact ⟨hsum, by nlinarith [hW0c, hW1c, hW2c, hW3c, hsumR, hSpos]⟩
