import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R1
import Mathlib
-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R2.H3.R1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R1.H1 := by
  intro X Y B hB
  classical
  calc
    B.card ≤ ((X ×ˢ Y).image (fun q => line[ℝ, q.1, q.2])).card := by
      apply Finset.card_le_card
      intro L hL
      obtain ⟨x, hx, y, hy, he⟩ := hB L hL
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, he⟩
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product X Y
