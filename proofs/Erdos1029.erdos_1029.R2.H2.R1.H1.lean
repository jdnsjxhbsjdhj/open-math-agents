import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R1

-- Step Erdos1029.erdos_1029.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R2.H2.R1
-- f k <= B g k <= B g m = (B/A)(A g m) <= (B/A) f m, using that g is monotone from K on.

open Filter Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H2_R1.H1 := by
  intro f g A B K hA hB hg hfg k m hk hkm
  have hgkm : g k ≤ g m := by
    induction hkm with
    | refl => exact le_rfl
    | step h ih => exact ih.trans (hg _ (hk.trans h)).2
  calc f k ≤ B * g k := (hfg k hk).2
    _ ≤ B * g m := mul_le_mul_of_nonneg_left hgkm hB.le
    _ = (B / A) * (A * g m) := by field_simp
    _ ≤ (B / A) * f m := mul_le_mul_of_nonneg_left (hfg m (hk.trans hkm)).1 (by positivity)
