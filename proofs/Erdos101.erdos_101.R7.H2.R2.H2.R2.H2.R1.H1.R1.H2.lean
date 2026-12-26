import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1

/-!
# Fractional linear transformations preserve the four-point cross-ratio
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro x y a b d e h f hx _
  have hd := fun i => (f i).1
  have hy := fun i => eq_div_of_mul_eq (hd i) (f i).2
  have H (i j : Fin 4) :
      y i - y j = (a*e-b*d)*(x i-x j)/((d*x i+e)*(d*x j+e)) := by
    rw [hy i, hy j, div_sub_div _ _ (hd i) (hd j)]
    congr 1
    ring
  have h₁ : x 3 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h₂ : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  simp only [H]
  field_simp [h, h₁, h₂, hd 0, hd 1, hd 2, hd 3]
