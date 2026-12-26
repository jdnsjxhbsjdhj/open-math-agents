import OMAStatements.S_mo_26346


theorem OMA.solution : type_of% @OMA.S_mo_26346.main := by
  intro G inst D v k ε hk he hd A hA
  constructor
  · have H : (∑ g, (v (D g) / (k+2) + v g / (k+2))) = (Fintype.card G : ℝ) := by
      simp_rw [← add_div, hd, div_self hk.ne']
      simp
    rw [Finset.sum_add_distrib, Equiv.sum_comp D (fun g => v g / (k+2))] at H
    linarith
  · calc
      _ = ∑ _g ∈ A, (ε * (k+2))^2 := by simp
      _ ≤ ∑ g ∈ A, (v g - (k+2)/2)^2 := by
        apply Finset.sum_le_sum
        intro g hg
        have e : ε * (k+2) ≤ |v g - (k+2)/2| := by
          calc
            _ ≤ |v g / (k+2) - 1/2| * (k+2) := mul_le_mul_of_nonneg_right (hA g hg) hk.le
            _ = _ := by
              nth_rw 2 [← abs_of_pos hk]
              rw [← abs_mul]
              congr 1
              field_simp
              <;> ring
        nlinarith [sq_abs (v g - (k+2)/2), mul_pos he hk]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
