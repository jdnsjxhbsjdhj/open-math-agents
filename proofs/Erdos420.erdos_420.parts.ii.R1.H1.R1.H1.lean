import OMAReductions.R_Erdos420_erdos_420_parts_ii_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_ii_R1_H1_R1.H1 := by
  intro K
  have hf := Nat.factorial_pos K
  refine ⟨(range K).image (fun i => K.factorial * (i + 1)), ?_, ?_, ?_⟩
  · rw [card_image_of_injective, card_range]
    intro i j hij
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hf hij)
  · intro p hp
    by_cases h : p ≤ K
    · refine ⟨1, ?_⟩
      intro j hj hd
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      have d := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos h) (i + 1)
      exact hp.not_dvd_one ((Nat.dvd_add_left d).mp hd)
    · refine ⟨0, ?_⟩
      intro j hj hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      rw [zero_add] at hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact h (hp.dvd_factorial.mp d)
      · exact h ((Nat.le_of_dvd (Nat.succ_pos i) d).trans (mem_range.mp hi))
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact Nat.mul_pos hf (Nat.succ_pos i)
