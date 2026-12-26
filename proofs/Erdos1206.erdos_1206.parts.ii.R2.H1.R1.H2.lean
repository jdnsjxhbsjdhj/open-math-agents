import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R2_H1_R1.H2 := by
  intro x y z w hxy hyz he
  have hzw : z < w := by
    by_contra! hw
    have hx : x^3 < y^3 := by gcongr
    have hz : w^3 ≤ z^3 := by gcongr
    omega
  have cube (a b : ℕ) (hab : a ≤ b) :
      (b - a) * (b*b + b*a + a*a) + a^3 = b^3 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    ring
  have prodEq : (w - z) * (w*w + w*z + z*z) =
      (y - x) * (y*y + y*x + x*x) := by
    have := cube z w hzw.le
    have h := cube x y hxy.le
    omega
  refine ⟨hzw, ?_, prodEq⟩
  have hyw := lt_of_le_of_lt hyz hzw
  have hxz := lt_of_lt_of_le hxy hyz
  have hq : y*y + y*x + x*x < w*w + w*z + z*z := by
    gcongr
  by_contra! hgap
  exact (ne_of_lt (lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left hq (Nat.sub_pos_of_lt hxy))
    (Nat.mul_le_mul_right _ hgap))) prodEq.symm
