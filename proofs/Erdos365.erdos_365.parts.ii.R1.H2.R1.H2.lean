import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1.H2 := by
  intro d a b u v ha hab hu hv
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  let x := 2 * a * (a + c) + a + (a + c)
  let y := 2 * d * u * v
  have hsq : x ^ 2 = y ^ 2 + c ^ 2 := by
    calc
      x ^ 2 = 4 * (a * (a + 1)) * ((a + c) * (a + c + 1)) + c ^ 2 := by
        unfold x
        ring
      _ = y ^ 2 + c ^ 2 := by
        rw [hu, hv]
        unfold y
        ring
  have hc : 0 < c := by omega
  have hy : y < x := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 2
    have hp : 0 < c ^ 2 := by positivity
    omega
  -- The difference of two distinct natural squares is at least the larger base.
  have hgap : x ≤ c ^ 2 := by
    nlinarith [Nat.mul_le_mul_left x (show y + 1 ≤ x from hy),
      Nat.mul_le_mul_right y hy.le]
  by_contra! h
  have hca : c < a := by omega
  unfold x at hgap
  nlinarith [Nat.mul_le_mul hca.le (Nat.le_add_left c a)]
