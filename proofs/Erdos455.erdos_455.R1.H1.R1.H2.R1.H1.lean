import OMAReductions.R_Erdos455_erdos_455_R1_H1_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H1_R1_H2_R1.H1 := by
  intro m _
  filter_upwards [eventually_ge_atTop (4*m)] with k hk
  intro S hS sep
  have hsize : 4*m ≤ 2^k := hk.trans (Nat.lt_two_pow_self (n := k)).le
  have bound : (Set.Iio (4*m) ×ˢ S).ncard ≤
      (Set.Ico (2^k) (2^(k+1) + 4*m)).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => p.2 + p.1)
    · rintro ⟨i, x⟩ ⟨hi, hx⟩
      exact ⟨(hS hx).1.trans (Nat.le_add_right x i), Nat.add_lt_add (hS hx).2 hi⟩
    · rintro ⟨i, x⟩ ⟨hi, hx⟩ ⟨j, y⟩ ⟨hj, hy⟩ he
      change i < 4*m at hi
      change j < 4*m at hj
      change x + i = y + j at he
      rcases lt_trichotomy x y with h | rfl | h
      · have := sep x hx y hy h
        omega
      · exact Prod.ext (Nat.add_left_cancel he) rfl
      · have := sep y hy x hx h
        omega
  rw [Set.ncard_prod, Set.ncard_Iio_nat, Set.ncard_Ico_nat, pow_succ,
    Nat.mul_assoc] at bound
  rw [Nat.mul_assoc]
  omega
