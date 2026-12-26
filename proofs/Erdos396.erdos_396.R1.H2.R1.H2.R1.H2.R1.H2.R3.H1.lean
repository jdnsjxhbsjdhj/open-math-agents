import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3

/-! Doubling a digit that is at least half the base forces a carry into the next position. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro p n r hp hr hdigit
  have hplace : p ^ r * ((n / p ^ r) % p) ≤ n % p ^ (r + 1) := by
    rw [Nat.mod_pow_succ]
    exact Nat.le_add_left _ _
  have hcarry : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
    calc
      p ^ (r + 1) = p ^ r * p := pow_succ p r
      _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hdigit
      _ = _ := by rw [two_mul, Nat.mul_add]
      _ ≤ _ := Nat.add_le_add hplace hplace
  exact ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega,
    Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))))⟩, hcarry⟩
