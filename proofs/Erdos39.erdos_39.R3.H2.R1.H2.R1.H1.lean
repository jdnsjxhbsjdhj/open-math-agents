import OMAReductions.R_Erdos39_erdos_39_R3_H2_R1_H2_R1

-- Step Erdos39.erdos_39.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos39.erdos_39.R3.H2.R1.H2.R1
-- Credit: @derek1403
-- Write k = j + 3. Then 4^k N^(k-2) <= 2^(3k-2) D^(k-2) <= D^(k-1) <= B^(2k) <= (2C)^(2k),
-- and cancel 4^k.

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos39_erdos_39_R3_H2_R1_H2_R1.H1
  intro k D N B C hk hD hN hB hC
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rw [show j + 3 - 2 = j + 1 by omega]
  rw [show j + 3 - 1 = j + 2 by omega] at hB
  have h1 : N ^ (j + 1) ≤ (2 * D) ^ (j + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : B ^ (2 * (j + 3)) ≤ (2 * C) ^ (2 * (j + 3)) := Nat.pow_le_pow_left hC _
  have h3 : 2 ^ (3 * j + 7) ≤ 2 ^ (3 * (j + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (2 * (j + 3)) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc 2 ^ (2 * (j + 3)) * N ^ (j + 1) ≤ 2 ^ (2 * (j + 3)) * (2 * D) ^ (j + 1) :=
        Nat.mul_le_mul_left _ h1
    _ = 2 ^ (3 * j + 7) * D ^ (j + 1) := by ring
    _ ≤ 2 ^ (3 * (j + 3)) * D ^ (j + 1) := Nat.mul_le_mul_right _ h3
    _ ≤ D * D ^ (j + 1) := Nat.mul_le_mul_right _ hD
    _ = D ^ (j + 2) := by ring
    _ ≤ B ^ (2 * (j + 3)) := hB
    _ ≤ (2 * C) ^ (2 * (j + 3)) := h2
    _ = 2 ^ (2 * (j + 3)) * C ^ (2 * (j + 3)) := by ring
