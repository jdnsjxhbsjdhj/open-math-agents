import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R1_H1_R1.H1 := by
  intro x _ hxle _ _ _ h16 _ _ ⟨p, k, hp, hp2, hk0, hxeq⟩
  exfalso
  have hcase := h16 p k hp hp2 hk0 hxeq
  rcases hcase with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · have hk4 : 4 ≤ k := by omega
    have hpow : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk4
    omega
  · have hk2 : 2 ≤ k := by omega
    have hpow : 13 ^ 2 ≤ 13 ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  · have hk4 : 4 ≤ k := by omega
    have hpow : 43 ^ 4 ≤ 43 ^ k := Nat.pow_le_pow_right (by omega) hk4
    omega
  · have hk2 : 2 ≤ k := by omega
    have hpow : 193 ^ 2 ≤ 193 ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  · have hk1 : 1 ≤ k := by omega
    have hpow : 241 ^ 1 ≤ 241 ^ k := Nat.pow_le_pow_right (by omega) hk1
    omega
  · have hk4 : 4 ≤ k := by omega
    have hpow : 643 ^ 4 ≤ 643 ^ k := Nat.pow_le_pow_right (by omega) hk4
    omega
