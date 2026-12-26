import OMAReductions.R_Erdos9_erdos_9_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos9_erdos_9_R1_H2_R1_H1_R1.H1 := by
  intro t r hr hlt hnp
  have hp := Nat.minFac_prime (by omega : r ≠ 1)
  have hle : r.minFac ≤ 2 * 2 ^ t := by
    by_contra h
    push_neg at h
    have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    nlinarith [Nat.pow_le_pow_left h 2,
      Nat.minFac_sq_le_self (by omega : 0 < r) hnp]
  refine ⟨⟨r.minFac, by omega⟩, hp.two_le, Nat.minFac_dvd r⟩
