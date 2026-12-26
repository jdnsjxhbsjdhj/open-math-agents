import OMAReductions.R_oeis_a036236_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a036236_R1_H2_R1.H1 := by
  rintro n k hnk ⟨q, hq⟩
  have hk_pow : k < 2 ^ k := Nat.lt_two_pow_self
  have hsum : 2 ^ k = n + k * q := by omega
  refine ⟨by omega, ?_⟩
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hnk]
