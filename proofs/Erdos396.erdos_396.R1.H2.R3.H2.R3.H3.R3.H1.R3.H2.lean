import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3.H2 := by
  intro p n hp _
  apply Finset.card_le_card_of_injOn (fun r => r + 1)
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hdig⟩
    have hq := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
    rw [pow_succ, Nat.mod_mul_right_div_self] at hq
    have hc : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
      calc
        p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
        _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
        _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
        _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left 2 hq
        _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.le_log_of_pow_le hp.one_lt (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))⟩, hc⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab
