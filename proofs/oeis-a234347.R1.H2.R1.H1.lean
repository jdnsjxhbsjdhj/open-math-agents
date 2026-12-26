import OMAReductions.R_oeis_a234347_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a234347_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  interval_cases n
  · refine ⟨3, by decide, by decide, ?_⟩
    have ht : Nat.totient (54 - 3) / 2 = 16 := by decide
    rw [ht]; norm_num
  · refine ⟨7, by decide, by decide, ?_⟩
    have ht : Nat.totient (55 - 7) / 2 = 8 := by decide
    rw [ht]; norm_num
  · refine ⟨4, by decide, by decide, ?_⟩
    have ht : Nat.totient (56 - 4) / 2 = 12 := by decide
    rw [ht]; norm_num
  · refine ⟨3, by decide, by decide, ?_⟩
    have ht : Nat.totient (57 - 3) / 2 = 9 := by decide
    rw [ht]; norm_num
  · refine ⟨4, by decide, by decide, ?_⟩
    have ht : Nat.totient (58 - 4) / 2 = 9 := by decide
    rw [ht]; norm_num
  · refine ⟨1, by decide, by decide, ?_⟩
    have ht : Nat.totient (59 - 1) / 2 = 14 := by decide
    rw [ht]; norm_num
  · refine ⟨2, by decide, by decide, ?_⟩
    have ht : Nat.totient (60 - 2) / 2 = 14 := by decide
    rw [ht]; norm_num
  · refine ⟨1, by decide, by decide, ?_⟩
    have ht : Nat.totient (61 - 1) / 2 = 8 := by decide
    rw [ht]; norm_num
  · refine ⟨2, by decide, by decide, ?_⟩
    have ht : Nat.totient (62 - 2) / 2 = 8 := by decide
    rw [ht]; norm_num
  · refine ⟨1, by decide, by decide, ?_⟩
    have ht : Nat.totient (63 - 1) / 2 = 15 := by decide
    rw [ht]; norm_num
  · refine ⟨6, by decide, by decide, ?_⟩
    have ht : Nat.totient (64 - 6) / 2 = 14 := by decide
    rw [ht]; norm_num
  · refine ⟨5, by decide, by decide, ?_⟩
    have ht : Nat.totient (65 - 5) / 2 = 8 := by decide
    rw [ht]; norm_num
  · refine ⟨10, by decide, by decide, ?_⟩
    have ht : Nat.totient (66 - 10) / 2 = 12 := by decide
    rw [ht]; norm_num
  · refine ⟨1, by decide, by decide, ?_⟩
    have ht : Nat.totient (67 - 1) / 2 = 10 := by decide
    rw [ht]; norm_num
  · refine ⟨8, by decide, by decide, ?_⟩
    have ht : Nat.totient (68 - 8) / 2 = 8 := by decide
    rw [ht]; norm_num
  · refine ⟨5, by decide, by decide, ?_⟩
    have ht : Nat.totient (69 - 5) / 2 = 16 := by decide
    rw [ht]; norm_num
  · refine ⟨10, by decide, by decide, ?_⟩
    have ht : Nat.totient (70 - 10) / 2 = 8 := by decide
    rw [ht]; norm_num
  · refine ⟨3, by decide, by decide, ?_⟩
    have ht : Nat.totient (71 - 3) / 2 = 16 := by decide
    rw [ht]; norm_num
  · refine ⟨12, by decide, by decide, ?_⟩
    have ht : Nat.totient (72 - 12) / 2 = 8 := by decide
    rw [ht]; norm_num
  · refine ⟨5, by decide, by decide, ?_⟩
    have ht : Nat.totient (73 - 5) / 2 = 16 := by decide
    rw [ht]; norm_num
  · refine ⟨4, by decide, by decide, ?_⟩
    have ht : Nat.totient (74 - 4) / 2 = 12 := by decide
    rw [ht]; norm_num
