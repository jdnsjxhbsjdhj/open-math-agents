import OMAReductions.R_oeis_a071558_R1_H2_R1
import Mathlib

open OMA.S_oeis_a071558

theorem OMA.solution : OMA.R_oeis_a071558_R1_H2_R1.H1 := by
  intro n
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ Nat.Prime (n * k - 1) ∧ Nat.Prime (n * k + 1)}
  constructor
  · rintro ⟨hne, hlt⟩
    have hmem : a n ∈ S := Nat.sInf_mem hne
    exact ⟨a n, hmem.1, hmem.2.1, hmem.2.2, hlt⟩
  · rintro ⟨k, hk1, hp1, hp2, hklt⟩
    have hmem : k ∈ S := ⟨hk1, hp1, hp2⟩
    refine ⟨⟨k, hmem⟩, ?_⟩
    have hle : (a n : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sInf_le hmem
    exact lt_of_le_of_lt hle hklt
