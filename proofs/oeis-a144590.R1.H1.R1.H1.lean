import OMAReductions.R_oeis_a144590_R1_H1_R1
import Mathlib

private abbrev Q (m : ℕ) : Prop :=
  ∃ B ∈ [13, 180, 2100], 1 < m ∧ m < B * B ∧ m.Coprime (min (m - 1) B).factorial

private lemma pq {m : ℕ} (h : Q m) : m.Prime := by
  obtain ⟨B, -, d, e, f⟩ := h
  rw [Nat.coprime_factorial_iff (by omega)] at f
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  rcases min_lt_iff.1 f with g | g
  · omega
  nlinarith

private abbrev A (j : ℕ) : Prop :=
  ∃ k < 65, (2 * k + 1) ^ 2 + 4 * ((8 * j + 21 - (2 * k + 1) ^ 2) / 4) = 8 * j + 21 ∧
    (Q ((8 * j + 21 - (2 * k + 1) ^ 2) / 4) ∨
      ∃ s < 90, s ^ 2 = (8 * j + 21 - (2 * k + 1) ^ 2) / 4)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a144590_R1_H1_R1.H1 := by
  have : ∀ a < 38, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro D _ hD h8
  obtain ⟨j, rfl⟩ : ∃ j, D = 8 * j + 21 := ⟨(D - 21) / 8, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨k, -, e, p | ⟨s, -, t⟩⟩ := h
  · exact ⟨k, _, e.symm, Or.inl (pq p)⟩
  · exact ⟨k, _, e.symm, Or.inr ⟨s, t.symm⟩⟩
