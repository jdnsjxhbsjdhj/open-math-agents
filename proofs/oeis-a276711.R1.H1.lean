import OMAReductions.R_oeis_a276711_R1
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
  ∃ x < 40, ∃ e < 11, x ^ (e + 2) ≤ j + 2 ∧
    (j + 2 - x ^ (e + 2) = 2 ∨ Q (j + 2 - x ^ (e + 2)))

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a276711_R1.H1 := by
  have : ∀ a < 50, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨x, -, e, -, v, h⟩ := h
  refine ⟨_, x, e + 2, ?_, by omega, Nat.sub_add_cancel v⟩
  rcases h with h | h
  · rw [h]
    exact Nat.prime_two
  · exact pq h
