import OMAReductions.R_oeis_a237819_R1_H2_R1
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
  ∃ s < 24, Q s ∧ Q (2 * s + 1) ∧ ∃ t < 2 * s + 1,
    (0 < s * s + t ∧ s * s + t < j + 1006) ∧ Q (j + 1006 - (s * s + t))

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a237819_R1_H2_R1.H1 := by
  have : ∀ a < 40, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ h hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1006 := ⟨n - 1006, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨s, -, a, b, t, ht, c, d⟩ := h
  have e : j + 1006 - (j + 1006 - (s * s + t)) = s * s + t := by omega
  refine ⟨_, pq d, by omega, ?_⟩
  rw [e, Nat.sqrt_add_eq s (by omega)]
  exact ⟨pq a, pq b⟩
