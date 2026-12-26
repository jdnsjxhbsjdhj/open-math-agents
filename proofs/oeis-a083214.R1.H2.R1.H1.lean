import OMAReductions.R_oeis_a083214_R1_H2_R1
import Mathlib

private lemma le_two_pow : ∀ m : ℕ, m ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := le_two_pow m
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [pow_succ]
    omega

theorem OMA.solution : OMA.R_oeis_a083214_R1_H2_R1.H1 := by
  refine ⟨le_two_pow, ?_⟩
  intro m m' n hm hle hu hl
  have hm'_pos : 0 < m' := lt_of_lt_of_le hm hle
  constructor
  · have h1 : m' * (m * OMA.S_oeis_a083214.a n) ≤ m' * ((3 * m + 1) * n) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h1 hm'_pos
  · have h2 : m' * (3 * m * n) ≤ m' * (m * OMA.S_oeis_a083214.a n + n) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 hm'_pos
