import OMAReductions.R_oeis_a083214_R1

namespace OMA.R_oeis_a083214_R1_H2_R1

/-- Monotonicity and dyadic domination `m ≤ 2 ^ m`: two-sided integer bounds at `m'` transfer downward to any `0 < m ≤ m'`. -/
def H1 : Prop :=
  (∀ m : ℕ, m ≤ 2 ^ m) ∧
  (∀ m m' n : ℕ, 0 < m → m ≤ m' →
    m' * OMA.S_oeis_a083214.a n ≤ (3 * m' + 1) * n →
    3 * m' * n ≤ m' * OMA.S_oeis_a083214.a n + n →
    m * OMA.S_oeis_a083214.a n ≤ (3 * m + 1) * n ∧ 3 * m * n ≤ m * OMA.S_oeis_a083214.a n + n)

/-- Two-sided integer asymptotic core restricted to the dyadic subsequence `m = 2 ^ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    2 ^ k * OMA.S_oeis_a083214.a n ≤ (3 * 2 ^ k + 1) * n ∧
    3 * 2 ^ k * n ≤ 2 ^ k * OMA.S_oeis_a083214.a n + n

theorem main : H1 → H2 → OMA.R_oeis_a083214_R1.H2 := by
  rintro ⟨hpow, hmono⟩ h2 m hm
  obtain ⟨N, hN⟩ := h2 m
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hu, hl⟩ := hN n hn
  exact hmono m (2 ^ m) n hm (hpow m) hu hl

end OMA.R_oeis_a083214_R1_H2_R1
