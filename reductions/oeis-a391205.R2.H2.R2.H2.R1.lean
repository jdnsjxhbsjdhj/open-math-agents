import OMAReductions.R_oeis_a391205_R2_H2_R2

/-!
Split tail 10 ≤ m at m = 310.
-/

namespace OMA.R_oeis_a391205_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m ≤ 310 → m % 10 ≠ 0 →
    (¬ ∃ a b d : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧
      0 < d ∧ m = a * 10 ^ d + b) →
    (¬ ∃ a b c p g : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧ c ∈ Finset.Icc 1 9 ∧
      0 < p ∧ 0 < g ∧ m = a * 10 ^ (p + g) + b * 10 ^ p + c) →
    (∀ x j : ℕ, 3 ≤ x → x < m → x % 10 ≠ 0 → m % 10 ^ j = x → 10 ^ j ≤ x ^ 14) →
    (∀ x j r : ℕ, 3 ≤ x → x < m → x % 10 ≠ 0 → r < 10 ^ j →
      m = x * 10 ^ j + r → 10 ^ j ≤ 14 * r * (x + 1) ^ 13) →
    (¬ ((∃ t : ℕ, 0 < t ∧ m = 5 ^ t) ∨ (5 ^ 3 ∣ m ∧ m % 2 = 1))) →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

def H2 : Prop :=
  ∀ m : ℕ, 310 < m → m % 10 ≠ 0 →
    (¬ ∃ a b d : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧
      0 < d ∧ m = a * 10 ^ d + b) →
    (¬ ∃ a b c p g : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧ c ∈ Finset.Icc 1 9 ∧
      0 < p ∧ 0 < g ∧ m = a * 10 ^ (p + g) + b * 10 ^ p + c) →
    (∀ x j : ℕ, 3 ≤ x → x < m → x % 10 ≠ 0 → m % 10 ^ j = x → 10 ^ j ≤ x ^ 14) →
    (∀ x j r : ℕ, 3 ≤ x → x < m → x % 10 ≠ 0 → r < 10 ^ j →
      m = x * 10 ^ j + r → 10 ^ j ≤ 14 * r * (x + 1) ^ 13) →
    (¬ ((∃ t : ℕ, 0 < t ∧ m = 5 ^ t) ∨ (5 ^ 3 ∣ m ∧ m % 2 = 1))) →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R2_H2_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 310
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a391205_R2_H2_R2_H2_R1
