import OMAReductions.R_oeis_a038664_R1

namespace OMA.R_oeis_a038664_R1_H2_R1

/-- Certified prime gap `2 * 41 = 82` at `p = 265621` together with odd-only interior verification. -/
def H1 : Prop :=
  (∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * 41) ∧
    ∀ q : ℕ, p < q → q < p + 2 * 41 → ¬ Nat.Prime q) ∧
  (∀ n p : ℕ, 3 ≤ p →
    (∀ k : ℕ, p < 2 * k + 1 → 2 * k + 1 < p + 2 * n → ¬ Nat.Prime (2 * k + 1)) →
    ∀ q : ℕ, p < q → q < p + 2 * n → ¬ Nat.Prime q)

/-- Open tail for `n ≥ 42` requiring only odd interior non-primality checks. -/
def H2 : Prop :=
  ∀ n : ℕ, 41 < n → ∃ p : ℕ, 3 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2 * n) ∧
    ∀ k : ℕ, p < 2 * k + 1 → 2 * k + 1 < p + 2 * n → ¬ Nat.Prime (2 * k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a038664_R1.H2 := by
  intro h1 h2 n hn
  by_cases h41 : n = 41
  · subst h41
    exact h1.1
  · obtain ⟨p, hp3, hp, hp2, hodd⟩ := h2 n (by omega)
    exact ⟨p, hp, hp2, h1.2 n p hp3 hodd⟩

end OMA.R_oeis_a038664_R1_H2_R1
