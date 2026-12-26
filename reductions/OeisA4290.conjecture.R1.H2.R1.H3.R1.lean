import OMAReductions.R_OeisA4290_conjecture_R1_H2_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_OeisA4290_conjecture_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 300 → 0 < n → n < 10 ^ k - 1 → ¬ Nat.Coprime n 10 →
    (∀ d e t : ℕ, 0 < e → 0 < t → n ∣ 10 ^ e * d → d ∣ 10 ^ t - 1 → ¬ 9 * t + e ≤ 9 * k) →
    (∀ d e t : ℕ, 0 < e → 0 < t → n ∣ 10 ^ e * d → 9 * d ∣ 10 ^ t - 1 → ¬ t + e ≤ 9 * k) →
    ∃ m < (10 ^ (9 * k) - 1) / 9,
      0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

def H2 : Prop :=
  ∀ k n : ℕ, 300 < k → 0 < n → n < 10 ^ k - 1 → ¬ Nat.Coprime n 10 →
    (∀ d e t : ℕ, 0 < e → 0 < t → n ∣ 10 ^ e * d → d ∣ 10 ^ t - 1 → ¬ 9 * t + e ≤ 9 * k) →
    (∀ d e t : ℕ, 0 < e → 0 < t → n ∣ 10 ^ e * d → 9 * d ∣ 10 ^ t - 1 → ¬ t + e ≤ 9 * k) →
    ∃ m < (10 ^ (9 * k) - 1) / 9,
      0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 k n
  by_cases hle : k ≤ 300
  · exact h1 k n hle
  · exact h2 k n (by omega)

end OMA.R_OeisA4290_conjecture_R1_H2_R1_H3_R1
