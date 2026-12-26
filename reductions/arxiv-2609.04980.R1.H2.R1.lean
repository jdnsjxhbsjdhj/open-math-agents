import OMAReductions.R_arxiv_2609_04980_R1

/-!
Split H2 at h = 300.
-/

namespace OMA.R_arxiv_2609_04980_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ h k : ℕ, h ≤ 300 → 1 ≤ h → 1 ≤ k →
    ¬ (k = 1 ∧ 2 ∣ h) →
    (∀ b : ℕ, 1 ≤ b → 2 ∣ b → (3 ∣ b ∨ 3 ∣ h ∨ b % 3 = 2) →
      ArithmeticFunction.sigma 1 b = k * b → ¬ Nat.Coprime h b) →
    (∀ v : ℕ, 1 ≤ v →
      (v + h) * ArithmeticFunction.sigma 1 v ≠ k * (v * ArithmeticFunction.sigma 1 (v + h))) →
    (∀ a : ℕ, 1 ≤ a →
      a * ArithmeticFunction.sigma 1 (a + h) ≠ k * ((a + h) * ArithmeticFunction.sigma 1 a)) →
    {n : ℕ | 1 ≤ n ∧
      ArithmeticFunction.sigma 1 (n + h) = k * ArithmeticFunction.sigma 1 n}.Infinite

/-! ### The sum of divisors -/

def H2 : Prop :=
  ∀ h k : ℕ, 300 < h → 1 ≤ h → 1 ≤ k →
    ¬ (k = 1 ∧ 2 ∣ h) →
    (∀ b : ℕ, 1 ≤ b → 2 ∣ b → (3 ∣ b ∨ 3 ∣ h ∨ b % 3 = 2) →
      ArithmeticFunction.sigma 1 b = k * b → ¬ Nat.Coprime h b) →
    (∀ v : ℕ, 1 ≤ v →
      (v + h) * ArithmeticFunction.sigma 1 v ≠ k * (v * ArithmeticFunction.sigma 1 (v + h))) →
    (∀ a : ℕ, 1 ≤ a →
      a * ArithmeticFunction.sigma 1 (a + h) ≠ k * ((a + h) * ArithmeticFunction.sigma 1 a)) →
    {n : ℕ | 1 ≤ n ∧
      ArithmeticFunction.sigma 1 (n + h) = k * ArithmeticFunction.sigma 1 n}.Infinite

/-! ### The sum of divisors -/

theorem main : H1 → H2 → OMA.R_arxiv_2609_04980_R1.H2 := by
  intro h1 h2 h k
  by_cases hle : h ≤ 300
  · exact h1 h k hle
  · exact h2 h k (by omega)

end OMA.R_arxiv_2609_04980_R1_H2_R1
