import OMAReductions.R_oeis_a260888_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a260888_R1_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 0 < a → 0 < b → Nat.Coprime a b → ∀ c : ℤ, c < 0 → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℤ) * Nat.primeCounting (p * n) - b * Nat.primeCounting (q * n) = c

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 0 < a → 0 < b → Nat.Coprime a b → ∀ c : ℤ, c < 0 → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℤ) * Nat.primeCounting (p * n) - b * Nat.primeCounting (q * n) = c

theorem main : H1 → H2 → OMA.R_oeis_a260888_R1.H2 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a260888_R1_H2_R1
