import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R2

/-!
Split H1 interval 100001 < n at n = 101001.
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1

open JugglerConjecture

def H1 : Prop :=
  ∀ n : ℕ, 100001 < n → n ≤ 101001 → Odd n → (¬ ∃ a : ℕ, n = a^2) → Odd (Nat.sqrt (n^3)) →
    ∃ k, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, 101001 < n → Odd n → (¬ ∃ a : ℕ, n = a^2) → Odd (Nat.sqrt (n^3)) →
    ∃ k, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 101001
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1
