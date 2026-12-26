import OMAReductions.R_oeis_a046927_R1_H2_R1_H2_R1

/-!
Split tail 550 < n at n = 850.
-/

namespace OMA.R_oeis_a046927_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 550 < n → n ≤ 850 → Odd n →
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

def H2 : Prop :=
  ∀ n : ℕ, 850 < n → Odd n →
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

theorem main : H1 → H2 → OMA.R_oeis_a046927_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 850
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a046927_R1_H2_R1_H2_R1_H2_R1
