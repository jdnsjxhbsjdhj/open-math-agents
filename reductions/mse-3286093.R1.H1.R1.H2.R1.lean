import OMAReductions.R_mse_3286093_R1_H1_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_mse_3286093_R1_H1_R1_H2_R1

open OMA.S_mse_3286093

def H1 : Prop :=
  ∀ a m : ℕ, a ≤ 300 → 2 ≤ a → a + 2 ≤ m → Odd a → Even m →
    Odd (Nat.log a (m ^ m) + 1) →
    m + 1 ≤ Nat.log a (m ^ m) + 1 →
    a ^ Nat.log a (m ^ m) < m ^ m →
    m ^ m < a ^ (Nat.log a (m ^ m) + 1) →
    a ^ (Nat.log a (m ^ m) + 1) < 2 * m ^ m →
    (a + (Nat.log a (m ^ m) + 1)) % 8 = 0 →
    2 ^ (m + 1) ∣ L a (Nat.log a (m ^ m) + 1) →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    L a (Nat.log a (m ^ m) + 1) ≠ L m m

def H2 : Prop :=
  ∀ a m : ℕ, 300 < a → 2 ≤ a → a + 2 ≤ m → Odd a → Even m →
    Odd (Nat.log a (m ^ m) + 1) →
    m + 1 ≤ Nat.log a (m ^ m) + 1 →
    a ^ Nat.log a (m ^ m) < m ^ m →
    m ^ m < a ^ (Nat.log a (m ^ m) + 1) →
    a ^ (Nat.log a (m ^ m) + 1) < 2 * m ^ m →
    (a + (Nat.log a (m ^ m) + 1)) % 8 = 0 →
    2 ^ (m + 1) ∣ L a (Nat.log a (m ^ m) + 1) →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    L a (Nat.log a (m ^ m) + 1) ≠ L m m

theorem main : H1 → H2 → OMA.R_mse_3286093_R1_H1_R1.H2 := by
  intro h1 h2 a m
  by_cases hle : a ≤ 300
  · exact h1 a m hle
  · exact h2 a m (by omega)

end OMA.R_mse_3286093_R1_H1_R1_H2_R1
