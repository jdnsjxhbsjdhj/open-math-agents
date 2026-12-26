import OMAReductions.R_oeis_a231635_R1_H2_R1

/-!
Split H1 interval 50 < n at n = 350.
-/

namespace OMA.R_oeis_a231635_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 50 < n → n ≤ 350 → (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime (2 * (n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (2 * (n / m * k * (m - k)) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime (2 * (n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (2 * (n / m * k * (m - k)) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a231635_R1_H2_R1_H1_R1
