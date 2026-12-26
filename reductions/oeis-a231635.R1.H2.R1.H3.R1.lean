import OMAReductions.R_oeis_a231635_R1_H2_R1

/-!
Split H3 interval 100 < n at n = 400.
-/

namespace OMA.R_oeis_a231635_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → n % 2 = 1 → ¬ n.Prime →
    (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime ((n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (n / m * k * (m - k) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → n % 2 = 1 → ¬ n.Prime →
    (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime ((n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (n / m * k * (m - k) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a231635_R1_H2_R1_H3_R1
