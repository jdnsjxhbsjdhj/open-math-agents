import OMAReductions.R_Erdos683_erdos_683_R1_H2_R1

/-!
Split H2 interval 1 ≤ m at m = 301.
-/

namespace OMA.R_Erdos683_erdos_683_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n → n < k ^ 3 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n → n < k ^ 3 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)

theorem main : H1 → H2 → OMA.R_Erdos683_erdos_683_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos683_erdos_683_R1_H2_R1_H2_R1
