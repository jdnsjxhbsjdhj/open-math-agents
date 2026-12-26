import OMAReductions.R_oeis_a232891_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a232891_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ^ 2 + 6 ∧
    (k * Nat.nth Nat.Prime (k - 1)) % n = r

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ^ 2 + 6 ∧
    (k * Nat.nth Nat.Prime (k - 1)) % n = r

theorem main : H1 → H2 → OMA.R_oeis_a232891_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a232891_R1_H1_R1
