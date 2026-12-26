import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1

/-!
Split tail 1 ≤ m at m = 301.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      m * (q * r) ≤ (2 * m + 1) * (Nat.nth Nat.Prime n) ^ 2

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      m * (q * r) ≤ (2 * m + 1) * (Nat.nth Nat.Prime n) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1_H2_R1
