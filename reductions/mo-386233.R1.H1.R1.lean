import OMAReductions.R_mo_386233_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_mo_386233_R1_H1_R1

open scoped Nat

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ (N : ℕ) (a b : Fin k → ℕ),
    (∀ i, a i * b i = N ∧
      (∀ x ∈ ({a i, b i} : Finset ℕ), x.Prime ∨ (∃ n : ℕ, 5 ≤ n ∧ x = n ! / 2) ∨
        ∃ p m : ℕ, p.Prime ∧ 4 ≤ p ^ m ∧ x = p ^ m * ((p ^ m) ^ 2 - 1) / Nat.gcd 2 (p ^ m - 1))) ∧
    ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ (N : ℕ) (a b : Fin k → ℕ),
    (∀ i, a i * b i = N ∧
      (∀ x ∈ ({a i, b i} : Finset ℕ), x.Prime ∨ (∃ n : ℕ, 5 ≤ n ∧ x = n ! / 2) ∨
        ∃ p m : ℕ, p.Prime ∧ 4 ≤ p ^ m ∧ x = p ^ m * ((p ^ m) ^ 2 - 1) / Nat.gcd 2 (p ^ m - 1))) ∧
    ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j

theorem main : H1 → H2 → OMA.R_mo_386233_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_mo_386233_R1_H1_R1
