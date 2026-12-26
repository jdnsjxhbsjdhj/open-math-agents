import OMAReductions.R_oeis_a237049_R1

/-!
Split tail 2 ≤ k at k = 302.
-/

namespace OMA.R_oeis_a237049_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → ∃ B : ℕ, 0 < B ∧ ∀ x : Fin k → ℕ, Function.Injective x →
    (∀ i, 0 < x i ∧ (x i).Coprime B) → ∀ c : ℕ, (∀ i, ∑ d ∈ (x i).divisors, d = c) →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n →
      (¬∃ m : ℕ, 0 < m ∧ (∀ i, (x i).Coprime m) ∧ (∑ i, x i) * m = n) →
      ∃ y : Fin k → ℕ, Function.Injective y ∧
        (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧ ∃ t : ℕ, ∏ i, (∑ d ∈ (y i).divisors, d) = t ^ k

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∃ B : ℕ, 0 < B ∧ ∀ x : Fin k → ℕ, Function.Injective x →
    (∀ i, 0 < x i ∧ (x i).Coprime B) → ∀ c : ℕ, (∀ i, ∑ d ∈ (x i).divisors, d = c) →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n →
      (¬∃ m : ℕ, 0 < m ∧ (∀ i, (x i).Coprime m) ∧ (∑ i, x i) * m = n) →
      ∃ y : Fin k → ℕ, Function.Injective y ∧
        (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧ ∃ t : ℕ, ∏ i, (∑ d ∈ (y i).divisors, d) = t ^ k

theorem main : H1 → H2 → OMA.R_oeis_a237049_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a237049_R1_H2_R1
