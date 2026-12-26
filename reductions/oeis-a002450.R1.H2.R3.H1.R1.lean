import OMAReductions.R_oeis_a002450_R1_H2_R3

/-!
Split H1 interval 0 < k at k = 300.
-/

namespace OMA.R_oeis_a002450_R1_H2_R3_H1_R1

open OMA.S_oeis_a002450 Function Finset

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∀ a b : ℕ → ℕ, a 0 = 1 → b 0 = 0 →
    (∀ i < k, (a (i+1) = a i ∧ b (i+1) = b i) ∨
      (a (i+1) = 3*a i ∧ b (i+1) = 3*b i + 2^i)) →
    a k < 2^k → (2^k)^6 ≤ (k+1)*(a k)^6 →
    ∀ m : ℕ, 3 ≤ m → (2^k-a k)*m ≠ b k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∀ a b : ℕ → ℕ, a 0 = 1 → b 0 = 0 →
    (∀ i < k, (a (i+1) = a i ∧ b (i+1) = b i) ∨
      (a (i+1) = 3*a i ∧ b (i+1) = 3*b i + 2^i)) →
    a k < 2^k → (2^k)^6 ≤ (k+1)*(a k)^6 →
    ∀ m : ℕ, 3 ≤ m → (2^k-a k)*m ≠ b k

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R3.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a002450_R1_H2_R3_H1_R1
