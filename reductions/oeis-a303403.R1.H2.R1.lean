import OMAReductions.R_oeis_a303403_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a303403_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → 100000 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
      Nat.nth Nat.Prime (p - 1) + Nat.nth Nat.Prime (q - 1) = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → 100000 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
      Nat.nth Nat.Prime (p - 1) + Nat.nth Nat.Prime (q - 1) = n

theorem main : H1 → H2 → OMA.R_oeis_a303403_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a303403_R1_H2_R1
