import OMAReductions.R_Erdos396_erdos_396_R28_H2_R1

/-!
Split H3 interval 0 < m at m = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R28_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ∃ n : ℕ, 2 * m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ m → p ^ m ∣ n + 1) ∧
    ∀ i p : ℕ, i < m → p.Prime → m < p → p ∣ n - i →
      (n - i).factorization p ≤
        #{j ∈ Ico 1 (Nat.log p (n + n) + 1) |
          p ^ j ≤ n % p ^ j + n % p ^ j}

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ n : ℕ, 2 * m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ m → p ^ m ∣ n + 1) ∧
    ∀ i p : ℕ, i < m → p.Prime → m < p → p ∣ n - i →
      (n - i).factorization p ≤
        #{j ∈ Ico 1 (Nat.log p (n + n) + 1) |
          p ^ j ≤ n % p ^ j + n % p ^ j}

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R28_H2_R1.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos396_erdos_396_R28_H2_R1_H3_R1
