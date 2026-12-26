import OMAReductions.R_oeis_a066023_R2_H2_R1_H2_R1

/-!
Split tail 50 < n at n = 350.
-/

namespace OMA.R_oeis_a066023_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50 < n → n ≤ 350 → ∀ m : ℕ, n ^ 2 ≤ m → m < n ^ 3 →
      (∀ p e : ℕ, Nat.Prime p → p ^ e ∣ n ^ 7 + 1 →
        p ^ e ≤ n ^ 4 + m ∨
          (p ^ e + m ≤ n ^ 5 ∧ p ^ e ≤ m * n ^ 2 + 1)) →
      ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → ∀ m : ℕ, n ^ 2 ≤ m → m < n ^ 3 →
      (∀ p e : ℕ, Nat.Prime p → p ^ e ∣ n ^ 7 + 1 →
        p ^ e ≤ n ^ 4 + m ∨
          (p ^ e + m ≤ n ^ 5 ∧ p ^ e ≤ m * n ^ 2 + 1)) →
      ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a066023_R2_H2_R1_H2_R1_H2_R1
