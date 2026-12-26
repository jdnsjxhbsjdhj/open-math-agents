import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1

/-!
Split H1 interval 6 ≤ b at b = 306.
-/

namespace OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a336744

def H1 : Prop :=
  ∀ b : ℕ, 6 ≤ b → b ≤ 306 → 4 ∣ b → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      ∃ k U V C : ℕ, 0 < k ∧ 0 < U ∧ 0 < V ∧ 0 < C ∧ b = k * C ∧
        Nat.Coprime U V ∧ U ^ 2 + V ^ 2 = C ^ 2 ∧
        (∃ u v : ℕ, (k * U) * (k * C) + k * V = u ^ 2 + v ^ 2) ∧
        ∀ p : ℕ, p.Prime → p % 4 = 3 → Odd (b.factorization p) → p ∣ k ∧ p ∣ V) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

def H2 : Prop :=
  ∀ b : ℕ, 306 < b → 4 ∣ b → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      ∃ k U V C : ℕ, 0 < k ∧ 0 < U ∧ 0 < V ∧ 0 < C ∧ b = k * C ∧
        Nat.Coprime U V ∧ U ^ 2 + V ^ 2 = C ^ 2 ∧
        (∃ u v : ℕ, (k * U) * (k * C) + k * V = u ^ 2 + v ^ 2) ∧
        ∀ p : ℕ, p.Prime → p % 4 = 3 → Odd (b.factorization p) → p ∣ k ∧ p ∣ V) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → OMA.R_oeis_a336744_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 306
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1
