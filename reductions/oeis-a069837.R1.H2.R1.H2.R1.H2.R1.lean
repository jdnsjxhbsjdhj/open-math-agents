import OMAReductions.R_oeis_a069837_R1_H2_R1_H2_R1

/-!
Split tail 128 < n at n = 428.
-/

namespace OMA.R_oeis_a069837_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 128 < n → n ≤ 428 → n ≠ 129 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

def H2 : Prop :=
  ∀ n : ℕ, 428 < n → n ≠ 129 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

theorem main : H1 → H2 → OMA.R_oeis_a069837_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 428
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a069837_R1_H2_R1_H2_R1_H2_R1
