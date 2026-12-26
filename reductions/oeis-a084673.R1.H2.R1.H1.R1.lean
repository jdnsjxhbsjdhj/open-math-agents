import OMAReductions.R_oeis_a084673_R1_H2_R1

/-!
Split H1 interval 32 < n at n = 332.
-/

namespace OMA.R_oeis_a084673_R1_H2_R1_H1_R1

open OMA.S_oeis_a084673

def H1 : Prop :=
  ∀ n : ℕ, 32 < n → n ≤ 332 → (∃ prime digit : ℕ, prime.Prime ∧ digit < 10 ∧ (Nat.digits 10 prime).count digit = n ∧ 10^(n+1) ≤ prime) →
    ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n

def H2 : Prop :=
  ∀ n : ℕ, 332 < n → (∃ prime digit : ℕ, prime.Prime ∧ digit < 10 ∧ (Nat.digits 10 prime).count digit = n ∧ 10^(n+1) ≤ prime) →
    ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n

theorem main : H1 → H2 → OMA.R_oeis_a084673_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 332
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a084673_R1_H2_R1_H1_R1
