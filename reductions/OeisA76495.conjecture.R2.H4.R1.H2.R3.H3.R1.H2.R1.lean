import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1

/-!
Split H2 at s = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(9+1)-1 ∣ 26*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^9*s^2) → jacobiSym (-(10*(26:ℤ))) d ≠ -1)) → 1023*sigma 1 (s^2) ≠ 13312*s^2+5

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(9+1)-1 ∣ 26*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^9*s^2) → jacobiSym (-(10*(26:ℤ))) d ≠ -1)) → 1023*sigma 1 (s^2) ≠ 13312*s^2+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H2_R1
