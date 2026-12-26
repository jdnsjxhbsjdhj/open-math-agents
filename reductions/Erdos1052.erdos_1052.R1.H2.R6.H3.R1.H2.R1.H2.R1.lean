import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ b q : ℕ, b ≤ 300 → q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∃ k : ℕ, padicValNat 2 n = q ^ (k + 1) * b) →
      ((2 ^ (padicValNat 2 n) + 1).primeFactors.filter
        (fun p => q ^ 2 ∣ p - 1)).card ≤ C

def H2 : Prop :=
  ∀ b q : ℕ, 300 < b → q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∃ k : ℕ, padicValNat 2 n = q ^ (k + 1) * b) →
      ((2 ^ (padicValNat 2 n) + 1).primeFactors.filter
        (fun p => q ^ 2 ∣ p - 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1.H2 := by
  intro h1 h2 b q
  by_cases hle : b ≤ 300
  · exact h1 b q hle
  · exact h2 b q (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1_H2_R1
