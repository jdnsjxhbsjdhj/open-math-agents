import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ B

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p ≠ 2 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
