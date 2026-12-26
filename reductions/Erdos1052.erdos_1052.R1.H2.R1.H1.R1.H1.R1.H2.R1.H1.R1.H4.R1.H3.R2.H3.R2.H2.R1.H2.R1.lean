import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2_H2_R1

/-!
Split tail 44 ≤ t at t = 344.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, 44 ≤ t → t ≤ 344 → ∃ U : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    Odd u → padicValNat 2 n = 2 ^ t * u →
    (∀ p ∈ (2 ^ (2 ^ t * u) + 1).primeFactors, ∀ q ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ q ∣ p + 1) →
    (∀ d v : ℕ, u = d * v → (2 ^ (2 ^ t * d) + 1).Coprime v) → u ≤ U

def H2 : Prop :=
  ∀ t : ℕ, 344 < t → ∃ U : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    Odd u → padicValNat 2 n = 2 ^ t * u →
    (∀ p ∈ (2 ^ (2 ^ t * u) + 1).primeFactors, ∀ q ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ q ∣ p + 1) →
    (∀ d v : ℕ, u = d * v → (2 ^ (2 ^ t * d) + 1).Coprime v) → u ≤ U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 344
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2_H2_R1_H2_R1
