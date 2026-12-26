import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H1_R1

/-!
Split H2 at s = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → ∃ K : ℕ, ∀ n P r m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 0 < s → Odd m →
    n.factorization r = 2 ^ s * m → P ∣ r ^ (2 ^ s) + 1 →
    r ≤ K

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → ∃ K : ℕ, ∀ n P r m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 0 < s → Odd m →
    n.factorization r = 2 ^ s * m → P ∣ r ^ (2 ^ s) + 1 →
    r ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H1_R1.H2 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H1_R1_H2_R1
