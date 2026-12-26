import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1

/-!
Split H1 at j = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ j B : ℕ, j ≤ 300 → {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧
    Nat.Prime ((2 ^ p + 1) / 3) ∧
    ∃ m : ℕ, Odd m ∧ Nat.Coprime ((2 ^ p + 1) / 3) m ∧
      (2 ^ (p - 2) + 1) / 3 ∣ m ∧
      (∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r) ∧
      ((2 ^ (p - 2) + 1) / 3) * (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
        2 ^ (j + p - 4) * m}.Finite

def H2 : Prop :=
  ∀ j B : ℕ, 300 < j → {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧
    Nat.Prime ((2 ^ p + 1) / 3) ∧
    ∃ m : ℕ, Odd m ∧ Nat.Coprime ((2 ^ p + 1) / 3) m ∧
      (2 ^ (p - 2) + 1) / 3 ∣ m ∧
      (∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r) ∧
      ((2 ^ (p - 2) + 1) / 3) * (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
        2 ^ (j + p - 4) * m}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 j B
  by_cases hle : j ≤ 300
  · exact h1 j B hle
  · exact h2 j B (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1
