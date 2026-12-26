import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → 14155777 ∈ S → Odd (padicValNat 2 n) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ d ∈ ({7, 13, 19, 73, 97, 157, 181, 193, 211, 241, 271, 283,
        331, 337, 367, 373, 397, 421, 433, 499, 541, 571, 577, 607,
        661, 709, 727, 751, 769, 787, 823, 853, 877, 883, 937, 967,
        991, 997, 1009, 1021, 1039, 1093, 1153, 1171, 1201, 1237, 1249, 1279,
        1291, 1327, 1399} : Finset ℕ), ¬ d ∣ padicValNat 2 n)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → 14155777 ∈ S → Odd (padicValNat 2 n) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ d ∈ ({7, 13, 19, 73, 97, 157, 181, 193, 211, 241, 271, 283,
        331, 337, 367, 373, 397, 421, 433, 499, 541, 571, 577, 607,
        661, 709, 727, 751, 769, 787, 823, 853, 877, 883, 937, 967,
        991, 997, 1009, 1021, 1039, 1093, 1153, 1171, 1201, 1237, 1249, 1279,
        1291, 1327, 1399} : Finset ℕ), ¬ d ∣ padicValNat 2 n)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1
