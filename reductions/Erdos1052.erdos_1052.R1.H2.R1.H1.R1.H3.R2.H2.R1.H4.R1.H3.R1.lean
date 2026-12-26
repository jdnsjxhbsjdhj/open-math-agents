import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1_H4_R1

/-!
Split H3 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ K p : ℕ, K ≤ 300 → p.Prime → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ q ∈ S, p ≤ q) →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S ∧ p ∣ 1 + q)).card ≤ B

def H2 : Prop :=
  ∀ K p : ℕ, 300 < K → p.Prime → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ q ∈ S, p ≤ q) →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S ∧ p ∣ 1 + q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1_H4_R1.H3 := by
  intro h1 h2 K p
  by_cases hle : K ≤ 300
  · exact h1 K p hle
  · exact h2 K p (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1_H4_R1_H3_R1
