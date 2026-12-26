import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R1

/-!
Split tail 3 ≤ e at e = 303.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e → e ≤ 303 → (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, ¬ 3 ∣ r + 1 →
        (S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1)).card ≤ M2

def H2 : Prop :=
  ∀ e : ℕ, 303 < e → (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, ¬ 3 ∣ r + 1 →
        (S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1)).card ≤ M2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 303
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1
