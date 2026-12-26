import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2

/-!
Split tail 3 ≤ e at e = 303.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e → e ≤ 303 → Odd e → (∀ d, d ∣ e → d % 6 = 1) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ t ∈ S, ∃ i : ℕ, 2 ≤ i ∧ 1 + p = 2 ^ i * t)).card ≤ K

def H2 : Prop :=
  ∀ e : ℕ, 303 < e → Odd e → (∀ d, d ∣ e → d % 6 = 1) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ t ∈ S, ∃ i : ℕ, 2 ≤ i ∧ 1 + p = 2 ^ i * t)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2.H2 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 303
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2_H2_R1
