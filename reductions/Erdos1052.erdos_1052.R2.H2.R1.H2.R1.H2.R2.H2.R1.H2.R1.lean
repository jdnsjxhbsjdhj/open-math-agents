import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ q e : ℕ, q ≤ 300 → q.Prime → q % 3 = 1 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + q ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)).card ≤ K

def H2 : Prop :=
  ∀ q e : ℕ, 300 < q → q.Prime → q % 3 = 1 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + q ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 q e
  by_cases hle : q ≤ 300
  · exact h1 q e hle
  · exact h2 q e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
