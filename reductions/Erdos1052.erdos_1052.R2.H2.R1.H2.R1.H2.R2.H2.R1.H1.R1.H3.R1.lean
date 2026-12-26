import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

/-!
Split H3 interval 23 ≤ e at e = 323.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ e : ℕ, 23 ≤ e → e ≤ 323 → Odd e →
    1 + 3 ∣ 1 + 3 ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (∀ d ∈ ({9, 15, 17, 21, 33, 39, 57, 95, 133, 143, 209, 247} : Finset ℕ), ¬ d ∣ e) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      ∑ p ∈ S, (1 + p).factorization 2 = a - 1 →
      (1 + 2 ^ a).factorization 3 + ∑ p ∈ S, (1 + p).factorization 3 = e →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∈ S) →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c ^ 2 ∣ 1 + p) →
      (∀ p ∈ S, ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∣ 1 + q → p = q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → (r ∣ 1 + 2 ^ a ∨ r ∣ 1 + 3 ^ e) → ∀ p ∈ S, ¬ r ∣ 1 + p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + 3 ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + 3 ^ e)).card ≤ K

def H2 : Prop :=
  ∀ e : ℕ, 323 < e → Odd e →
    1 + 3 ∣ 1 + 3 ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (∀ d ∈ ({9, 15, 17, 21, 33, 39, 57, 95, 133, 143, 209, 247} : Finset ℕ), ¬ d ∣ e) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      ∑ p ∈ S, (1 + p).factorization 2 = a - 1 →
      (1 + 2 ^ a).factorization 3 + ∑ p ∈ S, (1 + p).factorization 3 = e →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∈ S) →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c ^ 2 ∣ 1 + p) →
      (∀ p ∈ S, ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∣ 1 + q → p = q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → (r ∣ 1 + 2 ^ a ∨ r ∣ 1 + 3 ^ e) → ∀ p ∈ S, ¬ r ∣ 1 + p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + 3 ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + 3 ^ e)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 323
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1
