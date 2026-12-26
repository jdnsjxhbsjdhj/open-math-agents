import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Split H3 interval 8 ≤ e at e = 308.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ e : ℕ, 8 ≤ e → e ≤ 308 → Even e →
    (1 + 3 ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → Odd a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (S.filter (fun p => p % 3 = 2)).card ≤ e →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

def H2 : Prop :=
  ∀ e : ℕ, 308 < e → Even e →
    (1 + 3 ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → Odd a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (S.filter (fun p => p % 3 = 2)).card ≤ e →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 308
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
