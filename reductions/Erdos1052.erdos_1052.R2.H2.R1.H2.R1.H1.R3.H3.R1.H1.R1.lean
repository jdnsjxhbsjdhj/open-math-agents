import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1

/-!
Split H1 interval 2 ≤ e at e = 302.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1_H1_R1

def H1 : Prop :=
  ∀ e : ℕ, 2 ≤ e → e ≤ 302 → Even e → 3 ^ e ≠ 9 →
    (1 + 3 ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    {a : ℕ | 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) ∧
        (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) ∧
        ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = 3 ∨ r ∈ S}.Finite

def H2 : Prop :=
  ∀ e : ℕ, 302 < e → Even e → 3 ^ e ≠ 9 →
    (1 + 3 ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    {a : ℕ | 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) ∧
        (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) ∧
        ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = 3 ∨ r ∈ S}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1.H1 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 302
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1_H1_R1
