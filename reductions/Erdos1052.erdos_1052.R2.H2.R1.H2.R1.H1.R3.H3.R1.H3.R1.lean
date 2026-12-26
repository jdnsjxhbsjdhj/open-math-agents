import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1

/-!
Split H3 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1_H3_R1

def H1 : Prop :=
  ∀ q e : ℕ, q ≤ 300 → q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    q % 12 = 5 → ¬ (∃ T : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q^e → r ∈ T) ∧
      (∀ p ∈ T, p % 3 ≠ 2) ∧
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1+p → r = q ∨ r ∈ T) →
    {a : ℕ | Even a ∧ q ∣ 1 + 2^a ∧ 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) ∧
        (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) ∧
        ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = q ∨ r ∈ S}.Finite

def H2 : Prop :=
  ∀ q e : ℕ, 300 < q → q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    q % 12 = 5 → ¬ (∃ T : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q^e → r ∈ T) ∧
      (∀ p ∈ T, p % 3 ≠ 2) ∧
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1+p → r = q ∨ r ∈ T) →
    {a : ℕ | Even a ∧ q ∣ 1 + 2^a ∧ 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) ∧
        (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) ∧
        ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = q ∨ r ∈ S}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1.H3 := by
  intro h1 h2 q e
  by_cases hle : q ≤ 300
  · exact h1 q e hle
  · exact h2 q e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1_H3_R1
