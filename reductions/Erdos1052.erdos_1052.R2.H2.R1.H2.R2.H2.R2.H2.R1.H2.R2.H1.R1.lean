import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1_H2_R2

/-!
Split H1 interval 2 ≤ e at e = 302.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1_H2_R2_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1.Sparse

def H1 : Prop :=
  ∀ e : ℕ, 2 ≤ e → e ≤ 302 → Odd e → ∃ K : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ), (∀ d : ℕ, d ∣ e → d % 6 = 1) →
    5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
    (∀ q : ℕ, q ∈ S ↔ ∀ U : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 →
        (r ∣ (2^a+1)*(5^e+1) ∨ ∃ t ∈ U, r ∣ t+1) → r ∈ U) → q ∈ U) →
    4 ≤ S.card → 3 ∈ S → (∀ q ∈ S, q % 3 ≠ 2) →
    (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) = (2^(a+1)*5^e)*(∏ q ∈ S, q) →
    ∀ p k j : ℕ, p ∈ S → 5^e+1 < p → p % 12 = 7 →
      (∃! r : ℕ, r ∈ S ∧ 2*p ≤ r+1 ∧ p ∣ r+1) →
      (∃ r ∈ S, r ∣ 2^a+1 ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y ∣ x+1) r p) →
      0 < j → j < e → Odd (k+j) → 1+p = 2^k*5^j → k ≤ K

def H2 : Prop :=
  ∀ e : ℕ, 302 < e → Odd e → ∃ K : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ), (∀ d : ℕ, d ∣ e → d % 6 = 1) →
    5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
    (∀ q : ℕ, q ∈ S ↔ ∀ U : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 →
        (r ∣ (2^a+1)*(5^e+1) ∨ ∃ t ∈ U, r ∣ t+1) → r ∈ U) → q ∈ U) →
    4 ≤ S.card → 3 ∈ S → (∀ q ∈ S, q % 3 ≠ 2) →
    (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) = (2^(a+1)*5^e)*(∏ q ∈ S, q) →
    ∀ p k j : ℕ, p ∈ S → 5^e+1 < p → p % 12 = 7 →
      (∃! r : ℕ, r ∈ S ∧ 2*p ≤ r+1 ∧ p ∣ r+1) →
      (∃ r ∈ S, r ∣ 2^a+1 ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y ∣ x+1) r p) →
      0 < j → j < e → Odd (k+j) → 1+p = 2^k*5^j → k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 302
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1_H2_R2_H1_R1
