import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-!
Split H1 at b = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_child two_mul_le path_bound one_add_le_B B_step)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ b r : ℕ, b ≤ 300 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬7933 ∣ n → 16381 ∣ n → ¬19423 ∣ n →
    (126943 ∣ n → 126943^2 ∣ n) → (131071 ∣ n → 131071^2 ∣ n) →
    31653/31652 < ∏ z ∈ S, (1+5/(z:ℚ)) → S.card ≤ 298 →
    (∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=16381) →
    2 ≤ S.card → b ∈ S → r ∈ S → b < 47162223 → b < r →
    (∀ z ∈ S, b ≤ z) → (∀ z ∈ S, z ≠ b → r ≤ z) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ b r : ℕ, 300 < b → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬7933 ∣ n → 16381 ∣ n → ¬19423 ∣ n →
    (126943 ∣ n → 126943^2 ∣ n) → (131071 ∣ n → 131071^2 ∣ n) →
    31653/31652 < ∏ z ∈ S, (1+5/(z:ℚ)) → S.card ≤ 298 →
    (∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=16381) →
    2 ≤ S.card → b ∈ S → r ∈ S → b < 47162223 → b < r →
    (∀ z ∈ S, b ≤ z) → (∀ z ∈ S, z ≠ b → r ≤ z) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.H1 := by
  intro h1 h2 b r
  by_cases hle : b ≤ 300
  · exact h1 b r hle
  · exact h2 b r (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1
