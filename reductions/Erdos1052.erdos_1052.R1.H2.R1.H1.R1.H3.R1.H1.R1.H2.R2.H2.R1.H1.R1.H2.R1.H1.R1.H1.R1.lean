import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    n.factorization 29 = 2 ∧ 6 ≤ (n.primeFactors.filter (fun p => 29≤p ∧ p≤5000 ∧ n.factorization p=2)).card ∧
      (61^2 ∣ n → 4 ∣ padicValNat 2 n → 32 ≤ padicValNat 2 n)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    n.factorization 29 = 2 ∧ 6 ≤ (n.primeFactors.filter (fun p => 29≤p ∧ p≤5000 ∧ n.factorization p=2)).card ∧
      (61^2 ∣ n → 4 ∣ padicValNat 2 n → 32 ≤ padicValNat 2 n)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
