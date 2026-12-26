import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1

/-!
Split H1 at z = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ z a : ℕ, z ≤ 300 → ∀ S : Finset ℕ, z ∈ S → z.Prime → (2*z-1).Prime →
    25000 ≤ z → z < 63473 → z%3 = 1 → 16 ∣ a → a%64 ≠ 32 →
    (∏ t ∈ S, (1+5/(t : ℚ))) ≤ 5001/5000 →
    (∀ r ∈ ({193,449,769,3329,7937,11777,14081} : Finset ℕ), ¬ r ∣ 2^a+1) →
    (∀ r : ℕ, r.Prime → 19423 < r → r < 126943 → r ≠ 2*z-1 → r ∣ 2^a+1 → r ∈ S) →
    2*z-1 ∣ 2^a+1 →
      (z = 39937 ∧ a%39936 = 19968 ∧ ¬ 5 ∣ a) ∨
      (z = 45697 ∧ a%15232 = 7616 ∧
        ∀ k ∈ ({3,13,23,31,55,157,181} : Finset ℕ), ¬ k ∣ a)

def H2 : Prop :=
  ∀ z a : ℕ, 300 < z → ∀ S : Finset ℕ, z ∈ S → z.Prime → (2*z-1).Prime →
    25000 ≤ z → z < 63473 → z%3 = 1 → 16 ∣ a → a%64 ≠ 32 →
    (∏ t ∈ S, (1+5/(t : ℚ))) ≤ 5001/5000 →
    (∀ r ∈ ({193,449,769,3329,7937,11777,14081} : Finset ℕ), ¬ r ∣ 2^a+1) →
    (∀ r : ℕ, r.Prime → 19423 < r → r < 126943 → r ≠ 2*z-1 → r ∣ 2^a+1 → r ∈ S) →
    2*z-1 ∣ 2^a+1 →
      (z = 39937 ∧ a%39936 = 19968 ∧ ¬ 5 ∣ a) ∨
      (z = 45697 ∧ a%15232 = 7616 ∧
        ∀ k ∈ ({3,13,23,31,55,157,181} : Finset ℕ), ¬ k ∣ a)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 z a
  by_cases hle : z ≤ 300
  · exact h1 z a hle
  · exact h2 z a (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1
