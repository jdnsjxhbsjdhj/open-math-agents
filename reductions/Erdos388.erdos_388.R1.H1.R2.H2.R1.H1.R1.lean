import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1_H1_R1

open Finset Polynomial
open Polynomial Finset
open Polynomial Finset
open Finset Polynomial
open LeftToSolve.Erdos388

def H1 : Prop :=
  ∀ k l : ℕ, k ≤ 300 → 3 < l → l < k → ¬ l ∣ k →
    {p : ℕ × ℕ | p.1 + k ≤ p.2 ∧
      ∏ i ∈ Icc 1 k, (p.1 + i) = ∏ j ∈ Icc 1 l, (p.2 + j)}.Infinite →
    l ∣ 2 * k

def H2 : Prop :=
  ∀ k l : ℕ, 300 < k → 3 < l → l < k → ¬ l ∣ k →
    {p : ℕ × ℕ | p.1 + k ≤ p.2 ∧
      ∏ i ∈ Icc 1 k, (p.1 + i) = ∏ j ∈ Icc 1 l, (p.2 + j)}.Infinite →
    l ∣ 2 * k

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 k l
  by_cases hle : k ≤ 300
  · exact h1 k l hle
  · exact h2 k l (by omega)

end OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1_H1_R1
