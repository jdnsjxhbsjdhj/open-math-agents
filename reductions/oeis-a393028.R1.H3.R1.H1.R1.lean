import OMAReductions.R_oeis_a393028_R1_H3_R1

/-!
Split H1 interval 1000000 ≤ r at r = 96000000.
-/

namespace OMA.R_oeis_a393028_R1_H3_R1_H1_R1

open OMA.S_oeis_a393028

def H1 : Prop :=
  ∀ r : ℕ, 1000000 ≤ r → r ≤ 96000000 → r ≤ 191000000 →
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r

def H2 : Prop :=
  ∀ r : ℕ, 96000000 < r → r ≤ 191000000 →
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r

theorem main : H1 → H2 → OMA.R_oeis_a393028_R1_H3_R1.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 96000000
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_oeis_a393028_R1_H3_R1_H1_R1
