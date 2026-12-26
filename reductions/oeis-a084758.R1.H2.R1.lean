import OMAReductions.R_oeis_a084758_R1

/-!
Split tail 0 < e at e = 300.
-/

namespace OMA.R_oeis_a084758_R1_H2_R1

open OMA.S_oeis_a084758

def H1 : Prop :=
  ∀ e : ℕ, 0 < e → e ≤ 300 → Even e → ∃ N : ℕ, 1 ≤ N ∧
    ∃ s : Finset ℕ, e / 2 ≤ s.card ∧ ∀ n ∈ s, 1 ≤ n ∧
      ((n < N ∧ a (n+1) - a n < e) ∨ (N ≤ n ∧ (a n + e).Prime))

def H2 : Prop :=
  ∀ e : ℕ, 300 < e → Even e → ∃ N : ℕ, 1 ≤ N ∧
    ∃ s : Finset ℕ, e / 2 ≤ s.card ∧ ∀ n ∈ s, 1 ≤ n ∧
      ((n < N ∧ a (n+1) - a n < e) ∨ (N ≤ n ∧ (a n + e).Prime))

theorem main : H1 → H2 → OMA.R_oeis_a084758_R1.H2 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 300
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_oeis_a084758_R1_H2_R1
