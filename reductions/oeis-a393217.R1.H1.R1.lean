import OMAReductions.R_oeis_a393217_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a393217_R1_H1_R1

open Finset Set OMA.S_oeis_a393217

def H1 : Prop :=
  ∀ m k : ℕ, m ≤ 300 → 1 < m → 1 < k → m ≠ 10 → k ≠ 10 →
    Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset →
    m ^ k ≤ 5 ^ 23

def H2 : Prop :=
  ∀ m k : ℕ, 300 < m → 1 < m → 1 < k → m ≠ 10 → k ≠ 10 →
    Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset →
    m ^ k ≤ 5 ^ 23

theorem main : H1 → H2 → OMA.R_oeis_a393217_R1.H1 := by
  intro h1 h2 m k
  by_cases hle : m ≤ 300
  · exact h1 m k hle
  · exact h2 m k (by omega)

end OMA.R_oeis_a393217_R1_H1_R1
