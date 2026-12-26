import OMAReductions.R_oeis_a253647_R1_H3_R1_H1_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → r < 50 → r % 2 = 1 → r % 4 = 1 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r < 50 → r % 2 = 1 → r % 4 = 1 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

theorem main : H1 → H2 → OMA.R_oeis_a253647_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H1_R1
