import OMAReductions.R_oeis_a252477_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a252477_R2_H2_R1

def H1 : Prop :=
  ∀ m q : ℕ, m ≤ 300 → 2 ≤ m → m * (m + 1) < q → q < (m + 1) ^ 2 → q.Prime →
    (∀ t : ℕ, m ^ 2 < t → t < q → ¬ t.Prime) →
    ∃ p : ℕ, p.Prime ∧ p < m ^ 2 ∧ q ≤ p + 2 * m

def H2 : Prop :=
  ∀ m q : ℕ, 300 < m → 2 ≤ m → m * (m + 1) < q → q < (m + 1) ^ 2 → q.Prime →
    (∀ t : ℕ, m ^ 2 < t → t < q → ¬ t.Prime) →
    ∃ p : ℕ, p.Prime ∧ p < m ^ 2 ∧ q ≤ p + 2 * m

theorem main : H1 → H2 → OMA.R_oeis_a252477_R2.H2 := by
  intro h1 h2 m q
  by_cases hle : m ≤ 300
  · exact h1 m q hle
  · exact h2 m q (by omega)

end OMA.R_oeis_a252477_R2_H2_R1
