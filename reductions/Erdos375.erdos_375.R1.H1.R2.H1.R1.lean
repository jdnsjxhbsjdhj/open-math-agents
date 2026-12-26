import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → 127 ≤ p → p ≤ 4 * 10^18 → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → 127 ≤ p → p ≤ 4 * 10^18 → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1_H1_R2.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1
