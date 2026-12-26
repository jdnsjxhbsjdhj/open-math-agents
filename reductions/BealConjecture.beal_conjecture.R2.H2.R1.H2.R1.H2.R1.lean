import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1

/-!
Split H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ u v : ℕ, u ≤ 300 → ∀ t : ℤ, 0 < u → 1 < v → u.Coprime v → ¬ 3 ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) →
    4 * (v : ℤ) ^ 23 ≠ 3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2

def H2 : Prop :=
  ∀ u v : ℕ, 300 < u → ∀ t : ℤ, 0 < u → 1 < v → u.Coprime v → ¬ 3 ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) →
    4 * (v : ℤ) ^ 23 ≠ 3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 u v
  by_cases hle : u ≤ 300
  · exact h1 u v hle
  · exact h2 u v (by omega)

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1
