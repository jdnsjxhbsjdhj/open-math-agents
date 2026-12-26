import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 24 = 1 → p % 5 = 1 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
    (∃ c d k s : ℕ, 0 < c ∧ 0 < d ∧ k * s = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + s)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 24 = 1 → p % 5 = 1 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
    (∃ c d k s : ℕ, 0 < c ∧ 0 < d ∧ k * s = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + s)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1
