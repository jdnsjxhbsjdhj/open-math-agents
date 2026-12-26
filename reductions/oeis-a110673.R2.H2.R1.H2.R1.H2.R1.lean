import OMAReductions.R_oeis_a110673_R2_H2_R1_H2_R1

/-!
Split tail 55 < m at m = 355.
-/

namespace OMA.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 55 < m → m ≤ 355 → (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

def H2 : Prop :=
  ∀ m : ℕ, 355 < m → (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

theorem main : H1 → H2 → OMA.R_oeis_a110673_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 355
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1
