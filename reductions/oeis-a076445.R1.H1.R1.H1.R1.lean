import OMAReductions.R_oeis_a076445_R1_H1_R1

/-!
Split H1 at t = 300.
-/

namespace OMA.R_oeis_a076445_R1_H1_R1_H1_R1

open OMA.S_oeis_a076445

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → Powerful (36 * t * (t + 1) + 7) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      ((p ∣ 3 * t + 1 ∧ ¬ p ^ 2 ∣ 3 * t + 1) ∨
       (p ∣ 3 * t + 2 ∧ ¬ p ^ 2 ∣ 3 * t + 2))

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → Powerful (36 * t * (t + 1) + 7) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      ((p ∣ 3 * t + 1 ∧ ¬ p ^ 2 ∣ 3 * t + 1) ∨
       (p ∣ 3 * t + 2 ∧ ¬ p ^ 2 ∣ 3 * t + 2))

theorem main : H1 → H2 → OMA.R_oeis_a076445_R1_H1_R1.H1 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_oeis_a076445_R1_H1_R1_H1_R1
