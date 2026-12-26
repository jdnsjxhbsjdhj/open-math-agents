import OMAReductions.R_oeis_a281312_R1_H1_R1_H2_R1

/-!
Split tail 1024 ≤ t at t = 2024.
-/

namespace OMA.R_oeis_a281312_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, 1024 ≤ t → t ≤ 2024 → ¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨
      t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) → ¬(t % 48 = 43 ∨
      t % 66 = 6 ∨
      t % 51 = 9 ∨
      t % 96 = 90 ∨
      t % 52 = 43 ∨
      t % 39 = 10 ∨
      t % 100 = 19 ∨
      t % 135 = 63 ∨
      t % 196 = 83) →
    (2^t+3).Prime → ¬(2*(2^t+3)+1).Prime → ¬((2^2^t+1).Prime ∧ (2^(2^t+3)-1).Prime)

def H2 : Prop :=
  ∀ t : ℕ, 2024 < t → ¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨
      t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) → ¬(t % 48 = 43 ∨
      t % 66 = 6 ∨
      t % 51 = 9 ∨
      t % 96 = 90 ∨
      t % 52 = 43 ∨
      t % 39 = 10 ∨
      t % 100 = 19 ∨
      t % 135 = 63 ∨
      t % 196 = 83) →
    (2^t+3).Prime → ¬(2*(2^t+3)+1).Prime → ¬((2^2^t+1).Prime ∧ (2^(2^t+3)-1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a281312_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 2024
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_oeis_a281312_R1_H1_R1_H2_R1_H2_R1
