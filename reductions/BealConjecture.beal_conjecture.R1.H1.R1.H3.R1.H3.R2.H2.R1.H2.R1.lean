import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → ∀ X Y Z : ℤ, p.Prime → 113 ≤ p →
    X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    X.natAbs.Coprime Y.natAbs → X.natAbs.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    X ^ 5 + Y ^ 3 = Z ^ p →
    (5 : ℤ) ∣ X → (3125 : ℤ) ∣ X ^ 5 → ¬ (5 : ℤ) ∣ Y → ¬ (5 : ℤ) ∣ Z →
    ¬ (3 : ℤ) ∣ Y → ¬ (3 : ℤ) ∣ Z → Z % 2 = 1 →
    (29 : ℤ) ∣ X * Y → ((11 : ℤ) ∣ Y ∨ (19 : ℤ) ∣ X) →
    (Y ^ 4 % 25 = 11 ∨ Y ^ 4 % 25 = 21) →
    (6 : ℤ) ∣ X → Z ≠ 1 → Z ≠ -1 → (30 : ℤ) ∣ X → Y % 2 = 1 → False

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → ∀ X Y Z : ℤ, p.Prime → 113 ≤ p →
    X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    X.natAbs.Coprime Y.natAbs → X.natAbs.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    X ^ 5 + Y ^ 3 = Z ^ p →
    (5 : ℤ) ∣ X → (3125 : ℤ) ∣ X ^ 5 → ¬ (5 : ℤ) ∣ Y → ¬ (5 : ℤ) ∣ Z →
    ¬ (3 : ℤ) ∣ Y → ¬ (3 : ℤ) ∣ Z → Z % 2 = 1 →
    (29 : ℤ) ∣ X * Y → ((11 : ℤ) ∣ Y ∨ (19 : ℤ) ∣ X) →
    (Y ^ 4 % 25 = 11 ∨ Y ^ 4 % 25 = 21) →
    (6 : ℤ) ∣ X → Z ≠ 1 → Z ≠ -1 → (30 : ℤ) ∣ X → Y % 2 = 1 → False

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1_H2_R1
