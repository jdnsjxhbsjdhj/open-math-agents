import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1

/-!
Split tail 67 ≤ m at m = 367.
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 67 ≤ m → m ≤ 367 → Squarefree m → m % 4 = 3 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(((2 * m : ℕ) : ℚ) ^ 2), 0⟩
    (∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) →
    ∃ P : E.Point, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 367 < m → Squarefree m → m % 4 = 3 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(((2 * m : ℕ) : ℚ) ^ 2), 0⟩
    (∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) →
    ∃ P : E.Point, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 367
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1_H2_R1
