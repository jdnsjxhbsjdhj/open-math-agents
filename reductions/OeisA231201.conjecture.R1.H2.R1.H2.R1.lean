import OMAReductions.R_OeisA231201_conjecture_R1_H2_R1

/-!
Split tail 29 ≤ m at m = 329.
-/

namespace OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 29 ≤ m → m ≤ 329 → ∃ k j : ℕ, ∃ e : Fin 2,
      m = k + 3 * j + (e : ℕ) ∧
      (4 ^ (k + 1) + (6 * j + 1 + 2 * (e : ℕ))).Prime

def H2 : Prop :=
  ∀ m : ℕ, 329 < m → ∃ k j : ℕ, ∃ e : Fin 2,
      m = k + 3 * j + (e : ℕ) ∧
      (4 ^ (k + 1) + (6 * j + 1 + 2 * (e : ℕ))).Prime

theorem main : H1 → H2 → OMA.R_OeisA231201_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 329
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1
