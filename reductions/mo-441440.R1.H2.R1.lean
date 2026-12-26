import OMAReductions.R_mo_441440_R1

/-!
Split H2 at M = 300.
-/

namespace OMA.R_mo_441440_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 300 → ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

theorem main : H1 → H2 → OMA.R_mo_441440_R1.H2 := by
  intro h1 h2 M
  by_cases hle : M ≤ 300
  · exact h1 M hle
  · exact h2 M (by omega)

end OMA.R_mo_441440_R1_H2_R1
