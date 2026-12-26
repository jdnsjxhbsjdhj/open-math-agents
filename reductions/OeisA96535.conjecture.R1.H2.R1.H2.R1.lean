import OMAReductions.R_OeisA96535_conjecture_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k N : ℕ, k ≤ 300 → (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

def H2 : Prop :=
  ∀ k N : ℕ, 300 < k → (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

theorem main : H1 → H2 → OMA.R_OeisA96535_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k N
  by_cases hle : k ≤ 300
  · exact h1 k N hle
  · exact h2 k N (by omega)

end OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1
