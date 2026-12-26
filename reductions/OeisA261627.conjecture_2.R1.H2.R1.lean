import OMAReductions.R_OeisA261627_conjecture_2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA261627_conjecture_2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → OeisA261627.a n = 1 →
    n ∈ ({5, 7, 10, 11, 12, 19, 22, 30, 34, 44, 46, 72, 142} : Finset ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → OeisA261627.a n = 1 →
    n ∈ ({5, 7, 10, 11, 12, 19, 22, 30, 34, 44, 46, 72, 142} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_OeisA261627_conjecture_2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA261627_conjecture_2_R1_H2_R1
