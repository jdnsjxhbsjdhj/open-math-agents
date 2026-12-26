import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2

/-!
Split tail 100 ≤ r at r = 400.
-/

namespace OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 100 ≤ r → r ≤ 400 → (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t) →
    (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r + 1 ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t)

/-- The Thue-Morse sequence exists: parity of the binary digit sum. -/

def H2 : Prop :=
  ∀ r : ℕ, 400 < r → (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t) →
    (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r + 1 ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t)

/-- The Thue-Morse sequence exists: parity of the binary digit sum. -/

theorem main : H1 → H2 → OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 400
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2_H2_R1
