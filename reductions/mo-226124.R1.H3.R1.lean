import OMAReductions.R_mo_226124_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_mo_226124_R1_H3_R1

open OMA.S_mo_226124

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → IsLeast {t : ℕ | ∀ m : ℕ, t < m →
    Wins (chomp (chomp Set.univ (2, 2, t)) (0, 0, m))} k →
    ∀ n : ℕ, k < n → ∀ j : Fin 3, 1 ≤ j →
      Wins (chomp (chomp Set.univ (2, 2, k)) (1, j, n))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → IsLeast {t : ℕ | ∀ m : ℕ, t < m →
    Wins (chomp (chomp Set.univ (2, 2, t)) (0, 0, m))} k →
    ∀ n : ℕ, k < n → ∀ j : Fin 3, 1 ≤ j →
      Wins (chomp (chomp Set.univ (2, 2, k)) (1, j, n))

theorem main : H1 → H2 → OMA.R_mo_226124_R1.H3 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_mo_226124_R1_H3_R1
