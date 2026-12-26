import OMAReductions.R_CollatzConjecture_collatz_conjecture_R18

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R18_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → (n % 32 = 27 ∨ n % 32 = 31) →
    ∃ k : ℕ, collatzStep^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → (n % 32 = 27 ∨ n % 32 = 31) →
    ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R18.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R18_H2_R1
