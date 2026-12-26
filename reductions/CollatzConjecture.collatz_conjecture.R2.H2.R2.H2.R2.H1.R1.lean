import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2

/-!
Split H1 interval 1000 ≤ n at n = 2000.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n ≤ 2000 → n % 256 = 27 → n % 3 ≠ 2 →
    ∃ k : ℕ, 0 < k ∧
      ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → n % 256 = 27 → n % 3 ≠ 2 →
    ∃ k : ℕ, 0 < k ∧
      ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1
