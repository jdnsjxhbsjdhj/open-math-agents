import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1

open Function CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 4608 ∈ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ) →
    (∃ B : ℕ, ∀ t : ℕ, (collatzStep^[t]) n ≤ B) ∨
    (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[i]) n = (collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4608 ∈ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ) →
    (∃ B : ℕ, ∀ t : ℕ, (collatzStep^[t]) n ≤ B) ∨
    (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[i]) n = (collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1
