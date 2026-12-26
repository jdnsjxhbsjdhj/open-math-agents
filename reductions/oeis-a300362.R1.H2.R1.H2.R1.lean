import OMAReductions.R_oeis_a300362_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a300362_R1_H2_R1_H2_R1

open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n ∉ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) →
    n ∉ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) →
    (Squarefree n ∨ ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ n = p*p*m ∧
      (m ∈ ({7, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
       m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) ∧
      (m = 7 → p % 4 = 3)) → 1 < a n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ∉ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) →
    n ∉ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) →
    (Squarefree n ∨ ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ n = p*p*m ∧
      (m ∈ ({7, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
       m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) ∧
      (m = 7 → p % 4 = 3)) → 1 < a n

theorem main : H1 → H2 → OMA.R_oeis_a300362_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a300362_R1_H2_R1_H2_R1
