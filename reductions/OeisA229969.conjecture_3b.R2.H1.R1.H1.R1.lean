import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1

/-!
Split H1 interval 3 < n at n = 303.
-/

namespace OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 303 → 3 ∣ n →
    ∃ x y z : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x+y+z = n ∧
      (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → 3 ∣ n →
    ∃ x y z : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x+y+z = n ∧
      (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3b_R2_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1
