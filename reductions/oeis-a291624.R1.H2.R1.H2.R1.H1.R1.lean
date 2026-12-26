import OMAReductions.R_oeis_a291624_R1_H2_R1_H2_R1

/-!
Split H1 interval 656 < n at n = 956.
-/

namespace OMA.R_oeis_a291624_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 656 < n → n ≤ 956 → ¬ 4 ∣ n → Even n →
    (¬ ∃ c ∈ ({2, 5, 6, 10, 13, 14, 17, 21, 22, 25, 26, 33, 34, 37, 38, 41, 42, 49, 50, 53, 54, 58, 62, 65} : Finset ℕ), ∃ w : ℕ, n = c+w^2) →
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4)

def H2 : Prop :=
  ∀ n : ℕ, 956 < n → ¬ 4 ∣ n → Even n →
    (¬ ∃ c ∈ ({2, 5, 6, 10, 13, 14, 17, 21, 22, 25, 26, 33, 34, 37, 38, 41, 42, 49, 50, 53, 54, 58, 62, 65} : Finset ℕ), ∃ w : ℕ, n = c+w^2) →
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧ Nat.Prime (x+2*y+5*z) ∧
      Nat.Prime (x+2*y+5*z-2) ∧ Nat.Prime (x+2*y+5*z+4)

theorem main : H1 → H2 → OMA.R_oeis_a291624_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 956
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a291624_R1_H2_R1_H2_R1_H1_R1
