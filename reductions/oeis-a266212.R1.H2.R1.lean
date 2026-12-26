import OMAReductions.R_oeis_a266212_R1

/-!
Split H2 at m = 0.
-/

namespace OMA.R_oeis_a266212_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℤ, m ≤ 0 → m ≠ 0 → (∀ k : ℕ, 1 < k → ¬ (k : ℤ)^12 ∣ m) →
    ¬ (∃ A B C D u v : ℤ,
      0 < C ∧ ¬ IsSquare C ∧ 0 < u ∧ 0 ≤ v ∧ u^2-C*v^2 = D ∧
      3*A-2*B = C^2 ∧ 3*A^2-B^2 = 2*C*D ∧ m = D^2-A^3) →
    ∀ N : ℕ, ∃ x y z : ℤ,
      0 < x ∧ 0 < y ∧ 0 < z ∧ N < x+y+z ∧ x^4-y^3+z^2=m

def H2 : Prop :=
  ∀ m : ℤ, 0 < m → m ≠ 0 → (∀ k : ℕ, 1 < k → ¬ (k : ℤ)^12 ∣ m) →
    ¬ (∃ A B C D u v : ℤ,
      0 < C ∧ ¬ IsSquare C ∧ 0 < u ∧ 0 ≤ v ∧ u^2-C*v^2 = D ∧
      3*A-2*B = C^2 ∧ 3*A^2-B^2 = 2*C*D ∧ m = D^2-A^3) →
    ∀ N : ℕ, ∃ x y z : ℤ,
      0 < x ∧ 0 < y ∧ 0 < z ∧ N < x+y+z ∧ x^4-y^3+z^2=m

theorem main : H1 → H2 → OMA.R_oeis_a266212_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 0
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a266212_R1_H2_R1
