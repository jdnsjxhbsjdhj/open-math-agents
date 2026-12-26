import OMAReductions.R_oeis_a273488_R2

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a273488_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → Even n →
    ∀ r : ℕ, r < n →
      ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n →
    ∀ r : ℕ, r < n →
      ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

theorem main : H1 → H2 → OMA.R_oeis_a273488_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a273488_R2_H1_R1
