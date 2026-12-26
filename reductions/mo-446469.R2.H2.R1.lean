import OMAReductions.R_mo_446469_R2

/-!
Split tail 599 < n at n = 899.
-/

namespace OMA.R_mo_446469_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 599 < n → n ≤ 899 → Odd n →
    (¬ ∃ p m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧
      (n = p * m ^ 2 ∨ n = p * m ^ 2 + 2)) →
    ∃ x y z t : ℕ, n = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4

def H2 : Prop :=
  ∀ n : ℕ, 899 < n → Odd n →
    (¬ ∃ p m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧
      (n = p * m ^ 2 ∨ n = p * m ^ 2 + 2)) →
    ∃ x y z t : ℕ, n = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4

theorem main : H1 → H2 → OMA.R_mo_446469_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 899
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_446469_R2_H2_R1
