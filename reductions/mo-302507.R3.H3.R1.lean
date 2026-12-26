import OMAReductions.R_mo_302507_R3

/-!
Split H3 interval 131071 < a at a = 132071.
-/

namespace OMA.R_mo_302507_R3_H3_R1

def H1 : Prop :=
  ∀ a : ℕ, 131071 < a → a ≤ 132071 → Squarefree a → a % 8 = 7 →
    (∀ x w : ℕ, a ≠ x ^ 2 + 1 + (x ^ 2 + 420) ^ 2 + w ^ 2) →
    (∀ c : ℕ,
      (c = 3 ∨ c = 9 ∨ c = 11 ∨ c = 18 ∨ c = 22 ∨ c = 46 ∨ c = 49 ∨ c = 51 ∨
       c = 66 ∨ c = 69 ∨ c = 81 ∨ c = 98 ∨ c = 99 ∨ c = 105 ∨ c = 114 ∨ c = 118 ∨
       c = 126 ∨ c = 131 ∨ c = 134 ∨ c = 141 ∨ c = 161 ∨ c = 182 ∨ c = 189 ∨ c = 198 ∨
       c = 201 ∨ c = 211 ∨ c = 222 ∨ c = 226 ∨ c = 230 ∨ c = 235 ∨ c = 246 ∨ c = 249) →
      ∀ t w : ℕ, a ≠ c * t ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, a = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

def H2 : Prop :=
  ∀ a : ℕ, 132071 < a → Squarefree a → a % 8 = 7 →
    (∀ x w : ℕ, a ≠ x ^ 2 + 1 + (x ^ 2 + 420) ^ 2 + w ^ 2) →
    (∀ c : ℕ,
      (c = 3 ∨ c = 9 ∨ c = 11 ∨ c = 18 ∨ c = 22 ∨ c = 46 ∨ c = 49 ∨ c = 51 ∨
       c = 66 ∨ c = 69 ∨ c = 81 ∨ c = 98 ∨ c = 99 ∨ c = 105 ∨ c = 114 ∨ c = 118 ∨
       c = 126 ∨ c = 131 ∨ c = 134 ∨ c = 141 ∨ c = 161 ∨ c = 182 ∨ c = 189 ∨ c = 198 ∨
       c = 201 ∨ c = 211 ∨ c = 222 ∨ c = 226 ∨ c = 230 ∨ c = 235 ∨ c = 246 ∨ c = 249) →
      ∀ t w : ℕ, a ≠ c * t ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, a = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

theorem main : H1 → H2 → OMA.R_mo_302507_R3.H3 := by
  intro h1 h2 a hlo
  by_cases hle : a ≤ 132071
  · exact h1 a hlo hle
  · exact h2 a (by omega)

end OMA.R_mo_302507_R3_H3_R1
