import OMAReductions.R_mo_302507_R2

/-!
Split H3 interval 16384 < m at m = 17384.
-/

namespace OMA.R_mo_302507_R2_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 16384 < m → m ≤ 17384 → m % 8 = 7 →
    (∀ c : ℕ, (c = 3 ∨ c = 11 ∨ c = 51 ∨ c = 99 ∨ c = 131 ∨ c = 211 ∨ c = 235 ∨ c = 251 ∨ c = 259 ∨ c = 291) →
      ∀ a w : ℕ, m ≠ c * a ^ 2 + w ^ 2) →
    (∀ s w : ℕ, m ≠ 2 + (420 * s ^ 2 + s) ^ 2 + w ^ 2) →
    (∀ s w : ℕ, m ≠ 2 + (420 * s ^ 2 + 41 * s + 1) ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

def H2 : Prop :=
  ∀ m : ℕ, 17384 < m → m % 8 = 7 →
    (∀ c : ℕ, (c = 3 ∨ c = 11 ∨ c = 51 ∨ c = 99 ∨ c = 131 ∨ c = 211 ∨ c = 235 ∨ c = 251 ∨ c = 259 ∨ c = 291) →
      ∀ a w : ℕ, m ≠ c * a ^ 2 + w ^ 2) →
    (∀ s w : ℕ, m ≠ 2 + (420 * s ^ 2 + s) ^ 2 + w ^ 2) →
    (∀ s w : ℕ, m ≠ 2 + (420 * s ^ 2 + 41 * s + 1) ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

theorem main : H1 → H2 → OMA.R_mo_302507_R2.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 17384
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_mo_302507_R2_H3_R1
