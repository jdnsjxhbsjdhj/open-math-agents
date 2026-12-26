import OMAReductions.R_oeis_a163511_R2_H1_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_oeis_a163511_R2_H1_R1_H1_R1

open OMA.S_oeis_a163511

def H1 : Prop :=
  ∀ u y : ℕ, u ≤ 300 → 3 ≤ u → Odd u →
    (u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28) →
    (∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (16 * w + 1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → 5 ∣ s - 1) →
    a (u ^ 5) ≠ y ^ 5

def H2 : Prop :=
  ∀ u y : ℕ, 300 < u → 3 ≤ u → Odd u →
    (u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28) →
    (∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (16 * w + 1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → 5 ∣ s - 1) →
    a (u ^ 5) ≠ y ^ 5

theorem main : H1 → H2 → OMA.R_oeis_a163511_R2_H1_R1.H1 := by
  intro h1 h2 u y
  by_cases hle : u ≤ 300
  · exact h1 u y hle
  · exact h2 u y (by omega)

end OMA.R_oeis_a163511_R2_H1_R1_H1_R1
