import OMAReductions.R_mo_484996_R1

/-!
Split tail 3 ≤ b at b = 303.
-/

namespace OMA.R_mo_484996_R1_H2_R1

open OMA.S_mo_484996 (digit)
open LiouvilleNumber
open scoped BigOperators

def H1 : Prop :=
  ∀ b : ℕ, 3 ≤ b → b ≤ 303 → (∀ k : ℕ, 0 < k → b ≠ 3 ^ k) →
    {d : ℤ | {n : ℕ | digit (liouvilleNumber 3) b n = d}.Infinite}.ncard ≤ 2

/-- After scaling by `3^t`, the terms with exponents at most `t` give the
integer part; the remaining terms contribute less than one. -/

def H2 : Prop :=
  ∀ b : ℕ, 303 < b → (∀ k : ℕ, 0 < k → b ≠ 3 ^ k) →
    {d : ℤ | {n : ℕ | digit (liouvilleNumber 3) b n = d}.Infinite}.ncard ≤ 2

/-- After scaling by `3^t`, the terms with exponents at most `t` give the
integer part; the remaining terms contribute less than one. -/

theorem main : H1 → H2 → OMA.R_mo_484996_R1.H2 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 303
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_mo_484996_R1_H2_R1
