import OMAReductions.R_oeis_a365861_R2

/-!
Split H1 at x = 300.
-/

namespace OMA.R_oeis_a365861_R2_H1_R1

open OMA.S_oeis_a365861

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 300 → IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

def H2 : Prop :=
  ∀ x : ℕ, 300 < x → IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a365861_R2.H1 := by
  intro h1 h2 x
  by_cases hle : x ≤ 300
  · exact h1 x hle
  · exact h2 x (by omega)

end OMA.R_oeis_a365861_R2_H1_R1
