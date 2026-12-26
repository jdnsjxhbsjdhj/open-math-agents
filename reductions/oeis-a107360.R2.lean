import OMAStatements.S_oeis_a107360

/-!
# The New Mersenne conjecture through exponent 127

Separate the bounded classification, including the exact list of simultaneous
solutions, from the assertion for odd exponents above 127.
-/

namespace OMA.R_oeis_a107360_R2

open OMA.S_oeis_a107360

/-- Every odd exponent at most 127 obeys the conjecture, with nine simultaneous hits. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 127 → Odd p →
    let m := (2^p-1).Prime
    let w := ((2^p+1)/3).Prime
    (((NA p ∧ m) → w) ∧ ((NA p ∧ w) → m) ∧ ((m ∧ w) → NA p)) ∧
      ((NA p ∧ m ∧ w) ↔ p ∈ ({3, 5, 7, 13, 17, 19, 31, 61, 127} : Finset ℕ))

/-- The New Mersenne conjecture for odd exponents beyond the certified prefix. -/
def H2 : Prop :=
  ∀ p : ℕ, 127 < p → Odd p →
    let m := (2^p-1).Prime
    let w := ((2^p+1)/3).Prime
    ((NA p ∧ m) → w) ∧ ((NA p ∧ w) → m) ∧ ((m ∧ w) → NA p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a107360.main := by
  intro finite tail p ho
  rcases le_or_gt p 127 with hp | hp
  · exact (finite p hp ho).1
  · exact tail p hp ho

end OMA.R_oeis_a107360_R2
