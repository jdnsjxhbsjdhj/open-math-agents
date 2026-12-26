import OMAReductions.R_oeis_a004000_R3

namespace OMA.R_oeis_a004000_R3_H1_R1

open OMA.S_oeis_a004000

/-- Sorted multiples of nine with at most 5 digits reach a cycle. -/
def H1 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 0 →
  (Nat.digits 10 m).length ≤ 5 →
  ∃ i p : ℕ, 0 < p ∧ rats^[i + p] m = rats^[i] m

/-- Sorted multiples of nine with more than 5 digits reach a cycle. -/
def H2 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 0 →
  5 < (Nat.digits 10 m).length →
  ∃ i p : ℕ, 0 < p ∧ rats^[i + p] m = rats^[i] m

theorem main : H1 → H2 → OMA.R_oeis_a004000_R3.H1 := by
  intro finite tail m hsort hmod
  rcases le_or_gt (Nat.digits 10 m).length 5 with h | h
  · exact finite m hsort hmod h
  · exact tail m hsort hmod h

end OMA.R_oeis_a004000_R3_H1_R1
