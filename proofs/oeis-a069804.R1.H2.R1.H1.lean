import OMAReductions.R_oeis_a069804_R1_H2_R1
import Mathlib

open OMA.S_oeis_a069804

theorem OMA.solution : OMA.R_oeis_a069804_R1_H2_R1.H1 := by
  intro q hle hpal ⟨p, hp, _, hqprime, hpq, _⟩
  have hmem : q ∈ (Finset.range 101).filter (fun n => n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqprime, hpal⟩
  have hdec : ∀ r ∈ (Finset.range 101).filter (fun n => n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n),
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by
    decide
  rcases hdec q hmem with rfl | rfl | rfl | rfl | rfl
  · exfalso
    have := hp.two_le
    omega
  · simp
  · simp
  · simp
  · simp
