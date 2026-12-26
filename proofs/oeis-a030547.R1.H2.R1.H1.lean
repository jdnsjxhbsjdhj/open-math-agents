import OMAReductions.R_oeis_a030547_R1_H2_R1
import Mathlib

open OMA.S_oeis_a030547

private lemma iterate_add_law (a : ℕ) :
    ∀ (b n : ℕ), iterate (a + b) n = iterate a (iterate b n)
  | 0, n => rfl
  | b + 1, n => by
      rw [← Nat.add_assoc]
      exact iterate_add_law a b (reverseThenAdd n)

theorem OMA.solution : OMA.R_oeis_a030547_R1_H2_R1.H1 := by
  refine ⟨iterate_add_law, ?_⟩
  intro k hk
  unfold isDecimalPalindrome
  interval_cases k <;> decide
