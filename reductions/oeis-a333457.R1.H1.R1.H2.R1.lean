import OMAReductions.R_oeis_a333457_R1_H1_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a333457.R1.H1.R1 at n = 7.
  For every 6 < n ≤ 7, r = 1 and b = 4 give at least 7 primes in [500, 10000]
  with base-10 digit sum 10: {523, 541, 613, 631, 811, 1009, 1063}.
  The leftover is every n > 7.
-/

namespace OMA.R_oeis_a333457_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 7 → ∃ r b : ℕ,
    n ≤ ((Icc (100 * (b + 1)) (10 ^ b)).filter fun p => p.Prime ∧ (Nat.digits 10 p).sum = 10 ^ r).card

def H2 : Prop :=
  ∀ n : ℕ, 7 < n → ∃ r b : ℕ,
    n ≤ ((Icc (100 * (b + 1)) (10 ^ b)).filter fun p => p.Prime ∧ (Nat.digits 10 p).sum = 10 ^ r).card

theorem H1_holds : H1 := by
  intro n hlo hhi
  refine ⟨1, 4, ?_⟩
  let S : Finset ℕ := {523, 541, 613, 631, 811, 1009, 1063}
  have hcard : S.card = 7 := by decide
  have hsub : S ⊆ (Icc (100 * (4 + 1)) (10 ^ 4)).filter
      (fun p => p.Prime ∧ (Nat.digits 10 p).sum = 10 ^ 1) := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [mem_filter, mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by decide⟩)
  have := Finset.card_le_card hsub
  omega

theorem main : H1 → H2 → OMA.R_oeis_a333457_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 7
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a333457_R1_H1_R1_H2_R1
