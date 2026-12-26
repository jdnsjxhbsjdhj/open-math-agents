import OMAReductions.R_oeis_a033502_R1_H1_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a033502.R1.H1.R1.H2.R1 at B = 5.
  For 4 < B ≤ 5, T = 5 works: 25 values below 5 ^ 5 each make
  6*(14*n+13)+1, 12*(14*n+13)+1 and 18*(14*n+13)+1 prime.
  The leftover is every B > 5.
-/

namespace OMA.R_oeis_a033502_R1_H1_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ B : ℕ, 4 < B → B ≤ 5 → ∃ T ≥ B, T ^ 2 ≤ ((Finset.range (T ^ 5)).filter fun n =>
    IsPrimePow (6 * (14 * n + 13) + 1) ∧ IsPrimePow (12 * (14 * n + 13) + 1) ∧
    IsPrimePow (18 * (14 * n + 13) + 1)).card

def H2 : Prop :=
  ∀ B : ℕ, 5 < B → ∃ T ≥ B, T ^ 2 ≤ ((Finset.range (T ^ 5)).filter fun n =>
    IsPrimePow (6 * (14 * n + 13) + 1) ∧ IsPrimePow (12 * (14 * n + 13) + 1) ∧
    IsPrimePow (18 * (14 * n + 13) + 1)).card

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨5, by omega, ?_⟩
  let S : Finset ℕ := {3, 13, 52, 58, 82, 102, 128, 133, 137, 273, 337, 372, 397, 493, 552, 602, 617, 712, 722, 723, 737, 783, 788, 887, 932}
  have hcard : S.card = 5 ^ 2 := by decide
  have hsub : S ⊆ (Finset.range (5 ^ 5)).filter (fun n =>
      IsPrimePow (6 * (14 * n + 13) + 1) ∧ IsPrimePow (12 * (14 * n + 13) + 1) ∧
      IsPrimePow (18 * (14 * n + 13) + 1)) := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [Finset.mem_filter, Finset.mem_range];
       exact ⟨by norm_num, (by norm_num : Nat.Prime _).isPrimePow,
         (by norm_num : Nat.Prime _).isPrimePow, (by norm_num : Nat.Prime _).isPrimePow⟩)
  exact hcard ▸ Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_oeis_a033502_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 5
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a033502_R1_H1_R1_H2_R1_H2_R1
