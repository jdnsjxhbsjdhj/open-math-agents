import OMAReductions.R_oeis_a206246_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a206246.R1.H1.R1.H2.R1 at B = 48; witness N = 49, 49 / (10 * 5) = 0. -/

namespace OMA.R_oeis_a206246_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 38 < B → B ≤ 48 → ∃ N > B,
    N / (10 * Nat.log 2 N) ≤ ((Finset.Ico N (2 * N)).filter
      (fun n => n < 2 * (n ^ 2 + 1).minFac)).card

def H2 : Prop := ∀ B : ℕ, 48 < B → ∃ N > B,
    N / (10 * Nat.log 2 N) ≤ ((Finset.Ico N (2 * N)).filter
      (fun n => n < 2 * (n ^ 2 + 1).minFac)).card

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨49, by omega, ?_⟩
  have hlog : Nat.log 2 49 = 5 := by decide
  rw [hlog]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a206246_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 48
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a206246_R1_H1_R1_H2_R1_H2_R1
