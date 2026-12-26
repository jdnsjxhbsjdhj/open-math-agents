import OMAReductions.R_oeis_a349576_R1_H1_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a349576.R1.H1.R1.H2.R1 at k = 28.
  For every 21 < k ≤ 28, n = 109 has exactly 27 indices i < 109 with 1 < gcd((pair i).2, (pair i).1),
  so 3 * 27 + k = 81 + k ≤ 109. The leftover is every k > 28.
-/

namespace OMA.R_oeis_a349576_R1_H1_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a349576

private def pairFast : ℕ → ℕ × ℕ
  | 0 => (1, 5)
  | n + 1 => let p := pairFast n; (p.2, (p.2 + p.1) / Nat.gcd p.2 p.1 + 1)

private lemma pair_eq_fast (n : ℕ) : pair n = pairFast n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pair, pairFast, ih]

private lemma card_109 : ((range 109).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card = 27 := by
  simp_rw [pair_eq_fast]
  decide

def H1 : Prop :=
  ∀ k : ℕ, 21 < k → k ≤ 28 → ∃ n : ℕ,
    3 * ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card + k ≤ n

def H2 : Prop :=
  ∀ k : ℕ, 28 < k → ∃ n : ℕ,
    3 * ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card + k ≤ n

theorem H1_holds : H1 := by
  intro k hlo hhi
  refine ⟨109, ?_⟩
  rw [card_109]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a349576_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 28
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a349576_R1_H1_R1_H2_R1_H2_R1
