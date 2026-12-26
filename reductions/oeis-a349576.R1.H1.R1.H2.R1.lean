import OMAReductions.R_oeis_a349576_R1_H1_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a349576.R1.H1.R1 at k = 21.
  For every 20 < k ≤ 21, n = 54 has exactly 11 indices i < 54 with 1 < gcd((pair i).2, (pair i).1),
  so 3 * 11 + k = 33 + k ≤ 54. The leftover is every k > 21.
-/

namespace OMA.R_oeis_a349576_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a349576

private def pairFast : ℕ → ℕ × ℕ
  | 0 => (1, 5)
  | n + 1 => let p := pairFast n; (p.2, (p.2 + p.1) / Nat.gcd p.2 p.1 + 1)

private lemma pair_eq_fast (n : ℕ) : pair n = pairFast n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pair, pairFast, ih]

private lemma card_54 : ((range 54).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card = 11 := by
  simp_rw [pair_eq_fast]
  decide

def H1 : Prop :=
  ∀ k : ℕ, 20 < k → k ≤ 21 → ∃ n : ℕ,
    3 * ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card + k ≤ n

def H2 : Prop :=
  ∀ k : ℕ, 21 < k → ∃ n : ℕ,
    3 * ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card + k ≤ n

theorem H1_holds : H1 := by
  intro k hlo hhi
  refine ⟨54, ?_⟩
  rw [card_54]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a349576_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 21
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a349576_R1_H1_R1_H2_R1
