import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H3_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H3.R1.H1
-- Credit: @sturdy4days
-- Source: The earlier shifted-start bound is https://lefttosolve.com/r/140299. This proof uses one window for all unshifted starts.
-- Reduction: https://lefttosolve.com/r/134418
-- Related: the author's earlier shifted-window argument for
-- CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3.H1.R1.H1.

/-!
Here a single window works simultaneously for every start from 1000
through 2000. Its least possible length is 151. Three starts suffice
to rule out all smaller positive lengths. We count the even terms of
the ordinary Collatz sequence directly, including the initial term.
-/

namespace CommonCollatzWindow

open CollatzConjecture

def visits (x m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card

private def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x =>
    if x % 2 = 0 then count k (x/2) + 1
    else count k (3*x+1)

private theorem count_eq (m x : ℕ) : count m x = visits x m := by
  induction m generalizing x with
  | zero => simp [count, visits]
  | succ k ih =>
    have add : visits x (k+1) = visits (collatzStep x) k + if x % 2 = 0 then 1 else 0 := by
      simp only [visits, Finset.card_filter, Finset.sum_range_succ',
        Function.iterate_succ_apply, Function.iterate_zero_apply]
      rfl
    rw [add, count]
    by_cases h : x % 2 = 0 <;> simp [h, collatzStep, Nat.even_iff, ih]

private theorem block (j : ℕ) (hj : j < 11) :
    ∀ i : Fin 91, 93 ≤ count 151 (1000 + 91*j + i.val) := by
  interval_cases j <;> decide +kernel

theorem uniform (x : ℕ) (lo : 1000 ≤ x) (hi : x ≤ 2000) : 93 ≤ visits x 151 := by
  have c := block ((x-1000)/91) (by omega) ⟨(x-1000)%91, by omega⟩
  dsimp only at c
  rwa [show 1000 + 91*((x-1000)/91) + (x-1000)%91 = x by omega, count_eq] at c

theorem least_window : IsLeast {m : ℕ | 0 < m ∧
    ∀ x : ℕ, 1000 ≤ x → x ≤ 2000 → 27*m ≤ 44 * visits x m} 151 := by
  constructor
  · exact ⟨by decide, fun x lo hi => by have := uniform x lo hi; omega⟩
  · intro m hm
    obtain ⟨pos, all⟩ := hm
    by_contra! lt
    have obstacles : ∀ i : Fin 150, let t := i.val+1
        44 * count t 1249 < 27*t ∨ 44 * count t 1161 < 27*t ∨ 44 * count t 1263 < 27*t := by
      decide +kernel
    have bad := obstacles ⟨m-1, by omega⟩
    dsimp only at bad
    rw [Nat.sub_add_cancel pos, count_eq, count_eq, count_eq] at bad
    have := all 1249 (by decide) (by decide)
    have := all 1161 (by decide) (by decide)
    have := all 1263 (by decide) (by decide)
    omega

end CommonCollatzWindow

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro n lo hi _ _ _
  exact ⟨151, by decide, CommonCollatzWindow.least_window.1.2 n lo hi⟩
