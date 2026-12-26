import OMAReductions.R_oeis_a400984_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a400984

-- At the end of the finite trace we require entry into a forward-invariant set.
private def avoids (target : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n ≤ 2)
  | fuel + 1, n => decide (n ≠ target) && avoids target fuel (T n)

private theorem small_iterates {n : ℕ} (hn : n ≤ 2) (j : ℕ) : T^[j] n ≤ 2 := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have step : ∀ a : ℕ, a ≤ 2 → T a ≤ 2 := by
      intro a ha
      interval_cases a <;> decide
    exact step _ ih

private theorem avoids_sound {target : ℕ} (ht : 2 < target) (fuel n : ℕ)
    (h : avoids target fuel n = true) (j : ℕ) : T^[j] n ≠ target := by
  induction fuel generalizing n j with
  | zero =>
    simp only [avoids, decide_eq_true_eq] at h
    exact (lt_of_le_of_lt (small_iterates h j) ht).ne
  | succ fuel ih =>
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact ih (T n) h.2 j

theorem OMA.solution : OMA.R_oeis_a400984_R1_H1_R1_H2_R1.H1 := by
  intro k hk hmod h
  obtain ⟨hk₁, j, hj⟩ := h
  have check : ∀ i : Fin 301, let k := i.val
      k % 3 ≠ 2 → 1 < k → avoids (k + 1) 80 k = true ∨
      (k = 3 ∨ k = 7 ∨ k = 9 ∨ k = 19 ∨ k = 25 ∨ k = 91 ∨ k = 121 ∨ k = 166 ∨ k = 243 ∨ k = 250 ∨
       k = 333 ∨ k = 376 ∨ k = 432 ∨ k = 487 ∨ k = 649 ∨ k = 667 ∨ k = 865 ∨ k = 889 ∨ k = 1153 ∨
       k = 2307 ∨ k = 3643) := by
    decide +kernel
  rcases check ⟨k, by omega⟩ hmod hk₁ with ha | hs
  · exact (avoids_sound (target := k + 1) (by omega) 80 k ha j hj).elim
  · exact hs
