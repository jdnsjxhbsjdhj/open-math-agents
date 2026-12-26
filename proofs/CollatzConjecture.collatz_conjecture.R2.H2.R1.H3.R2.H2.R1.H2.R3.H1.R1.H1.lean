import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3.H1.R1.H1
-- Credit: @sturdy4days
-- Source: The interval split in https://lefttosolve.com/r/135949

/-!
Bound the length of the required initial segment on the entire interval,
before any congruence filters are applied. The best uniform bound is 125.
The test below follows the ordinary Collatz iterates and records how many
more points are needed. An even term earns 44 points and every term costs
27. Upon reaching the target we may stop, so truncating at zero is exact.
-/

namespace EvenVisitBound

open CollatzConjecture

def visits (m x : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card

private theorem visits_succ (m x : ℕ) :
    visits (m+1) x = visits m (collatzStep x) + if x % 2 = 0 then 1 else 0 := by
  simp only [visits, Finset.card_filter, Finset.sum_range_succ',
    Function.iterate_succ_apply, Function.iterate_zero_apply]
  rfl

private def advance (x : ℕ) := if x % 2 = 0 then x / 2 else 3*x+1

private def reaches : ℕ → ℕ → ℕ → Bool
  | 0, _, debt => decide (debt = 0)
  | k+1, x, debt =>
    if debt = 0 then true
    else reaches k (advance x) (debt + 27 - (if x % 2 = 0 then 44 else 0))

private theorem reaches_iff (k x debt : ℕ) :
    reaches k x debt = true ↔ ∃ m ≤ k, 27*m + debt ≤ 44 * visits m x := by
  induction k generalizing x debt with
  | zero => simp [reaches, visits]
  | succ k ih =>
    by_cases paid : debt = 0
    · rw [reaches, if_pos paid, eq_self, true_iff]
      exact ⟨0, Nat.zero_le _, by simp [paid]⟩
    have step : advance x = collatzStep x := by simp [advance, collatzStep, Nat.even_iff]
    rw [reaches, if_neg paid, step, ih]
    constructor
    · rintro ⟨m, hm, good⟩
      refine ⟨m+1, by omega, ?_⟩
      rw [visits_succ]
      split_ifs at * <;> omega
    · rintro ⟨m, hm, good⟩
      cases m with
      | zero =>
        simp [visits] at good
        omega
      | succ m =>
        rw [visits_succ] at good
        by_cases done : debt + 27 ≤ (if x % 2 = 0 then 44 else 0)
        · exact ⟨0, by omega, by rw [Nat.sub_eq_zero_of_le done]; simp⟩
        · refine ⟨m, by omega, ?_⟩
          split_ifs at * <;> omega

private theorem block (j : ℕ) (hj : j < 11) :
    ∀ i : Fin 91, reaches 125 ((3 * (32768 + 91*j + i.val) + 1) / 2) 10 = true := by
  interval_cases j <;> decide +kernel

theorem interval (n : ℕ) (lo : 32768 ≤ n) (hi : n ≤ 33768) :
    ∃ m ≤ 125, 27*m + 10 ≤ 44 * visits m ((3*n+1)/2) := by
  have cert := block ((n-32768)/91) (by omega) ⟨(n-32768)%91, by omega⟩
  dsimp only at cert
  rw [show 32768 + 91*((n-32768)/91) + (n-32768)%91 = n by omega] at cert
  exact (reaches_iff _ _ _).mp cert

theorem sharp (m : ℕ) (hm : 27*m + 10 ≤ 44 * visits m ((3*33019+1)/2)) :
    125 ≤ m := by
  by_contra! lt
  have ok := (reaches_iff 124 _ _).mpr ⟨m, by omega, hm⟩
  have fail : reaches 124 ((3*33019+1)/2) 10 = false := by decide +kernel
  rw [fail] at ok
  contradiction

end EvenVisitBound

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H1_R1.H1 := by
  intro n lo hi _ _ _ _
  obtain ⟨m, _, h⟩ := EvenVisitBound.interval n lo hi
  exact ⟨m, h⟩
