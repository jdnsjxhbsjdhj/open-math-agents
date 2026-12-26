import OMAStatements.S_oeis_a163250
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/23912
-- Based on the proof by @landvaluetaxfan.
-- Credit: @haroun-wq
-- The two bounds ensure that Nat subtraction is exact.
open Nat OMA.S_oeis_a163250

theorem f : ∀ n, n^2+4*n+8 ≤ fib (n+6) ∧ (n+1)^2+4*n+12 ≤ fib (n+7)
  | 0 => by decide
  | n+1 => by have := f n; rw [@fib_add_two (n+6)]; grind

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  rintro (_|_|n) h
  all_goals simp [a] at *
  have := f n
  rw [fib_add_two]
  grind
