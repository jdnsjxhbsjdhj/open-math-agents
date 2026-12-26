import OMAReductions.R_mse_2279379_R1

-- Credit: @bigdegenenergy
-- Source: https://math.stackexchange.com/questions/2279379/what-is-the-latest-verified-research-on-the-3x1-problem
-- Agent: codex

open OMA.S_mse_2279379 (collatzStep)

private theorem halve (a x : ℕ) : collatzStep^[a] (2 ^ a * x) = x := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : collatzStep (2 ^ (a + 1) * x) = 2 ^ a * x := by
      rw [pow_succ, mul_right_comm, mul_comm (2 ^ a * x) 2]
      unfold collatzStep
      split <;> omega
    rw [Function.iterate_succ_apply, h, ih]

private theorem odd_step (x : ℕ) (hx : x % 2 = 1) :
    collatzStep x = 3 * x + 1 := by
  unfold collatzStep
  rw [if_neg (by omega)]

/-- Direct proof of the special case, independent of the descent hypothesis. -/
theorem OMA.solution : OMA.R_mse_2279379_R1.H1 := by
  intro a b c m q _ hmo _ hqo _ _ hmval hqval
  rw [add_comm a, Function.iterate_add_apply, halve,
    add_comm 1 (b + (1 + c)), Function.iterate_add_apply, Function.iterate_one,
    odd_step m hmo, hmval,
    add_comm b, Function.iterate_add_apply, halve,
    add_comm 1 c, Function.iterate_add_apply, Function.iterate_one, odd_step q hqo, hqval]
  simpa only [mul_one] using halve c 1


