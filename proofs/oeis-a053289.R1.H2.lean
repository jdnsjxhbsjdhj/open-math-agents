import OMAReductions.R_oeis_a053289_R1
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a053289_R1.H2 := by
  intro k x y hk hx hy h
  have hlt : y < x := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  have hs := Nat.pow_le_pow_left (show y + 1 ≤ x by omega) 2
  have he : x ^ 2 = k + y ^ 2 := by omega
  nlinarith

