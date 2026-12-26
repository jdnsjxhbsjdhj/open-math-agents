import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1.H1 := by
  intro n a D hn ha hD hsmall hlarge
  have hn0 : 0 ≤ n := by omega
  have ha0 : 0 < a := by nlinarith
  by_cases h : n < 28
  · have hd := hsmall h
    have hda := mul_le_mul_of_nonneg_left hd hn0
    have han : a ≤ n := by
      by_contra! han
      have hh := mul_pos ha0 (show 0 < a - n by omega)
      nlinarith
    have hh := mul_nonneg hn0 (show 0 ≤ n - 12 by omega)
    nlinarith
  · have hn28 : 28 ≤ n := by omega
    have hl := hlarge hn28
    have hl' := mul_le_mul_of_nonneg_left hl hn0
    have h4 := mul_lt_mul_of_pos_right ha (show 0 < 2500*a + 467*n^2 by positivity)
    have hpoly := mul_nonneg (show 0 ≤ n^3 by positivity) (show 0 ≤ n - 28 by omega)
    have hh := mul_le_mul_of_nonneg_left hD (show 0 ≤ (28 : ℤ) by norm_num)
    nlinarith
