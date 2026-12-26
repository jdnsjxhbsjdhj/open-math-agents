import OMAReductions.R_oeis_a096469_R1
import Mathlib

set_option maxRecDepth 100000 in
open OMA.S_oeis_a096469 in
theorem OMA.solution : OMA.R_oeis_a096469_R1.H1 := by
  intro n hn1 hn3
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num [concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩
  · exact ⟨3, by norm_num, by norm_num [concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩
  · exact ⟨33, by norm_num, by norm_num [concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]⟩
