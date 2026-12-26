import OMAReductions.R_oeis_a372891_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a372891_R1_H1_R1_H1_R1.H1`.

The hypotheses are vacuous: the arithmetic conditions `97 ≤ p ≤ 300`, `p % 24 = 13`, and
`p % 17 ∈ {1, 2, 4, 8}` force `p ∈ {157, 205, 229}`.
- `205 = 5 * 41` is composite.
- `jacobiSym 229 257 = -1 ≠ 1`.
- `jacobiSym 157 4294967297 = -1 ≠ 1`.
-/

theorem OMA.solution : OMA.R_oeis_a372891_R1_H1_R1_H1_R1.H1 := by
  intro p hle hp hge h24 h17 h257 _h65537 h4294967297
  have hcases : p = 157 ∨ p = 205 ∨ p = 229 := by omega
  rcases hcases with rfl | rfl | rfl
  · exfalso
    have hne : jacobiSym (157 : ℤ) 4294967297 ≠ 1 := by norm_num
    exact hne h4294967297
  · exfalso
    have hnp : ¬ Nat.Prime 205 := by norm_num
    exact hnp hp
  · exfalso
    have hne : jacobiSym (229 : ℤ) 257 ≠ 1 := by norm_num
    exact hne h257
