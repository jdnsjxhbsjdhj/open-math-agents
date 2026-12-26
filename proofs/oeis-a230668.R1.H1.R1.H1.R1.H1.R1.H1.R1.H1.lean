import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Proof of `oeis-a230668.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`.
Only `m ∈ {100183, 100543, 100903}` satisfy `100000 ≤ m ≤ 101000`, `m % 180 = 103`,
and `m % 8 = 7`, and each violates the base-2 Fermat order condition for one of the
listed moduli (`(19, 18)` at `i = 2`, `(29, 28)` at `i = 0`, and `(11, 10)` at `i = 0`,
respectively).
-/

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m hlo hhi h180 h8 hcond _
  have hm : m = 100183 ∨ m = 100543 ∨ m = 100903 := by omega
  rcases hm with rfl | rfl | rfl
  · have h := hcond 2 (by decide) (19, 18) (by decide) (by decide)
    exact absurd h (by decide)
  · have h := hcond 0 (by decide) (29, 28) (by decide) (by decide)
    exact absurd h (by decide)
  · have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
    exact absurd h (by decide)
