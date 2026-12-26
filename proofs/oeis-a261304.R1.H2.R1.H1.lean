import OMAReductions.R_oeis_a261304_R1_H2_R1

open OMA.S_oeis_a261304 (a)

-- The desired bound is equivalent to 4 * s + 3 ≤ a (n + 1) + n.
-- Check the possible zero positions and the three corresponding thresholds
-- together. This stronger estimate does not require n to be a jump.
set_option maxRecDepth 4096 in
private theorem initial :
    ∀ i : Fin 301, let n := i.val
                   (a n = 0 → n = 2 ∨ n = 14 ∨ n = 62) ∧
                   (2 < n → 11 ≤ a (n + 1) + n) ∧
                   (14 < n → 59 ≤ a (n + 1) + n) ∧
                   (62 < n → 251 ≤ a (n + 1) + n) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a261304_R1_H2_R1.H1 := by
  intro s n hs _ hsn hz _ _ _
  have zeros := (initial ⟨s, by omega⟩).1 hz
  change s = 2 ∨ s = 14 ∨ s = 62 at zeros
  by_cases hn : n ≤ 300
  · have bounds := (initial ⟨n, by omega⟩).2
    dsimp only at bounds
    omega
  · -- Beyond the checked interval, n alone exceeds every threshold.
    omega
