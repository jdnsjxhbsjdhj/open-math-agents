import OMAReductions.R_oeis_a329203_R1_H1_R1
import Mathlib

-- Test all square moduli with base below 18, since 18² exceeds the cutoff.
theorem OMA.solution : OMA.R_oeis_a329203_R1_H1_R1.H1 := by
  rintro n hn ⟨hpos, hrem⟩
  have check : ∀ i : Fin 301, let n := i.val
      1 ≤ n → (∀ j : Fin 18, let m := j.val
        1 < m → m * m < n → ¬ (n % (m ^ 2)).Prime) →
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 17 ∨ n = 24 ∨
       n = 33 ∨ n = 40 ∨ n = 64 ∨ n = 76 ∨ n = 108 ∨ n = 116 ∨ n = 208 ∨ n = 220 ∨ n = 324 ∨
       n = 496 ∨ n = 504 ∨ n = 564 ∨ n = 1176) := by
    decide +kernel
  exact check ⟨n, by omega⟩ hpos (fun j => hrem j.val)
