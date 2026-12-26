import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/r/132774

/-!
For the finite obligation split off by @walterreade (receipt 132774),
we can discard both the residue masks of @jjbaloo2023 and the extra sieve
condition from @Oceanswave's reduction. For @Dugongue's map with 1 fixed,
127 steps suffice to reach 1 on the whole interval, and 231 needs all 127.
-/

open OMA.S_opg_strange_series

namespace SmallOrbitBound

theorem sharp : IsLeast {k : ℕ | ∀ n : ℕ, 1 < n → n ≤ 301 → f^[k] n = 1} 127 := by
  constructor
  · have values : ∀ j : Fin 300, f^[127] (j.val + 2) = 1 := by
      decide +kernel
    intro n lo hi
    have h := values ⟨n - 2, by omega⟩
    simpa only [Nat.sub_add_cancel (show 2 ≤ n by omega)] using h
  · intro k hk
    by_contra! h
    have le : k ≤ 126 := by omega
    have early : f^[126] 231 = 1 := by
      rw [← Nat.sub_add_cancel le, Function.iterate_add_apply,
        hk 231 (by decide) (by decide)]
      exact Function.iterate_fixed (show f 1 = 1 by decide) _
    have before : f^[126] 231 = 2 := by decide +kernel
    omega

end SmallOrbitBound

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _ _
  exact ⟨127, by rw [SmallOrbitBound.sharp.1 n lo hi]; exact lo⟩
