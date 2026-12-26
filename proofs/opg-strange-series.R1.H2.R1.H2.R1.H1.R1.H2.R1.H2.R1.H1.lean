import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/r/132548

/-!
In @walterreade's finite split (receipt 132548), the two possible residues
of @jjbaloo2023 are already below 1024. Using the odd map from @Oceanswave's
reduction, their orbits meet at 911. The common tail reaches 61 seven steps
later. This proves descent without testing either residue mask.
-/

namespace OddOrbitJoin

def step (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2

theorem meet (n : ℕ) (hn : n = 111 ∨ n = 239) :
    ∃ a : ℕ, a ≤ 12 ∧ step^[a] n = 911 := by
  rcases hn with rfl | rfl
  · exact ⟨12, by decide, by decide +kernel⟩
  · exact ⟨5, by decide, by decide +kernel⟩

theorem descend (n : ℕ) (hn : n = 111 ∨ n = 239) :
    ∃ k : ℕ, k ≤ 19 ∧ step^[k] n = 61 := by
  obtain ⟨a, ha, h⟩ := meet n hn
  refine ⟨7 + a, by omega, ?_⟩
  rw [Function.iterate_add_apply, h]
  decide +kernel

end OddOrbitJoin

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi h
  have hn : n = 111 ∨ n = 239 := by
    rw [Nat.mod_eq_of_lt (show n < 1024 by omega)] at h
    exact h.imp And.left And.left
  obtain ⟨k, _, hk⟩ := OddOrbitJoin.descend n hn
  refine ⟨k, ?_⟩
  change OddOrbitJoin.step^[k] n < n
  rw [hk]
  omega
