import OMAReductions.R_oeis_a060064_R2
import Mathlib

open OMA.S_oeis_a060064 (a)

theorem OMA.solution : OMA.R_oeis_a060064_R2.H1 := by
  intro c m hm hf ho hc
  have hs (k : ℕ) : k + 1 ≤ m → a (k + 1) ≤ c (k + 1) := by
    induction k with
    | zero =>
      intro _
      exact hf
    | succ k ih =>
      intro hk
      have hp := ih (by omega : k + 1 ≤ m)
      have hn := ho (k + 1) (by omega) (by omega)
      rw [a]
      apply Nat.sInf_le
      exact ⟨by omega, hc (k + 2) (by omega) (by omega)⟩
  cases m with
  | zero => omega
  | succ k => exact hs k le_rfl
