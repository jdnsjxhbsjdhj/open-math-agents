import OMAReductions.R_wp_what_is_the_smallest_skewes_s_number_R1
import Mathlib

open OMA.S_wp_what_is_the_smallest_skewes_s_number

theorem OMA.solution :
    OMA.R_wp_what_is_the_smallest_skewes_s_number_R1.H2 := by
  let S := {x : ℕ | (Nat.primeCounting x : ℝ) > li (x : ℝ)}
  have h : S.Nonempty := by
    refine ⟨2, ?_⟩
    have hv : Nat.primeCounting 2 = 1 := by decide
    change (Nat.primeCounting 2 : ℝ) > li ((2 : ℕ) : ℝ)
    simp [hv, li]
  change (Nat.primeCounting (sInf S) : ℝ) > li ((sInf S : ℕ) : ℝ)
  exact Nat.sInf_mem h
