import OMAStatements.S_mo_330634
import Mathlib

open OMA.S_mo_330634

theorem OMA.solution : type_of% @OMA.S_mo_330634.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ L n
    refine ⟨?_, ?_, ?_⟩
    · unfold projClass
      rw [mul_comm]
      exact geom_sum_mul L (n + 1)
    · unfold projClass
      rw [Finset.sum_range_succ, add_comm]
    · unfold gl2Class sl2Class; ring
  · intro n
    exact ⟨by simp [projClass], by simp [gl2Class], by simp [sl2Class]⟩
  · decide
  · intro K _ pts c₁ c₂ h1 h2 heq
    have hpts : pts c₁ = pts c₂ := congrArg pts heq
    rw [h1, h2] at hpts
    have hcnt : ellF5Count 1 = 4 ∧ ellF5Count 2 = 2 := by decide
    rw [hcnt.1, hcnt.2] at hpts
    omega
