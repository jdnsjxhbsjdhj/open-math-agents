import OMAStatements.S_mo_71008
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_71008

theorem step (n : ℕ) : bernQ (n + 1) = -(1 / ((n + 2 : ℕ) : ℚ)) *
      ∑ j ∈ Finset.range (n + 1), (Nat.choose (n + 2) j : ℚ) * bernQ j := by
  rw [bernQ, Finset.sum_range]

theorem b0 : bernQ 0 = 1 := by rw [bernQ]
theorem b1 : bernQ 1 = -1/2 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0]
theorem b2 : bernQ 2 = 1/6 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, Nat.choose]
theorem b3 : bernQ 3 = 0 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, b2, Nat.choose]
theorem b4 : bernQ 4 = -1/30 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, b2, b3, Nat.choose]
theorem b5 : bernQ 5 = 0 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, Nat.choose]
theorem b6 : bernQ 6 = 1/42 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, Nat.choose]
theorem b7 : bernQ 7 = 0 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, Nat.choose]
theorem b8 : bernQ 8 = -1/30 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, Nat.choose]
theorem b9 : bernQ 9 = 0 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, b8, Nat.choose]
theorem b10 : bernQ 10 = 5/66 := by
  rw [step]; norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, Nat.choose]
theorem b11 : bernQ 11 = 0 := by
  rw [step]
  norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, Nat.choose]
theorem b12 : bernQ 12 = -691/2730 := by
  rw [step]
  norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, Nat.choose]

theorem j1 : imJOrder 1 = 24 := by
  rw [imJOrder, show 2 * 1 = 2 from rfl, b2]; norm_num
theorem j2 : imJOrder 2 = 240 := by
  rw [imJOrder, show 2 * 2 = 4 from rfl, b4]; norm_num
theorem j3 : imJOrder 3 = 504 := by
  rw [imJOrder, show 2 * 3 = 6 from rfl, b6]; norm_num
theorem j4 : imJOrder 4 = 480 := by
  rw [imJOrder, show 2 * 4 = 8 from rfl, b8]; norm_num
theorem j5 : imJOrder 5 = 264 := by
  rw [imJOrder, show 2 * 5 = 10 from rfl, b10]; norm_num
theorem j6 : imJOrder 6 = 65520 := by
  rw [imJOrder, show 2 * 6 = 12 from rfl, b12]; norm_num

end OMA_Helpers

open OMA.S_mo_71008 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_71008.main := by
  intro m k p
  refine ⟨?_, ?_, ⟨rfl, rfl⟩, ⟨b2, b4, b6, b8, b10, b12⟩, ⟨j1, j2, j3, j4, j5, j6⟩, ?_, ?_, ?_, ?_⟩
  · simp [bottPiSO]
  · intro hk
    have h : (4 * k - 1) % 8 = 3 ∨ (4 * k - 1) % 8 = 7 := by omega
    rcases h with h | h <;> simp [bottPiSO, h]
  · rw [j4, j5]; norm_num
  · rw [j4, j5, b12]; norm_num
  · simp [stableSO]
  · intro hk hp h3 h13
    rw [Finset.mem_Icc] at hk
    obtain ⟨h1, h6⟩ := hk
    interval_cases k <;> simp only [j1, j2, j3, j4, j5, j6] <;>
      interval_cases p <;> first | decide | (exfalso; revert hp; decide)
