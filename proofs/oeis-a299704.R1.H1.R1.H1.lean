import OMAReductions.R_oeis_a299704_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a299704_R1_H1_R1.H1 := by
  intro A hA
  refine ⟨168, ?_⟩
  have hden : 168 / (Nat.log 2 168 + 1) ^ 5 + 1 = 1 := by decide
  have hsub : ({17, 23, 53, 83, 167} : Finset ℕ) ⊆
      (Finset.range 168).filter (fun n =>
        n.Prime ∧ (n + 6).Prime ∧ (n + 14).Prime ∧ (n + 44).Prime) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcard : 5 ≤ ((Finset.range 168).filter fun n =>
      n.Prime ∧ (n + 6).Prime ∧ (n + 14).Prime ∧ (n + 44).Prime).card := by
    have hc5 : ({17, 23, 53, 83, 167} : Finset ℕ).card = 5 := by decide
    rw [← hc5]
    exact Finset.card_le_card hsub
  rw [hden]
  omega
