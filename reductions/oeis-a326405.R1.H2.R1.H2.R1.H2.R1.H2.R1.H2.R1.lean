import OMAReductions.R_oeis_a326405_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a326405.R1.H2.R1.H2.R1.H2.R1.H2.R1 at N = 206819; witness n = 206820. -/

namespace OMA.R_oeis_a326405_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a326405

def H1 : Prop := ∀ N : ℕ, 206177 < N → N ≤ 206819 → ∃ n > N, 4 ≤ OMA.S_oeis_a326405.a n

def H2 : Prop := ∀ N : ℕ, 206819 < N → ∃ n > N, 4 ≤ OMA.S_oeis_a326405.a n

theorem H1_holds : H1 := by
  intro N hlo hhi
  refine ⟨206820, by omega, ?_⟩
  have hdiag : diag 206820 = 642 := by
    unfold diag
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega, by decide, ?_⟩
    intro m hm1 hm2
    have : 643 * 644 / 2 ≤ m * (m + 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hrow : row 206820 = 416 := by simp [row, hdiag]
  have hcol : col 206820 = 226 := by simp [col, hdiag, hrow]
  unfold OMA.S_oeis_a326405.a
  rw [if_neg (by norm_num), hrow, hcol]
  have hsub : ({(415, 226), (415, 227), (416, 227), (417, 225)} : Finset (ℕ × ℕ)) ⊆
      (Finset.Icc (416 - 1) (416 + 1) ×ˢ Finset.Icc (226 - 1) (226 + 1)).filter
        (fun p => p ≠ (416, 226) ∧ (val p.1 p.2).Prime) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by decide, ?_⟩ <;>
      (dsimp [val]; norm_num)
  have hcard : ({(415, 226), (415, 227), (416, 227), (417, 225)} : Finset (ℕ × ℕ)).card = 4 := by decide
  have hle : 4 ≤ ((Finset.Icc (416 - 1) (416 + 1) ×ˢ Finset.Icc (226 - 1) (226 + 1)).filter
      (fun p => p ≠ (416, 226) ∧ (val p.1 p.2).Prime)).card := by
    linarith [Finset.card_le_card hsub]
  exact_mod_cast hle

theorem main : H1 → H2 → OMA.R_oeis_a326405_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 206819
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_oeis_a326405_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
