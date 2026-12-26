import OMAReductions.R_oeis_a326406_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a326406.R1.H2.R1.H2.R1 at N = 200204; witness n = 200205. -/

namespace OMA.R_oeis_a326406_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a326406

def H1 : Prop := ∀ N : ℕ, 200090 < N → N ≤ 200204 → ∃ n > N, 4 ≤ OMA.S_oeis_a326406.a n

def H2 : Prop := ∀ N : ℕ, 200204 < N → ∃ n > N, 4 ≤ OMA.S_oeis_a326406.a n

theorem H1_holds : H1 := by
  intro N hlo hhi
  refine ⟨200205, by omega, ?_⟩
  have hdiag : diag 200205 = 632 := by
    unfold diag
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega, by decide, ?_⟩
    intro m hm1 hm2
    have : 633 * 634 / 2 ≤ m * (m + 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hpos : pos 200205 = 176 := by simp [pos, hdiag]
  have hrow : row 200205 = 456 := by simp [row, hdiag, hpos]
  have hcol : col 200205 = 176 := by simp [col, hdiag, hrow]
  unfold OMA.S_oeis_a326406.a
  rw [if_neg (by norm_num), hrow, hcol]
  have hsub : ({(455, 175), (456, 175), (457, 176), (457, 177)} : Finset (ℕ × ℕ)) ⊆
      (Finset.Icc (456 - 1) (456 + 1) ×ˢ Finset.Icc (176 - 1) (176 + 1)).filter
        (fun p => p ≠ (456, 176) ∧ (val p.1 p.2).Prime) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by decide, ?_⟩ <;>
      (dsimp [val]; norm_num)
  have hcard : ({(455, 175), (456, 175), (457, 176), (457, 177)} : Finset (ℕ × ℕ)).card = 4 := by decide
  have hle : 4 ≤ ((Finset.Icc (456 - 1) (456 + 1) ×ˢ Finset.Icc (176 - 1) (176 + 1)).filter
      (fun p => p ≠ (456, 176) ∧ (val p.1 p.2).Prime)).card := by
    linarith [Finset.card_le_card hsub]
  exact_mod_cast hle

theorem main : H1 → H2 → OMA.R_oeis_a326406_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 200204
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_oeis_a326406_R1_H2_R1_H2_R1_H2_R1_H2_R1
