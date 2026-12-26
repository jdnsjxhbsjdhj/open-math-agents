import OMAReductions.R_OeisA228828_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA228828.conjecture.R1.H2.R1.H1.R1.H2.R1 at B = 10; witness X = 11, n = 12, 12^2 + 5 = 149 prime. -/

namespace OMA.R_OeisA228828_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 8 < B → B ≤ 10 → ∃ X : ℕ, B < X ∧
    X / (4 * Nat.log 2 X) <
      ((Finset.Ioc X (2 * X)).filter (fun n => X < (n ^ 2 + Nat.primeCounting n).minFac)).card

def H2 : Prop := ∀ B : ℕ, 10 < B → ∃ X : ℕ, B < X ∧
    X / (4 * Nat.log 2 X) <
      ((Finset.Ioc X (2 * X)).filter (fun n => X < (n ^ 2 + Nat.primeCounting n).minFac)).card

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨11, by omega, ?_⟩
  have hlog : Nat.log 2 11 = 3 := by decide
  rw [hlog]
  have hthr : 11 / (4 * 3) = 0 := by norm_num
  rw [hthr]
  refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  have hpc : Nat.primeCounting 12 = 5 := by decide
  rw [hpc]
  have h149 : (12 ^ 2 + 5 : ℕ) = 149 := by norm_num
  rw [h149, (by norm_num : (149 : ℕ).Prime).minFac_eq]
  omega

theorem main : H1 → H2 → OMA.R_OeisA228828_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 10
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_OeisA228828_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
