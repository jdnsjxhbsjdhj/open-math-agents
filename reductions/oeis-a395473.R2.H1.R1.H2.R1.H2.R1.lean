import OMAReductions.R_oeis_a395473_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a395473.R2.H1.R1.H2.R1 at B = 299890; witness p = 299891, u = 149945 = 5 * 29989. -/

namespace OMA.R_oeis_a395473_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 299842 < B → B ≤ 299890 → ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u : ℕ, p = 2 * u + 1 ∧ Odd u ∧ (u.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ u = r * s)

def H2 : Prop := ∀ B : ℕ, 299890 < B → ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u : ℕ, p = 2 * u + 1 ∧ Odd u ∧ (u.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ u = r * s)

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨299891, by omega, by norm_num, 149945, by norm_num, ⟨74972, by norm_num⟩, Or.inr ⟨5, 29989, by norm_num, by norm_num, by norm_num⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a395473_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 299890
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a395473_R2_H1_R1_H2_R1_H2_R1
