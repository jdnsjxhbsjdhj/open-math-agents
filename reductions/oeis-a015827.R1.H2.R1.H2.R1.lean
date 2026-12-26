import OMAReductions.R_oeis_a015827_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a015827.R1.H2.R1 at N = 99970; witness p = 799759, q = 99971. -/

namespace OMA.R_oeis_a015827_R1_H2_R1_H2_R1

def H1 : Prop := ∀ N : ℕ, 1000 < N → N ≤ 99970 → ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧ (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

def H2 : Prop := ∀ N : ℕ, 99970 < N → ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧ (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

theorem H1_holds : H1 := by
  intro N hlo hhi
  exact ⟨799759, 99971, by omega, by omega, by norm_num, by norm_num, Or.inl (by norm_num)⟩

theorem main : H1 → H2 → OMA.R_oeis_a015827_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 99970
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_oeis_a015827_R1_H2_R1_H2_R1
