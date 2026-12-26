import OMAReductions.R_oeis_a083139_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083139.R1.H2.R1 at B = 8; witness L = 9, p = 100161001. -/

namespace OMA.R_oeis_a083139_R1_H2_R1_H2_R1

open OMA.S_oeis_a083139

def H1 : Prop := ∀ B : ℕ, 2 < B → B ≤ 8 → ∃ L > B, Odd L ∧ ∃ p : ℕ, p.Prime ∧ palindrome p ∧ (Nat.digits 10 p).length = L ∧ L ∣ p - 1

def H2 : Prop := ∀ B : ℕ, 8 < B → ∃ L > B, Odd L ∧ ∃ p : ℕ, p.Prime ∧ palindrome p ∧ (Nat.digits 10 p).length = L ∧ L ∣ p - 1

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨9, by omega, ⟨4, by norm_num⟩, 100161001, by norm_num, by unfold palindrome; decide, by decide, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a083139_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 8
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a083139_R1_H2_R1_H2_R1
