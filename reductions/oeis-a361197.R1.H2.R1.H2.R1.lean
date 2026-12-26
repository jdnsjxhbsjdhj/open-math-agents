import OMAReductions.R_oeis_a361197_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a361197_R1_H2_R1_H2_R1

private lemma sqfree_58 : Squarefree (58 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hle : p ≤ 7 := by nlinarith [Nat.le_of_dvd (by decide : 0 < 58) hpp]
  have hp2 := hp.two_le
  interval_cases p <;> omega

def H1 : Prop := ∀ B : ℕ, 42 ≤ B → B < 58 → ∃ Q : ℕ, sInf {n : ℕ | B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x ^ 2 + y ^ 2 ≤ Q → n % (x ^ 2 + y ^ 2) ≠ y ^ 2} ≤ Q

def H2 : Prop := ∀ B : ℕ, 58 ≤ B → ∃ Q : ℕ, sInf {n : ℕ | B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x ^ 2 + y ^ 2 ≤ Q → n % (x ^ 2 + y ^ 2) ≠ y ^ 2} ≤ Q

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨58, Nat.sInf_le ⟨hhi, by decide, by decide, sqfree_58, ?_⟩⟩
  intro x y hx hy hxy
  have hx7 : x ≤ 7 := by nlinarith
  have hy7 : y ≤ 7 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a361197_R1_H2_R1.H2 := by
  intro h1 h2 B hB
  by_cases hlt : B < 58
  · exact h1 B hB hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a361197_R1_H2_R1_H2_R1
