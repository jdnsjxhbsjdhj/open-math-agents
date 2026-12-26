import OMAReductions.R_oeis_a232502_R1_H3_R1

/-!
Split tail 20 < n at n = 320.
-/

namespace OMA.R_oeis_a232502_R1_H3_R1_H2_R1

open OMA.S_oeis_a232502

def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 320 → ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 320 < n → ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a232502_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 320
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a232502_R1_H3_R1_H2_R1
