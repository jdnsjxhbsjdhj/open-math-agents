import OMAReductions.R_oeis_a166945_R1_H2_R1

/-!
Split H1 interval 200 < n at n = 500.
-/

namespace OMA.R_oeis_a166945_R1_H2_R1_H1_R1

open OMA.S_oeis_a166945

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → (∀ k : ℕ, 2 ≤ k → k < n → diff k < diff n) → 5 < diff n →
    ∃ m : ℕ, 6 ∣ m ∧ a m = 2 * m ∧ n = m + 3

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → (∀ k : ℕ, 2 ≤ k → k < n → diff k < diff n) → 5 < diff n →
    ∃ m : ℕ, 6 ∣ m ∧ a m = 2 * m ∧ n = m + 3

theorem main : H1 → H2 → OMA.R_oeis_a166945_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a166945_R1_H2_R1_H1_R1
