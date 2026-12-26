import OMAReductions.R_oeis_a210394_R1

/-!
Split H1 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_oeis_a210394_R1_H1_R1

open OMA.S_oeis_a210394

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∃ p : ℕ, p.Prime ∧ S (n - 1) < p ∧ p ≤ S n ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j < n → ¬ p ∣ (S i).factorial + (S j).factorial

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∃ p : ℕ, p.Prime ∧ S (n - 1) < p ∧ p ≤ S n ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j < n → ¬ p ∣ (S i).factorial + (S j).factorial

theorem main : H1 → H2 → OMA.R_oeis_a210394_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a210394_R1_H1_R1
