import OMAReductions.R_oeis_a113918_R1

/-!
Split H1 interval 2 ≤ b at b = 302.
-/

namespace OMA.R_oeis_a113918_R1_H1_R1

open OMA.S_oeis_a113918

def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b ≤ 302 → ∀ s ∈ Reach b, 2 ≤ s →
    ¬ (s < b ∧ ∃ L : ℕ, 1 < L ∧ Odd L ∧ s^L ≡ 1 [MOD b^2]) →
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s^(2^n))

def H2 : Prop :=
  ∀ b : ℕ, 302 < b → ∀ s ∈ Reach b, 2 ≤ s →
    ¬ (s < b ∧ ∃ L : ℕ, 1 < L ∧ Odd L ∧ s^L ≡ 1 [MOD b^2]) →
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s^(2^n))

theorem main : H1 → H2 → OMA.R_oeis_a113918_R1.H1 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 302
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_oeis_a113918_R1_H1_R1
