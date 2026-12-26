import OMAReductions.R_oeis_a388425_R1_H2_R2

/-!
Split H2 at t = 300.
-/

namespace OMA.R_oeis_a388425_R1_H2_R2_H2_R1

open OMA.S_oeis_a388425

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j) - 1)/11 + 1) →
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*(4*t+3)

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j) - 1)/11 + 1) →
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*(4*t+3)

theorem main : H1 → H2 → OMA.R_oeis_a388425_R1_H2_R2.H2 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_oeis_a388425_R1_H2_R2_H2_R1
