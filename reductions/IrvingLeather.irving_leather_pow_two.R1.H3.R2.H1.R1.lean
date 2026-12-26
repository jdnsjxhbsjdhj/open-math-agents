import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2_H1_R1

open Finset Equiv
open Classical StableMarriage

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ p : Profile (2 ^ k),
    (∀ m, (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card ≤ 3) →
    (∃ m, (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card = 3) →
    numStableMatchings p ≤ IrvingLeather.irvingLeatherCount k

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ p : Profile (2 ^ k),
    (∀ m, (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card ≤ 3) →
    (∃ m, (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card = 3) →
    numStableMatchings p ≤ IrvingLeather.irvingLeatherCount k

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2_H1_R1
