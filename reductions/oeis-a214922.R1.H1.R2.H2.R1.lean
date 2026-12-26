import OMAReductions.R_oeis_a214922_R1_H1_R2

/-!
Split tail 125 ≤ k at k = 425.
-/

namespace OMA.R_oeis_a214922_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 125 ≤ k → k ≤ 425 → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 2 ∧
      ¬ ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3) → S.card < k

def H2 : Prop :=
  ∀ k : ℕ, 425 < k → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 2 ∧
      ¬ ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3) → S.card < k

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1_H1_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 425
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a214922_R1_H1_R2_H2_R1
