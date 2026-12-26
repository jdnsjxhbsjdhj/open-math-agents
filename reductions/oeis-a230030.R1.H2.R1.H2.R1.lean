import OMAReductions.R_oeis_a230030_R1_H2_R1

/-!
The base-five sieve classifies the solutions below (5^{12}), including both
explicit exceptions. The remaining claim excludes solutions above that range.
-/

namespace OMA.R_oeis_a230030_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k < 5 ^ 12 →
    ((∀ d ∈ Nat.digits 5 (25*k^2 + 48*k + 23), d ≤ 1) ↔ k = 38911 ∨ k = 122050934)

def H2 : Prop :=
  ∀ k : ℕ, 5 ^ 12 ≤ k → ¬ (∀ d ∈ Nat.digits 5 (25*k^2 + 48*k + 23), d ≤ 1)

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H2_R1.H2 := by
  intro hlow hhigh k hg
  by_cases hb : k < 5 ^ 12
  · exact (hlow k hb).mp hg
  · exact (hhigh k (le_of_not_gt hb) hg).elim

end OMA.R_oeis_a230030_R1_H2_R1_H2_R1
