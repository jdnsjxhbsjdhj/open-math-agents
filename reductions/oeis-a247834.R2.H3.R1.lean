import OMAReductions.R_oeis_a247834_R2

/-!
Split H3 at k = 300.
-/

namespace OMA.R_oeis_a247834_R2_H3_R1

open Finset OMA.S_oeis_a247834

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 300 → 1 ≤ k → m ∈ candidates k → (k.nth Nat.Prime)^2-1 ≤ m →
    m < max (64^7) (64*k^3) → 4 ≤ m.primeFactorsList.length →
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≤ b ∧ b ≤ c ∧
      m < a*b*c ∧ a*b*c ∈ candidates k

def H2 : Prop :=
  ∀ k m : ℕ, 300 < k → 1 ≤ k → m ∈ candidates k → (k.nth Nat.Prime)^2-1 ≤ m →
    m < max (64^7) (64*k^3) → 4 ≤ m.primeFactorsList.length →
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≤ b ∧ b ≤ c ∧
      m < a*b*c ∧ a*b*c ∈ candidates k

theorem main : H1 → H2 → OMA.R_oeis_a247834_R2.H3 := by
  intro h1 h2 k m
  by_cases hle : k ≤ 300
  · exact h1 k m hle
  · exact h2 k m (by omega)

end OMA.R_oeis_a247834_R2_H3_R1
