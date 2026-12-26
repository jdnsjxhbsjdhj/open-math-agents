import OMAReductions.R_oeis_a335898_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a335898_R1_H1_R1_H2_R1

open OMA.S_oeis_a335898 BookerAlkan

def H1 : Prop :=
  ∀ k r : ℕ, k ≤ 300 → 2 ≤ k → 11 ≤ r → 2^k ≤ r → r < 2^(k+1) →
    (∃ i, 3 * 2^(k*(k+1)/2) ≤ i ∧ i < 2 * 2^((k+1)*(k+2)/2) ∧
      a i = r ∧ a (i+1) = r+1) →
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a ((2*r+1)*(q+1)-1) = 2*r+1 ∧ a ((2*r+1)*(q+1)) = 2*r+1

def H2 : Prop :=
  ∀ k r : ℕ, 300 < k → 2 ≤ k → 11 ≤ r → 2^k ≤ r → r < 2^(k+1) →
    (∃ i, 3 * 2^(k*(k+1)/2) ≤ i ∧ i < 2 * 2^((k+1)*(k+2)/2) ∧
      a i = r ∧ a (i+1) = r+1) →
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a ((2*r+1)*(q+1)-1) = 2*r+1 ∧ a ((2*r+1)*(q+1)) = 2*r+1

theorem main : H1 → H2 → OMA.R_oeis_a335898_R1_H1_R1.H2 := by
  intro h1 h2 k r
  by_cases hle : k ≤ 300
  · exact h1 k r hle
  · exact h2 k r (by omega)

end OMA.R_oeis_a335898_R1_H1_R1_H2_R1
