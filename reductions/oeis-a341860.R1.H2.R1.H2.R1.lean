import OMAReductions.R_oeis_a341860_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a341860_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → 0 < e → 1000 < p^e →
    (¬ ∃ T : Finset ℕ, p ∈ T ∧ ∀ r ∈ T, r.Prime ∧ r-1 ∣ 2 * ∏ s ∈ T, s) →
    ∃ S : Finset ℕ,
      (∀ r ∈ S, r.Prime ∧ r-1 ∣ 2 * p^e * ∏ s ∈ S, s) ∧
      ∃ q ∈ S, p^e ∣ q-1

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p.Prime → p ≠ 2 → 0 < e → 1000 < p^e →
    (¬ ∃ T : Finset ℕ, p ∈ T ∧ ∀ r ∈ T, r.Prime ∧ r-1 ∣ 2 * ∏ s ∈ T, s) →
    ∃ S : Finset ℕ,
      (∀ r ∈ S, r.Prime ∧ r-1 ∣ 2 * p^e * ∏ s ∈ S, s) ∧
      ∃ q ∈ S, p^e ∣ q-1

theorem main : H1 → H2 → OMA.R_oeis_a341860_R1_H2_R1.H2 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_oeis_a341860_R1_H2_R1_H2_R1
