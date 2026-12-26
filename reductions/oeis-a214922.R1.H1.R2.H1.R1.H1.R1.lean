import OMAReductions.R_oeis_a214922_R1_H1_R2_H1_R1

/-!
Split H1 interval 4000000 ≤ m at m = 2002000000.
-/

namespace OMA.R_oeis_a214922_R1_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 4000000 ≤ m → m ≤ 2002000000 → m < 4000000000 → m % 8 = 1 →
    ∃ t : ℕ, (2 * t) ^ 3 ≤ m ∧
      ∀ p ∈ (m - (2 * t) ^ 3).primeFactors, p % 4 = 3 →
        Even (padicValNat p (m - (2 * t) ^ 3))

def H2 : Prop :=
  ∀ m : ℕ, 2002000000 < m → m < 4000000000 → m % 8 = 1 →
    ∃ t : ℕ, (2 * t) ^ 3 ≤ m ∧
      ∀ p ∈ (m - (2 * t) ^ 3).primeFactors, p % 4 = 3 →
        Even (padicValNat p (m - (2 * t) ^ 3))

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 2002000000
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a214922_R1_H1_R2_H1_R1_H1_R1
