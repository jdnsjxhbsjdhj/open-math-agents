import OMAReductions.R_mo_273976_R1_H2_R2_H2_R1

/-!
Split H2 at exp = 300.
-/

namespace OMA.R_mo_273976_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ exp divisor factor : ℕ, exp ≤ 300 → exp.Prime → 3 ≤ exp → divisor.Prime → factor.Prime →
    divisor ≠ factor → divisor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    factor ^ 3 ∣ 2 ^ (factor - 1) - 1 →
    3 ≤ orderOf (factor : ZMod divisor) →
    ¬ factor ^ orderOf (factor : ZMod divisor) ∣ 2 ^ exp - 1

def H2 : Prop :=
  ∀ exp divisor factor : ℕ, 300 < exp → exp.Prime → 3 ≤ exp → divisor.Prime → factor.Prime →
    divisor ≠ factor → divisor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    factor ^ 3 ∣ 2 ^ (factor - 1) - 1 →
    3 ≤ orderOf (factor : ZMod divisor) →
    ¬ factor ^ orderOf (factor : ZMod divisor) ∣ 2 ^ exp - 1

theorem main : H1 → H2 → OMA.R_mo_273976_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 exp divisor factor
  by_cases h : exp ≤ 300
  · exact h1 exp divisor factor h
  · exact h2 exp divisor factor (Nat.lt_of_not_ge h)

end OMA.R_mo_273976_R1_H2_R2_H2_R1_H2_R1
