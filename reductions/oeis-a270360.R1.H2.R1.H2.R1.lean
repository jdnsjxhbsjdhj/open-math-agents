import OMAReductions.R_oeis_a270360_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a270360.R1.H2.R1 at K = 6; witness n = 7. -/

namespace OMA.R_oeis_a270360_R1_H2_R1_H2_R1

def H1 : Prop := ∀ K : ℕ, 2 < K → K ≤ 6 → ∃ n > K, n.Prime ∧ Odd n ∧
    ∀ q : ℕ, q.Prime → q ≤ 10 ^ n.sqrt → q % (2 * n) = 1 →
      (q % 40 = 1 ∨ q % 40 = 9 ∨ q % 40 = 31 ∨ q % 40 = 39) → ¬ q ∣ 2 ^ n - 1

def H2 : Prop := ∀ K : ℕ, 6 < K → ∃ n > K, n.Prime ∧ Odd n ∧
    ∀ q : ℕ, q.Prime → q ≤ 10 ^ n.sqrt → q % (2 * n) = 1 →
      (q % 40 = 1 ∨ q % 40 = 9 ∨ q % 40 = 31 ∨ q % 40 = 39) → ¬ q ∣ 2 ^ n - 1

theorem H1_holds : H1 := by
  intro K hlo hhi
  refine ⟨7, by omega, by norm_num, ⟨3, rfl⟩, ?_⟩
  intro q hq hqle hqmod hq40
  have hsq : Nat.sqrt 7 = 2 := by
    have h1 : 2 ≤ Nat.sqrt 7 := Nat.le_sqrt.mpr (by norm_num)
    have h2 : Nat.sqrt 7 < 3 := Nat.sqrt_lt'.mpr (by norm_num)
    omega
  rw [hsq] at hqle
  have hq2 : 2 ≤ q := hq.two_le
  have hq100 : q ≤ 100 := by norm_num at hqle; exact hqle
  interval_cases q <;> revert hq hqmod hq40 <;> decide

theorem main : H1 → H2 → OMA.R_oeis_a270360_R1_H2_R1.H2 := by
  intro h1 h2 K hlo
  by_cases hle : K ≤ 6
  · exact h1 K hlo hle
  · exact h2 K (by omega)

end OMA.R_oeis_a270360_R1_H2_R1_H2_R1
