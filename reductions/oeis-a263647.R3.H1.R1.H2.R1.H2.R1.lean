import OMAReductions.R_oeis_a263647_R3_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a263647_R3_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ threshold : ℕ, 17 ≤ threshold → threshold < 19 → ∃ power : ℕ, power.Prime ∧ threshold < power ∧
    ∀ divisor : ℕ, divisor.Prime → divisor ≤ power ^ 2 →
      ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)

def H2 : Prop := ∀ threshold : ℕ, 19 ≤ threshold → ∃ power : ℕ, power.Prime ∧ threshold < power ∧
    ∀ divisor : ℕ, divisor.Prime → divisor ≤ power ^ 2 →
      ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)

theorem H1_holds : H1 := by
  intro threshold hlo hhi
  refine ⟨19, by norm_num, hhi, ?_⟩
  intro divisor hdp hle hboth
  have h1 : divisor ∣ 2 ^ 19 - 1 := hboth.1
  have h2 : divisor ∣ 3 ^ 19 - 1 := hboth.2
  have hg : divisor ∣ Nat.gcd (2 ^ 19 - 1) (3 ^ 19 - 1) := Nat.dvd_gcd h1 h2
  have : Nat.gcd (2 ^ 19 - 1) (3 ^ 19 - 1) = 1 := by norm_num
  rw [this] at hg
  exact hdp.ne_one (Nat.dvd_one.mp hg)

theorem main : H1 → H2 → OMA.R_oeis_a263647_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 threshold hM
  by_cases hlt : threshold < 19
  · exact h1 threshold hM hlt
  · exact h2 threshold (by omega)

end OMA.R_oeis_a263647_R3_H1_R1_H2_R1_H2_R1
