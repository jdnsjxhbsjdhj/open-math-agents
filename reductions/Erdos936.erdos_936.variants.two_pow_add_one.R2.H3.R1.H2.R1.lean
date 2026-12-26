import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1

/-!
Split H2 at bound = 300.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1_H2_R1

open Nat Filter

def H1 : Prop :=
  ∀ bound : ℕ, bound ≤ 300 → ∀ᶠ exponent : ℕ in atTop, exponent % 8 = 4 → 17 ∣ exponent →
    354689 ∣ exponent → 964754081 ∣ exponent →
    (∀ factor ∈ exponent.primeFactors, factor ≤ bound) →
    ∃ witness : ℕ, witness.Prime ∧ witness ∣ 2 ^ exponent + 1 ∧ ¬ witness ^ 2 ∣ 2 ^ exponent + 1

def H2 : Prop :=
  ∀ bound : ℕ, 300 < bound → ∀ᶠ exponent : ℕ in atTop, exponent % 8 = 4 → 17 ∣ exponent →
    354689 ∣ exponent → 964754081 ∣ exponent →
    (∀ factor ∈ exponent.primeFactors, factor ≤ bound) →
    ∃ witness : ℕ, witness.Prime ∧ witness ∣ 2 ^ exponent + 1 ∧ ¬ witness ^ 2 ∣ 2 ^ exponent + 1

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1.H2 := by
  intro h1 h2 bound
  by_cases hle : bound ≤ 300
  · exact h1 bound hle
  · exact h2 bound (by omega)

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1_H2_R1
