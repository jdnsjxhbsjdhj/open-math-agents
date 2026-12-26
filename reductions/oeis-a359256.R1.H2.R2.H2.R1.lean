import OMAReductions.R_oeis_a359256_R1_H2_R2

/-!
Split tail 0 < d at d = 300.
-/

namespace OMA.R_oeis_a359256_R1_H2_R2_H2_R1

open OMA.S_oeis_a359256
open OMA.R_oeis_a359256_R1 (length_terms terms_succ a_eq mem_terms a_add_three a_one)
open OMA.S_oeis_a359256

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → ∀ B : ℕ, 1 < B → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∀ l r : ℕ, 0 < l → r ≤ B ^ (4 * t) → l + B ^ (2 * t) ≤ r →
      ∃ x : ℕ, d ∣ x ∧ l ≤ x ∧ x ≤ r ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∀ B : ℕ, 1 < B → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∀ l r : ℕ, 0 < l → r ≤ B ^ (4 * t) → l + B ^ (2 * t) ≤ r →
      ∃ x : ℕ, d ∣ x ∧ l ≤ x ∧ x ≤ r ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x

theorem main : H1 → H2 → OMA.R_oeis_a359256_R1_H2_R2.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 300
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_oeis_a359256_R1_H2_R2_H2_R1
