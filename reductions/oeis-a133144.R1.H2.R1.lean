import OMAReductions.R_oeis_a133144_R1

/-!
Split tail 100 ≤ n at n = 400.
-/

namespace OMA.R_oeis_a133144_R1_H2_R1

open OMA.S_oeis_a133144

def H1 : Prop :=
  ∀ n : ℕ, 100 ≤ n → n ≤ 400 → ¬ 10 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) →
    powerback n ≠ n → n ≠ 175 → ∃ k : ℕ, powerback^[k + 1] n < n

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ¬ 10 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) →
    powerback n ≠ n → n ≠ 175 → ∃ k : ℕ, powerback^[k + 1] n < n

theorem main : H1 → H2 → OMA.R_oeis_a133144_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a133144_R1_H2_R1
