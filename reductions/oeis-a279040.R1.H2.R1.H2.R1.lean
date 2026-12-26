import OMAReductions.R_oeis_a279040_R1_H2_R1

/-!
Split tail 2000000000000000000 < k at k = 2000000000000001000.
-/

namespace OMA.R_oeis_a279040_R1_H2_R1_H2_R1

open OMA.S_oeis_a279040

def H1 : Prop :=
  ∀ k : ℕ, 2000000000000000000 < k → k ≤ 2000000000000001000 → (∃ p : ℕ, p.Prime ∧ (2 * k - p).Prime) →
    ∃ q : ℕ, q.Prime ∧ (2 * k - q).Prime ∧ q ^ 2 < k

def H2 : Prop :=
  ∀ k : ℕ, 2000000000000001000 < k → (∃ p : ℕ, p.Prime ∧ (2 * k - p).Prime) →
    ∃ q : ℕ, q.Prime ∧ (2 * k - q).Prime ∧ q ^ 2 < k

theorem main : H1 → H2 → OMA.R_oeis_a279040_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2000000000000001000
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a279040_R1_H2_R1_H2_R1
