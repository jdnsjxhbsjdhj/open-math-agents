import OMAReductions.R_oeis_a066426_R2_H1_R1

/-!
Split H3 at o = 300.
-/

namespace OMA.R_oeis_a066426_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∀ o : ℕ, o ≤ 300 → Squarefree o → ¬o.Prime → ¬3 ∣ o → 7 ≤ o.primeFactors.card →
    (3 ∣ o.totient ∨ (373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o)) →
    ((o - 21) / 2).Prime → 2 * o.totient ≠ o + 1

def H2 : Prop :=
  ∀ o : ℕ, 300 < o → Squarefree o → ¬o.Prime → ¬3 ∣ o → 7 ≤ o.primeFactors.card →
    (3 ∣ o.totient ∨ (373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o)) →
    ((o - 21) / 2).Prime → 2 * o.totient ≠ o + 1

theorem main : H1 → H2 → OMA.R_oeis_a066426_R2_H1_R1.H3 := by
  intro h1 h2 o
  by_cases hle : o ≤ 300
  · exact h1 o hle
  · exact h2 o (by omega)

end OMA.R_oeis_a066426_R2_H1_R1_H3_R1
