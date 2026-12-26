import OMAReductions.R_oeis_a066426_R2_H1_R1

/-!
Split H2 at o = 300.
-/

namespace OMA.R_oeis_a066426_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ o : ℕ, o ≤ 300 → Squarefree o → ¬o.Prime → o % 3 = 1 → 3 ∣ o.totient →
    7 ≤ o.primeFactors.card →
    (((o - 3) / 2).Prime ∨ ((o - 15) / 2).Prime) → 2 * o.totient + 1 ≠ o

def H2 : Prop :=
  ∀ o : ℕ, 300 < o → Squarefree o → ¬o.Prime → o % 3 = 1 → 3 ∣ o.totient →
    7 ≤ o.primeFactors.card →
    (((o - 3) / 2).Prime ∨ ((o - 15) / 2).Prime) → 2 * o.totient + 1 ≠ o

theorem main : H1 → H2 → OMA.R_oeis_a066426_R2_H1_R1.H2 := by
  intro h1 h2 o
  by_cases hle : o ≤ 300
  · exact h1 o hle
  · exact h2 o (by omega)

end OMA.R_oeis_a066426_R2_H1_R1_H2_R1
