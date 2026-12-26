import OMAReductions.R_oeis_a066426_R2_H2_R1

/-!
Split H2 at o = 300.
-/

namespace OMA.R_oeis_a066426_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ o : ℕ, o ≤ 300 → Squarefree o → o % 6 = 5 →
    (∀ p ∈ o.primeFactors, p % 6 = 5 ∧ (5 ∣ o → p % 5 ≠ 1)) →
    ((5 ∣ o ∧ 373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o) ∨
      (¬5 ∣ o ∧ 514 ≤ o.primeFactors.card ∧ 10 ^ 1752 < o)) →
    (((o + 3) / 2).Prime ∨ ((o + 15) / 2).Prime) →
    2 * o.totient + 3 ≠ o

def H2 : Prop :=
  ∀ o : ℕ, 300 < o → Squarefree o → o % 6 = 5 →
    (∀ p ∈ o.primeFactors, p % 6 = 5 ∧ (5 ∣ o → p % 5 ≠ 1)) →
    ((5 ∣ o ∧ 373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o) ∨
      (¬5 ∣ o ∧ 514 ≤ o.primeFactors.card ∧ 10 ^ 1752 < o)) →
    (((o + 3) / 2).Prime ∨ ((o + 15) / 2).Prime) →
    2 * o.totient + 3 ≠ o

theorem main : H1 → H2 → OMA.R_oeis_a066426_R2_H2_R1.H2 := by
  intro h1 h2 o
  by_cases hle : o ≤ 300
  · exact h1 o hle
  · exact h2 o (by omega)

end OMA.R_oeis_a066426_R2_H2_R1_H2_R1
