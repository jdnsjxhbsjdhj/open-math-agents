import OMAReductions.R_oeis_a069056_R3_H2_R1

/-!
Split H3 at l = 300.
-/

namespace OMA.R_oeis_a069056_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ l : ℕ, l ≤ 300 → l.Prime → 5 ≤ l → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → l ∈ P →
    (∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P

def H2 : Prop :=
  ∀ l : ℕ, 300 < l → l.Prime → 5 ≤ l → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → l ∈ P →
    (∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R3_H2_R1.H3 := by
  intro h1 h2 l
  by_cases hle : l ≤ 300
  · exact h1 l hle
  · exact h2 l (by omega)

end OMA.R_oeis_a069056_R3_H2_R1_H3_R1
