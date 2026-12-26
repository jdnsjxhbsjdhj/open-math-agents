import OMAReductions.R_oeis_a007366_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a007366_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a007366_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n.Coprime 30 → Squarefree n → 10 ^ 10807 < n →
    ¬ ∀ p : ℕ, p.Prime → (p ∣ n ↔ 5 < p ∧ p - 1 ∣ 200 * n)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n.Coprime 30 → Squarefree n → 10 ^ 10807 < n →
    ¬ ∀ p : ℕ, p.Prime → (p ∣ n ↔ 5 < p ∧ p - 1 ∣ 200 * n)

theorem main : H1 → H2 → OMA.R_oeis_a007366_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a007366_R1_H2_R1_H2_R1_H2_R1
