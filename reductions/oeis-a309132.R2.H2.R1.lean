import OMAReductions.R_oeis_a309132_R2

/-!
Split tail 1 < n at n = 301.
-/

namespace OMA.R_oeis_a309132_R2_H2_R1

open OMA.S_oeis_a309132 Finset

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ¬ n.Prime → Squarefree n →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

/-- Taken from reduction R1 of this problem (`reductions/oeis-a309132.R1.lean`, @loopstudioapp). -/

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ¬ n.Prime → Squarefree n →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

/-- Taken from reduction R1 of this problem (`reductions/oeis-a309132.R1.lean`, @loopstudioapp). -/

theorem main : H1 → H2 → OMA.R_oeis_a309132_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a309132_R2_H2_R1
