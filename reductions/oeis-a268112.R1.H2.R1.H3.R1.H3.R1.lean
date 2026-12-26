import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1

open Finset OMA.S_oeis_a268112

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 300 → p.Prime → 3511 < p → 1 ≤ k → 2*k+1 < p → (p:ℤ) ∣ (H k).num →
    (¬ (p:ℤ)^4 ∣ (H k).num) ∧ (¬ (p:ℤ)^4 ∣ (H (p-1-k)).num)

def H2 : Prop :=
  ∀ p k : ℕ, 300 < p → p.Prime → 3511 < p → 1 ≤ k → 2*k+1 < p → (p:ℤ) ∣ (H k).num →
    (¬ (p:ℤ)^4 ∣ (H k).num) ∧ (¬ (p:ℤ)^4 ∣ (H (p-1-k)).num)

theorem main : H1 → H2 → OMA.R_oeis_a268112_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 p k
  by_cases hle : p ≤ 300
  · exact h1 p k hle
  · exact h2 p k (by omega)

end OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1
