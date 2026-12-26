import OMAReductions.R_oeis_a392732_R1

/-!
Split H2 at c = 0.
-/

namespace OMA.R_oeis_a392732_R1_H2_R1

open OMA.S_oeis_a392732

def H1 : Prop :=
  ∀ c : ℤ, c ≤ 0 → 1 < |c| → ¬ c % 8 = 3 → ¬ (-c) % 8 = 3 →
    ∀ n : ℕ, (c.natAbs + 1 < n) → (D c n).Prime

def H2 : Prop :=
  ∀ c : ℤ, 0 < c → 1 < |c| → ¬ c % 8 = 3 → ¬ (-c) % 8 = 3 →
    ∀ n : ℕ, (c.natAbs + 1 < n) → (D c n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a392732_R1.H2 := by
  intro h1 h2 c
  by_cases hle : c ≤ 0
  · exact h1 c hle
  · exact h2 c (by omega)

end OMA.R_oeis_a392732_R1_H2_R1
