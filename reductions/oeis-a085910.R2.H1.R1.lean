import OMAReductions.R_oeis_a085910_R2

/-!
Split H1 at d = 300.
-/

namespace OMA.R_oeis_a085910_R2_H1_R1

open OMA.S_oeis_a085910

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → ∀ h : {i : ℕ | 1 ≤ i ∧ primeGap i = d}.Finite, h.toFinset.card ≠ 1

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∀ h : {i : ℕ | 1 ≤ i ∧ primeGap i = d}.Finite, h.toFinset.card ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a085910_R2.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_oeis_a085910_R2_H1_R1
