import OMAReductions.R_oeis_a081169_R2_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a081169_R2_H1_R1_H2_R1

open OMA.S_oeis_a081169

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 300 → 1 ≤ m → 0 < p → (tmap^[p]) m = m → m ∈ loopEntries

def H2 : Prop :=
  ∀ m p : ℕ, 300 < m → 1 ≤ m → 0 < p → (tmap^[p]) m = m → m ∈ loopEntries

theorem main : H1 → H2 → OMA.R_oeis_a081169_R2_H1_R1.H2 := by
  intro h1 h2 m p
  by_cases hle : m ≤ 300
  · exact h1 m p hle
  · exact h2 m p (by omega)

end OMA.R_oeis_a081169_R2_H1_R1_H2_R1
