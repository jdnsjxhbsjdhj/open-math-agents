import OMAReductions.R_mo_301662_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_mo_301662_R1_H1_R1

def H1 : Prop :=
  ∀ d v : ℕ, d ≤ 300 → 2 ≤ d → 2 ≤ v →
    Nat.primeCounting ((d * v) ^ 2) ≠ Nat.primeCounting (d ^ 2) * v ^ 2

def H2 : Prop :=
  ∀ d v : ℕ, 300 < d → 2 ≤ d → 2 ≤ v →
    Nat.primeCounting ((d * v) ^ 2) ≠ Nat.primeCounting (d ^ 2) * v ^ 2

theorem main : H1 → H2 → OMA.R_mo_301662_R1.H1 := by
  intro h1 h2 d v
  by_cases hle : d ≤ 300
  · exact h1 d v hle
  · exact h2 d v (by omega)

end OMA.R_mo_301662_R1_H1_R1
