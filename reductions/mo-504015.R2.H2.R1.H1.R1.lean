import OMAReductions.R_mo_504015_R2_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_mo_504015_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → q % 4 = 1 →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → q % 4 = 1 →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

theorem main : H1 → H2 → OMA.R_mo_504015_R2_H2_R1.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_mo_504015_R2_H2_R1_H1_R1
