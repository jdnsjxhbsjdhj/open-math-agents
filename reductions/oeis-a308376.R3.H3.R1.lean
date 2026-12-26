import OMAReductions.R_oeis_a308376_R3

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a308376_R3_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 18 < p →
    ∃ x : ZMod p, x ≠ 0 ∧ ∃ t : ℕ, x.val + (x⁻¹).val = t * (t + 1) / 2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 18 < p →
    ∃ x : ZMod p, x ≠ 0 ∧ ∃ t : ℕ, x.val + (x⁻¹).val = t * (t + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a308376_R3.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a308376_R3_H3_R1
