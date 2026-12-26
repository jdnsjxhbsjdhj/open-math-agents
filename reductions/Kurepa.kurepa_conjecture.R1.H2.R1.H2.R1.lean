import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1

/-!
Split tail 50000 < p at p = 51000.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1

open Kurepa Finset

def H1 : Prop :=
  ∀ p : ℕ, 50000 < p → p ≤ 51000 → p.Prime → p % 4 = 3 →
    (∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 51000 < p → p.Prime → p % 4 = 3 →
    (∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 51000
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1
