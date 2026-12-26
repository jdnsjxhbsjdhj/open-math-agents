import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1

/-!
Split tail 50000 < p at p = 51000.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 50000 < p → p ≤ 51000 → p.Prime → p % 4 = 1 →
    ∃ D : ℕ → ZMod p, D 0 = 1 ∧
      (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ZMod p) * D n + (-1 : ZMod p) ^ (n + 1)) ∧
      D (p - 1) ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 51000 < p → p.Prime → p % 4 = 1 →
    ∃ D : ℕ → ZMod p, D 0 = 1 ∧
      (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ZMod p) * D n + (-1 : ZMod p) ^ (n + 1)) ∧
      D (p - 1) ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 51000
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1_H2_R1
