import OMAReductions.R_oeis_a390352_R1

/-!
Split H3 interval 1 < m at m = 301.
-/

namespace OMA.R_oeis_a390352_R1_H3_R1

open OMA.S_oeis_a390352

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 301 → Odd m → ∀ a b : ℕ, Odd a → Odd b →
    ∃ p ∈ P m, ∃ q ∈ P m, (a : ℚ) / b = (p : ℚ) / q

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → Odd m → ∀ a b : ℕ, Odd a → Odd b →
    ∃ p ∈ P m, ∃ q ∈ P m, (a : ℚ) / b = (p : ℚ) / q

theorem main : H1 → H2 → OMA.R_oeis_a390352_R1.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a390352_R1_H3_R1
