import OMAReductions.R_oeis_a233341_R1

/-!
Split tail 1 ≤ d at d = 301.
-/

namespace OMA.R_oeis_a233341_R1_H2_R1

open OMA.S_oeis_a233341

def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 301 → Even d → d ≠ 2 →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite

def H2 : Prop :=
  ∀ d : ℕ, 301 < d → Even d → d ≠ 2 →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a233341_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 301
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_oeis_a233341_R1_H2_R1
