import OMAReductions.R_oeis_a380974_R1

namespace OMA.R_oeis_a380974_R1_H2_R1

open OMA.S_oeis_a380974

/-- First periodic decade `167 ≤ m ≤ 1001` (`k = 0`, `t = 1000`), where the only two-digit-product solutions are `167, 334, 667, 1000, 1001`. -/
def H1 : Prop :=
  ∀ m : ℕ, 167 ≤ m → m ≤ 1001 → P m → ∃ k : ℕ, let t := 10 ^ (3 + k)
    m = (t + 2) / 6 ∨ m = (t + 2) / 3 ∨ m = (2 * t + 1) / 3 ∨ m = t ∨ m = t + 1

/-- Remaining range `1002 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1002 ≤ m → P m → ∃ k : ℕ, let t := 10 ^ (3 + k)
    m = (t + 2) / 6 ∨ m = (t + 2) / 3 ∨ m = (2 * t + 1) / 3 ∨ m = t ∨ m = t + 1

theorem main : H1 → H2 → OMA.R_oeis_a380974_R1.H2 := by
  intro h1 h2 m hm hp
  by_cases hle : m ≤ 1001
  · exact h1 m hm hle hp
  · exact h2 m (by omega) hp

end OMA.R_oeis_a380974_R1_H2_R1
