import OMAReductions.R_oeis_a400414_R1

namespace OMA.R_oeis_a400414_R1_H2_R1

open OMA.S_oeis_a400414

/-- Every prime `p ≤ 13` reaches `11` under iteration of `advance`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 13 → ∃ k : ℕ, advance^[k] p = 11

/-- Every prime `p > 13` reaches `11` under iteration of `advance`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 13 < p → ∃ k : ℕ, advance^[k] p = 11

theorem main : H1 → H2 → OMA.R_oeis_a400414_R1.H2 := by
  intro h1 h2 p hp
  by_cases hle : p ≤ 13
  · exact h1 p hp hle
  · exact h2 p hp (by omega)

end OMA.R_oeis_a400414_R1_H2_R1
