import OMAReductions.R_mo_350204_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_mo_350204_R1_H3_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Odd k → 9 ≤ k → ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ k + b ^ k) / (c ^ k + d ^ k)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Odd k → 9 ≤ k → ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ k + b ^ k) / (c ^ k + d ^ k)

theorem main : H1 → H2 → OMA.R_mo_350204_R1.H3 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_mo_350204_R1_H3_R1
