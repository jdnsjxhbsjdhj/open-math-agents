import OMAReductions.R_oeis_a022008_R1

namespace OMA.R_oeis_a022008_R1_H2_R1

/-- Explicit prime sextuple at `p = 1091257`, discharging all thresholds `1000 ≤ M < 1091257`. -/
def H1 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → M < 1091257 →
    ∃ p : ℕ, M < p ∧ (Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6) ∧
      Nat.Prime (p + 10) ∧ Nat.Prime (p + 12) ∧ Nat.Prime (p + 16))

/-- Prime sextuple tail above `M ≥ 1091257`. -/
def H2 : Prop :=
  ∀ M : ℕ, 1091257 ≤ M →
    ∃ p : ℕ, M < p ∧ (Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6) ∧
      Nat.Prime (p + 10) ∧ Nat.Prime (p + 12) ∧ Nat.Prime (p + 16))

theorem main : H1 → H2 → OMA.R_oeis_a022008_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 1091257
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a022008_R1_H2_R1
