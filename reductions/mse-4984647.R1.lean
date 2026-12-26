import OMAStatements.S_mse_4984647

namespace OMA.R_mse_4984647_R1

-- Credit: @bigdegenenergy.

/-- Finite range: a search for a witness can be restricted to `b < 500`. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ 5000 → ¬ IsSquare a →
    ∃ b : ℕ, b < 500 ∧ b ^ 2 ≤ a ^ 3 ∧ (a ^ 3 - b ^ 2).Prime

/-- The complementary, unbounded range. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → 5000 < a → ¬ IsSquare a →
    ∃ b p : ℕ, p.Prime ∧ b ^ 2 + p = a ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_mse_4984647.main := by
  intro h1 h2 a ha hs
  by_cases hb : a ≤ 5000
  · obtain ⟨b, _, hle, hp⟩ := h1 a ha hb hs
    exact ⟨b, a ^ 3 - b ^ 2, hp, Nat.add_sub_of_le hle⟩
  · exact h2 a ha (lt_of_not_ge hb) hs

end OMA.R_mse_4984647_R1
