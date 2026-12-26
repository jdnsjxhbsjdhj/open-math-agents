import OMAReductions.R_oeis_a049488_R1

namespace OMA.R_oeis_a049488_R1_H2_R1

/-- Certified prime pair `(2593, 2609)` differing by `16`. -/
def H1 : Prop :=
  ∃ p : ℕ, 2593 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 16)

/-- Tail above `2593` for prime pairs `(p, p + 16)`. -/
def H2 : Prop :=
  ∀ M : ℕ, 2593 ≤ M → ∃ p : ℕ, M < p ∧ Nat.Prime p ∧ Nat.Prime (p + 16)

theorem main : H1 → H2 → OMA.R_oeis_a049488_R1.H2 := by
  intro h1 h2 M _
  by_cases hM : M < 2593
  · obtain ⟨p, hp, h1p, h2p⟩ := h1
    exact ⟨p, by omega, h1p, h2p⟩
  · exact h2 M (by omega)

end OMA.R_oeis_a049488_R1_H2_R1
