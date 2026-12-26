import OMAReductions.R_oeis_a046133_R1

namespace OMA.R_oeis_a046133_R1_H2_R1

/-- Certified prime pair `(2531, 2543)` differing by `12`. -/
def H1 : Prop :=
  ∃ p : ℕ, 2531 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 12)

/-- Tail above `2531` for prime pairs `(p, p + 12)`. -/
def H2 : Prop :=
  ∀ M : ℕ, 2531 ≤ M → ∃ p : ℕ, M < p ∧ Nat.Prime p ∧ Nat.Prime (p + 12)

theorem main : H1 → H2 → OMA.R_oeis_a046133_R1.H2 := by
  intro h1 h2 M _
  by_cases hM : M < 2531
  · obtain ⟨p, hp, h1p, h2p⟩ := h1
    exact ⟨p, by omega, h1p, h2p⟩
  · exact h2 M (by omega)

end OMA.R_oeis_a046133_R1_H2_R1
