import OMAReductions.R_oeis_a028870_R1

namespace OMA.R_oeis_a028870_R1_H2_R1

/-- Certified prime witness `k = 2507` (`2507^2 - 2 = 6285047`). -/
def H1 : Prop :=
  ∃ k : ℕ, 2507 ≤ k ∧ (k ^ 2 - 2).Prime

/-- Tail above `2507` for primes of the form `k^2 - 2`. -/
def H2 : Prop :=
  ∀ M : ℕ, 2507 ≤ M → ∃ k : ℕ, M < k ∧ (k ^ 2 - 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a028870_R1.H2 := by
  intro h1 h2 M _
  by_cases hM : M < 2507
  · obtain ⟨k, hk, hp⟩ := h1
    exact ⟨k, by omega, hp⟩
  · exact h2 M (by omega)

end OMA.R_oeis_a028870_R1_H2_R1
