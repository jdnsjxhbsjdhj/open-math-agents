import OMAReductions.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a308247.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a308247.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai

/-!
Split H2 of oeis-a308247.R1.H2.R1.H2.R1.H2.R1 into its two single pairs.
H1 is the `(32, 51292187)` pair and H2 is the `(38, 186323681)` pair.
Together they give every pair in the list, which is the step.
-/

namespace OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The `(32, 51292187)` pair. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d < 51292187 →
    (∀ p < 32, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 32, ∃ y ∈ Nat.smoothNumbers 32, x = y + d ∧ x ≤ 4096 * 51292187

/-- The `(38, 186323681)` pair. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → d < 186323681 →
    (∀ p < 38, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 38, ∃ y ∈ Nat.smoothNumbers 38, x = y + d ∧ x ≤ 4096 * 186323681

theorem main : H1 → H2 → OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · intro d hd hlt hrough
    exact h1 d hd hlt hrough
  · intro d hd hlt hrough
    exact h2 d hd hlt hrough

end OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1_H2_R1
