import OMAReductions.R_oeis_a308247_R1_H2_R1

-- Reduction oeis-a308247.R1.H2.R1.H2.R1 of step oeis-a308247.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai

/-!
Split H2 of oeis-a308247.R1.H2.R1 by its four pairs. H1 is the `(24, 2516509)` pair.
H2 is the same statement for the other three pairs. Together they give every pair
in the list, which is the step.
-/

namespace OMA.R_oeis_a308247_R1_H2_R1_H2_R1

/-- The `(24, 2516509)` pair. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d < 2516509 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y + d ∧ x ≤ 4096 * 2516509

/-- The other three pairs. -/
def H2 : Prop :=
  ∀ s ∈ ([(30, 10772123), (32, 51292187), (38, 186323681)] :
      List (ℕ × ℕ)), ∀ d, 0 < d → d < s.2 →
    (∀ p < s.1, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers s.1, ∃ y ∈ Nat.smoothNumbers s.1, x = y + d ∧ x ≤ 4096 * s.2

theorem main : H1 → H2 → OMA.R_oeis_a308247_R1_H2_R1.H2 := by
  intro h1 h2 s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · intro d hd hlt hrough
    exact h1 d hd hlt hrough
  · exact h2 (30, 10772123) (by simp)
  · exact h2 (32, 51292187) (by simp)
  · exact h2 (38, 186323681) (by simp)

end OMA.R_oeis_a308247_R1_H2_R1_H2_R1
