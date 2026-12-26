import OMAReductions.R_oeis_a308247_R1_H2_R1_H2_R1

-- Reduction oeis-a308247.R1.H2.R1.H2.R1.H2.R1 of step oeis-a308247.R1.H2.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai

/-!
Split H2 of oeis-a308247.R1.H2.R1.H2.R1 by its three pairs. H1 is the `(30, 10772123)` pair.
H2 is the same statement for the other two pairs. Together they give every pair
in the list, which is the step.
-/

namespace OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1

/-- The `(30, 10772123)` pair. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d < 10772123 →
    (∀ p < 30, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 30, ∃ y ∈ Nat.smoothNumbers 30, x = y + d ∧ x ≤ 4096 * 10772123

/-- The other two pairs. -/
def H2 : Prop :=
  ∀ s ∈ ([(32, 51292187), (38, 186323681)] :
      List (ℕ × ℕ)), ∀ d, 0 < d → d < s.2 →
    (∀ p < s.1, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers s.1, ∃ y ∈ Nat.smoothNumbers s.1, x = y + d ∧ x ≤ 4096 * s.2

theorem main : H1 → H2 → OMA.R_oeis_a308247_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · intro d hd hlt hrough
    exact h1 d hd hlt hrough
  · exact h2 (32, 51292187) (by simp)
  · exact h2 (38, 186323681) (by simp)

end OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1
