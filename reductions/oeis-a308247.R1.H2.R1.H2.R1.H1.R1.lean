import OMAReductions.R_oeis_a308247_R1_H2_R1_H2_R1

/-!
Split the `(24, 2516509)` coverage range `0 < d < 2516509` into four disjoint
sub-ranges at multiples of 30 (`629130`, `1258260`, `1887390`) so each child
certificate fits comfortably under the 512 KiB proof size limit.
-/

namespace OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H1_R1

/-- First quarter: `0 < d < 629130`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d < 629130 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y + d ∧ x ≤ 4096 * 2516509

/-- Second quarter: `629130 ≤ d < 1258260`. -/
def H2 : Prop :=
  ∀ d : ℕ, 629130 ≤ d → d < 1258260 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y + d ∧ x ≤ 4096 * 2516509

/-- Third quarter: `1258260 ≤ d < 1887390`. -/
def H3 : Prop :=
  ∀ d : ℕ, 1258260 ≤ d → d < 1887390 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y + d ∧ x ≤ 4096 * 2516509

/-- Fourth quarter: `1887390 ≤ d < 2516509`. -/
def H4 : Prop :=
  ∀ d : ℕ, 1887390 ≤ d → d < 2516509 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y + d ∧ x ≤ 4096 * 2516509

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a308247_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 d hd hlt hrough
  by_cases c1 : d < 629130
  · exact h1 d hd c1 hrough
  · by_cases c2 : d < 1258260
    · exact h2 d (Nat.le_of_not_lt c1) c2 hrough
    · by_cases c3 : d < 1887390
      · exact h3 d (Nat.le_of_not_lt c2) c3 hrough
      · exact h4 d (Nat.le_of_not_lt c3) hlt hrough

end OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H1_R1
