import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
Split the remaining two six-vertex induced left-block cases (`(6, 6208)` and
`(6, 14400)`) into individual fixed-graph gluing problems.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ rows : Fin 6 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 6)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (6208 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xacb96354eb266b51b2b6553699403b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H2 : Prop :=
  ∀ rows : Fin 6 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 6)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (14400 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xacb96354eb266b51b2b6553699403b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 p hp rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1 rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h2 rows
  · cases hp

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
