import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
Split group 2 ([433344, 437696, 439488, 466056]) of seven-vertex induced left-block cases into
individual fixed-graph gluing problems (`H1`..`H4`).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ rows : Fin 7 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 7)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (433344 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xacb96354eb266b51b2b6553699403b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H2 : Prop :=
  ∀ rows : Fin 7 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 7)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (437696 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xacb96354eb266b51b2b6553699403b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H3 : Prop :=
  ∀ rows : Fin 7 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 7)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (439488 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xacb96354eb266b51b2b6553699403b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H4 : Prop :=
  ∀ rows : Fin 7 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 7)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (466056 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xacb96354eb266b51b2b6553699403b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 p hp rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1 rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h2 rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h3 rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h4 rows
  · cases hp

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
