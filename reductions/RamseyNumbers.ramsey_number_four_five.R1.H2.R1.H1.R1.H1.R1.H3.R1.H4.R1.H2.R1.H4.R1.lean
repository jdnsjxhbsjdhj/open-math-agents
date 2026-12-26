import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
Split the four eight-vertex induced left-block cases of `H4` into individual
fixed-graph gluing problems (`H1`: 31956160, `H2`: 31960512, `H3`: 59186376,
`H4`: 59227328).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ rows : Fin 8 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (31956160 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H2 : Prop :=
  ∀ rows : Fin 8 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (31960512 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H3 : Prop :=
  ∀ rows : Fin 8 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (59186376 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H4 : Prop :=
  ∀ rows : Fin 8 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → (59227328 : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
