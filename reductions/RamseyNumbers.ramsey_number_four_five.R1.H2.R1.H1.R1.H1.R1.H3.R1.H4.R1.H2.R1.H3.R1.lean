import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
Split the sixteen seven-vertex induced left-block cases of `H3` into four
groups of four graphs (`H1`..`H4`).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ p ∈ ([(7,236608),(7,332992),(7,368064),(7,396480)] : List (ℕ × ℕ)), ∀ rows : Fin p.1 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin p.1)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → p.2.testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H2 : Prop :=
  ∀ p ∈ ([(7,433344),(7,437696),(7,439488),(7,466056)] : List (ℕ × ℕ)), ∀ rows : Fin p.1 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin p.1)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → p.2.testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H3 : Prop :=
  ∀ p ∈ ([(7,472256),(7,494784),(7,496832),(7,498752)] : List (ℕ × ℕ)), ∀ rows : Fin p.1 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin p.1)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → p.2.testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H4 : Prop :=
  ∀ p ∈ ([(7,506944),(7,507840),(7,922816),(7,924864)] : List (ℕ × ℕ)), ∀ rows : Fin p.1 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin p.1)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → p.2.testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val*(j.val-1)/2+i.val) = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 p hp rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1 _ (List.mem_cons_self) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1 _ (List.mem_cons_of_mem _ List.mem_cons_self) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h2 _ (List.mem_cons_self) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h2 _ (List.mem_cons_of_mem _ List.mem_cons_self) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h3 _ (List.mem_cons_self) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h3 _ (List.mem_cons_of_mem _ List.mem_cons_self) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h3 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h3 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h4 _ (List.mem_cons_self) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h4 _ (List.mem_cons_of_mem _ List.mem_cons_self) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h4 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rows
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h4 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rows
  · cases hp

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
