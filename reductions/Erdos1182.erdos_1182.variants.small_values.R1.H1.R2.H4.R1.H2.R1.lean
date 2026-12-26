import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Cut of the 11-vertex template embeddings by the minimum degree of the host and by its independence number.
For a vertex `v` of small degree the non-neighbours of `v` avoid the 10-vertex template, and there are few such graphs. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1

open SimpleGraph

/-- A triangle-free host on 21 vertices without the template has minimum degree at least five. -/
def H1 : Prop :=
  ∀ mask ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ),
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j : Fin 11, i ≠ j →
      mask.testBit ((min i j).val * 11 + (max i j).val) = false → ¬ C.Adj (f i) (f j)) →
    (∀ v, ∃ S : Finset (Fin 21), S.card = 5 ∧ ∀ w ∈ S, C.Adj v w)

/-- A host without the template and with minimum degree at least five has minimum degree at least six. -/
def H2 : Prop :=
  ∀ mask ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ),
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j : Fin 11, i ≠ j →
      mask.testBit ((min i j).val * 11 + (max i j).val) = false → ¬ C.Adj (f i) (f j)) →
    (∀ v, ∃ S : Finset (Fin 21), S.card = 5 ∧ ∀ w ∈ S, C.Adj v w) →
    (∀ v, ∃ S : Finset (Fin 21), S.card = 6 ∧ ∀ w ∈ S, C.Adj v w)

/-- A host without the template and with minimum degree at least six has no independent set of size seven. -/
def H3 : Prop :=
  ∀ mask ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ),
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j : Fin 11, i ≠ j →
      mask.testBit ((min i j).val * 11 + (max i j).val) = false → ¬ C.Adj (f i) (f j)) →
    (∀ v, ∃ S : Finset (Fin 21), S.card = 6 ∧ ∀ w ∈ S, C.Adj v w) →
    (∀ I : Finset (Fin 21), I.card = 7 → ∃ a ∈ I, ∃ b ∈ I, C.Adj a b)

/-- There is no host without the template that has minimum degree at least six and no independent set of size seven. -/
def H4 : Prop :=
  ∀ mask ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ),
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j : Fin 11, i ≠ j →
      mask.testBit ((min i j).val * 11 + (max i j).val) = false → ¬ C.Adj (f i) (f j)) →
    (∀ v, ∃ S : Finset (Fin 21), S.card = 6 ∧ ∀ w ∈ S, C.Adj v w) →
    (∀ I : Finset (Fin 21), I.card = 7 → ∃ a ∈ I, ∃ b ∈ I, C.Adj a b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4 mask hm C ht
  by_contra no
  have d5 := h1 mask hm C ht no
  have d6 := h2 mask hm C ht no d5
  exact h4 mask hm C ht no d6 (h3 mask hm C ht no d6)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1
