import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R2 of step
-- opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H1.R1.H2

/-!
# The two exceptional fibres, with rareness carried in

Same split as `…H1.R1.H2.R1` (the canonical fibre `{0}` and the canonical fibre `{0, 1}`), but each
branch is stated in contradiction form: the hypothesis may assume that **no** element of the ground
set is abundant, and has only to derive `False`.  The parent step's goal is a bare existential, so
`by_contra` makes that rareness available for free; `…H1.R1.H2.R1` throws it away, which leaves both
of its hypotheses strictly stronger than the step needs.

* `H1`: no union-closed family without singletons or pairs, with a three-element member whose fibre
  over `Y` traces exactly `insert univ {0}.powerset`, has every element rare.
* `H2`: the same for the fibre `insert univ {0, 1}.powerset`.
-/

namespace OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R2

open Finset

private lemma frequent {α : Type} [DecidableEq α] (F : Finset (Finset α)) (z : α)
    (closed : ∀ S ∈ F, z ∉ S → insert z S ∈ F) :
    F.card ≤ 2 * (F.filter (fun S => z ∈ S)).card := by
  have bound : (F.filter (fun S => z ∉ S)).card ≤ (F.filter (fun S => z ∈ S)).card := by
    apply Finset.card_le_card_of_injOn (fun S => insert z S)
    · intro S hS
      obtain ⟨h, hs⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨closed S h hs, mem_insert_self _ _⟩
    · intro S hS T hT eq
      have h := congrArg (fun U : Finset α => U.erase z) eq
      simpa only [erase_insert (mem_filter.mp hS).2, erase_insert (mem_filter.mp hT).2] using h
  have total := F.card_filter_add_card_filter_not (fun S => z ∈ S)
  omega

/-- The exceptional configuration with canonical fibre `insert univ J.powerset`, in contradiction
form: every element rare is impossible. -/
private def Rare (J : Finset (Fin 3)) : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∀ (x : Fin 3 ↪ α), Finset.univ.map x ∈ F →
    ∀ Y : Finset α, Y ∈ F → 3 ≤ Y.card → Disjoint Y (Finset.univ.map x) →
      insert (x 0) Y ∈ F → insert (x 2) Y ∉ F →
      ((F.filter (fun S => S \ univ.map x = Y)).image
        (fun S => univ.filter (fun i => x i ∈ S))) = insert univ J.powerset →
      (∃ A ∈ F, x 0 ∉ A ∧ insert (x 0) A ∉ F ∧ ¬ Y ⊆ A) →
      (∀ z : α, 2 * (F.filter (fun S => z ∈ S)).card < F.card) →
      False

def H1 : Prop := Rare {0}

def H2 : Prop := Rare {0, 1}

theorem main : H1 → H2 → OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro one two α inst F ne union sizes mixed x hx Y hY big dis ins miss trace
  by_contra rare
  push Not at rare
  by_cases good : ∀ S ∈ F, x 0 ∉ S → insert (x 0) S ∈ F
  · exact absurd (frequent F (x 0) good) (by simpa using rare (x 0))
  push Not at good
  obtain ⟨A, ha, out, bad⟩ := good
  have gap : ¬ Y ⊆ A := by
    intro sub
    have u := union _ ins A ha
    rw [insert_union, union_eq_right.mpr sub] at u
    exact bad u
  rcases trace with h | h
  · exact one α F ne union sizes mixed x hx Y hY big dis ins miss h ⟨A, ha, out, bad, gap⟩ rare
  · exact two α F ne union sizes mixed x hx Y hY big dis ins miss h ⟨A, ha, out, bad, gap⟩ rare

end OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R2
