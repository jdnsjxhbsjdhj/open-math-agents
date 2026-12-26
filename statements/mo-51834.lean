import Mathlib

/-!
# Collapse of a typed hierarchy of choice

Source: https://mathoverflow.net/questions/51834
Credit: @Kay0k1

A membership structure (U, E) with an increasing hierarchy of levels of sets, where families
living at level n receive choice sets at level n+1. If a higher level creates no new subsets of
lower-level sets, then every level already satisfies choice.
-/

namespace OMA.S_mo_51834

def Transversal {U : Type} (E : U → U → Prop) (L : U → Prop) (C F : U) : Prop :=
  ∀ X, L X → E X F → ∃! z, L z ∧ E z X ∧ E z C

def Admissible {U : Type} (E : U → U → Prop) (L : U → Prop) (F : U) : Prop :=
  L F ∧ (∀ X, E X F → ∃ z, E z X) ∧
    (∀ X Y z, E X F → E Y F → E z X → E z Y → X = Y)

def ChoiceSet {U : Type} (E : U → U → Prop) (L : U → Prop) (C F : U) : Prop :=
  L C ∧ Transversal E L C F ∧ ∀ z, E z C → ∃ X, E X F ∧ E z X

theorem main :
    ∀ (U : Type) (E : U → U → Prop) (L : ℕ → U → Prop),
      (∀ n x, L n x → L (n + 1) x) →
      (∀ n x y, E x y → L n y → L n x) →
      (∀ n F, Admissible E (L n) F → ∃ C, ChoiceSet E (L (n + 1)) C F) →
      (∀ F, Admissible E (fun x => ∃ n, L n x) F →
        ∃ C, ChoiceSet E (fun x => ∃ n, L n x) C F) ∧
      (∀ n,
        (∀ F, L n F → ∃ u, L n u ∧ ∀ X z, E X F → E z X → E z u) →
        (∀ C u, L (n + 1) C → L n u → (∀ z, E z C → E z u) → L n C) →
        ∀ F, Admissible E (L n) F → ∃ C, ChoiceSet E (L n) C F) := by
  sorry

end OMA.S_mo_51834
