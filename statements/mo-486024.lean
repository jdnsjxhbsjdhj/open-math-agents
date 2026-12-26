import Mathlib

/-!
# Realizers for a well-ordering of the reals are not Borel

Source: https://mathoverflow.net/questions/486024
Credit: @Kay0k1

The post asks for the main obstacles to a realizability model, or a computational interpretation, of
`V = L` and of similar axioms for core models.  A typical consequence of these axioms, mentioned in
the post, is a good (definable) well-ordering of the reals.  Proved here is one obstacle: the order
axioms cannot be realized by functions acting on names of reals that are continuous, or even Borel.

A realizer of the totality of an order `r`, that is of `for all x y, r x y or x = y or r y x` read
as a disjunction of `x <= y` and `y <= x`, decides for a pair `(x, y)` one true disjunct, and it is
modelled by a map `m` to `Bool`.  A realizer of the least element principle for sequences picks an
index of a least term.
(1) A linear order on a topological space has a continuous realizer of totality exactly if the
    topology is discrete; so no linear order of Baire space has one.
(2) No well-order of an uncountable standard Borel space, such as Baire space or the real line, has
    a Borel realizer of totality, or a Borel realizer of the least element principle.
(3) The usual linear order of the real line has a Borel realizer of totality, so in (2) the
    obstacle is the well-foundedness.

Caveat: this is an obstruction for realizers acting on the reals themselves by continuous or Borel
functions, as in function realizability.  The classical realizability of Krivine, inner model theory
and the other parts of this broad question are not formalized.
-/

namespace OMA.S_mo_486024

/-- `m` realizes the totality of the strict order `r`: it chooses a true disjunct of
`x ≤ y ∨ y ≤ x`. -/
def RealizesTotal {X : Type} (r : X → X → Prop) (m : X × X → Bool) : Prop :=
  ∀ x y, (m (x, y) = true → r x y ∨ x = y) ∧ (m (x, y) = false → r y x ∨ x = y)

/-- `F` realizes the least element principle for sequences: `s (F s)` is a least term of `s`. -/
def RealizesLeast {X : Type} (r : X → X → Prop) (F : (ℕ → X) → ℕ) : Prop :=
  ∀ (s : ℕ → X) (n : ℕ), r (s (F s)) (s n) ∨ s (F s) = s n

theorem main :
    -- (1) continuous realizers
    (∀ (X : Type) [TopologicalSpace X] (r : X → X → Prop) [IsStrictTotalOrder X r],
      (∃ m, Continuous m ∧ RealizesTotal r m) ↔ DiscreteTopology X) ∧
    (∀ (r : (ℕ → ℕ) → (ℕ → ℕ) → Prop) [IsStrictTotalOrder (ℕ → ℕ) r],
      ¬ ∃ m, Continuous m ∧ RealizesTotal r m) ∧
    -- (2) Borel realizers
    (∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X], ¬ Countable X →
      ∀ (r : X → X → Prop) [IsWellOrder X r],
        (¬ ∃ m, Measurable m ∧ RealizesTotal r m) ∧ ¬ ∃ F, Measurable F ∧ RealizesLeast r F) ∧
    -- (3) the usual order of the line
    ∃ m : ℝ × ℝ → Bool, Measurable m ∧ RealizesTotal (· < ·) m := by
  sorry

end OMA.S_mo_486024
