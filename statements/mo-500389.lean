import Mathlib

/-!
# Amoeba forcing is sigma-n-linked and generic amoebas make sets measurable

Source: https://mathoverflow.net/questions/500389
Credit: @Kay0k1

The post asks whether measurability of all boldface Sigma-1-3 sets can be forced without collapsing aleph_1 when aleph_1 is
inaccessible to the reals, and, in the postscript, about absoluteness for amoeba forcing. The theorem
establishes in ZFC the facts about amoeba forcing on which such an attempt rests.

Part 1: for every n the amoeba poset is a countable union of n-linked pieces.
Part 2: hence a name for a function on the natural numbers has countably many possible values, so
aleph_1 is preserved.
Part 3: each null set is covered by some extension of any condition.
Part 4: if directed sets of amoeba conditions exist for families of dense sets indexed by I, then the union of any family of
Lebesgue measurable sets indexed by I is Lebesgue measurable. For I of size aleph_1 this gives measurability of all
boldface Sigma-1-2 sets, since these are unions of aleph_1 many Borel sets.

Conventions. Conditions of Amoeba e are the open sets of reals of measure below e, and larger sets are stronger.
Lebesgue measurable means null measurable for the volume.
Scope: the question about boldface Sigma-1-3 sets is not decided.
-/

namespace OMA.S_mo_500389

open MeasureTheory

/-- Amoeba forcing: open sets of reals of measure below e, ordered by reverse inclusion. -/
def Amoeba (e : ENNReal) : Type := {U : Set ℝ // IsOpen U ∧ volume U < e}

/-- D is dense: every condition is included in a member of D. -/
def IsDense {e : ENNReal} (D : Set (Amoeba e)) : Prop := ∀ U : Amoeba e, ∃ V ∈ D, U.1 ⊆ V.1

/-- For each e, every family of dense sets indexed by I is met by a directed set of conditions. -/
def AmoebaAxiom (I : Type) : Prop :=
  ∀ e : ENNReal, 0 < e → ∀ D : I → Set (Amoeba e), (∀ i, IsDense (D i)) →
    ∃ G : Set (Amoeba e), G.Nonempty ∧ (∀ U ∈ G, ∀ V ∈ G, ∃ W ∈ G, U.1 ⊆ W.1 ∧ V.1 ⊆ W.1) ∧
      ∀ i, ∃ U ∈ G, U ∈ D i

theorem main :
    (∀ e : ENNReal, 0 < e → ∀ n : ℕ, ∃ c : Amoeba e → ℕ, ∀ x : Fin n → Amoeba e,
      (∀ i j, c (x i) = c (x j)) → ∃ V : Amoeba e, ∀ i, (x i).1 ⊆ V.1) ∧
    (∀ e : ENNReal, 0 < e → ∀ (X : Type) (R : Amoeba e → ℕ → X → Prop),
      (∀ U V n v, U.1 ⊆ V.1 → R U n v → R V n v) → (∀ U n v w, R U n v → R U n w → v = w) →
        {v | ∃ U n, R U n v}.Countable) ∧
    (∀ e : ENNReal, ∀ N : Set ℝ, volume N = 0 → IsDense {V : Amoeba e | N ⊆ V.1}) ∧
    (∀ I : Type, AmoebaAxiom I → ∀ A : I → Set ℝ, (∀ i, NullMeasurableSet (A i) volume) →
      NullMeasurableSet (⋃ i, A i) volume) := by
  sorry

end OMA.S_mo_500389
