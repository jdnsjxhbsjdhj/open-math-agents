import Mathlib

/-!
# Forcings which add Cohen or random reals add no minimal generic real

Source: https://mathoverflow.net/questions/208638
Credit: @Kay0k1

The post asks for the consistency of: no nontrivial ccc forcing adds a minimal generic real. It notes that this
follows from a positive answer to the question of Prikry, whether consistently every nontrivial ccc forcing adds a
Cohen real or a random real. The theorem proves this implication for forcings with Borel sets as conditions.

For a sigma-ideal J on a Polish space X, conditions are the Borel sets not in J. The generic real is minimal iff for
every Borel map g on a condition B there is a smaller condition C on which g is constant (g of the generic
is in the ground model) or injective (the generic is computed from g of the generic). A Borel map g gives a Cohen real
below B iff the preimage in B of each meager set is in J, and a random real iff the same holds for null sets.

The theorem: (1) if B adds a Cohen or random real by g, then an explicit h, the even half
of g, gives an intermediate real below every condition C inside B; so J does not add a minimal real;
(2) the statement of Prikry for ccc ideals implies that no nontrivial ccc ideal adds a minimal real;
(3) in particular Cohen forcing and random forcing add no minimal real.

Scope: the consistency of either statement is not decided. Only forcings of this Borel form are treated.
-/

namespace OMA.S_mo_208638

open MeasureTheory

abbrev Cantor : Type := ℕ → Bool

/-- The fair coin measure on the Cantor space. -/
noncomputable def coin : Measure Cantor :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

structure IsSigmaIdeal {X : Type} (J : Set (Set X)) : Prop where
  empty : ∅ ∈ J
  mono : ∀ s t : Set X, s ⊆ t → t ∈ J → s ∈ J
  iUnion : ∀ s : ℕ → Set X, (∀ n, s n ∈ J) → (⋃ n, s n) ∈ J

/-- The forcing conditions: Borel sets not in J. -/
def Cond {X : Type} [MeasurableSpace X] (J : Set (Set X)) (B : Set X) : Prop :=
  MeasurableSet B ∧ B ∉ J

/-- Below B, the map h gives a real which is neither in the ground model nor computes the generic real. -/
def Intermediate {X : Type} [MeasurableSpace X] (J : Set (Set X)) (B : Set X) (h : X → Cantor) :
    Prop :=
  Measurable h ∧ ∀ C ⊆ B, Cond J C → (¬ ∃ z, ∀ x ∈ C, h x = z) ∧ ¬ Set.InjOn h C

/-- The generic real of J is of minimal degree. -/
def AddsMinimal {X : Type} [MeasurableSpace X] (J : Set (Set X)) : Prop :=
  ∀ B, Cond J B → ∀ g : X → Cantor, Measurable g →
    ∃ C ⊆ B, Cond J C ∧ ((∃ z, ∀ x ∈ C, g x = z) ∨ Set.InjOn g C)

/-- The condition B forces that g of the generic real is a Cohen real. -/
def AddsCohen {X : Type} [MeasurableSpace X] (J : Set (Set X)) (B : Set X) (g : X → Cantor) : Prop :=
  Measurable g ∧ ∀ N : Set Cantor, IsMeagre N → B ∩ g ⁻¹' N ∈ J

/-- The condition B forces that g of the generic real is a random real. -/
def AddsRandom {X : Type} [MeasurableSpace X] (J : Set (Set X)) (B : Set X) (g : X → Cantor) : Prop :=
  Measurable g ∧ ∀ N : Set Cantor, coin N = 0 → B ∩ g ⁻¹' N ∈ J

/-- The countable chain condition: pairwise incompatible families of conditions are countable. -/
def CCC {X : Type} [MeasurableSpace X] (J : Set (Set X)) : Prop :=
  ∀ F : Set (Set X), (∀ B ∈ F, Cond J B) → (∀ B ∈ F, ∀ C ∈ F, B ≠ C → B ∩ C ∈ J) → F.Countable

/-- A nontrivial ccc forcing with Borel conditions. -/
structure Nontriv {X : Type} [MeasurableSpace X] (J : Set (Set X)) : Prop where
  ideal : IsSigmaIdeal J
  points : ∀ x, {x} ∈ J
  univ : Set.univ ∉ J
  ccc : CCC J

/-- The even half of a real. -/
def even (x : Cantor) : Cantor := fun n => x (2 * n)

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (J : Set (Set X)), IsSigmaIdeal J → ∀ (B : Set X) (g : X → Cantor),
        (AddsCohen J B g ∨ AddsRandom J B g) →
          Intermediate J B (even ∘ g) ∧ (Cond J B → ¬ AddsMinimal J)) ∧
    ((∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (J : Set (Set X)), Nontriv J → ∃ B g, Cond J B ∧ (AddsCohen J B g ∨ AddsRandom J B g)) →
      ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        (J : Set (Set X)), Nontriv J → ¬ AddsMinimal J) ∧
    ¬ AddsMinimal {N : Set Cantor | IsMeagre N} ∧
    ¬ AddsMinimal {N : Set Cantor | coin N = 0} := by
  sorry

end OMA.S_mo_208638
