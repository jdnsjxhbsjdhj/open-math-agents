import Mathlib

/-!
# Reductions between countable Borel equivalence relations are Borel on large invariant sets

Source: https://mathoverflow.net/questions/514517
Credit: @Kay0k1

The post asks how complicated a reduction f from a countable Borel equivalence relation E on X to such a relation F on Y must be, if the
quotient X/E injects into Y/F at all.  Under AD each function between Polish spaces is measurable for all Borel measures and has the
property of Baire.  So the question is about functions f that are measurable in this sense but not Borel.

main is a partial result: neither measure nor category sees the complexity of the reduction.  Let f be a reduction of E to F.

* If f is measurable for a Borel measure m, then there is an E-invariant Borel set X0 with complement of measure 0 and a Borel function g
  that reduces E to F on X0.  Moreover g(x) and f(x) are F-equivalent on X0, so g induces the same injection of quotients as f.
* If f has the property of Baire, then the same holds with an E-invariant comeager Borel set X0.

So if each reduction of E to F is complicated, then for each measure the complexity is confined to an invariant null set, and it is also
confined to an invariant meager set.

Conventions.
* X is a Polish space and Y is a standard Borel space.  F may be any equivalence relation on Y.
* CBER g E says that E is an equivalence relation and that the class of x is the set of the points g n x for a sequence of Borel functions g n.
  By the Feldman-Moore theorem each countable Borel equivalence relation has this form, and conversely.
* MeasMod l f says that the preimage of each Borel set agrees with a Borel set on a set in the filter l.  For the filter of sets with null complement this is
  measurability for the completion of the measure, and for the filter of comeager sets it is the property of Baire.
* The theorem is proved in ZFC for a given measurable f.  That all functions are measurable under AD is not used and not formalized.
-/

namespace OMA.S_mo_514517

open Filter MeasureTheory

universe u v

/-- E is an equivalence relation whose classes are enumerated by the Borel functions g n. -/
structure CBER {X : Type u} [MeasurableSpace X] (g : ℕ → X → X) (E : X → X → Prop) : Prop where
  equiv : Equivalence E
  meas : ∀ n, Measurable (g n)
  enum : ∀ x y, E x y ↔ ∃ n, y = g n x

/-- f is measurable modulo sets with complement in l. -/
def MeasMod {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y] (l : Filter X) (f : X → Y) : Prop :=
  ∀ s : Set Y, MeasurableSet s → ∃ t : Set X, MeasurableSet t ∧ ∀ᶠ x in l, (f x ∈ s ↔ x ∈ t)

/-- On an invariant Borel set in l there is a Borel reduction of E to F that induces the same map of quotients as f. -/
def BorelOnLarge {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y] (l : Filter X) (E : X → X → Prop)
    (F : Y → Y → Prop) (f : X → Y) : Prop :=
  ∃ X0 : Set X, MeasurableSet X0 ∧ X0 ∈ l ∧ (∀ x y, E x y → x ∈ X0 → y ∈ X0) ∧
    ∃ g : X → Y, Measurable g ∧ (∀ x ∈ X0, F (g x) (f x)) ∧ ∀ x ∈ X0, ∀ y ∈ X0, (E x y ↔ F (g x) (g y))

theorem main :
    ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      [MeasurableSpace Y] [StandardBorelSpace Y] (γ : ℕ → X → X) (E : X → X → Prop) (F : Y → Y → Prop) (f : X → Y),
      CBER γ E → Equivalence F → (∀ x y, E x y ↔ F (f x) (f y)) →
        (∀ m : Measure X, MeasMod (ae m) f → BorelOnLarge (ae m) E F f) ∧
        (MeasMod (residual X) f → BorelOnLarge (residual X) E F f) := by
  sorry

end OMA.S_mo_514517
