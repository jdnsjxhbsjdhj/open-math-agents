import Mathlib

/-!
# Budney's action of overlapping intervals on framed long knots

Source: https://arxiv.org/abs/2301.08858
Credit: @Kay0k1

The article defines an action of the operad of projective spineless cacti on the Taylor tower of the space of framed long knots, and compares
it with Budney's little 2-cubes action on the space of framed long knots itself, by means of the overlapping intervals operad.

main is about the second side of this comparison: the overlapping intervals operad and its action on framed long knots, in every dimension.
A framed long knot is modelled topologically: a continuous injective map from R x D^n to itself which is the identity where the first coordinate
has absolute value at least 1.  A little interval is an increasing affine map t to r t + c which maps [-1, 1] into itself.
An operation of arity I is a family L of little intervals indexed by I with a linear order on I, written as a list o without repetition.
Two orders are identified if they agree on all pairs of intervals whose interiors overlap.  The action kappa conjugates the knot f i by L i
and composes the results in the order o.

1. kappa gives framed long knots.
2. kappa depends only on the class of the order: the action is well defined on the overlapping intervals operad.
3. The operad identities hold: unit, relabelling, and compatibility with the composition of operations.
4. kappa is continuous in families of intervals and knots.
5. As a consequence of the action, the composites of two framed long knots in the two orders are joined by a path of framed long knots.
-/

namespace OMA.S_arxiv_2301_08858

/-- The closed unit disc of dimension n. -/
abbrev Disc (n : ℕ) : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The maps from R x D^n to itself. -/
abbrev Map (n : ℕ) : Type := ℝ × Disc n → ℝ × Disc n

/-- Framed long knots. -/
def IsFramedLongKnot {n : ℕ} (f : Map n) : Prop :=
  Continuous f ∧ Function.Injective f ∧ ∀ t x, 1 ≤ |t| → f (t, x) = (t, x)

/-- Little intervals: the affine maps t to r t + c with r positive that map [-1, 1] into itself. -/
structure Interval where
  r : ℝ
  c : ℝ
  pos : 0 < r
  lo : -1 ≤ c - r
  hi : c + r ≤ 1

/-- The identity interval. -/
def Interval.one : Interval := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

/-- Composition of affine maps. -/
def Interval.comp (L M : Interval) : Interval where
  r := L.r * M.r
  c := L.r * M.c + L.c
  pos := mul_pos L.pos M.pos
  lo := by nlinarith [L.lo, M.lo, L.pos]
  hi := by nlinarith [L.hi, M.hi, L.pos]

/-- The interiors of the images of [-1, 1] are disjoint. -/
def Interval.Disj (L M : Interval) : Prop := L.c + L.r ≤ M.c - M.r ∨ M.c + M.r ≤ L.c - L.r

/-- Conjugation of f by the interval L, acting on the first coordinate. -/
noncomputable def shrink {n : ℕ} (L : Interval) (f : Map n) : Map n :=
  fun p => (L.r * (f ((p.1 - L.c) / L.r, p.2)).1 + L.c, (f ((p.1 - L.c) / L.r, p.2)).2)

/-- The action: conjugate the knot with index i by the interval with index i and compose in the order o. -/
noncomputable def kappa {n : ℕ} {I : Type} (L : I → Interval) (o : List I) (f : I → Map n) : Map n :=
  (o.map fun i => shrink (L i) (f i)).foldr (fun a b => a ∘ b) id

/-- The list o is a linear order of the index set. -/
def IsOrder {I : Type} (o : List I) : Prop := o.Nodup ∧ ∀ i, i ∈ o

/-- The orders o and o' agree on all pairs of intervals with overlapping interiors. -/
def SameClass {I : Type} (L : I → Interval) (o o' : List I) : Prop :=
  ∀ i j, i ≠ j → ¬ (L i).Disj (L j) → (List.Sublist [i, j] o ↔ List.Sublist [i, j] o')

theorem main :
    ∀ n : ℕ,
    -- the action has values in framed long knots
    (∀ (I : Type) (L : I → Interval) (o : List I) (f : I → Map n),
      (∀ i, IsFramedLongKnot (f i)) → IsFramedLongKnot (kappa L o f)) ∧
    -- it is well defined on classes
    (∀ (I : Type) (L : I → Interval) (o o' : List I) (f : I → Map n), (∀ i, IsFramedLongKnot (f i)) →
      IsOrder o → IsOrder o' → SameClass L o o' → kappa L o f = kappa L o' f) ∧
    -- unit
    (∀ f : Map n, kappa (fun _ : Unit => Interval.one) [()] (fun _ => f) = f) ∧
    -- relabelling
    (∀ (I J : Type) (e : J ≃ I) (L : I → Interval) (o : List I) (f : I → Map n),
      kappa (fun j => L (e j)) (o.map e.symm) (fun j => f (e j)) = kappa L o f) ∧
    -- composition of operations
    (∀ (I : Type) (J : I → Type) (L : I → Interval) (M : ∀ i, J i → Interval) (o : List I) (u : ∀ i, List (J i))
        (f : ∀ i, J i → Map n),
      kappa (fun p : Sigma J => (L p.1).comp (M p.1 p.2)) (o.flatMap fun i => (u i).map (Sigma.mk i)) (fun p => f p.1 p.2) =
        kappa L o (fun i => kappa (M i) (u i) (f i))) ∧
    -- continuity in families
    (∀ (Z : Type) [TopologicalSpace Z] (I : Type) (L : Z → I → Interval) (o : List I) (f : Z → I → Map n),
      (∀ i, Continuous fun z => (L z i).r) → (∀ i, Continuous fun z => (L z i).c) →
      (∀ i, Continuous fun q : Z × (ℝ × Disc n) => f q.1 i q.2) →
        Continuous fun q : Z × (ℝ × Disc n) => kappa (L q.1) o (f q.1) q.2) ∧
    -- homotopy commutativity
    (∀ f g : Map n, IsFramedLongKnot f → IsFramedLongKnot g →
      ∃ H : unitInterval → Map n, (Continuous fun q : unitInterval × (ℝ × Disc n) => H q.1 q.2) ∧
        (∀ s, IsFramedLongKnot (H s)) ∧ H 0 = f ∘ g ∧ H 1 = g ∘ f) := by
  sorry

end OMA.S_arxiv_2301_08858
