import Mathlib

/-!
# Two gaps in the plan: fibrations, long exact sequence, five lemma, Whitehead

Source: https://mathoverflow.net/questions/490104
Credit: @Kay0k1

The post is about filling in the details of Hatcher's proof of the Smale conjecture.  The plan is: prove that some maps are
fibrations, apply the long exact sequence of homotopy groups (since all topological spaces are homotopy equivalent to CW complexes),
apply the five lemma.  The post reports a hole in the resulting proof and asks which background is missing.

main isolates two places where this plan needs more than these tools.
* It is not true that every space is homotopy equivalent to a CW complex.  A map which is bijective on all homotopy groups need not
  be a homotopy equivalence.  For spaces of diffeomorphisms one needs the theorem that they have the homotopy type of a CW complex.
* At the end of the long exact sequence there are only sets with base point, and the five lemma fails for them.  One needs the fibres
  over all components of the base, or group structures.
-/

namespace OMA.S_mo_490104

open Topology ContinuousMap

/-- A space is homotopy equivalent to a CW complex. -/
def HasCWType (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CWComplex (Set.univ : Set K)), Nonempty (X ≃ₕ K)

/-- The map on sets of path components. -/
def pi0Map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map' f fun _ _ h => h.map f.continuous

/-- The map on homotopy groups. -/
def piMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (x : X) : π_ n X x → π_ n Y (f x) :=
  Quotient.map' (fun g => ⟨f.comp g.1, fun t ht => congrArg f (g.2 t ht)⟩) fun _ _ h => Nonempty.map (fun H => H.compContinuousMap f) h

theorem main :
    -- let X be totally disconnected and not discrete, and let D be the same set with the discrete topology:
    -- then D → X is bijective on path components and on all homotopy groups, for all base points,
    -- but it is not a homotopy equivalence, and X is not homotopy equivalent to any CW complex
    (∀ (D X : Type) [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace X] [TotallyDisconnectedSpace X] (f : C(D, X)),
      Function.Bijective f → ¬ DiscreteTopology X →
        Function.Bijective (pi0Map f) ∧ (∀ (n : ℕ) (d : D), Function.Bijective (piMap f n d)) ∧
        (¬ ∃ e : D ≃ₕ X, e.toFun = f) ∧ ¬ HasCWType X) ∧
    -- such a space X is the Cantor space, which is compact and metrizable
    (CompactSpace (ℕ → Bool) ∧ TopologicalSpace.MetrizableSpace (ℕ → Bool) ∧ TotallyDisconnectedSpace (ℕ → Bool) ∧ ¬ DiscreteTopology (ℕ → Bool)) ∧
    -- a map of fibrations of discrete spaces over the same base which is bijective on the fibre through the base point,
    -- but not bijective on the total spaces
    (∃ (E E' B : Type) (_ : Finite E) (_ : Finite E') (_ : Finite B) (p : E → B) (p' : E' → B) (h : E → E') (e : E),
      p.Surjective ∧ p'.Surjective ∧ (∀ x, p' (h x) = p x) ∧
      Set.BijOn h {x | p x = p e} {y | p' y = p' (h e)} ∧ ¬ h.Surjective ∧ ¬ h.Injective) ∧
    -- with the fibres through all points the conclusion holds
    (∀ (E E' B B' : Type) (p : E → B) (p' : E' → B') (h : E → E') (b : B → B'), p.Surjective → (∀ x, p' (h x) = b (p x)) →
      b.Bijective → (∀ e : E, Set.BijOn h {x | p x = p e} {y | p' y = p' (h e)}) → h.Bijective) ∧
    -- for group homomorphisms the fibre through the unit is enough
    (∀ (E E' B B' : Type) [Group E] [Group E'] [Group B] [Group B'] (p : E →* B) (p' : E' →* B') (h : E →* E') (b : B →* B'),
      Function.Surjective p → (∀ x, p' (h x) = b (p x)) → Function.Bijective b →
      Set.BijOn h {x | p x = 1} {y | p' y = 1} → Function.Bijective h) := by
  sorry

end OMA.S_mo_490104
