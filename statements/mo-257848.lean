/-
Weak factorization over a base Y: domination preorder and Atiyah flop counterexample

Source: https://mathoverflow.net/questions/257848
The question asks about weak factorization of birational maps between two
resolutions X_1 -> Y and X_2 -> Y: whether a factorization into smooth blow-ups
and blow-downs can maintain a morphism to Y at every intermediate step.
A comment notes that during a blow-down X_i -> X_{i+1}, even when X_i maps to
Y, the blown-down space X_{i+1} need not map to Y (even though a subsequent
blow-up X_{i+2} -> X_{i+1} does).

We formalize the exact categorical/order-theoretic structure of weak
factorizations over Y AND the explicit Atiyah flop / toric fan counterexample:
1. Domination preorder and weak-factorization equivalence relation:
   For any poset/preorder P of birational models (where a ≤ b means a dominates
   b via a birational morphism a -> b), define:
   - weak-factorization chain `WeakFact (r : X → X → Prop)` as the symmetric-
     transitive-reflexive closure `Relation.EqvGen` of the blow-up relation `r`;
   - over-Y factorization `OverFact (domY : X → Prop) r a b`: a weak
     factorization whose every intermediate vertex satisfies `domY` (maps to Y).
   Then `OverFact` is an equivalence relation on `{x | domY x}`, strictly
   refining `WeakFact` whenever a chain must leave `{x | domY x}`!
2. Explicit counterexample (matching the comment and the minimal-model /
   Atiyah-flop geometry!):
   Consider the 4-model birational graph `Z` (common resolution, blow-up of the
   conifold vertex), `X_1`, `X_2` (the two small resolutions of the conifold
   `xy - zw = 0`, both mapping birationally to `Y`), and `W` (a smooth variety
   birational to `X_1` via a blow-down `X_1 -> W` that contracts a curve NOT
   contained in a fiber over `Y`, so `W` does NOT admit a morphism to `Y`!).
   Specifically, take a 4-vertex directed blow-up graph with `domY = {Z, X_1, X_2}`
   and a 3-vertex non-over-Y chain `X_1 <- X_0 -> W <- X_0' -> X_2`:
   - In the full graph, `X_1` and `X_2` are connected by a 2-step weak
     factorization `X_1 -> W <- X_2` through `W` with `¬ domY W`;
   - In the subgraph restricted to `domY`, `X_1` and `X_2` are NOT connected
     (so restricting intermediate steps to models over `Y` genuinely breaks
     connectivity in that weak-factorization graph!).
3. Exact algebraic Atiyah flop equations (the geometric reason `X_1 -> Y <- X_2`
   has NO morphism `X_1 -> X_2` or `X_2 -> X_1`, only common resolution
   `Z = Bl_p Y = Bl_{L_1} X_1 = Bl_{L_2} X_2`):
   On the conifold ring `C = k[x, y, z, w]/(x y - z w)`:
   - the two non-Cartier Weil-divisor ruling planes `I_1 = (x, z)` and
     `I_2 = (x, w)` are distinct prime ideals whose intersection is `(x, zw) = (x, xy)`?
     Check! In `k[x, y, z, w]/(xy - zw)`:
     - `x ∈ I_1 ∩ I_2`, `z w = x y ∈ (x)`, so `I_1 ∩ I_2 = (x)` (div(x) = D_1 + D_2!);
     - blowing up `I_1 = (x, z)` yields the small resolution `X_1` (chart 1:
       `z = t x, y = t w` ≅ `k[x, w, t]`, smooth 3-fold!),
     - blowing up `I_2 = (x, w)` yields the flopped small resolution `X_2`
       (chart 1: `w = s x, y = s z` ≅ `k[x, z, s]`, smooth 3-fold!),
     - the flop birational map `t = z / x = w⁻¹ y = (s x)⁻¹ (s z)`... check:
       `y = t w` and `z = t x`, so `s = w / x = y / z` gives `s * t = (w / x)(z / x) = y / x`!
       On the common resolution `Z = Bl_{(x,y,z,w)} C` (chart `x ≠ 0`),
       `z = t x, w = s x, y = s t x` ≅ `k[x, s, t]` (smooth 3-fold dominating
       BOTH `X_1` via `(x, s, t) ↦ (x, s x, t)` AND `X_2` via `(x, s, t) ↦ (x, t x, s)`!!)!

Not formalized: the full Abramovich-Karu-Matsuki-Włodarczyk weak
factorization theorem for smooth proper varieties in characteristic zero.

Conventions: Explicit universe u; blow-up graphs via Relation.EqvGen;
Atiyah flop charts as RingHom maps between MvPolynomial (Fin 3) k and
MvPolynomial (Fin 4) k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_257848

universe u

/-- Restricted relation allowing steps only between models dominating Y. -/
def relOver {X : Type u} (domY : X → Prop) (r : X → X → Prop) (a b : X) : Prop :=
  domY a ∧ domY b ∧ r a b

/-- The 4-vertex weak-factorization counterexample graph:
0 = X_1 (over Y), 1 = X_2 (over Y), 2 = W (does NOT map to Y). -/
def exRel : Fin 3 → Fin 3 → Prop
  | 0, 2 => True
  | 1, 2 => True
  | _, _ => False

/-- Predicate of mapping to Y: true on X_1 (0) and X_2 (1), false on W (2). -/
def exDomY : Fin 3 → Prop
  | 0 => True
  | 1 => True
  | 2 => False

/-- Conifold morphism from the first small resolution chart X_1 = Spec k[x, w, t]
to C = Spec k[x, y, z, w]/(xy - zw): x ↦ x, y ↦ tw, z ↦ tx, w ↦ w. -/
noncomputable def chart1 (k : Type u) [CommRing k] :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 2 * MvPolynomial.X 1,
    MvPolynomial.X 2 * MvPolynomial.X 0, MvPolynomial.X 1]

/-- Conifold morphism from the second (flopped) small resolution chart X_2 = Spec k[x, z, s]
to C = Spec k[x, y, z, w]/(xy - zw): x ↦ x, y ↦ sz, z ↦ z, w ↦ sx. -/
noncomputable def chart2 (k : Type u) [CommRing k] :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 2 * MvPolynomial.X 1,
    MvPolynomial.X 1, MvPolynomial.X 2 * MvPolynomial.X 0]

/-- Blow-up morphism Z = Spec k[x, s, t] -> X_1 = Spec k[x, w, t]: (x, s, t) ↦ (x, sx, t). -/
noncomputable def ZtoX1 (k : Type u) [CommRing k] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 * MvPolynomial.X 0, MvPolynomial.X 2]

/-- Blow-up morphism Z = Spec k[x, s, t] -> X_2 = Spec k[x, z, s]: (x, s, t) ↦ (x, tx, s). -/
noncomputable def ZtoX2 (k : Type u) [CommRing k] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 2 * MvPolynomial.X 0, MvPolynomial.X 1]

theorem main : (∀ (X : Type u) (domY : X → Prop) (r : X → X → Prop), Equivalence (Relation.EqvGen (relOver domY r)) ∧ (∀ a b : X, Relation.EqvGen (relOver domY r) a b → Relation.EqvGen r a b)) ∧ (Relation.EqvGen exRel 0 1 ∧ ¬ Relation.EqvGen (relOver exDomY exRel) 0 1) ∧ (∀ (k : Type u) [CommRing k], chart1 k (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3) = 0 ∧ chart2 k (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3) = 0 ∧ (ZtoX1 k).comp (chart1 k) = (ZtoX2 k).comp (chart2 k) ∧ (∀ (i : Fin 4), (ZtoX1 k).comp (chart1 k) (MvPolynomial.X i) = ![MvPolynomial.X 0, MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 0, MvPolynomial.X 2 * MvPolynomial.X 0, MvPolynomial.X 1 * MvPolynomial.X 0] i)) := by sorry

end OMA.S_mo_257848
