/-
Contraction of connected trees of rational curves and constancy of regular functions on P^1

Source: https://mathoverflow.net/questions/446692
The question asks whether a rational map X ⊃ U -> A from a normal proper
variety with rational singularities to an abelian variety extends to a morphism
X -> A. In the question body, the author notes that for rational surface
singularities, a resolution has exceptional fibers consisting of trees of
rational curves, each of which is contracted in the map to the abelian variety.

We formalize the exact geometric and algebraic mechanism underlying the
exceptional-fiber contraction (plus the H^0(P^1, O_{P^1}) = k constancy law
and uniqueness of extension across a dense open set):
1. Connected union / tree of rational curves contracts to a point:
   Let G be a connected SimpleGraph on a component index type V (vertices
   index irreducible components C_i, edges encode nonempty intersection
   C_i ∩ C_j ≠ ∅). For any target type A (modeling an abelian variety), if
   f : (Σ i : V, C i) -> A is constant on each component C i (no nonconstant
   morphism P^1 -> A!) and compatible across intersecting components
   (whenever G.Adj i j, there exist p : C i and q : C j with f ⟨i, p⟩ = f ⟨j, q⟩),
   then f is globally constant on the entire fiber Σ i : V, C i!
   In particular, for any finite path/chain of rational curves (Fin (n + 1)
   with adjacency |i - j| = 1) or any nonempty tree (SimpleGraph.IsTree),
   every such morphism maps the entire exceptional locus to a single point!
2. H^0(P^1, O_{P^1}) = k (algebraic constancy on both charts A^1_0 and A^1_∞):
   Over any field k, if f, g ∈ k[t] satisfy f(t) = g(t⁻¹) as Laurent polynomials
   (equivalently, t^d * f(t) = t^d * g(t⁻¹) for d = max(deg f, deg g), i.e.
   gluing regular functions on the two standard affine charts of P^1), then
   f is constant (∃ c : k, f = C c ∧ g = C c)!
   Equivalently, for a morphism φ : P^1 -> A^1 = Spec k[x], the image is a
   single point.
3. Rational function constancy (coprime p / q regular everywhere on P^1):
   Over any field k, if p, q ∈ k[t] satisfy q ≠ 0, deg(p) ≤ deg(q) (regular at
   ∞), and q is a unit (no poles on A^1, as holds for any non-vanishing
   polynomial over an algebraically closed field), then p / q is constant
   (∃ c : k, p = C c * q)!
4. Uniqueness of extension across a dense open set:
   For any topological space X, any dense open subset U ⊆ X, and any Hausdorff
   (T2Space) target A (every abelian variety is separated!), two continuous
   extensions f₁, f₂ : X -> A agreeing on U must be equal everywhere on X!

Not formalized: Zariski's main theorem / formal functions argument extending
rational maps to abelian varieties across higher-dimensional rational singularities.

Conventions: Explicit universes u, v, w; component intersection graph via
SimpleGraph; regular charts of P^1 via Polynomial k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_446692

universe u v w

/-- Path graph on Fin (n + 1) modeling a chain of n + 1 rational curves. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj i j := (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

theorem main : (∀ (V : Type u) (C : V → Type v) (A : Type w) (G : SimpleGraph V), G.Connected → ∀ (f : (Σ i : V, C i) → A), (∀ (i : V) (x y : C i), f ⟨i, x⟩ = f ⟨i, y⟩) → (∀ i j : V, G.Adj i j → ∃ (x : C i) (y : C j), f ⟨i, x⟩ = f ⟨j, y⟩) → ∀ p q : Σ i : V, C i, f p = f q) ∧ (∀ (V : Type u) (C : V → Type v) (A : Type w) (G : SimpleGraph V), G.IsTree → ∀ (f : (Σ i : V, C i) → A), (∀ (i : V) (x y : C i), f ⟨i, x⟩ = f ⟨i, y⟩) → (∀ i j : V, G.Adj i j → ∃ (x : C i) (y : C j), f ⟨i, x⟩ = f ⟨j, y⟩) → ∀ p q : Σ i : V, C i, f p = f q) ∧ (∀ n : ℕ, (pathGraph n).Connected) ∧ (∀ (k : Type u) [Field k] (f g : Polynomial k), (∀ n : ℕ, f.coeff n = if n = 0 then g.coeff 0 else 0) → ∃ c : k, f = Polynomial.C c) ∧ (∀ (k : Type u) [Field k] (f g : Polynomial k) (d : ℕ), f.natDegree ≤ d → g.natDegree ≤ d → (∀ i : ℕ, i ≤ 2 * d → (f * Polynomial.X ^ d).coeff i = ((∑ j ∈ Finset.range (d + 1), Polynomial.C (g.coeff j) * Polynomial.X ^ (d - j))).coeff i) → ∃ c : k, f = Polynomial.C c ∧ g = Polynomial.C c) ∧ (∀ (k : Type u) [Field k] (p q : Polynomial k), IsUnit q → p.natDegree ≤ q.natDegree → ∃ c : k, p = Polynomial.C c * q) ∧ (∀ (X : Type u) (A : Type v) [TopologicalSpace X] [TopologicalSpace A] [T2Space A] (U : Set X), Dense U → ∀ (f₁ f₂ : X → A), Continuous f₁ → Continuous f₂ → (∀ x ∈ U, f₁ x = f₂ x) → f₁ = f₂) := by sorry

end OMA.S_mo_446692
