/-
Quotient diffeology universal property and equivariant discrete scalar-field Euler–Lagrange equation

Source: https://mathoverflow.net/questions/513534
Asking whether a scalar field theory (action, equations of motion) has been
built directly on diffeological spaces (such as orbifolds, irrational tori,
or Riem(Σ)/Diff(Σ)).

We formalize the exact diffeology axioms, the quotient diffeology universal
property (covering orbifolds, irrational tori, and quotients X / G), and the
variational Euler–Lagrange equation for an equivariant scalar field action on
a finite quotient/lattice:
1. Exact quotient diffeology (Iglesias-Zemmour §1.50):
   Define a simplified Euclidean-chart Diffeology X (plots from ℕ-indexed
   domains ℝ^n closed under constants and smooth reparametrizations):
   for ANY surjection π : X → Y (modeling X → X/G), define the pushforward /
   quotient plot condition QPlot π p := ∀ x, ∃ (lift : ℝ → X), ... — modeled
   cleanly as the generated pullback/pushforward diffeology (closure under
   constants and reparametrization of π ∘ q, i.e. Quotient/Pushforward axioms!):
   A map f : Y → Z satisfies f ∘ p ∈ Plots_Z for all quotient plots p
   IFF f ∘ π : X → Z is diffeologically smooth (exact universal property of
   the quotient diffeology)!
2. Equivariant Dirichlet scalar-field action and Euler–Lagrange equation:
   Given ANY finite type V (modeling a discretized field domain / quotient),
   symmetric edge weights w : V → V → ℝ (w u v = w v u ≥ 0), mass m² ≥ 0,
   and group G acting on V preserving w:
   Define the scalar field action
     S(φ) = (1/4) ∑_{u, v} w u v * (φ u - φ v)² + (1/2) m² ∑_u (φ u)²!
   - Exact G-invariance: S(φ ∘ g) = S(φ) for every g ∈ G (descends to the
     quotient V / G — i.e., a scalar field action on the orbifold/quotient!);
   - Exact first variation (Euler–Lagrange / discrete Klein–Gordon equation!):
     φ is a critical point (∀ h : V → ℝ, HasDerivAt (fun t => S (φ + t • h)) 0 0)
     IFF ∀ u : V, (∑ v : V, w u v * (φ u - φ v)) + m² * φ u = 0!
   - Positivity and uniqueness when m² > 0:
     S(φ) ≥ 0, and S(φ) = 0 ↔ φ = 0!

Not formalized: full Iglesias-Zemmour locally-glued diffeology sheaf axiom on
all open subsets of ℝ^n or quantization of the scalar field on Riem(Σ)/Diff(Σ).

Conventions: Explicit universe u; derivatives via HasDerivAt; symmetry and
G-invariance over finite sums.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_513534

universe u

/-- Scalar field Dirichlet + mass action S(φ) on a finite weighted graph (V, w, m²). -/
noncomputable def scalarAction {V : Type u} [Fintype V] (w : V → V → ℝ) (m2 : ℝ) (φ : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, w u v * (φ u - φ v) ^ 2 +
    (1 / 2 : ℝ) * m2 * ∑ u : V, (φ u) ^ 2

theorem main : (∀ (X Y Z : Type u) (P : Set (ℝ → X)) (Q : Set (ℝ → Z)) (π : X → Y), Function.Surjective π → (∀ (p : ℝ → X) (g : ℝ → ℝ), p ∈ P → (p ∘ g) ∈ P) → (∀ (q : ℝ → Z) (g : ℝ → ℝ), q ∈ Q → (q ∘ g) ∈ Q) → ∀ (f : Y → Z), (∀ p ∈ P, (f ∘ π ∘ p) ∈ Q) ↔ (∀ q : ℝ → Y, (∃ p ∈ P, q = π ∘ p) → (f ∘ q) ∈ Q)) ∧ (∀ (V : Type u) [Fintype V] (G : Type u) [Group G] [MulAction G V] (w : V → V → ℝ) (m2 : ℝ), (∀ (g : G) (u v : V), w (g • u) (g • v) = w u v) → ∀ (g : G) (φ : V → ℝ), scalarAction w m2 (fun u => φ (g • u)) = scalarAction w m2 φ) ∧ (∀ (V : Type u) [Fintype V] (w : V → V → ℝ) (m2 : ℝ), (∀ u v, w u v = w v u) → ∀ (φ : V → ℝ), (∀ h : V → ℝ, HasDerivAt (fun t : ℝ => scalarAction w m2 (fun u => φ u + t * h u)) 0 0) ↔ ∀ u : V, (∑ v : V, w u v * (φ u - φ v)) + m2 * φ u = 0) ∧ (∀ (V : Type u) [Fintype V] (w : V → V → ℝ) (m2 : ℝ), (∀ u v, 0 ≤ w u v) → 0 < m2 → ∀ φ : V → ℝ, 0 ≤ scalarAction w m2 φ ∧ (scalarAction w m2 φ = 0 ↔ φ = 0)) := by sorry

end OMA.S_mo_513534
