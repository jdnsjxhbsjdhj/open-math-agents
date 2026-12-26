/-
Rational representation of elliptic-curve isogenies in arbitrary characteristic

Source: https://mathoverflow.net/questions/231654
Recalling that every isogeny between elliptic curves in long Weierstrass form
over a field k can be written as (u(x)/v(x), (s₁(x) + s₂(x) y)/t(x)) with
u, v, s₁, s₂, t ∈ k[x] (even in characteristics 2 and 3), the question asks
about the structure of the space of such rational-function tuples.

We formalize the exact algebraic properties of this representation over ANY
commutative ring / field k (characteristic-free, no assumption that 2 or 3 is
invertible):
1. Canonical lowest-terms normalization of the x-coordinate rational function:
   For ANY field k and u, v ∈ k[x] with v ≠ 0, there exist UNIQUE u', v' ∈ k[x]
   such that v' is monic, IsCoprime u' v', and u * v' = u' * v!
   (Thus the non-zero x-coordinate space partitions canonically into disjoint
    coprime monic-denominator strata!)
2. Uniqueness of the linear-in-y representation:
   For ANY field K (e.g., K = RatFunc k) and any element y in a field/ring
   extension L with y ∉ K (modeling the quadratic function field K(E)/K):
   a₁ + b₁ * y = a₂ + b₂ * y ↔ a₁ = a₂ ∧ b₁ = b₂!
3. Closure under composition:
   Maps of the form (φ, ψ₁ + ψ₂ y) with φ, ψ₁, ψ₂ ∈ R (modeling k(x)) are
   closed under composition: substituting x ↦ α, y ↦ β₁ + β₂ y into
   (φ(x), ψ₁(x) + ψ₂(x) y) yields another map linear in y with coefficients
   (ψ₁(α) + ψ₂(α) β₁) and (ψ₂(α) β₂)!
4. Characteristic-free long Weierstrass negation involution:
   For ANY commutative ring k (including char 2 and char 3!) and ANY long
   Weierstrass coefficients a₁, a₂, a₃, a₄, a₆ ∈ k, the affine negation
   ι(x, y) = (x, -y - a₁ * x - a₃) is an exact involution (ι ∘ ι = id) and
   preserves the long Weierstrass equation y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆!

Not formalized: constructing the scheme/ind-scheme structure on Hom(E₁, E₂)
via Hilbert schemes of graphs.

Conventions: Explicit universe u; Polynomial k via Mathlib; char-free
long Weierstrass equation over arbitrary CommRing k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_231654

universe u

/-- Long Weierstrass polynomial relation over any commutative ring k. -/
def onWeierstrass {k : Type u} [CommRing k] (a1 a2 a3 a4 a6 x y : k) : Prop :=
  y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6

theorem main : (∀ (k : Type u) [Field k] (u v : Polynomial k), v ≠ 0 → ∃! p : Polynomial k × Polynomial k, p.2.Monic ∧ IsCoprime p.1 p.2 ∧ u * p.2 = p.1 * v) ∧ (∀ (K L : Type u) [Field K] [Ring L] [Algebra K L] (y : L), (∀ c : K, algebraMap K L c ≠ y) → ∀ (a1 b1 a2 b2 : K), algebraMap K L a1 + algebraMap K L b1 * y = algebraMap K L a2 + algebraMap K L b2 * y → a1 = a2 ∧ b1 = b2) ∧ (∀ (k : Type u) [CommRing k] (φ ψ1 ψ2 α β1 β2 : Polynomial k) (x y : k), let y1 := β1.eval x + β2.eval x * y; let x1 := α.eval x; ψ1.eval x1 + ψ2.eval x1 * y1 = (ψ1.comp α + ψ2.comp α * β1).eval x + (ψ2.comp α * β2).eval x * y) ∧ (∀ (k : Type u) [CommRing k] (a1 a2 a3 a4 a6 x y : k), let y' := -y - a1 * x - a3; (-y' - a1 * x - a3 = y) ∧ (onWeierstrass a1 a2 a3 a4 a6 x y → onWeierstrass a1 a2 a3 a4 a6 x y')) := by sorry

end OMA.S_mo_231654
