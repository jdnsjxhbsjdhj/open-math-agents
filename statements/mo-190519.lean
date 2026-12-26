import Mathlib

/-!
# Degree 4 twists are not visible in algebras: twisted group algebras and associators

Source: https://mathoverflow.net/questions/190519
Credit: @Kay0k1

The post asks for higher C*-algebras that do for tmf what C*-algebras do for K-theory.  Twists of K-theory by degree 3 classes come
from bundles and crossed products of algebras.  Twists of tmf should come from classes of degree 4, and one candidate for a higher
C*-algebra is a tensor category.  main compares the two for a group G.  If G is finite, then for its classifying space classes of degree
n + 1 with integer coefficients are classes of n-cocycles of G with values in the circle.

* mul c is the product of the group algebra of G twisted by a function c of two variables: δ_g δ_h = c(g, h) δ_{gh}.
* A function ω of three variables is an associator for lines graded by G.  IsPentagon ω is the pentagon axiom of a tensor category,
  which says that ω is a 3-cocycle.
* Realizes c ω says that the product mul c is associative up to ω: (δ_g δ_h) δ_k = ω(g, h, k) δ_g (δ_h δ_k).
-/

namespace OMA.S_mo_190519

/-- The product twisted by c on the finitely supported functions on G. -/
noncomputable def mul {G : Type} [Group G] (c : G → G → Circle) (x y : G →₀ ℂ) : G →₀ ℂ :=
  x.sum fun g a => y.sum fun h b => Finsupp.single (g * h) (a * b * (c g h : ℂ))

/-- The basis vector of g. -/
noncomputable def e {G : Type} (g : G) : G →₀ ℂ := Finsupp.single g 1

/-- The pentagon axiom for the associator ω on lines graded by G. -/
def IsPentagon {G : Type} [Group G] (ω : G → G → G → Circle) : Prop :=
  ∀ g h k l, ω g h k * ω g (h * k) l * ω h k l = ω (g * h) k l * ω g h (k * l)

/-- The product twisted by c is associative up to ω. -/
def Realizes {G : Type} [Group G] (c : G → G → Circle) (ω : G → G → G → Circle) : Prop :=
  ∀ g h k, mul c (mul c (e g) (e h)) (e k) = (ω g h k : ℂ) • mul c (e g) (mul c (e h) (e k))

theorem main :
    -- degree 3 twists: the twisted product is associative if and only if c is a 2-cocycle
    (∀ (G : Type) [Group G] (c : G → G → Circle),
      (∀ x y z, mul c (mul c x y) z = mul c x (mul c y z)) ↔
        ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k)) ∧
    -- an associator that comes from a product satisfies the pentagon axiom, and it is a coboundary
    (∀ (G : Type) [Group G] (c : G → G → Circle) (ω : G → G → G → Circle),
      (Realizes c ω ↔ ∀ g h k, ω g h k = c g h * c (g * h) k / (c h k * c g (h * k))) ∧
        (Realizes c ω → IsPentagon ω)) ∧
    -- degree 4 twists: the group with two elements has an associator which does not come from any product
    (∃ ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle,
      IsPentagon ω ∧ (∀ g h k, ω g h k ^ 2 = 1) ∧
        ∀ c : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle, ¬ Realizes c ω) := by
  sorry

end OMA.S_mo_190519
