import Mathlib

/-!
# Curves with framed points: automorphisms in genus 0, and an obstruction in characteristic 3

Source: https://mathoverflow.net/questions/85335
Credit: @Kay0k1

The post considers the moduli problem of smooth proper genus g curves with n marked points, each endowed
with a nonzero tangent vector (a frame), and asks for a reference for the folklore statement that it is
representable as soon as n (g + 1) > 1. A representable moduli problem has no object with a nontrivial
automorphism, so the automorphisms of framed curves are the first thing to control.

Conventions. A point of the projective space of a vector space V is a line K v, and a tangent vector at
it is a linear map from K v to V / K v, given by the class of the image w of v. A linear map g fixes the
framed point (v, w) when g v = c v and g w = c w + t v for some scalars c, t with c nonzero; this is
FixesFramed K g v w. An automorphism of the projective space is trivial when g is a scalar.

main proves three facts.
(A1) Genus 0, two marked points. On a projective line (V of dimension 2, basis b 0, b 1), a linear map
     which fixes the framed point (b 0, b 1) and one more point K u different from K (b 0) is a scalar.
     So a genus 0 curve with n >= 2 framed points has no nontrivial automorphism.
(A2) Genus 0, one marked point. There is an invertible linear map fixing the framed point (b 0, b 1)
     which is not a scalar. So (g, n) = (0, 1), where n (g + 1) = 1, has nontrivial automorphisms.
(B)  Genus 1, one marked point, characteristic 3. The smooth plane cubic Y^2 Z = X^3 - X Z^2 has the
     linear automorphism shift (X, Y, Z) = (X + Z, Y, Z) of order 3, which fixes the point O = (0 : 1 : 0)
     and the nonzero tangent vector (1, 0, 0) of the curve at O, but moves the point (0 : 0 : 1) of the
     curve. So over a base on which 3 is not invertible the framed problem for (g, n) = (1, 1) has an
     object with a nontrivial automorphism, although n (g + 1) = 2 > 1.

Scope: schemes, the moduli functor and its representability are NOT formalized. grad is the triple of
formal partial derivatives of the cubic, written out by hand. Genus at least 2 and the positive
statement in characteristic 0 are not treated, and no reference is supplied.
-/

namespace OMA.S_mo_85335

/-- The map g fixes the point K v of the projective space of V together with the tangent vector at
that point given by w. -/
def FixesFramed (K : Type) {V : Type} [Field K] [AddCommGroup V] [Module K V]
    (g : V → V) (v w : V) : Prop :=
  ∃ c t : K, c ≠ 0 ∧ g v = c • v ∧ g w = c • w + t • v

/-- The cubic form Y^2 Z - X^3 + X Z^2 at p = (X, Y, Z): the projective closure of y^2 = x^3 - x. -/
def cubic (K : Type) [Field K] (p : K × K × K) : K :=
  p.2.1 ^ 2 * p.2.2 - p.1 ^ 3 + p.1 * p.2.2 ^ 2

/-- The partial derivatives of the cubic form with respect to X, Y, Z at p. -/
def grad (K : Type) [Field K] (p : K × K × K) : K × K × K :=
  (-3 * p.1 ^ 2 + p.2.2 ^ 2, 2 * p.2.1 * p.2.2, p.2.1 ^ 2 + 2 * p.1 * p.2.2)

/-- The vector w is tangent to the cubic curve at the point p. -/
def Tangent (K : Type) [Field K] (p w : K × K × K) : Prop :=
  (grad K p).1 * w.1 + (grad K p).2.1 * w.2.1 + (grad K p).2.2 * w.2.2 = 0

/-- The map (X, Y, Z) -> (X + Z, Y, Z). -/
def shift (K : Type) [Field K] (p : K × K × K) : K × K × K :=
  (p.1 + p.2.2, p.2.1, p.2.2)

theorem main :
    -- (A1) genus 0: a framed point and one more point leave no automorphism
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 2) K V)
        (f : V →ₗ[K] V) (u : V),
        FixesFramed K (⇑f) (b 0) (b 1) → (∀ a : K, u ≠ a • b 0) → (∃ μ : K, f u = μ • u) →
        ∃ c : K, ∀ x : V, f x = c • x) ∧
    -- (A2) genus 0: one framed point has nontrivial automorphisms
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 2) K V),
        ∃ f : V →ₗ[K] V, Function.Bijective f ∧ FixesFramed K (⇑f) (b 0) (b 1) ∧
          ¬ ∃ c : K, ∀ x : V, f x = c • x) ∧
    -- (B) genus 1 in characteristic 3: a framed point with an automorphism of order 3
    (∀ (K : Type) [Field K] [CharP K 3],
        -- shift is linear, of order 3, and preserves the cubic
        (∀ p q : K × K × K, shift K (p + q) = shift K p + shift K q) ∧
        (∀ (c : K) (p : K × K × K), shift K (c • p) = c • shift K p) ∧
        (∀ p : K × K × K, shift K (shift K (shift K p)) = p) ∧
        (∀ p : K × K × K, cubic K (shift K p) = cubic K p) ∧
        -- the cubic curve is smooth
        (∀ p : K × K × K, cubic K p = 0 → grad K p = 0 → p = 0) ∧
        -- O = (0 : 1 : 0) is on the curve, (1, 0, 0) is a nonzero tangent vector there
        cubic K (0, 1, 0) = 0 ∧
        Tangent K (0, 1, 0) (1, 0, 0) ∧
        (¬ ∃ c : K, ((1, 0, 0) : K × K × K) = c • ((0, 1, 0) : K × K × K)) ∧
        -- shift fixes this framed point
        FixesFramed K (shift K) (0, 1, 0) (1, 0, 0) ∧
        -- but shift moves the point (0 : 0 : 1) of the curve
        cubic K (0, 0, 1) = 0 ∧
        (¬ ∃ c : K, shift K (0, 0, 1) = c • ((0, 0, 1) : K × K × K))) := by
  sorry

end OMA.S_mo_85335
