import Mathlib

/-!
# The GSO projection for classes in H^d with Z/2 coefficients

Source: https://mathoverflow.net/questions/315262

On a closed oriented surface the spin structures used by the GSO projection form a torsor over
H^1(M; Z/2), and they are the same as the quadratic refinements q of the mod 2 intersection
form, q(x+y) = q(x) + q(y) + x.y. The sector is weighted by the sign (-1)^Arf(q). The post asks
for an analogue for H^d(M; Z/2) and how to define it consistently. The statement gives the
linear algebra of two such analogues, for finite dimensional vector spaces over Z/2 standing
for the cohomology groups.

Part A, middle dimension: V = H^d(M; Z/2) for a closed 2d-manifold M, with its cup product form b,
a nondegenerate symmetric form (d = 1 is the surface case).
1. Quadratic refinements exist iff x.x = 0 for all x (the vanishing of the d-th Wu class).
2. If they exist they form a torsor over V, by q to q + b(a, -); there are card V of them.
3. The Gauss sum of (-1)^q(x) over x has square card V. Its sign is the Arf sign of q. Shifting q
   by a multiplies the Gauss sum by (-1)^q(a), and isometries of b preserve it.
4. The projection: from sector functions F(q) define the projected function
   (P F)(q0, a) = 2^-g sum over e of (-1)^(Arf(q0+e) + b(a, e)) F(q0+e), g half the dimension.
   It is inverted by the same type of sum over a, so no information is lost. The untwisted
   projection (a = 0) does not change when the sectors are permuted by an isometry of b, for
   instance by a mapping class: this is the modular invariance of the projected theory.

Part B, any degree: V = H^d(M; Z/2) and W = H^(n-d)(M; Z/2) with a perfect pairing. Summing over V
with signs given by an element of W is a projection onto characters, with explicit inverse.
This covers d = 2 on a surface, where W = H^0.

Part C, the 2-torus: for V = (Z/2)^2 with q(x, y) = xy + r x + s y, of the four sectors only the
one with r = s = 1 (periodic in both directions, the Ramond-Ramond sector) has negative Arf
sign, so the projection is (1/2)(F00 + F01 + F10 - F11).

Scope: manifolds, cohomology, Wu structures and conformal field theories are not formalized;
Poincare duality and the identification of spin structures with quadratic refinements are
quoted. In degrees d above the dimension the group H^d vanishes and there is nothing to sum.
-/

open Finset

namespace OMA.S_mo_315262

/-- The sign (-1)^t of a class t in Z/2. -/
def sgn (t : ZMod 2) : ℚ := if t = 0 then 1 else -1

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- q is a quadratic refinement of b. -/
def IsRef (b : LinearMap.BilinForm (ZMod 2) V) (q : V → ZMod 2) : Prop :=
  ∀ x y, q (x + y) = q x + q y + b x y

/-- The Gauss sum. -/
def gauss [Fintype V] (q : V → ZMod 2) : ℚ := ∑ x, sgn (q x)

/-- The Arf sign: the sign of the Gauss sum. -/
def arf [Fintype V] (q : V → ZMod 2) : ℚ := if 0 ≤ gauss q then 1 else -1

/-- The projected function: 2^-g times the sum over all sectors q0 + e, with Arf signs, twisted
by the class a. -/
def proj [Fintype V] (b : LinearMap.BilinForm (ZMod 2) V) (g : ℕ) (q₀ : V → ZMod 2)
    (F : (V → ZMod 2) → ℚ) (a : V) : ℚ :=
  (1 / 2 ^ g) * ∑ e, arf (q₀ + ⇑(b e)) * sgn (b a e) * F (q₀ + ⇑(b e))

/-- The quadratic refinement on the 2-torus with boundary conditions r and s. -/
def torus (r s : ZMod 2) (v : Fin 2 → ZMod 2) : ZMod 2 := v 0 * v 1 + r * v 0 + s * v 1

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      (b : LinearMap.BilinForm (ZMod 2) V), b.IsSymm → b.Nondegenerate →
      ((∃ q, IsRef b q) ↔ ∀ x, b x x = 0) ∧
      (∀ q₀, IsRef b q₀ → (∀ q, IsRef b q ↔ ∃! a, q = q₀ + ⇑(b a)) ∧
        Nat.card {q // IsRef b q} = Fintype.card V) ∧
      (∀ q, IsRef b q →
        ∃ g : ℕ, Fintype.card V = 2 ^ (2 * g) ∧ gauss q = arf q * 2 ^ g ∧
        (∀ a, gauss (q + ⇑(b a)) = sgn (q a) * gauss q ∧ arf (q + ⇑(b a)) = sgn (q a) * arf q) ∧
        (∀ T : V ≃ₗ[ZMod 2] V, (∀ x y, b (T x) (T y) = b x y) →
          IsRef b (q ∘ T) ∧ arf (q ∘ T) = arf q) ∧
        (∑ e, arf (q + ⇑(b e)) = 2 ^ g) ∧
        (∀ (F : (V → ZMod 2) → ℚ) (e : V), F (q + ⇑(b e)) =
          (1 / 2 ^ g) * arf (q + ⇑(b e)) * ∑ a, sgn (b a e) * proj b g q F a) ∧
        (∀ (F : (V → ZMod 2) → ℚ) (T : V ≃ₗ[ZMod 2] V), (∀ x y, b (T x) (T y) = b x y) →
          proj b g q (fun p => F (p ∘ T)) 0 = proj b g q F 0))) ∧
    (∀ (V W : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
      (b : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2),
      (∀ v, (∀ w, b v w = 0) → v = 0) → (∀ w, (∀ v, b v w = 0) → w = 0) →
      ∀ F : V → ℚ,
        (∀ v, F v = ∑ w, sgn (b v w) * ((1 / Fintype.card V) * ∑ u, sgn (b u w) * F u)) ∧
        (∀ w v, (1 / Fintype.card V) * ∑ u, sgn (b u w) * F (u + v) =
          sgn (b v w) * ((1 / Fintype.card V) * ∑ u, sgn (b u w) * F u))) ∧
    (∃ b : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2), b.IsSymm ∧ b.Nondegenerate ∧
      (∀ r s, IsRef b (torus r s) ∧ arf (torus r s) = if r = 1 ∧ s = 1 then -1 else 1) ∧
      (∀ q, IsRef b q ↔ ∃ r s, q = torus r s) ∧
      ∀ F : ((Fin 2 → ZMod 2) → ZMod 2) → ℚ, proj b 1 (torus 0 0) F 0 =
        (1 / 2) * (F (torus 0 0) + F (torus 0 1) + F (torus 1 0) - F (torus 1 1))) := by
  sorry

end OMA.S_mo_315262
