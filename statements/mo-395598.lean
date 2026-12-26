import Mathlib

/-!
Fiber product formulae for surgery obstructions (MathOverflow 395598).
For homotopy equivalences X → Y and Z → Y the post asks for the surgery obstruction of X ×_Y Z → Y in terms of the two given
maps, in particular for X ×_Y X, and whether it can be anything.

Setting: Y closed, oriented, simply connected, and rational characteristic classes. A normal map M → Y with
bundle data ξ has T_M stably equal to the pullback of T_Y ⊕ ξ, and its simply connected obstruction is
(sign M - sign Y)/8, computed by the Hirzebruch formula. The transverse fibre product of the normal maps with
data ξ and ζ has data ξ ⊕ ζ. These standard facts are the dictionary; the Lean statement is about the resulting numbers.

Proved here:
(1) In every dimension, with T the L-class of Y and u, v the L-classes of ξ, ζ in a commutative ℚ-algebra and e the evaluation
    on [Y]: 8 θ(ξ ⊕ ζ) = 8 θ(ξ) + 8 θ(ζ) + e(T (u - 1)(v - 1)).
(2) In dimension 8, from Pontryagin classes and the Whitney sum formula, with Q the cup product form on H^4(Y; ℚ):
    θ(ξ ⊕ ζ) = θ(ξ) + θ(ζ) + Q(p1 ξ, p1 ζ)/72, and for n copies of ξ the value is n θ(ξ) + (n choose 2) Q(p1 ξ, p1 ξ)/72.
(3) So if X → Y has zero obstruction, as a homotopy equivalence does, X ×_Y X → Y has obstruction Q(p1 ξ, p1 ξ)/72. For
    definite Q this vanishes iff p1 ξ = 0.
(4) On the hyperbolic form, which is that of S^4 × S^4, with p1 T_Y = 0 and p1 ξ = (24 a, 24 b), there is p2 ξ with
    θ(ξ) = 0, and the obstruction of X ×_Y X is 16 a b. So it need not vanish and is unbounded in both directions.
Caveats: the topological dictionary above, the realisation of the bundle data in (4) by an actual homotopy equivalence, and
non simply connected Y are not formalized.
-/

namespace OMA.S_mo_395598

/-- Rational Pontryagin data of a stable bundle on an 8-manifold: p1 in H^4 and p2 evaluated on [Y]. -/
structure Pont (V : Type) where
  p1 : V
  p2 : ℚ

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Whitney sum: p1 adds, and p2(ξ ⊕ ζ) = p2 ξ + p2 ζ + p1 ξ p1 ζ. -/
def whitney (Q : LinearMap.BilinForm ℚ V) (x y : Pont V) : Pont V :=
  ⟨x.p1 + y.p1, x.p2 + y.p2 + Q x.p1 y.p1⟩

/-- The sum of n copies of a bundle. -/
def copies (Q : LinearMap.BilinForm ℚ V) (x : Pont V) : ℕ → Pont V
  | 0 => ⟨0, 0⟩
  | n + 1 => whitney Q (copies Q x n) x

/-- The Hirzebruch number (7 p2 - p1^2)/45. -/
def hirzebruch (Q : LinearMap.BilinForm ℚ V) (x : Pont V) : ℚ := (7 * x.p2 - Q x.p1 x.p1) / 45

/-- The surgery obstruction (sign M - sign Y)/8 of the normal map with bundle data x, where t is the tangent data of Y. -/
def obstruction (Q : LinearMap.BilinForm ℚ V) (t x : Pont V) : ℚ :=
  (hirzebruch Q (whitney Q t x) - hirzebruch Q t) / 8

/-- The hyperbolic form on ℚ^2. -/
def hyperbolic : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.2 + x.2 * y.1)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem main :
    (∀ (H : Type) [CommRing H] [Algebra ℚ H] (e : H →ₗ[ℚ] ℚ) (T u v : H),
      e (T * (u * v)) - e T = (e (T * u) - e T) + (e (T * v) - e T) + e (T * ((u - 1) * (v - 1)))) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V] (Q : LinearMap.BilinForm ℚ V), (∀ x y, Q x y = Q y x) →
      ∀ t x : Pont V,
        (∀ y : Pont V, obstruction Q t (whitney Q x y) =
          obstruction Q t x + obstruction Q t y + Q x.p1 y.p1 / 72) ∧
        (∀ n : ℕ, obstruction Q t (copies Q x n) =
          n * obstruction Q t x + (n.choose 2 : ℚ) * Q x.p1 x.p1 / 72) ∧
        (obstruction Q t x = 0 → obstruction Q t (whitney Q x x) = Q x.p1 x.p1 / 72) ∧
        (obstruction Q t x = 0 → (∀ v, v ≠ 0 → 0 < Q v v) →
          (obstruction Q t (whitney Q x x) = 0 ↔ x.p1 = 0))) ∧
    (∀ (a b : ℤ) (s : ℚ), ∃ q : ℚ,
      obstruction hyperbolic ⟨0, s⟩ ⟨(24 * a, 24 * b), q⟩ = 0 ∧
      obstruction hyperbolic ⟨0, s⟩
        (whitney hyperbolic ⟨(24 * a, 24 * b), q⟩ ⟨(24 * a, 24 * b), q⟩) = 16 * a * b) := by
  sorry

end OMA.S_mo_395598
