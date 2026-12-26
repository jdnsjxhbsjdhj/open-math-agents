import Mathlib

/-!
# Holomorphic tubular neighbourhoods of divisors at infinity

Source: https://mathoverflow.net/questions/364445

A smooth quasi-projective variety X is compactified by a normal crossing divisor D, and the question is what prevents the
components of D from having holomorphic tubular neighbourhoods. A tubular neighbourhood of D (an open neighbourhood
biholomorphic to a neighbourhood of the zero section of a line bundle on D) gives by composition with the bundle projection a
holomorphic retraction of an open neighbourhood onto D. The results below concern this retraction.

1. Example 1 of the post, for a vector space V (a bundle over a point), of any dimension: the compactification
   P(V + C) of V has the divisor at infinity P(V), the retraction [v : c] -> [v] is defined on the whole complement of the
   origin, and this complement is the total space of the line bundle O(1) over P(V): its points over the line p are the
   graphs of the linear forms on p.
2. Smoothness of the compactification and D = P^1 with positive normal bundle are not enough: the affine surface
   X = P^2 minus a smooth conic has the compactification P^2 whose divisor at infinity is the conic
   D = {[s^2 : s t : t^2]}, isomorphic to P^1, and no open neighbourhood of D in P^2 retracts holomorphically
   onto D. In particular D has no holomorphic tubular neighbourhood in P^2.

The second part comes from an obstruction on the first order neighbourhood of D (the tangent sequence of D in P^2 does not
split). Other compactifications of the same X are not discussed.
-/

open Topology

namespace OMA.S_mo_364445

/-- Openness in projective space: the cone over the set, without the origin, is open. -/
def IsOpenProj {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (U : Set (Projectivization ℂ V)) : Prop :=
  IsOpen {v : V | ∃ h : v ≠ 0, Projectivization.mk ℂ v h ∈ U}

/-- Holomorphic maps between projective spaces on U: near every point given by holomorphic homogeneous coordinates. -/
def HolOnProj {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (r : Projectivization ℂ V → Projectivization ℂ W) (U : Set (Projectivization ℂ V)) : Prop :=
  ∀ (v : V) (h : v ≠ 0), Projectivization.mk ℂ v h ∈ U → ∃ F : V → W, AnalyticAt ℂ F v ∧
    ∀ᶠ w in 𝓝 v, ∃ (h1 : w ≠ 0) (h2 : F w ≠ 0),
      r (Projectivization.mk ℂ w h1) = Projectivization.mk ℂ (F w) h2

/-- The map r is a holomorphic retraction of the open set U onto the subvariety of P(V) parametrized by P(W) through the
homogeneous map phi. -/
def IsHolRetraction {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (phi : W → V) (U : Set (Projectivization ℂ V)) (r : Projectivization ℂ V → Projectivization ℂ W) : Prop :=
  IsOpenProj U ∧ HolOnProj r U ∧ ∀ (w : W) (h : w ≠ 0), ∃ h' : phi w ≠ 0,
    Projectivization.mk ℂ (phi w) h' ∈ U ∧ r (Projectivization.mk ℂ (phi w) h') = Projectivization.mk ℂ w h

/-- The line q in V x C is the graph of the linear form psi on the line p in V. -/
def IsGraph {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (q : Projectivization ℂ (V × ℂ))
    (p : Projectivization ℂ V) (psi : p.submodule →ₗ[ℂ] ℂ) : Prop :=
  ∀ (v : V) (c : ℂ), (v, c) ∈ q.submodule ↔ ∃ h : v ∈ p.submodule, psi ⟨v, h⟩ = c

/-- The cone over the conic. -/
def conic (v : Fin 2 → ℂ) : Fin 3 → ℂ := ![v 0 ^ 2, v 0 * v 1, v 1 ^ 2]

theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V],
      ∃ (U : Set (Projectivization ℂ (V × ℂ))) (r : Projectivization ℂ (V × ℂ) → Projectivization ℂ V),
        (∀ (w : V × ℂ) (h : w ≠ 0), Projectivization.mk ℂ w h ∈ U ↔ w.1 ≠ 0) ∧
        IsHolRetraction (fun v : V => (v, (0 : ℂ))) U r ∧
        (∀ q ∈ U, ∃! psi : (r q).submodule →ₗ[ℂ] ℂ, IsGraph q (r q) psi) ∧
        (∀ (p : Projectivization ℂ V) (psi : p.submodule →ₗ[ℂ] ℂ), ∃! q, q ∈ U ∧ r q = p ∧ IsGraph q p psi)) ∧
    ¬ ∃ (U : Set (Projectivization ℂ (Fin 3 → ℂ)))
        (r : Projectivization ℂ (Fin 3 → ℂ) → Projectivization ℂ (Fin 2 → ℂ)), IsHolRetraction conic U r := by
  sorry

end OMA.S_mo_364445
