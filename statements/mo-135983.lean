import Mathlib

/-!
# Pushforward of the Euler characteristic along a map of the affine line: tame maps and the Artin-Schreier map

Source: https://mathoverflow.net/questions/135983

The post recalls that the pushforward of constructible functions, (f_* xi)(p) = sum over n of n chi(fibre of xi = n
over p), is functorial over the complex numbers and is not functorial in characteristic p. The standard
counterexample is the Artin-Schreier map g(z) = z^p - z of the affine line: g_* 1 = p, so the pushforward of g_* 1 to
the point is p, while the pushforward of 1 to the point is chi(A^1) = 1. The post says that the problem seems to be
the wild ramification at infinity, and asks what is known now.

Here g is a polynomial map of the affine line over an algebraically closed field k. `fiberCard g c` is the number of
points of the fibre over c, that is (g_* 1)(c). `pushforwardEuler g` is the pushforward of g_* 1 to the point, computed
with chi(point) = 1 and chi(A^1 minus s points) = 1 - s: if g_* 1 equals d = deg g outside a finite set S, it is
d (1 - #S) + sum over c in S of (g_* 1)(c) = d - sum over c of (d - (g_* 1)(c)).

`main` states:
1. (Tame maps.) If deg g is not zero in k and no ramification index of g is zero in k, then g_* 1 = deg g outside
   a finite set and the pushforward of g_* 1 to the point is 1 = chi(A^1): functoriality holds for g.
2. In characteristic zero this holds for every nonconstant g.
3. (Artin-Schreier.) In characteristic p every fibre of z^p - z has exactly p points, and the pushforward of g_* 1 to
   the point is p.
-/

namespace OMA.S_mo_135983

open Polynomial

/-- The number of points of the fibre of `g` over `c`. -/
noncomputable def fiberCard {k : Type} [Field k] (g : k[X]) (c : k) : ℕ :=
  {z : k | g.eval z = c}.ncard

/-- The pushforward to the point of the function `c ↦ fiberCard g c` on the affine line. -/
noncomputable def pushforwardEuler {k : Type} [Field k] (g : k[X]) : ℤ :=
  (g.natDegree : ℤ) - ((∑ᶠ c : k, (g.natDegree - fiberCard g c) : ℕ) : ℤ)

theorem main :
    -- 1. tame maps
    (∀ (k : Type) [Field k] [IsAlgClosed k] (g : k[X]), (g.natDegree : k) ≠ 0 →
      (∀ z : k, ((g - C (g.eval z)).rootMultiplicity z : k) ≠ 0) →
      {c : k | fiberCard g c ≠ g.natDegree}.Finite ∧ pushforwardEuler g = 1) ∧
    -- 2. characteristic zero
    (∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (g : k[X]), 0 < g.natDegree →
      {c : k | fiberCard g c ≠ g.natDegree}.Finite ∧ pushforwardEuler g = 1) ∧
    -- 3. the Artin-Schreier map
    (∀ (p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime →
      (∀ c : k, fiberCard (X ^ p - X : k[X]) c = p) ∧ pushforwardEuler (X ^ p - X : k[X]) = p) := by
  sorry

end OMA.S_mo_135983
