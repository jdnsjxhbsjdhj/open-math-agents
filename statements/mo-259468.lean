import Mathlib

/-!
# The critical level for gl_2 is not determined by the Killing form alone

Source: https://mathoverflow.net/questions/259468
Credit: @Kay0k1

The post asks whether the Feigin-Frenkel results (centre at the critical level equals functions
on opers, and its refinements) hold verbatim for a reductive Lie algebra, mainly gl_n. For a
reductive algebra the level is an invariant symmetric form, and for gl_n the space of such forms
is two dimensional, while the critical level of Feigin-Frenkel is -1/2 of the Killing form,
which is degenerate on the centre. We compute everything explicitly for gl_2 = M_2(C).

main states:
1. the Killing form of gl_2 is K(X, Y) = 4 tr(XY) - 2 tr(X) tr(Y);
2. every invariant symmetric bilinear form on gl_2 is a tr(XY) + b tr(X) tr(Y), and every such
   form is invariant: the possible levels form a two dimensional family;
3. the level a tr(XY) + b tr(X) tr(Y) pairs the identity (the centre) trivially with everything
   exactly when a + 2 b = 0, i.e. exactly then the loop algebra of the centre is central in the
   affine algebra (its cocycle n kappa(1, Y) vanishes);
4. the Feigin-Frenkel critical level -K/2 = -2 tr(XY) + tr(X) tr(Y) satisfies this, and on sl_2 it
   is -2 tr(XY), the critical level of sl_2.
So verbatim statements require the critical level to be chosen as -K/2 (level 0 on the centre);
every other extension of the sl_2 critical level to gl_2 gives a Heisenberg factor at nonzero
level, whose loop elements are not central.
-/

namespace OMA.S_mo_259468

/-- The Lie algebra gl_2 over C. -/
abbrev gl2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The commutator Lie ring structure on gl_2. -/
instance : LieRing gl2 := LieRing.ofAssociativeRing

theorem main :
    (∀ X Y : gl2, killingForm ℂ gl2 X Y = 4 * (X * Y).trace - 2 * (X.trace * Y.trace)) ∧
    (∀ B : LinearMap.BilinForm ℂ gl2,
      (∀ x y z : gl2, B (x * y - y * x) z = B x (y * z - z * y)) →
      (∀ x y : gl2, B x y = B y x) →
      ∃ a b : ℂ, ∀ X Y : gl2, B X Y = a * (X * Y).trace + b * (X.trace * Y.trace)) ∧
    (∀ (a b : ℂ) (x y z : gl2),
      a * ((x * y - y * x) * z).trace + b * ((x * y - y * x).trace * z.trace) =
        a * (x * (y * z - z * y)).trace + b * (x.trace * (y * z - z * y).trace)) ∧
    (∀ a b : ℂ, (∀ Y : gl2, a * ((1 : gl2) * Y).trace + b * ((1 : gl2).trace * Y.trace) = 0) ↔
      a + 2 * b = 0) ∧
    (∀ Y : gl2, (-(1 / 2) : ℂ) * killingForm ℂ gl2 1 Y = 0) ∧
    (∀ X Y : gl2, X.trace = 0 → Y.trace = 0 →
      (-(1 / 2) : ℂ) * killingForm ℂ gl2 X Y = -2 * (X * Y).trace) := by
  sorry

end OMA.S_mo_259468
