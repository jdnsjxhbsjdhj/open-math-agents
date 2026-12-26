import Mathlib

/-!
# A Cohen-Macaulay, rationally chain connected surface that is not rationally connected

Source: https://mathoverflow.net/questions/415101
Credit: @Kay0k1

The surface is the projective cone x^3 + y^3 + z^3 = 0 in P^3 (coordinates x y z w) over a field k
in which 3 is nonzero. It is a hypersurface with vertex (0:0:0:1).

1. Vertex chart w = 1: the coordinate ring k[x,y][z]/(z^3 + x^3 + y^3) is a domain, is free of
   rank 3 over k[x,y], and (x, y) is a regular sequence on it (Cohen-Macaulay at the vertex).
2. The only singular direction of the affine cone is the vertex line.
3. Every point of the cone is joined to the vertex by a line on the cone, so any two points are
   joined by a chain of two lines.
4. Every polynomial (rational) curve on the cone stays on one line through the vertex after
   projection, so the two points (1:-1:0:0) and (1:0:-1:0) lie on no common rational curve.
-/

namespace OMA.S_mo_415101

open Polynomial

/-- The defining cubic of the chart w = 1, as a monic cubic in z over k[x][y]. -/
noncomputable def chart (k : Type) [Field k] : Polynomial (Polynomial (Polynomial k)) :=
  X ^ 3 + C (X ^ 3 + C (X ^ 3))

theorem main :
    ∀ (k : Type) [Field k], (3 : k) ≠ 0 →
      -- (1) the vertex chart is an integral Cohen-Macaulay surface
      (IsDomain (AdjoinRoot (chart k)) ∧
        Module.Free (Polynomial (Polynomial k)) (AdjoinRoot (chart k)) ∧
        Module.finrank (Polynomial (Polynomial k)) (AdjoinRoot (chart k)) = 3 ∧
        RingTheory.Sequence.IsRegular (AdjoinRoot (chart k))
          [(C X : Polynomial (Polynomial k)), X]) ∧
      -- (2) the gradient vanishes exactly on the vertex line
      (∀ x y z : k, (3 * x ^ 2 = 0 ∧ 3 * y ^ 2 = 0 ∧ 3 * z ^ 2 = 0) ↔ x = 0 ∧ y = 0 ∧ z = 0) ∧
      -- (3) rationally chain connected through the vertex (0:0:0:1)
      (∀ x y z w s t : k, x ^ 3 + y ^ 3 + z ^ 3 = 0 →
        (s * x + t * 0) ^ 3 + (s * y + t * 0) ^ 3 + (s * z + t * 0) ^ 3 = 0 ∧
        (s * x + t * 0, s * y + t * 0, s * z + t * 0, s * w + t * 1) =
          (s * x, s * y, s * z, s * w + t)) ∧
      -- (4) every rational curve projects to a single point of the base cubic
      (∀ a b c : Polynomial k, a ^ 3 + b ^ 3 + c ^ 3 = 0 →
        ∃ (g : Polynomial k) (u v w : k), a = C u * g ∧ b = C v * g ∧ c = C w * g) ∧
      -- (5) hence two explicit points of the cone lie on no common rational curve
      (¬ ∃ (a b c : Polynomial k) (s t l m : k), a ^ 3 + b ^ 3 + c ^ 3 = 0 ∧ l ≠ 0 ∧ m ≠ 0 ∧
        a.eval s = l ∧ b.eval s = -l ∧ c.eval s = 0 ∧
        a.eval t = m ∧ b.eval t = 0 ∧ c.eval t = -m) := by
  sorry

end OMA.S_mo_415101
