/-
Rational quartic surfaces in P^3: triple-point birational projection and cone/double cases

Source: https://mathoverflow.net/questions/319724
The question asks about Noether's classification of singularities of irreducible
rational quartic surfaces X in P^3:
(a) a point q of multiplicity 4 (cone over a rational quartic curve),
(b) a point q of multiplicity 3 (projection away from q is a birational map X ⇢ P^2),
(c) a curve of singular points, or (d)/(e) infinitely near double lines/points.

We formalize the exact algebraic geometry of cases (a), (b), and the double-point
projection over an arbitrary field K:
1. Embed P^2 coordinates into P^3 via lift3 : MvPolynomial (Fin 3) K ->+*
   MvPolynomial (Fin 4) K (x_i ↦ x_i for i = 0,1,2, leaving x_3 = w free).
   For any homogeneous F3 of degree 3 and F4 of degree 4 in (x, y, z), set
   F = w * lift3 F3 + lift3 F4. Then:
   - F is homogeneous of degree 4;
   - q = (0, 0, 0, 1) has multiplicity >= 3: F(q) = 0, every first partial
     derivative (pderiv i F)(q) = 0, and every second partial derivative
     (pderiv i (pderiv j F))(q) = 0.
2. Exact birational projection from q = [0:0:0:1]:
   With projMap F3 F4 p = ![p 0 * F3(p), p 1 * F3(p), p 2 * F3(p), -F4(p)] and
   forgetW r = fun i => r i.castSucc, on the nonempty-complement open loci
   U = {p : Fin 3 -> K | F3(p) != 0} and V = {r : Fin 4 -> K | F(r) = 0 ∧ F3(forgetW r) != 0}:
   - projMap preserves the quartic equation F(projMap p) = 0 and satisfies
     F3(forgetW (projMap p)) = F3(p)^4 != 0;
   - forgetW (projMap p) = F3(p) • p and projMap (forgetW r) = F3(forgetW r) • r
     (mutually inverse morphisms on projective space modulo K^x scaling!).
3. Case (a) quadruple-point cone: if F = lift3 F4 (no w term), then for every
   point (x, y, z, w) on V(F) and every t : K, (x, y, z, t) lies on V(F).
4. Double-point fiber bound: for F = w^2 * lift3 F2 + w * lift3 F3 + lift3 F4
   with F2(p) != 0, the fiber over p = (x, y, z) has at most 2 solutions for w.

Not formalized: completeness of Noether/Jessop's classification of rational
quartic surfaces (including tacnodes and the remaining Jessop types).

Conventions: Explicit universe u; homogeneous polynomials via MvPolynomial.IsHomogeneous.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_319724

universe u

/-- Embed K[x, y, z] into K[x, y, z, w] via the first three coordinates. -/
noncomputable def lift3 {K : Type u} [Field K] :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 4) K :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

/-- Quartic surface polynomial w * F3(x,y,z) + F4(x,y,z) with triple point at [0:0:0:1]. -/
noncomputable def tripleQuartic {K : Type u} [Field K]
    (F3 F4 : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 3 * lift3 F3 + lift3 F4

/-- The point q = (0, 0, 0, 1) representing [0:0:0:1] in P^3. -/
def qPt (K : Type u) [Field K] : Fin 4 → K := ![0, 0, 0, 1]

/-- Drop the w-coordinate: projection from [0:0:0:1] onto P^2. -/
def forgetW {K : Type u} [Field K] (r : Fin 4 → K) : Fin 3 → K :=
  fun i => r i.castSucc

/-- Inverse rational map P^2 ⇢ X sending [x:y:z] to [x*F3 : y*F3 : z*F3 : -F4]. -/
noncomputable def projInv {K : Type u} [Field K]
    (F3 F4 : MvPolynomial (Fin 3) K) (p : Fin 3 → K) : Fin 4 → K :=
  ![p 0 * MvPolynomial.eval p F3,
    p 1 * MvPolynomial.eval p F3,
    p 2 * MvPolynomial.eval p F3,
    -MvPolynomial.eval p F4]

theorem main : ∀ (K : Type u) [Field K] (F3 F4 : MvPolynomial (Fin 3) K), F3.IsHomogeneous 3 → F4.IsHomogeneous 4 → (tripleQuartic F3 F4).IsHomogeneous 4 ∧ MvPolynomial.eval (qPt K) (tripleQuartic F3 F4) = 0 ∧ (∀ i : Fin 4, MvPolynomial.eval (qPt K) (MvPolynomial.pderiv i (tripleQuartic F3 F4)) = 0) ∧ (∀ i j : Fin 4, MvPolynomial.eval (qPt K) (MvPolynomial.pderiv i (MvPolynomial.pderiv j (tripleQuartic F3 F4))) = 0) ∧ (∀ p : Fin 3 → K, MvPolynomial.eval p F3 ≠ 0 → MvPolynomial.eval (projInv F3 F4 p) (tripleQuartic F3 F4) = 0 ∧ MvPolynomial.eval (forgetW (projInv F3 F4 p)) F3 = MvPolynomial.eval p F3 ^ 4 ∧ MvPolynomial.eval (forgetW (projInv F3 F4 p)) F3 ≠ 0 ∧ forgetW (projInv F3 F4 p) = MvPolynomial.eval p F3 • p) ∧ (∀ r : Fin 4 → K, MvPolynomial.eval r (tripleQuartic F3 F4) = 0 → MvPolynomial.eval (forgetW r) F3 ≠ 0 → projInv F3 F4 (forgetW r) = MvPolynomial.eval (forgetW r) F3 • r) ∧ (∀ (r : Fin 4 → K) (t : K), MvPolynomial.eval r (lift3 F4) = 0 → MvPolynomial.eval (![r 0, r 1, r 2, t]) (lift3 F4) = 0) ∧ (∀ (F2 : MvPolynomial (Fin 3) K) (p : Fin 3 → K), MvPolynomial.eval p F2 ≠ 0 → ∀ w1 w2 w3 : K, let F := MvPolynomial.X 3 ^ 2 * lift3 F2 + MvPolynomial.X 3 * lift3 F3 + lift3 F4; MvPolynomial.eval ![p 0, p 1, p 2, w1] F = 0 → MvPolynomial.eval ![p 0, p 1, p 2, w2] F = 0 → MvPolynomial.eval ![p 0, p 1, p 2, w3] F = 0 → w1 = w2 ∨ w1 = w3 ∨ w2 = w3) := by sorry

end OMA.S_mo_319724
