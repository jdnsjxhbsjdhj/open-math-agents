import Mathlib

/-!
# Surfaces dominated by a product of curves

Source: https://mathoverflow.net/questions/103796

The question asks which smooth projective surfaces over a finite field admit a dominant rational map from a product of
two curves. The theorem gives an explicit family, over every field k: the surfaces in projective space with
equation f(x0, x1) = g(x2, x3), where f and g are any two nonzero binary forms of the same degree m.
They are dominated by the product of the plane curves z^m = f(x, y) and z^m = g(x, y), through the map
([a, b, c], [a', b', c']) to [a c', b c', a' c, b' c], which is defined over the prime field.
All diagonal surfaces are of this form, in particular smooth surfaces of every degree not divisible by the characteristic.

Points are taken over an algebraically closed field K containing k. Dominant means that a homogeneous
polynomial vanishing on the image vanishes on the surface.
-/

namespace OMA.S_mo_103796

open MvPolynomial LinearAlgebra.Projectivization

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- The value of a binary form at (a, b). -/
noncomputable def val (f : MvPolynomial (Fin 2) k) (a b : K) : K := aeval ![a, b] f

/-- The plane curve z ^ m = f(x, y). -/
def OnCurve (f : MvPolynomial (Fin 2) k) (m : ℕ) (p : ℙ K (Fin 3 → K)) : Prop :=
  p.rep 2 ^ m = val f (p.rep 0) (p.rep 1)

/-- The surface f(x0, x1) = g(x2, x3). -/
def OnSurface (f g : MvPolynomial (Fin 2) k) (x : ℙ K (Fin 4 → K)) : Prop :=
  val f (x.rep 0) (x.rep 1) = val g (x.rep 2) (x.rep 3)

/-- The formula for the map from the product of the curves, on coordinates. -/
def phi (v w : Fin 3 → K) : Fin 4 → K := ![v 0 * w 2, v 1 * w 2, w 0 * v 2, w 1 * v 2]

/-- The rational map is defined at (p, q) and sends it to x. -/
def Maps (p q : ℙ K (Fin 3 → K)) (x : ℙ K (Fin 4 → K)) : Prop :=
  ∃ h : phi p.rep q.rep ≠ 0, x = Projectivization.mk K (phi p.rep q.rep) h

theorem main : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K] (m : ℕ), 1 ≤ m →
    (∀ f g : MvPolynomial (Fin 2) k, f.IsHomogeneous m → g.IsHomogeneous m → f ≠ 0 → g ≠ 0 →
      -- the map goes to the surface, and is defined where the last coordinates are not both zero
      (∀ p q : ℙ K (Fin 3 → K), OnCurve f m p → OnCurve g m q →
        ((∃ x, Maps p q x) ↔ p.rep 2 ≠ 0 ∨ q.rep 2 ≠ 0) ∧ ∀ x, Maps p q x → OnSurface f g x) ∧
      -- it is dominant
      (∀ (d : ℕ) (H : MvPolynomial (Fin 4) K), H.IsHomogeneous d →
        (∀ p q x, OnCurve f m p → OnCurve g m q → Maps p q x → eval x.rep H = 0) →
        ∀ x, OnSurface f g x → eval x.rep H = 0) ∧
      -- on the open part of the surface where f is not zero it is onto with finite fibres,
      -- which have m points if m is not divisible by the characteristic
      (∀ x : ℙ K (Fin 4 → K), OnSurface f g x → val f (x.rep 0) (x.rep 1) ≠ 0 →
        {z : ℙ K (Fin 3 → K) × ℙ K (Fin 3 → K) |
          OnCurve f m z.1 ∧ OnCurve g m z.2 ∧ Maps z.1 z.2 x}.Nonempty ∧
        {z : ℙ K (Fin 3 → K) × ℙ K (Fin 3 → K) |
          OnCurve f m z.1 ∧ OnCurve g m z.2 ∧ Maps z.1 z.2 x}.Finite ∧
        ((m : k) ≠ 0 → {z : ℙ K (Fin 3 → K) × ℙ K (Fin 3 → K) |
          OnCurve f m z.1 ∧ OnCurve g m z.2 ∧ Maps z.1 z.2 x}.ncard = m))) ∧
    -- diagonal surfaces are in the family, and are smooth if m is not divisible by the characteristic
    (∀ a b c d : k, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → ∃ f g : MvPolynomial (Fin 2) k,
      f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ≠ 0 ∧ g ≠ 0 ∧
      (∀ x : ℙ K (Fin 4 → K), OnSurface f g x ↔
        aeval x.rep (C a * X 0 ^ m + C b * X 1 ^ m + C c * X 2 ^ m + C d * X 3 ^ m :
          MvPolynomial (Fin 4) k) = 0) ∧
      ((m : k) ≠ 0 → ∀ x : ℙ K (Fin 4 → K), ∃ i, aeval x.rep (pderiv i
        (C a * X 0 ^ m + C b * X 1 ^ m + C c * X 2 ^ m + C d * X 3 ^ m :
          MvPolynomial (Fin 4) k)) ≠ 0)) := by
  sorry

end OMA.S_mo_103796
