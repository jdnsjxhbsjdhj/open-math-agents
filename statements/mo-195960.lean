import Mathlib

/- Coefficient ring algebra behind forms of height n Johnson Wilson theory. A second choice of the top generator has the shape y plus x to the k, where x lies in the ideal of lower generators and for height two k equals p plus one. Inverting one choice does not invert the other, although an automorphism over the lower variables exchanges them, and after completion along the lower generators being a unit does not depend on the choice. Ring spectra, orientations, formal group laws and the classification of forms up to equivalence are not formalized. -/
namespace OMA.S_mo_195960

open Polynomial

theorem main :
    (∀ (R : Type) [CommRing R] [Nontrivial R] (k : ℕ), 0 < k →
      let y : Polynomial (Polynomial R) := X
      let y' : Polynomial (Polynomial R) := X + C (X ^ k)
      (¬ IsUnit (algebraMap (Polynomial (Polynomial R)) (Localization.Away y') y)) ∧
      (¬ IsUnit (algebraMap (Polynomial (Polynomial R)) (Localization.Away y) y')) ∧
      (∃ e : Polynomial (Polynomial R) ≃+* Polynomial (Polynomial R),
        e y = y' ∧ ∀ c, e (C c) = C c) ∧
      y'.map (evalRingHom 0) = y.map (evalRingHom 0)) ∧
    (∀ (A : Type) [CommRing A] (v : A) (f : PowerSeries A),
      IsUnit (PowerSeries.C v + PowerSeries.X * f) ↔ IsUnit v) ∧
    (∀ p : ℕ, 2 ≤ p → (p + 1) * (2 * (p - 1)) = 2 * (p ^ 2 - 1)) := by
  sorry

end OMA.S_mo_195960
