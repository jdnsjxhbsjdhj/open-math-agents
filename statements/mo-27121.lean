import Mathlib

namespace OMA.S_mo_27121

open PowerSeries

/- A series f is a logarithm of the multiplicative formal group law a + b + beta a b of K-theory
   when f(x + y + beta x y) = f(x) + f(y). The additive formal group law is the one of a Weil
   cohomology theory, where the first Chern class of a tensor product is the sum. -/
def IsLog {A : Type} [CommRing A] (beta : A) (f : PowerSeries A) : Prop :=
  constantCoeff f = 0 ∧ coeff 1 f = 1 ∧
  f.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1
      + MvPowerSeries.C beta * (MvPowerSeries.X 0 * MvPowerSeries.X 1) : MvPowerSeries (Fin 2) A)
    = f.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A)
      + f.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) A)

theorem main :
    (∀ (A : Type) [CommRing A] (beta : A) (f : PowerSeries A), IsLog beta f →
        ∀ n : ℕ, 1 ≤ n → (n : A) * coeff n f = (-beta) ^ (n - 1)) ∧
    (∀ (A : Type) [CommRing A] (beta : A) (p : ℕ), 2 ≤ p → (p : A) = 0 → beta ^ (p - 1) ≠ 0 →
        ¬ ∃ f : PowerSeries A, IsLog beta f) ∧
    (¬ ∃ f : PowerSeries ℤ, IsLog 1 f) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (beta : Aˣ),
        let e : A → A := fun s => ((beta⁻¹ : Aˣ) : A) * (IsNilpotent.exp ((beta : A) * s) - 1)
        (∀ s t : A, IsNilpotent s → IsNilpotent t →
            e (s + t) = e s + e t + (beta : A) * (e s * e t)) ∧
        (∀ s : A, IsNilpotent s → IsNilpotent (e s)) ∧
        (∀ s t : A, IsNilpotent s → IsNilpotent t → e s = e t → s = t)) := by
  sorry

end OMA.S_mo_27121
