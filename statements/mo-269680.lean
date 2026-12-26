import Mathlib

/-!
# What rationality gives: coefficients extrapolate, and the value at infinity

Source: https://mathoverflow.net/questions/269680

R is an arbitrary commutative ring, for instance a localised Grothendieck ring of varieties,
so zero divisors are allowed. F is a series without constant term with F * Q = P, where Q has
constant term 1 and invertible leading coefficient and deg P is at most deg Q. Denominators
of the form (1 - u T^N) with u a unit, as in Denef-Loeser, are of this kind.
-/

namespace OMA.S_mo_269680

open Polynomial

/-- The two-sided sequence b satisfies the linear recurrence with characteristic data Q. -/
def Rec {R : Type} [CommRing R] (Q : R[X]) (b : ℤ → R) : Prop :=
  ∀ n : ℤ, ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * b (n - j) = 0

/-- b continues the coefficients of F from positive indices to all integers. -/
def Extends {R : Type} [CommRing R] (Q : R[X]) (F : PowerSeries R) (b : ℤ → R) : Prop :=
  (∀ n : ℕ, 1 ≤ n → b n = PowerSeries.coeff n F) ∧ Rec Q b

/-- F = P / Q with the normalisations above. -/
structure Rat {R : Type} [CommRing R] (F : PowerSeries R) (P Q : R[X]) : Prop where
  eq : F * (Q : PowerSeries R) = (P : PowerSeries R)
  zero : PowerSeries.constantCoeff F = 0
  deg : P.natDegree ≤ Q.natDegree
  one : Q.coeff 0 = 1
  unit : IsUnit Q.leadingCoeff

theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ (F : PowerSeries R) (P Q : R[X]), Rat F P Q →
        -- a unique two-sided continuation of the coefficients
        (∃! b : ℤ → R, Extends Q F b) ∧
        ∀ b : ℤ → R, Extends Q F b →
          -- the value at T = infinity is minus the continued coefficient of index 0
          P.coeff Q.natDegree = -(b 0) * Q.leadingCoeff ∧
          -- reciprocity: F(1/S) is minus the generating series of b at non-positive indices
          (PowerSeries.mk (fun m : ℕ => b (-(m : ℤ)))) * (Q.reflect Q.natDegree : PowerSeries R)
            = -(P.reflect Q.natDegree : PowerSeries R) ∧
          -- functional equation F(1/S) = F(S) holds exactly for odd coefficient sequences
          (F * (Q.reflect Q.natDegree : PowerSeries R) = (P.reflect Q.natDegree : PowerSeries R) ↔
            b 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → b (-(n : ℤ)) = -(b n))) ∧
      -- the value at infinity does not depend on the chosen fraction
      (∀ (F : PowerSeries R) (P Q P' Q' : R[X]), Rat F P Q → Rat F P' Q' →
        P.coeff Q.natDegree * Q'.leadingCoeff = P'.coeff Q'.natDegree * Q.leadingCoeff) ∧
      -- products of factors (1 - u T^N) with u a unit are admissible denominators
      (∀ (s : Finset ℕ) (u : ℕ → Rˣ) (N : ℕ → ℕ), (∀ i ∈ s, 1 ≤ N i) →
        (∏ i ∈ s, (1 - C (u i : R) * X ^ (N i))).coeff 0 = 1 ∧
        IsUnit (∏ i ∈ s, (1 - C (u i : R) * X ^ (N i))).leadingCoeff) := by
  sorry

end OMA.S_mo_269680
