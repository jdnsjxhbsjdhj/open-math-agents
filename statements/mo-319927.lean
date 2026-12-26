import Mathlib

/-!
Source: https://mathoverflow.net/questions/319927
Credit: @Kay0k1

Effectivity of the second Chern class for complete intersection Calabi-Yau threefolds in
products of projective spaces (all CICY configurations).

The ambient is a product of projective spaces P^(n a) with hyperplane classes J a, and the
equations have multidegrees q a j. Adjunction gives the total Chern class
  product over a of (1 + J a)^(n a + 1) divided by product over j of (1 + sum of q a j * J a).
It is evaluated here on J a = x a * t for arbitrary rational x a, so the coefficient of t^k
is the k-th Chern class as a form in x. Under the Calabi-Yau condition, c1 vanishes and
c2 is half the sum of C a b * J a * J b with every C a b nonnegative. Each J a * J b is the
class of an effective curve on a threefold, so c2 is effective for this whole family.
Adjunction and the effectivity of J a * J b are standard inputs from geometry.
General simply connected Calabi-Yau threefolds are not covered.
-/

namespace OMA.S_mo_319927

open PowerSeries

/-- Total Chern class of the configuration, restricted to the line `J a = x a * t`. -/
noncomputable def chern {m K : ℕ} (n : Fin m → ℕ) (q : Fin m → Fin K → ℕ) (x : Fin m → ℚ) :
    PowerSeries ℚ :=
  (∏ a, (1 + PowerSeries.C (x a) * PowerSeries.X) ^ (n a + 1)) *
    ∏ j, (1 + PowerSeries.C (∑ a, (q a j : ℚ) * x a) * PowerSeries.X)⁻¹

/-- Coefficient matrix of twice the second Chern class. -/
def form {m K : ℕ} (n : Fin m → ℕ) (q : Fin m → Fin K → ℕ) (a b : Fin m) : ℚ :=
  (∑ j, (q a j : ℚ) * (q b j : ℚ)) - if a = b then (n a : ℚ) + 1 else 0

theorem main :
    ∀ (m K : ℕ) (n : Fin m → ℕ) (q : Fin m → Fin K → ℕ),
      (∀ a, ∑ j, q a j = n a + 1) →
      (∀ a b, 0 ≤ form n q a b) ∧
      ∀ x : Fin m → ℚ, coeff 1 (chern n q x) = 0 ∧
        coeff 2 (chern n q x) = (∑ a, ∑ b, form n q a b * x a * x b) / 2 := by
  sorry

end OMA.S_mo_319927
