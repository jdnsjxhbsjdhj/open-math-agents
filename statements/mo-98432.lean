import Mathlib

/-!
Source: https://mathoverflow.net/questions/98432
Credit: @Kay0k1

Unipotent nil-group torsion criterion and characteristic-zero sharpness.
In any commutative ring R of prime characteristic p, every polynomial unit of
the form 1 + X * f (modeling elements of the Bass nil group NK_1(R)) where
f is nilpotent (f^k = 0) has finite p-power order: (1 + X * f)^(p^m) = 1
whenever k <= p^m. In contrast, over Z[eps]/(eps^2) (characteristic zero,
modeling integral dual numbers), 1 + X * eps is a unipotent element with
nilpotent eps^2 = 0 that has infinite order: (1 + X * eps)^n != 1 for all n > 0.
-/

namespace OMA.S_mo_98432

theorem main :
  (∀ {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
      (f : Polynomial R) (k m : ℕ),
      f ^ k = 0 → k ≤ p ^ m →
      (1 + Polynomial.X * f) ^ (p ^ m) = 1) ∧
  (let D := DualNumber ℤ
   let eps : D := DualNumber.eps
   eps ^ 2 = 0 ∧
   ∀ n : ℕ, 0 < n → (1 + Polynomial.X * Polynomial.C eps) ^ n ≠ 1) := by
  sorry

end OMA.S_mo_98432
