import Mathlib

/-!
# Zeta functions and the affine space of dimension s: the half shift and supersingular curves

Source: https://mathoverflow.net/questions/25216

The post asks what fractional motives are good for, and (second edit) what is meant by the old heuristic idea that
the value of an L-function at a non-integer s is related to the dimension of an auxiliary affine space A^s by which one
multiplies a given scheme.

This file states the mechanism on zeta functions over a finite field with q elements. A variety is represented by its
numbers of points `N m` over the extensions of degree m >= 1, and its zeta function Z is the formal series with
Z (0) = 1 and Z' / Z = sum over m >= 1 of N_m T^(m-1), that is Z = exp (sum N_m T^m / m). This is `IsZeta N Z`. The
coefficients lie in a field `K` of characteristic zero which contains q and, where needed, a square root r of q.

`main` states:
1. every sequence of numbers of points has exactly one zeta function;
2. the zeta function of a point (N_m = 1) is the inverse of 1 - T;
3. if the numbers of points are multiplied by a^m, then Z (T) becomes Z (a T). With a = q^n this is the product with
   the affine space A^n, and in the variable s (T = q^(-s)) it is the shift from s to s - n. With a = r = q^(1/2) it would
   be the product with an affine space of dimension 1/2, the shift from s to s - 1/2;
4. numbers of points add when zeta functions are multiplied;
5. the half shift is realized by a curve: if E has (1 - r^m)^2 points over the extension of degree m (an elliptic
   curve whose Frobenius is r, which is supersingular), then for every X
   Z (X x E, T) * Z (X, r T)^2 = Z (X, T) * Z (X, q T);
6. for X a point: Z (E, T) (1 - T) (1 - q T) = (1 - r T)^2.
-/

namespace OMA.S_mo_25216

/-- `Z` is the zeta function of the numbers of points `N m`, m >= 1: Z (0) = 1 and Z' = Z * sum N_(m+1) T^m. -/
def IsZeta {K : Type} [Field K] (N : ℕ → K) (Z : PowerSeries K) : Prop :=
  PowerSeries.constantCoeff Z = 1 ∧
    PowerSeries.derivative K Z = Z * PowerSeries.mk fun m => N (m + 1)

theorem main :
    ∀ (K : Type) [Field K] [CharZero K],
      (∀ N : ℕ → K, ∃! Z : PowerSeries K, IsZeta N Z) ∧
      (∀ Z : PowerSeries K, IsZeta (fun _ => (1 : K)) Z ↔ Z * (1 - PowerSeries.X) = 1) ∧
      (∀ (N : ℕ → K) (Z : PowerSeries K) (a : K), IsZeta N Z →
        IsZeta (fun m => a ^ m * N m) (PowerSeries.rescale a Z)) ∧
      (∀ (N M : ℕ → K) (Z W : PowerSeries K), IsZeta N Z → IsZeta M W →
        IsZeta (fun m => N m + M m) (Z * W)) ∧
      (∀ q r : K, r ^ 2 = q → ∀ (N : ℕ → K) (Z W : PowerSeries K), IsZeta N Z →
        IsZeta (fun m => N m * (1 - r ^ m) ^ 2) W →
        W * (PowerSeries.rescale r Z) ^ 2 = Z * PowerSeries.rescale q Z) ∧
      (∀ q r : K, r ^ 2 = q → ∀ W : PowerSeries K, IsZeta (fun m => (1 - r ^ m) ^ 2) W →
        W * ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) =
          (1 - PowerSeries.C r * PowerSeries.X) ^ 2) := by
  sorry

end OMA.S_mo_25216
