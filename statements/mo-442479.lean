import Mathlib

/-!
# Where the twisted action on the pushforward from a Bruhat cell comes from, for sl2

Source: https://mathoverflow.net/questions/442479

The post asks where the action of the twisted differential operators on the pushforward of the
structure sheaf of a Bruhat cell comes from for arbitrary weights, and why the naive formula
h = 2 z d + n fails on the open cell of the projective line. We follow the convention of the
post: near the closed cell z = 0 the action is
  e = z^2 d + n z,  f = - d,  h = 2 z d + n.
With w = 1/z near the other fixed point the action is
  e = - d_w,  f = w^2 d_w + n w,  h = - (2 w d_w + n).
Here n is any scalar, integral or not. main states:
1. for every module over the Weyl algebra of a cell (indeed in any algebra containing x, d with
   d x - x d = 1) both sets of formulas satisfy the sl2 relations, with the same Casimir
   scalar n^2 - 2 n. So an ordinary D-module on a cell becomes twisted through a
   trivialisation of the twist over that cell;
2. where z is invertible the two formulas agree after replacing d by d - n / z, which is again
   a Weyl pair. This shift is the gluing of the twisted sheaf, and it is what the naive
   computation in the post omits;
3. if n = m is an integer the shift is conjugation by z^m, so there the two descriptions are
   intertwined by the transition function of a line bundle;
4. open cell, functions k[w]: w^j has weight - n - 2 j, e w^j = - j w^(j-1),
   f w^j = (n + j) w^(j+1), and every nonzero e-stable subspace contains the highest weight
   vector 1. This is the dual Verma module of highest weight - n. The vector 1 generates
   freely under f exactly when n is not in {0, -1, -2, ...};
5. closed cell, delta functions (the basis vector d^j delta is written X^j): weights
   n - 2 - 2 j as in the post, e and f explicit, and f^j delta = (-1)^j d^j delta, so this is
   the Verma module of highest weight n - 2.

Scope: sl2 and the projective line, in the two standard charts, over a field of characteristic
zero. Sheaves, the localization theorem, side switching, the dual of the open pushforward and
general flag varieties are not formalized. The words Verma and dual Verma are interpretations
of the explicit formulas.
-/

open Polynomial

namespace OMA.S_mo_442479

/-- The sl2 relations, with a prescribed value c of the Casimir h^2 + 2 h + 4 f e. -/
def Sl2WithCasimir {k A : Type} [Field k] [Ring A] [Algebra k A] (e f h : A) (c : k) : Prop :=
  e * f - f * e = h ∧ h * e - e * h = 2 * e ∧ h * f - f * h = -(2 * f) ∧
    h * h + 2 * h + 4 * (f * e) = algebraMap k A c

section
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

/-- Chart at the closed cell. -/
def eZ (n : k) (z d : A) : A := z * z * d + algebraMap k A n * z
def fZ (d : A) : A := -d
def hZ (n : k) (z d : A) : A := 2 * (z * d) + algebraMap k A n

/-- Chart at the other fixed point, that is on the open cell. -/
def eW (d : A) : A := -d
def fW (n : k) (w d : A) : A := w * w * d + algebraMap k A n * w
def hW (n : k) (w d : A) : A := -(2 * (w * d) + algebraMap k A n)
end

/-- Multiplication by the variable and the derivative, as operators on polynomials. -/
noncomputable def mulX (k : Type) [Field k] : Module.End k k[X] := LinearMap.mulLeft k X
noncomputable def der (k : Type) [Field k] : Module.End k k[X] := derivative

theorem main : ∀ (k : Type) [Field k] [CharZero k] (n : k),
    (∀ (A : Type) [Ring A] [Algebra k A] (x d : A), d * x - x * d = 1 →
      Sl2WithCasimir (eZ n x d) (fZ d) (hZ n x d) (n ^ 2 - 2 * n) ∧
      Sl2WithCasimir (eW d) (fW n x d) (hW n x d) (n ^ 2 - 2 * n)) ∧
    (∀ (A : Type) [Ring A] [Algebra k A] (z : Aˣ) (d : A), d * z - z * d = 1 →
      let w : A := ((z⁻¹ : Aˣ) : A)
      let dw : A := -(z * z * d)
      let d' : A := d - algebraMap k A n * w
      dw * w - w * dw = 1 ∧ d' * z - z * d' = 1 ∧
      eW dw = eZ n (z : A) d' ∧ fW n w dw = fZ d' ∧ hW n w dw = hZ n (z : A) d' ∧
      ∀ m : ℤ, n = m → d' * ((z ^ m : Aˣ) : A) = ((z ^ m : Aˣ) : A) * d) ∧
    ((∀ j : ℕ, hW n (mulX k) (der k) (X ^ j) = (-n - 2 * j) • X ^ j ∧
        eW (der k) (X ^ j) = (-(j : k)) • X ^ (j - 1) ∧
        fW n (mulX k) (der k) (X ^ j) = (n + j) • X ^ (j + 1)) ∧
      (∀ V : Submodule k k[X], V ≠ ⊥ → (∀ p ∈ V, eW (der k) p ∈ V) → (1 : k[X]) ∈ V) ∧
      ((∀ j : ℕ, ((fW n (mulX k) (der k)) ^ j) 1 ≠ 0) ↔ ∀ m : ℕ, n ≠ -(m : k))) ∧
    (mulX k * -der k - -der k * mulX k = 1 ∧
      ∀ j : ℕ, hZ n (-der k) (mulX k) (X ^ j) = (n - 2 - 2 * j) • X ^ j ∧
        eZ n (-der k) (mulX k) (X ^ j) = ((j : k) * (j + 1 - n)) • X ^ (j - 1) ∧
        ((fZ (mulX k)) ^ j) (1 : k[X]) = ((-1 : k) ^ j) • X ^ j) := by
  sorry

end OMA.S_mo_442479
