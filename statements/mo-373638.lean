import Mathlib

/-!
# The slope method for the Kodaira dimension of the moduli space of stable curves

Source: https://mathoverflow.net/questions/373638

The post recalls that the moduli space of stable curves of genus g is of general type for g at least 24, and asks for
the idea of the method. The method of Harris, Mumford and Eisenbud is: compute the canonical class in the rational Picard
group, find an effective divisor whose class is known (the Brill-Noether divisor), and write the canonical class as a
positive multiple of the effective divisor, plus a positive multiple of the big and nef class lambda, plus an effective
combination of boundary divisors. Then the canonical class is big, which gives general type once one knows that the
singularities impose no adjunction conditions (Harris-Mumford). This file checks the decisive numerical step.

A class is written in the basis lambda, delta_0, delta_1, ..., delta_[g/2]: `lam` is the coefficient of lambda and `del i`
the coefficient of delta_i.
* `canon` is the canonical class 13 lambda - 2 delta_0 - 3 delta_1 - 2 delta_2 - ... - 2 delta_[g/2] (Harris-Mumford).
* `bn g` is the class of the Brill-Noether divisor up to a positive factor (Eisenbud-Harris):
  (g + 3) lambda - (g + 1)/6 delta_0 - sum over i of i (g - i) delta_i.
* `Decomp g b D` says that D = a (bn g) + b lambda + sum c_i delta_i with a positive and all c_i nonnegative.

`main` states:
1. For g at least 2, the canonical class decomposes with b positive if and only if g is at least 24.
   This is the bound in the post: it is exactly the condition that the slope 6 + 12/(g + 1) of the Brill-Noether divisor
   is less than the slope 13/2 of the canonical class.
2. For g = 23 the canonical class decomposes with b = 0, so the method gives only that the Kodaira dimension is
   nonnegative (the borderline case, later settled by other divisors).
3. The general slope criterion: if E = s lambda - delta_0 - sum b_i delta_i with s less than 13/2 and every b_i, i at
   least 1, at least 3/2, then canon = 2 E + (13 - 2 s) lambda + an effective combination of boundary divisors.
-/

namespace OMA.S_mo_373638

/-- A divisor class: the coefficient of lambda and the coefficients of the boundary classes delta_i. -/
structure DivClass where
  lam : ℚ
  del : ℕ → ℚ

/-- The canonical class of the moduli space of stable curves (Harris-Mumford). -/
def canon : DivClass := ⟨13, fun i => if i = 1 then -3 else -2⟩

/-- The class of the Brill-Noether divisor in genus g, up to a positive factor (Eisenbud-Harris). -/
def bn (g : ℕ) : DivClass :=
  ⟨(g : ℚ) + 3, fun i => if i = 0 then -((g : ℚ) + 1) / 6 else -((i : ℚ) * ((g : ℚ) - i))⟩

/-- `D = a (bn g) + b lambda + sum c_i delta_i` with `a` positive and every `c_i` with `i` at most `g/2` nonnegative. -/
def Decomp (g : ℕ) (b : ℚ) (D : DivClass) : Prop :=
  ∃ a : ℚ, 0 < a ∧ D.lam = a * (bn g).lam + b ∧ ∀ i ≤ g / 2, 0 ≤ D.del i - a * (bn g).del i

theorem main :
    (∀ g : ℕ, 2 ≤ g → ((∃ b : ℚ, 0 < b ∧ Decomp g b canon) ↔ 24 ≤ g)) ∧
    Decomp 23 0 canon ∧
    (∀ (s : ℚ) (b : ℕ → ℚ), s < 13 / 2 → (∀ i, 1 ≤ i → 3 / 2 ≤ b i) →
      13 - 2 * s > 0 ∧ canon.lam = 2 * s + (13 - 2 * s) ∧ canon.del 0 = 2 * (-1) ∧
      ∀ i, 1 ≤ i → 0 ≤ canon.del i - 2 * (-(b i))) := by
  sorry

end OMA.S_mo_373638
