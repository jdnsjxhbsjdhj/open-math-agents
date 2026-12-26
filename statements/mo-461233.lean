import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity

/-!
Source: https://mathoverflow.net/questions/461233
Credit: @Kay0k1

Height rigidity under integral Tate approximation. For two objects of
heights x and y, record the following inputs in each direction. At every
modulus m greater than one an invertible map on torsion is realized by an
isogeny of degree D: in bases its determinant is D modulo m up to a unit.
The isogeny formula is exp(2d(y-x)) I^2 = D^d, with d the field degree
and I the index on invariant differentials. We show x=y. In particular a
height bound on representatives transfers with no loss to the whole family.

This is the arithmetic deduction for isomorphic full integral adelic Tate
modules: the approximation input models lifting a Galois isomorphism modulo
m by integral Hom density. Neither the Tate isogeny theorem nor the height
formula is proved here. A single rational Tate module does not supply these
inputs. No effective enumeration of representatives is claimed.
-/

namespace OMA.S_mo_461233

def Approx (d r : ℕ) (x y : ℝ) : Prop :=
  ∀ m : ℕ, 1 < m → ∃ (D I : ℕ) (T : Matrix (Fin r) (Fin r) (ZMod m))
    (u : (ZMod m)ˣ), 0 < D ∧ 0 < I ∧ IsUnit T.det ∧
    T.det = (D : ZMod m) * u ∧
    Real.exp (2*d*(y-x)) * (I : ℝ)^2 = (D : ℝ)^d

theorem main :
    ∀ d r : ℕ, 0 < d →
    (∀ x y : ℝ, Approx d r x y → Approx d r y x → x = y) ∧
    (∀ (A : Type) (h : A → ℝ) (S : Set A) (B : ℝ),
      (∀ a, ∃ b ∈ S, Approx d r (h a) (h b) ∧ Approx d r (h b) (h a)) →
      ((∀ a, h a ≤ B) ↔ ∀ b ∈ S, h b ≤ B)) := by
  sorry

end OMA.S_mo_461233
