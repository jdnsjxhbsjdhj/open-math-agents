import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic

/-!
Source: https://mathoverflow.net/questions/501111
Credit: @Kay0k1

Multiplicity obstruction in a finite counting-measure model. Consider
X = G × Y with left translation on G and trivial action on Y, for example
the rational points of a split torus times affine space over a finite field.
For every complex character the corresponding semi-invariant subspace of
L²(X) has dimension exactly |Y|, via evaluation on the identity slice.
Thus for nonempty Y the set of character labels stays fixed while the
multiplicities can grow arbitrarily. Our convention f(gx) = χ(g) f(x)
labels the inverse character of the pullback action. This tests what a
character parameter set alone can recover, not the full Knop-Schalke
datum or an analytic Plancherel formula over local fields.
-/

namespace OMA.S_mo_501111

variable {G : Type} [Group G]

def weight (Y : Type) (χ : G →* ℂ) : Submodule ℂ (G × Y → ℂ) where
  carrier := {f | ∀ g x y, f (g * x, y) = χ g * f (x, y)}
  zero_mem' := by intro g x y; simp
  add_mem' := by
    intro f h hf hh g x y
    simp only [Pi.add_apply, hf g x y, hh g x y, mul_add]
  smul_mem' := by
    intro c f hf g x y
    simp only [Pi.smul_apply, smul_eq_mul, hf g x y, mul_left_comm c (χ g)]

theorem main :
    ∀ (G Y : Type) [Group G] [Fintype G] [Fintype Y] (χ : G →* ℂ),
      (∃ e : weight Y χ ≃ₗ[ℂ] (Y → ℂ), ∀ f y, e f y = f.val (1, y)) ∧
      Module.finrank ℂ (weight Y χ) = Fintype.card Y := by
  sorry

end OMA.S_mo_501111
