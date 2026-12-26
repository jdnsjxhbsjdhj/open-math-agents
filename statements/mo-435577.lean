import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Rat

/-!
# A nonzero Brauer residue at a rational point of the projective line

Source https://mathoverflow.net/questions/435577
Credit: @asternberg

Use the point at infinity of ℙ¹ over ℚ. Its local coordinate u is
1/X. The section u=0 is defined over ℤ, so in particular this is a
rational point of the kind in the question (which recalls Stix's
unramifiedness result for rational point sections).

We use the Galois cochain definitions. A Brauer representative is a
continuous multiplicative 2-cocycle on the absolute Galois group with
values in the nonzero elements of the algebraic closure. We also test
nontriviality against every 1-cochain. For a factor set inflated from
the constant extension, residue applies the order at the point and
then inverts the connecting map for ℤ → ℚ → ℚ/ℤ. Here the entire
factor set even takes values in ℚ(X), so this order is just negative
integer degree. H¹ of the residue field with trivial coefficients is
the group of continuous additive characters, with zero coboundaries.
-/

namespace OMA.S_mo_435577
noncomputable section
open scoped Classical

abbrev F := RatFunc ℚ
abbrev QZ := AddCircle (1:ℚ)

variable {E : Type} [Field E] [Algebra F E] [CharZero E]
abbrev consts (E : Type) [Field E] [CharZero E] := algebraicClosure ℚ E
abbrev G (E : Type) [Field E] [CharZero E] := (consts E ≃ₐ[ℚ] consts E)
abbrev H (E : Type) [Field E] [Algebra F E] := (E ≃ₐ[F] E)

def brauer (c : H E → H E → E) : Prop :=
  IsLocallyConstant (Function.uncurry c) ∧ (∀ g h, c g h ≠ 0) ∧
  (∀ g h j, c g h * c (g*h) j = g (c h j) * c g (h*j)) ∧
  ¬ ∃ b : H E → E, (∀ g, b g ≠ 0) ∧ ∀ g h, c g h * b (g*h) = b g * g (b h)

/-- The connecting cocycle of the rational lift is the order of the
constant-extension factor set. -/
def residue (a : G E → G E → F) (χ : G E → QZ) : Prop :=
  IsLocallyConstant χ ∧ (∀ g h, χ (g*h) = χ g + χ h) ∧
    ∃ lift : G E → ℚ, IsLocallyConstant lift ∧
      (∀ g, χ g = (lift g : QZ)) ∧ ∀ g h,
        lift g + lift h - lift (g*h) = ((-(a g h).intDegree : ℤ):ℚ)

theorem main :
    (∃ s : Polynomial ℤ →+* ℤ, s Polynomial.X = 0 ∧ ∀ n : ℤ, s (Polynomial.C n) = n) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : CharZero E), IsAlgClosure F E ∧
      IsAlgClosure ℚ (consts E) ∧
      ∃ (r : H E →* G E) (a : G E → G E → F) (χ : G E → QZ),
        (∀ g x, (r g x).val = g x.val) ∧ IsLocallyConstant (Function.uncurry a) ∧
        (∀ g h, a g h ≠ 0) ∧ (∀ g h j, a g h * a (g*h) j = a h j * a g (h*j)) ∧
        brauer (fun g h => algebraMap F E (a (r g) (r h))) ∧
        residue a χ ∧ (∃ g, χ g ≠ 0) ∧ (∀ ψ, residue a ψ → ∃ g, ψ g ≠ 0) := by
  sorry
end
end OMA.S_mo_435577
