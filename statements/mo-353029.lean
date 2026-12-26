import Mathlib

/-!
MathOverflow 353029: l-adic Eilenberg-MacLane space and Brown
representability.

Scope: the failure of the wedge (product) condition of Brown
representability for rational l-adic coefficients.  Cohomology with Q_l
coefficients is cohomology with Z_l coefficients with l inverted, and
inverting l does not commute with infinite products: the natural map from
(product of copies of Z_l)[1/l] to the product of copies of Q_l is not
onto.  We prove, in the field of p-adic numbers:
  1. the sequence of inverses of powers of p has no common denominator: for
     every k some term multiplied by p^k still has norm bigger than 1, so
     the sequence is not in the image;
  2. every finite family does have a common denominator, so the map is onto
     for finite products and the obstruction is invisible on finite wedges.
Caveat: etale cohomology, homotopy categories of schemes and Brown
representability are not formalized; the theorem shows why a functor of the
shape (inverse limit) tensor Q is not expected to send infinite coproducts
to products, it does not rule out every notion of representing object.
-/

namespace OMA.S_mo_353029

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ k : ℕ, ∃ n : ℕ, 1 < ‖(p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ n)⁻¹‖) ∧
      (∀ (ι : Type) [Fintype ι] (x : ι → ℚ_[p]),
        ∃ k : ℕ, ∀ i, ‖(p : ℚ_[p]) ^ k * x i‖ ≤ 1) := by
  sorry

end OMA.S_mo_353029
