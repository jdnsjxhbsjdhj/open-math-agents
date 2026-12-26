import Mathlib

/-!
# Flatness Obstruction and Reduction Mod `p` of `W[t] / (p t)`

Source: https://mathoverflow.net/questions/331974 (question body and comment
citing the deformation base `W(𝔽_q)[t] / (p t)` as a source of non-liftable
families over `𝔽_q[[t]]`).

For a commutative ring `W` and an element `p : W`, consider the quotient ring
`R := W[X] ⧸ Ideal.span {C p * X}` and the image `t` of `X` in `R`:
1. `p • t = 0` (i.e., `mk (C p) * t = 0`).
2. Whenever `p` is not a unit in `W`, `t ≠ 0` (so if also `p ≠ 0`, `t` is a
   nonzero `p`-torsion element, obstructing flatness of `R` over `W`).
3. The special fiber `R ⧸ Ideal.span {mk (C p)}` is ring-isomorphic to
   `(W ⧸ Ideal.span {p})[X]`.

What is not formalized: Vakil's Murphy's Law for moduli spaces or smooth proper
families over `Spec W(𝔽_q)[[t]]`.

Credit: @yhay81
-/

namespace OMA.S_mo_331974

theorem main : ∀ (W : Type) [CommRing W] (p : W), let I : Ideal (Polynomial W) := Ideal.span {Polynomial.C p * Polynomial.X}; let R := Polynomial W ⧸ I; let mk : Polynomial W →+* R := Ideal.Quotient.mk I; (mk (Polynomial.C p) * mk Polynomial.X = 0) ∧ (¬ IsUnit p → mk Polynomial.X ≠ 0) ∧ Nonempty ((R ⧸ Ideal.span {mk (Polynomial.C p)}) ≃+* Polynomial (W ⧸ Ideal.span {p})) := by sorry

end OMA.S_mo_331974
