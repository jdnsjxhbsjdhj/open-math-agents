import Mathlib

/-!
# Jacobian Determinant Chain Rule and Valuation Additivity in Motivic Integration

Source: https://mathoverflow.net/questions/184458 (question body on the
change-of-variables formula in motivic integration involving the order of
the Jacobian ideal).

For any commutative ring `R` and `n : ℕ` (dimension of the smooth variety `Y`),
this statement formalizes the exact determinant and valuation laws underlying
the change of variables `∫_X |ω| = ∫_Y |Jac_f| · |f* ω|`:
1. **Multiplicativity of the Jacobian determinant:** for any chain of
   differentiable maps `g ∘ f` with Jacobian matrices `J_g, J_f : Matrix (Fin n) (Fin n) R`,
   `(J_g * J_f).det = J_g.det * J_f.det`, and for a `p`-adic valuation
   `v : R → ℕ` (specifically `padicValInt p` on `ℤ`),
   `padicValInt p (J_g * J_f).det = padicValInt p J_g.det + padicValInt p J_f.det`
   whenever both determinants are nonzero!
2. **Coordinate-change (`GL_n`) invariance:** for any invertible change of
   coordinates `U : Matrix.GeneralLinearGroup (Fin n) ℤ`, `U.1.det = 1 ∨ U.1.det = -1`,
   hence `padicValInt p U.1.det = 0` and `padicValInt p (U.1 * J).det = padicValInt p J.det`
   (the Jacobian order is an intrinsic invariant independent of local coordinates!).
3. **`p`-adic measure scaling:** for any prime `p : ℕ` (`[Fact p.Prime]`) and
   nonzero integer `d : ℤ`, `‖(d : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValInt p d : ℤ))`
   (converting `ord_t Jac_f` directly to the motivic measure factor `𝕃^{-ord Jac_f}`!).

What is not formalized: arc spaces `ℒ(X)`, motivic integration on singular
varieties, or Elkik's lifting ideal.

Credit: @yhay81
-/

namespace OMA.S_mo_184458

theorem main : (∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), (A * B).det = A.det * B.det) ∧ (∀ (p n : ℕ) [Fact (Nat.Prime p)] (A B : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 → B.det ≠ 0 → padicValInt p (A * B).det = padicValInt p A.det + padicValInt p B.det) ∧ (∀ (p n : ℕ) [Fact (Nat.Prime p)] (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (J : Matrix (Fin n) (Fin n) ℤ), J.det ≠ 0 → (U.1.det = 1 ∨ U.1.det = -1) ∧ padicValInt p U.1.det = 0 ∧ padicValInt p (U.1 * J).det = padicValInt p J.det) ∧ (∀ (p : ℕ) [Fact (Nat.Prime p)] (d : ℤ), d ≠ 0 → ‖(d : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValInt p d : ℤ))) := by sorry

end OMA.S_mo_184458
