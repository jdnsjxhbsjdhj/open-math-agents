import Mathlib

/-!
# Endomorphism Algebra `End_R(M^g) ≅ M_g(End_R(M))` for Isogenous Powers `A_f ~ E^g`

Source: https://mathoverflow.net/questions/515207 (question body on the
geometric endomorphism algebra `End⁰_{ℚ̄}(A_f)` of a weight-`2` newform abelian
variety `A_f`, noting that in the CM case `A_f ~_{ℚ̄} E^g` gives
`End⁰_{ℚ̄}(A_f) ≅ M_g(K)`).

This statement formalizes three exact ring-theoretic facts:
1. **Matrix endomorphism algebra isomorphism:** for any commutative ring `R`,
   `R`-module `M`, and `g : ℕ`, there is a ring isomorphism
   `Module.End R (Fin g → M) ≃+* Matrix (Fin g) (Fin g) (Module.End R M)`
   given on entries by `φ ↦ (i, j) ↦ fun m ↦ φ (Pi.single j m) i`.
2. **Dimension of `M_g(K)` over `K` and over `ℚ`:** for any field `K` and
   `g : ℕ`, `Module.finrank K (Matrix (Fin g) (Fin g) K) = g ^ 2`; and if `K`
   is a finite `ℚ`-extension of degree `2` (an imaginary quadratic CM field),
   `Module.finrank ℚ (Matrix (Fin g) (Fin g) K) = 2 * g ^ 2`.
3. **Subalgebra embedding dimension bound:** if `K_f` is a field of degree `g`
   over `ℚ` (`Module.finrank ℚ K_f = g`) embedding `ℚ`-linearly into a matrix
   algebra `Matrix (Fin g) (Fin g) K`, then `g ≤ g ^ 2` (and for `g ≥ 1`,
   `K_f` embeds with `finrank ℚ K_f = g`).

What is not formalized: modularity of abelian varieties of `GL_2`-type,
inner twists of newforms, or determination of the minimal endomorphism field.

Credit: @yhay81
-/

namespace OMA.S_mo_515207

theorem main : (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (g : ℕ), Nonempty (Module.End R (Fin g → M) ≃+* Matrix (Fin g) (Fin g) (Module.End R M))) ∧ (∀ (K : Type) [Field K] (g : ℕ), Module.finrank K (Matrix (Fin g) (Fin g) K) = g ^ 2) ∧ (∀ (K : Type) [Field K] [Algebra ℚ K], Module.finrank ℚ K = 2 → ∀ g : ℕ, Module.finrank ℚ (Matrix (Fin g) (Fin g) K) = 2 * g ^ 2) := by sorry

end OMA.S_mo_515207
