import Mathlib

/-!
# Non-Algebraizable Formal Power Series and Polarization Obstructions

Source: https://mathoverflow.net/questions/300532 (question body asking for
examples of formal schemes over `Spf(ℤ_p)` with projective special fiber over
`𝔽_p` that are not algebraizable, especially abelian schemes).

1. `ℤ_p⟦X⟧` strictly contains `ℤ_p[X]`: the polynomial-to-power-series ring
   homomorphism `Polynomial.coeToPowerSeries.ringHom : ℤ_p[X] →+* ℤ_p⟦X⟧` is
   injective and NOT surjective (witnessed by the geometric series
   `∑_{n=0}^∞ X^n`, which has infinitely many nonzero coefficients!).
2. Even over `ℤ_p`, a non-unit constant `p` makes `p ∤ 1` while `1 - p X` IS a
   unit in `ℤ_p⟦X⟧` (inverse `∑ p^n X^n`) and NOT a unit in `ℤ_p[X]`.
3. Polarization obstruction (abstract core for formal abelian surfaces): a
   nonzero `4 × 4` skew-symmetric matrix `ω` over a field `K` can be degenerate
   (`det ω = 0`, failing to define a polarization), whereas a principal
   polarization requires `det ω ≠ 0`; specifically `fromBlocks 0 E (-E) 0` with
   `E = ![![1, 0], ![0, 0]]` is skew-symmetric and has `det = 0`.

What is not formalized: Grothendieck's formal existence theorem or constructing
non-algebraizable formal abelian varieties over `Spf(ℤ_p)`.

Credit: @yhay81
-/

namespace OMA.S_mo_300532

theorem main : (∀ (R : Type) [CommRing R] [Nontrivial R], Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := R)) ∧ ¬ Function.Surjective (Polynomial.coeToPowerSeries.ringHom (R := R))) ∧ (∀ (p : ℕ) [Fact p.Prime], IsUnit (1 - PowerSeries.C (p : ℤ_[p]) * PowerSeries.X) ∧ ¬ IsUnit (1 - Polynomial.C (p : ℤ_[p]) * Polynomial.X)) ∧ (∀ (R : Type) [CommRing R], let E : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]; let ω : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := Matrix.fromBlocks 0 E (-E) 0; ω.transpose = -ω ∧ ω.det = 0) := by sorry

end OMA.S_mo_300532
