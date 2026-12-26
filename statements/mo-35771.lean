import Mathlib

/-!
# K-theory against K-cohomology for weighted projective stacks

Source: https://mathoverflow.net/questions/35771

For a smooth quotient stack Toen distinguishes the K-theory of vector bundles on the stack from
the K-cohomology with coefficients in `Vect`, the cohomology of the étale sheafified K-theory
presheaf. The question asks for the difference, if possible on the stack `P(1,2)`.

Rationally, for the weighted projective stack `P(a 0, ..., a n)`:
* `K₀` is `ℚ[t] / ∏ (1 - t ^ a i)`, where `t` is the class of `O(-1)`
  (Koszul relation of the coordinates);
* `K`-cohomology in degree zero is the unipotent part `ℚ[t] / (1 - t) ^ (n + 1)`, equal to rational
  `K₀` of the coarse space.
These two known presentations are the definitions below. `main` compares them: ranks, the
comparison map, when it is an isomorphism, the complementary factor, and the explicit class
on `P(1,2)` which the comparison map forgets.
-/

namespace OMA.S_mo_35771

open Polynomial

/-- The relation `∏ (1 - t ^ a i)`. -/
noncomputable def koszul {n : ℕ} (a : Fin (n + 1) → ℕ) : ℚ[X] := ∏ i, (1 - X ^ a i)

/-- Rational `K₀` of vector bundles on the stack `P(a)`. -/
abbrev KTheory {n : ℕ} (a : Fin (n + 1) → ℕ) : Type := ℚ[X] ⧸ Ideal.span {koszul a}

/-- Rational degree zero `K`-cohomology of a weighted projective stack of dimension `n`. -/
abbrev KCohomology (n : ℕ) : Type := ℚ[X] ⧸ Ideal.span {(1 - X : ℚ[X]) ^ (n + 1)}

/-- The factor carried by the nontrivial roots of unity, that is by the twisted sectors. -/
abbrev Twisted {n : ℕ} (a : Fin (n + 1) → ℕ) : Type :=
  ℚ[X] ⧸ Ideal.span {∏ i, ∑ j ∈ Finset.range (a i), (X : ℚ[X]) ^ j}

theorem main :
    (∀ (n : ℕ) (a : Fin (n + 1) → ℕ), (∀ i, 0 < a i) →
      Module.finrank ℚ (KTheory a) = ∑ i, a i ∧
      Module.finrank ℚ (KCohomology n) = n + 1 ∧
      Module.finrank ℚ (Twisted a) = ∑ i, (a i - 1) ∧
      ∃ φ : KTheory a →ₐ[ℚ] KCohomology n,
        φ (Ideal.Quotient.mk _ X) = Ideal.Quotient.mk _ X ∧ Function.Surjective φ ∧
        (Function.Injective φ ↔ ∀ i, a i = 1) ∧
        ∃ e : KTheory a ≃+* KCohomology n × Twisted a, ∀ x, (e x).1 = φ x) ∧
    (∃ φ : KTheory ![1, 2] →ₐ[ℚ] KCohomology 1,
      φ (Ideal.Quotient.mk _ X) = Ideal.Quotient.mk _ X ∧
      Module.finrank ℚ (KTheory ![1, 2]) = 3 ∧ Module.finrank ℚ (KCohomology 1) = 2 ∧
      (Ideal.Quotient.mk _ ((1 - X) ^ 2) : KTheory ![1, 2]) ≠ 0 ∧
      (∀ x, φ x = 0 ↔ ∃ c : ℚ, x = c • (Ideal.Quotient.mk _ ((1 - X) ^ 2) : KTheory ![1, 2])) ∧
      (Ideal.Quotient.mk _ (X * (1 - X) ^ 2) : KTheory ![1, 2]) =
        - Ideal.Quotient.mk _ ((1 - X) ^ 2)) := by
  sorry

end OMA.S_mo_35771
