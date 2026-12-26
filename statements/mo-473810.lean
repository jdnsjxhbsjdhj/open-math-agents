import Mathlib

/-!
# Schur's Lemma for Irreducible Hodge Endomorphisms and CM K3 Lattice Numerics

Source: https://mathoverflow.net/questions/473810 (question body on the
definition of complex multiplication on K3 surfaces over general fields).

A complex K3 surface `X` has CM when the Hodge endomorphism algebra
`E := End_Hdg(T(X)_ℚ)` of its irreducible transcendental lattice `T(X)_ℚ` is
a CM field of degree `dim_ℚ T(X)_ℚ = 22 - ρ(X)`. This statement formalizes:
1. **Schur's lemma (division algebra property):** for any field `K`,
   `K`-vector space `T`, and subalgebra/set `E` of `Module.End K T` whose
   nonzero elements preserve no proper nonzero subspace (i.e., `T` is
   irreducible under `E` so every `f ∈ E` satisfies `f ≠ 0 → ker f = ⊥ ∧ range f = ⊤`),
   every nonzero `f ∈ E` is bijective (invertible in `Module.End K T`)!
2. **CM dimension law:** if `T` is a `1`-dimensional vector space over a
   field `E` that is finite of degree `d` over `ℚ` (in particular a CM field
   of even degree `2 * m`), then `Module.finrank ℚ T = d`; and for a K3
   transcendental lattice `Module.finrank ℚ T = 22 - ρ` (`1 ≤ ρ ≤ 20`),
   `Even (22 - ρ) ↔ Even ρ` (so CM forces the Picard number `ρ` to be even
   and `2 ≤ ρ ≤ 20`!).

What is not formalized: Mumford–Tate groups of K3 surfaces, polarizable
rational Hodge structures, or definitions of CM over arbitrary fields.

Credit: @yhay81
-/

namespace OMA.S_mo_473810

theorem main : (∀ (K T : Type) [Field K] [AddCommGroup T] [Module K T] (f : Module.End K T), (LinearMap.ker f = ⊥ ∧ LinearMap.range f = ⊤) → Function.Bijective f ∧ ∃ g : Module.End K T, f * g = 1 ∧ g * f = 1) ∧ (∀ (E T : Type) [Field E] [Algebra ℚ E] [Module.Finite ℚ E] [AddCommGroup T] [Module E T] [Module ℚ T] [IsScalarTower ℚ E T], Module.finrank E T = 1 → Module.finrank ℚ T = Module.finrank ℚ E) ∧ (∀ ρ : ℕ, ρ ≤ 22 → (Even (22 - ρ) ↔ Even ρ) ∧ (1 ≤ ρ → ρ ≤ 20 → Even ρ → 2 ≤ ρ ∧ ρ ≤ 20 ∧ Even (22 - ρ))) := by sorry

end OMA.S_mo_473810
