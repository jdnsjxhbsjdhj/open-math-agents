import Mathlib

/-!
Source: https://mathoverflow.net/questions/455826
Credit: @Kay0k1

Explicit homogeneous polynomials whose zero locus is an embedded complex torus of dimension n > 1.

For every n ≥ 1 and any n elliptic curves in Weierstrass form, the product torus embeds in the
projective space with homogeneous coordinates z_a, where a runs over the functions from Fin n to
Fin 3. So the dimension is 3^n - 1, and n = 2 gives a torus in P^8. The equations are the explicit
quadrics quad (Segre relations) and cubics cub (one Weierstrass cubic on each coordinate line).
The theorem holds over every field; over the complex numbers these are the tori whose lattice is
a direct sum of n lattices of rank two.
-/

namespace OMA.S_mo_455826

open MvPolynomial

/-- Segre quadric: exchange the i-th entries of the two indices. -/
noncomputable def quad {K : Type} [Field K] {n : ℕ} (i : Fin n) (a b : Fin n → Fin 3) :
    MvPolynomial (Fin n → Fin 3) K :=
  X a * X b - X (Function.update a i (b i)) * X (Function.update b i (a i))

/-- The i-th Weierstrass cubic in the three coordinates obtained by varying the i-th entry of a. -/
noncomputable def cub {K : Type} [Field K] {n : ℕ} (W : Fin n → WeierstrassCurve K)
    (i : Fin n) (a : Fin n → Fin 3) : MvPolynomial (Fin n → Fin 3) K :=
  rename (fun c => Function.update a i c)
    (X 1 ^ 2 * X 2 + C (W i).a₁ * X 0 * X 1 * X 2 + C (W i).a₃ * X 1 * X 2 ^ 2
      - (X 0 ^ 3 + C (W i).a₂ * X 0 ^ 2 * X 2 + C (W i).a₄ * X 0 * X 2 ^ 2
        + C (W i).a₆ * X 2 ^ 3) : MvPolynomial (Fin 3) K)

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ (W : Fin n → WeierstrassCurve K),
      (∀ i a b, (quad i a b : MvPolynomial (Fin n → Fin 3) K).IsHomogeneous 2) ∧
      (∀ i a, (cub W i a).IsHomogeneous 3) ∧
      (∀ z : (Fin n → Fin 3) → K, z ≠ 0 →
        (((∀ i a b, eval z (quad i a b) = 0) ∧ (∀ i a, eval z (cub W i a) = 0)) ↔
          ∃ u : Fin n → Fin 3 → K, (∀ i, u i ≠ 0 ∧ (W i).toProjective.Equation (u i)) ∧
            ∀ a, z a = ∏ i, u i (a i))) ∧
      (∀ (u v : Fin n → Fin 3 → K), (∀ i, u i ≠ 0) → (∀ i, v i ≠ 0) →
        ∀ c : K, c ≠ 0 → (∀ a : Fin n → Fin 3, ∏ i, u i (a i) = c * ∏ i, v i (a i)) →
          ∀ i, ∃ t : K, t ≠ 0 ∧ u i = t • v i) := by
  sorry

end OMA.S_mo_455826
