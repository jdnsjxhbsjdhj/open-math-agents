import Mathlib

/-!
# Plücker Scaling, the `Gr(2, 4)` Quadric Relation, and Determinant Line Bundle

Source: https://mathoverflow.net/questions/91847 (question body on Grothendieck's
embedding of `Quot` into a Grassmannian and the determinant line bundle `D(m)`).

Multilinear-algebraic core of the Plücker embedding `Gr(r, N) ↪ ℙ(⋀^r K^N)`
and its pullback `O(1)|_{Gr} ≅ det`:
1. Plücker scaling: for any commutative ring `R`, `r N : ℕ`, matrix
   `A : Matrix (Fin r) (Fin N) R`, change-of-basis matrix
   `g : Matrix (Fin r) (Fin r) R`, and column selection `I : Fin r → Fin N`,
   the `r × r` minor scales by `det g`:
   `det((g * A).submatrix id I) = det g * det(A.submatrix id I)`.
2. Exact Plücker quadric for `Gr(2, 4) ↪ ℙ⁵`: for every `2 × 4` matrix `A`
   over `R`, writing `p i j := A 0 i * A 1 j - A 0 j * A 1 i`,
   `p 0 1 * p 2 3 - p 0 2 * p 1 3 + p 0 3 * p 1 2 = 0`.
3. Dimension identity: `dim Gr(2, 4) = 2 * (4 - 2) = 4 = C(4, 2) - 2` (a quadric
   hypersurface in `ℙ⁵`), and for any surjective linear map `q : V →ₗ[K] W`
   between finite-dimensional vector spaces, `finrank (ker q) + finrank W = finrank V`.

What is not formalized: cohomology vanishing for `Quot` schemes or global
sections of `D(m)` on `Quot`.

Credit: @yhay81
-/

namespace OMA.S_mo_91847

theorem main : (∀ (R : Type) [CommRing R] (r N : ℕ) (g : Matrix (Fin r) (Fin r) R) (A : Matrix (Fin r) (Fin N) R) (I : Fin r → Fin N), ((g * A).submatrix id I).det = g.det * (A.submatrix id I).det) ∧ (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 4) R), let p : Fin 4 → Fin 4 → R := fun i j ↦ A 0 i * A 1 j - A 0 j * A 1 i; p 0 1 * p 2 3 - p 0 2 * p 1 3 + p 0 3 * p 1 2 = 0) ∧ (2 * (4 - 2) = Nat.choose 4 2 - 2) ∧ (∀ (K : Type) [Field K] (V W : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] (q : V →ₗ[K] W), Function.Surjective q → Module.finrank K (LinearMap.ker q) + Module.finrank K W = Module.finrank K V) := by sorry

end OMA.S_mo_91847
