import Mathlib

/-!
# Maximal Unipotent Subgroup of SL_3, Coordinate Hopf Algebra, and A_2 Scattering Diagram

Source: https://mathoverflow.net/q/334635
The question discusses cluster algebras arising from semisimple groups, specifically the
coordinate ring C[N] of the maximal unipotent subgroup N of SL_n (uni-upper triangular matrices),
noting that C[N] is finite type for small rank (SL_2, ..., SL_5), and asks about the
Gross-Hacking-Keel-Kontsevich scattering diagrams in rank 2 and for C[N].

This formalization states:
1. The maximal unipotent subgroup N_3(R) of uni-upper triangular 3x3 matrices over any
   commutative ring R is closed under multiplication, identity, and inversion; its commutator
   [g, h] lies in the center; for nontrivial R the center is precisely the set of matrices with
   a = b = 0; and N_3(R) is isomorphic to the Heisenberg group on R^3.
2. Coordinate Hopf algebra R[N_3] = R[x, y, z] and flag minors: writing Δ_1 = x, Δ_2 = y,
   Δ_12 = z, Δ_21 = x*y - z, the exchange relation Δ_1 * Δ_2 = Δ_12 + Δ_21 holds, and the
   coproduct Δ(x) = x⊗1+1⊗x, Δ(y) = y⊗1+1⊗y, Δ(z) = z⊗1+x⊗y+1⊗z, counit ε(x)=ε(y)=ε(z)=0,
   and antipode S(x)=-x, S(y)=-y, S(z)=x*y-z satisfy the exact group-law duality identities
   and Hopf algebra axioms (coassociativity, counitality, antipode).
3. Type A_2 cluster mutation 5-periodicity: over any field k, iterating (u, v) ↦ (v, (1+v)/u)
   produces the five cluster variables u, v, (1+v)/u, (1+u+v)/(u*v), (1+u)/v and returns to
   (u, v) after exactly 5 steps (whenever all denominators are nonzero).
4. Rank-2 A_2 GHKK scattering-diagram pentagon identity: defining the wall-crossing birational
   automorphisms θ_(a,b)(x, y) = (x * (1 + x^a y^b)^b, y * (1 + x^a y^b)^(-a)), we have
   θ_(1,0) ∘ θ_(0,1) = θ_(0,1) ∘ θ_(1,1) ∘ θ_(1,0) wherever all denominators are nonzero.

Not formalized: higher-rank scattering diagrams (n >= 4), theta-basis positivity, or infinite
mutation type for SL_n with n >= 6.

Credit: @yhay81
-/

namespace OMA.S_mo_334635

open scoped TensorProduct

/-- Uni-upper triangular 3x3 matrix `[[1, a, c], [0, 1, b], [0, 0, 1]]` over `R`. -/
def heisMat (R : Type) [CommRing R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r s =>
    match r, s with
    | 0, 0 => 1 | 0, 1 => a | 0, 2 => c
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => b
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

/-- Subgroup `N_3(R)` of uni-upper triangular matrices in `M_3(R)`. -/
def IsUnip3 {R : Type} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∃ a b c : R, M = heisMat R a b c

/-- One step of the type `A_2` cluster mutation `(u, v) ↦ (v, (1 + v) / u)`. -/
def mutA2 {k : Type} [Field k] (p : k × k) : k × k :=
  (p.2, (1 + p.2) / p.1)

/-- GHKK wall-crossing birational automorphism `θ_{(a,b)}(x, y) = (x(1 + x^a y^b)^b, y(1 + x^a y^b)^{-a})`. -/
def wallTheta {k : Type} [Field k] (a b : ℕ) (p : k × k) : k × k :=
  (p.1 * (1 + p.1 ^ a * p.2 ^ b) ^ b, p.2 / (1 + p.1 ^ a * p.2 ^ b) ^ a)

theorem main : ∀ (R : Type) [CommRing R], (∀ a b c a' b' c' : R, heisMat R a b c * heisMat R a' b' c' = heisMat R (a + a') (b + b') (c + c' + a * b') ∧ heisMat R a b c * heisMat R (-a) (-b) (a * b - c) = 1 ∧ (heisMat R a b c).det = 1 ∧ heisMat R a b c * heisMat R a' b' c' * heisMat R (-a) (-b) (a * b - c) * heisMat R (-a') (-b') (a' * b' - c') = heisMat R 0 0 (a * b' - a' * b)) ∧ (∀ a b c : R, (∀ a' b' c' : R, heisMat R a b c * heisMat R a' b' c' = heisMat R a' b' c' * heisMat R a b c) ↔ a = 0 ∧ b = 0) ∧ (let μ : R × R × R → R × R × R → R × R × R := fun p q => (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + p.1 * q.2.1); ∀ (p q : R × R × R), let Δ1 := fun r : R × R × R => r.1; let Δ2 := fun r : R × R × R => r.2.1; let Δ12 := fun r : R × R × R => r.2.2; let Δ21 := fun r : R × R × R => r.1 * r.2.1 - r.2.2; Δ1 p * Δ2 p = Δ12 p + Δ21 p ∧ Δ12 (μ p q) = Δ12 p + Δ1 p * Δ2 q + Δ12 q ∧ Δ1 (μ p q) = Δ1 p + Δ1 q ∧ Δ2 (μ p q) = Δ2 p + Δ2 q ∧ Δ21 (μ p q) = Δ21 p + Δ2 p * Δ1 q + Δ21 q) ∧ (∃ (Δ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R ⊗[R] MvPolynomial (Fin 3) R) (ε : MvPolynomial (Fin 3) R →ₐ[R] R) (S : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R), Δ (MvPolynomial.X 0) = MvPolynomial.X 0 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] MvPolynomial.X 0 ∧ Δ (MvPolynomial.X 1) = MvPolynomial.X 1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] MvPolynomial.X 1 ∧ Δ (MvPolynomial.X 2) = MvPolynomial.X 2 ⊗ₜ[R] 1 + MvPolynomial.X 0 ⊗ₜ[R] MvPolynomial.X 1 + 1 ⊗ₜ[R] MvPolynomial.X 2 ∧ ε (MvPolynomial.X 0) = 0 ∧ ε (MvPolynomial.X 1) = 0 ∧ ε (MvPolynomial.X 2) = 0 ∧ S (MvPolynomial.X 0) = -MvPolynomial.X 0 ∧ S (MvPolynomial.X 1) = -MvPolynomial.X 1 ∧ S (MvPolynomial.X 2) = MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ∧ (∀ p : MvPolynomial (Fin 3) R, TensorProduct.assoc R _ _ _ ((Algebra.TensorProduct.map Δ (AlgHom.id R _)) (Δ p)) = (Algebra.TensorProduct.map (AlgHom.id R _) Δ) (Δ p)) ∧ (∀ p : MvPolynomial (Fin 3) R, Algebra.TensorProduct.lid R _ ((Algebra.TensorProduct.map ε (AlgHom.id R _)) (Δ p)) = p ∧ Algebra.TensorProduct.rid R R _ ((Algebra.TensorProduct.map (AlgHom.id R _) ε) (Δ p)) = p) ∧ (∀ p : MvPolynomial (Fin 3) R, Algebra.TensorProduct.lmul' R ((Algebra.TensorProduct.map S (AlgHom.id R _)) (Δ p)) = algebraMap R _ (ε p))) ∧ (∀ (k : Type) [Field k] (u v : k), u ≠ 0 → v ≠ 0 → 1 + v ≠ 0 → 1 + u + v ≠ 0 → 1 + u ≠ 0 → mutA2 (u, v) = (v, (1 + v) / u) ∧ mutA2 (mutA2 (u, v)) = ((1 + v) / u, (1 + u + v) / (u * v)) ∧ mutA2 (mutA2 (mutA2 (u, v))) = ((1 + u + v) / (u * v), (1 + u) / v) ∧ mutA2 (mutA2 (mutA2 (mutA2 (u, v)))) = ((1 + u) / v, u) ∧ mutA2 (mutA2 (mutA2 (mutA2 (mutA2 (u, v))))) = (u, v)) ∧ (∀ (k : Type) [Field k] (x y : k), 1 + x ≠ 0 → 1 + x + x * y ≠ 0 → wallTheta 1 0 (wallTheta 0 1 (x, y)) = wallTheta 0 1 (wallTheta 1 1 (wallTheta 1 0 (x, y)))) := by sorry

end OMA.S_mo_334635
