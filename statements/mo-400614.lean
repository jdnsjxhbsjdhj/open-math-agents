import Mathlib

/- Representation-theoretic and local Euler-factor foundations for the pole question on
L(s, sym^2 f x sym^2 g) at s = 1. The theorem proves five exact results:
(1) Explicit 3x3 symmetric square representation sym2Mat : M_2(K) -> M_3(K) is a monoid
homomorphism with trace tr(A)^2 - det(A) and determinant det(A)^3.
(2) Self-duality of sym^2 on SL_2: sym2Mat(A)^T Q sym2Mat(A) = det(A)^2 Q for the
symmetric matrix Q = [[0, 0, 2], [0, -1, 0], [2, 0, 0]], which is nondegenerate in
characteristic not equal to 2 (det Q = 4).
(3) Clebsch-Gordan character identity on Satake parameters: chi2(alpha)^2 = chi4(alpha) +
chi2(alpha) + 1, exhibiting the trivial representation with multiplicity 1 when f = g.
(4) Local Euler factor factorization at an unramified prime: for alpha = beta, the degree-9
polynomial prod_{i,j in {-1,0,1}} (1 - alpha^(2i) beta^(2j) X) factors as
(1 - X) * L_p(sym^2, alpha, X) * L_p(sym^4, alpha, X), exposing the zeta factor (1 - X).
(5) Ramification separation: if a group G acts on two representations V and W and some
inertia element acts nontrivially on V (ramified) and trivially on W (unramified), then
V and W cannot be G-equivariantly isomorphic. Global Rankin-Selberg theory (Jacquet-Shalika)
and analytic upper bounds on L(1, sym^2 f x sym^2 g) are not formalized. -/
namespace OMA.S_mo_400614

open Matrix

def sym2Mat {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 3) (Fin 3) K :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  !![a ^ 2, a * b, b ^ 2;
     2 * a * c, a * d + b * c, 2 * b * d;
     c ^ 2, c * d, d ^ 2]

def sym2Form (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, 2; 0, -1, 0; 2, 0, 0]

def chi2 {K : Type*} [Field K] (α : K) : K := α ^ 2 + 1 + α⁻¹ ^ 2

def chi4 {K : Type*} [Field K] (α : K) : K :=
  α ^ 4 + α ^ 2 + 1 + α⁻¹ ^ 2 + α⁻¹ ^ 4

theorem main :
    (∀ {K : Type*} [CommRing K] (A B : Matrix (Fin 2) (Fin 2) K),
      sym2Mat (1 : Matrix (Fin 2) (Fin 2) K) = 1 ∧
      sym2Mat (A * B) = sym2Mat A * sym2Mat B ∧
      Matrix.trace (sym2Mat A) = (Matrix.trace A) ^ 2 - Matrix.det A ∧
      Matrix.det (sym2Mat A) = (Matrix.det A) ^ 3) ∧
    (∀ {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K),
      (sym2Form K)ᵀ = sym2Form K ∧
      Matrix.det (sym2Form K) = 4 ∧
      (sym2Mat A)ᵀ * sym2Form K * sym2Mat A = (Matrix.det A) ^ 2 • sym2Form K) ∧
    (∀ {K : Type*} [Field K] (α : K), α ≠ 0 →
      chi2 α * chi2 α = chi4 α + chi2 α + 1) ∧
    (∀ {K : Type*} [Field K] (α X : K), α ≠ 0 →
      ((1 - α ^ 2 * α ^ 2 * X) * (1 - α ^ 2 * 1 * X) * (1 - α ^ 2 * α⁻¹ ^ 2 * X) *
       (1 - 1 * α ^ 2 * X) * (1 - 1 * 1 * X) * (1 - 1 * α⁻¹ ^ 2 * X) *
       (1 - α⁻¹ ^ 2 * α ^ 2 * X) * (1 - α⁻¹ ^ 2 * 1 * X) * (1 - α⁻¹ ^ 2 * α⁻¹ ^ 2 * X)) =
      (1 - X) *
      ((1 - α ^ 2 * X) * (1 - X) * (1 - α⁻¹ ^ 2 * X)) *
      ((1 - α ^ 4 * X) * (1 - α ^ 2 * X) * (1 - X) * (1 - α⁻¹ ^ 2 * X) * (1 - α⁻¹ ^ 4 * X))) ∧
    (∀ {G K V W : Type*} [Group G] [Field K]
      [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W)) (τ : G),
      (∃ v : V, ρ τ v ≠ v) →
      (∀ w : W, σ τ w = w) →
      ¬ ∃ e : V ≃ₗ[K] W, ∀ g : G, ∀ v : V, e (ρ g v) = σ g (e v)) := by
  sorry

end OMA.S_mo_400614
